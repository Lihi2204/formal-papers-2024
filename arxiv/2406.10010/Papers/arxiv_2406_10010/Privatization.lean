module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schlögl, Roman Kuznets, Giorgio
   Cignarale, "Consistent Update Synthesis via Privatized Beliefs", arXiv:2406.10010 (v1),
   https://arxiv.org/abs/2406.10010v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2406_10010.Preliminaries
public import Papers.arxiv_2406_10010.SynthModel
public import Papers.arxiv_2406_10010.SynthTrees

/-!
# Privatization and Walk Accessibility (`arXiv:2406.10010v1`)

Section 4 results from Schlögl–Kuznets–Cignarale, *Consistent Update Synthesis via Privatized
Beliefs* (`arXiv:2406.10010v1`, Section 4): bridges between clusters, root walks, and walk
accessibility; walk-accessibility characterizations of privatization and weak privatization;
privatization of the synthesized pointed action model $(\mathcal{U}_\varphi, 0)$; projection of
pointed-update clusters onto action and Kripke clusters; and weak privatization of pointed updates
with privatized (and synthesized) action models.

## Main declarations

- `Papers.arxiv_2406_10010.mem_cluster_iff_relWalk`,
  `Papers.arxiv_2406_10010.mem_cluster_iff_exists_walk`,
  `Papers.arxiv_2406_10010.mem_cluster_nsr_iff_exists_walkAcc`,
  `Papers.arxiv_2406_10010.mem_agSeq_walkAcc_iff`: bridges between clusters, frame walks, and
  walk accessibility (`def:rootw_nsr`–`def:wacc`).
- `Papers.arxiv_2406_10010.isPrivatized_iff_walkAcc`,
  `Papers.arxiv_2406_10010.isPrivatized_iff_walkAcc_subsingleton`,
  `Papers.arxiv_2406_10010.isWeaklyPrivatized_iff_walkAcc`: walk-accessibility characterizations
  of privatization and weak privatization (`cor:privat_via_wacc`, `cor:weakly_privat_via_wacc`).
- `Papers.arxiv_2406_10010.modalTreeEdge_parent_unique`,
  `Papers.arxiv_2406_10010.isTreePath_root_inj`,
  `Papers.arxiv_2406_10010.cluster_synthActionRel_eq`,
  `Papers.arxiv_2406_10010.synth_action_isPrivatized`: unique-path tree structure and proof that
  $(\mathcal{U}_\varphi, 0)$ is privatized w.r.t. any DBI normal formula $\varphi$
  (`thm:synth_ac_privatized`).
- `Papers.arxiv_2406_10010.mem_cluster_pointedUpdate_subset`,
  `Papers.arxiv_2406_10010.pointedUpdate_isWeaklyPrivatized_of_isWeaklyPrivatized`,
  `Papers.arxiv_2406_10010.pointedUpdate_isWeaklyPrivatized_of_isPrivatized`,
  `Papers.arxiv_2406_10010.synth_pointedUpdate_isWeaklyPrivatized`: cluster projection under
  pointed updates and weak privatization of $\mathcal{M} \odot \mathcal{U}_\varphi$
  (`lem:rootp_up_equiv_act`, `thm:update_with_privatized_ac_leads_to_weakly_privatized_em`,
  `thm:synth_ac_privatizing`).

## Source correspondence

- `main.tex` (`\label{def:rootp}`–`\label{def:wacc}`):
  `mem_cluster_iff_exists_walk`, `mem_cluster_nsr_iff_exists_walkAcc`, `mem_agSeq_walkAcc_iff`,
  and `isNsrSeq_agSeq_of_mem_rootPaths` (from `SynthTrees`).
- `main.tex`:
  `isPrivatized_iff_walkAcc`, `isPrivatized_iff_walkAcc_subsingleton`,
  `isPrivatized_iff_walkAcc_ncard`.
- `main.tex`:
  `isWeaklyPrivatized_iff_walkAcc`, `isWeaklyPrivatized_iff_walkAcc_subsingleton`,
  `isWeaklyPrivatized_iff_walkAcc_ncard`.
- `main.tex`:
  `synth_action_isPrivatized`.
- `main.tex`:
  `mem_cluster_pointedUpdate_subset`.
- `main.tex`:
  `pointedUpdate_isWeaklyPrivatized_of_isPrivatized`,
  `pointedUpdate_isWeaklyPrivatized_of_isWeaklyPrivatized`.
- `main.tex`:
  `synth_pointedUpdate_isWeaklyPrivatized`.

## Formalization Notes

In `main.tex` (`\label{cor:weakly_privat_via_wacc}`, L1996), the
prose reads "is privatized" instead of the intended "is weakly privatized" (as shown by the
corollary heading, label, omitted cluster-nonemptiness clause, and proof citation of
`\label{def:weakly_privatized}`). `isWeaklyPrivatized_iff_walkAcc` formalizes the intended
equivalence for `IsWeaklyPrivatized`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_10010

open MultiModal

universe u v w e

variable {I : Type u} {P : Type v} {W : Type w} {E : Type e}

section WalkAndClusterBridges

/-- Step identity for `walkEnd` across any prepended edge. -/
theorem walkEnd_cons_eq {α : Type*} (w : α) (e : TreeEdge α I) (tl : List (TreeEdge α I)) :
    walkEnd w (e :: tl) = walkEnd e.dst tl := by
  cases tl with
  | nil => rfl
  | cons e' tl' => exact walkEnd_cons w e.dst e (e' :: tl') (List.cons_ne_nil _ _)

/-- Endpoint of a walk with a final edge appended at the back. -/
theorem walkEnd_append_singleton {α : Type*} (w : α) (σ : List (TreeEdge α I))
    (e : TreeEdge α I) :
    walkEnd w (σ ++ [e]) = e.dst := by
  induction σ generalizing w with
  | nil => rfl
  | cons e₀ tl ih =>
    rw [List.cons_append, walkEnd_cons_eq]
    exact ih e₀.dst

/-- Membership in `cluster R w s` coincides with existence of a `RelWalk R w s u`. -/
theorem mem_cluster_iff_relWalk {R : I → SetRel W W} {w u : W} {s : List I} :
    u ∈ cluster R w s ↔ RelWalk R w s u := by
  induction s generalizing w with
  | nil =>
    rw [cluster_nil, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by subst h; exact RelWalk.nil _, fun h ↦ by cases h; rfl⟩
  | cons i s ih =>
    rw [cluster_cons, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hrv, hv⟩
      exact RelWalk.cons hrv ((ih (w := v)).mp hv)
    · intro h
      cases h with | cons hrv hrest => exact ⟨_, hrv, (ih.mpr hrest)⟩

/-- Cluster membership `u ∈ cluster R w s` holds iff there is a frame walk starting at `w` with
agent sequence `s` and endpoint `u` (`def:rootw_nsr`–`def:cluster`). -/
theorem mem_cluster_iff_exists_walk {R : I → SetRel W W} {w u : W} {s : List I} :
    u ∈ cluster R w s ↔ ∃ τ ∈ rootWalks R w, agSeq τ = s ∧ walkEnd w τ = u := by
  constructor
  · intro hu
    induction s generalizing w with
    | nil =>
      rw [cluster_nil, Set.mem_singleton_iff] at hu
      exact ⟨[], IsFrameWalk.nil w, rfl, hu.symm⟩
    | cons i s ih =>
      rw [cluster_cons, Set.mem_ofPred_eq] at hu
      obtain ⟨v, hrv, hv⟩ := hu
      obtain ⟨τ, hτ, hseq, hend⟩ := ih hv
      refine ⟨⟨w, v, i⟩ :: τ, IsFrameWalk.cons hrv hτ, ?_, ?_⟩
      · simp [hseq]
      · rw [walkEnd_cons_eq]; exact hend
  · rintro ⟨τ, hτ, rfl, rfl⟩
    change IsFrameWalk R w τ at hτ
    induction hτ with
    | nil w => simp
    | @cons u₁ u₂ i tl h₁₂ _ ih =>
      rw [agSeq_cons, walkEnd_cons_eq, cluster_cons]
      exact ⟨u₂, h₁₂, ih⟩

/-- For any non-self-repeating sequence `s`, `u ∈ cluster R w s` holds iff `u` is reached by a
walk in `walkAcc u R w` whose agent sequence is `s` (`def:rootw_nsr`–`def:wacc`). -/
theorem mem_cluster_nsr_iff_exists_walkAcc {R : I → SetRel W W} {w u : W} {s : List I}
    (hs : IsNsrSeq s) :
    u ∈ cluster R w s ↔ ∃ τ ∈ walkAcc u R w, agSeq τ = s := by
  rw [mem_cluster_iff_exists_walk]
  constructor
  · rintro ⟨τ, hτ, hseq, hend⟩
    exact ⟨τ, ⟨⟨hτ, hseq.symm ▸ hs⟩, hend⟩, hseq⟩
  · rintro ⟨τ, ⟨⟨hτ, _⟩, hend⟩, hseq⟩
    exact ⟨τ, hτ, hseq, hend⟩

/-- Characterization of the image `agSeq '' walkAcc u R w` (`def:agseq`, `def:wacc`). -/
theorem mem_agSeq_walkAcc_iff {R : I → SetRel W W} {w u : W} {s : List I} :
    s ∈ agSeq '' walkAcc u R w ↔ IsNsrSeq s ∧ u ∈ cluster R w s := by
  constructor
  · rintro ⟨τ, ⟨⟨hτ, hnsr⟩, hend⟩, rfl⟩
    exact ⟨hnsr, mem_cluster_iff_exists_walk.mpr ⟨τ, hτ, rfl, hend⟩⟩
  · rintro ⟨hnsr, hu⟩
    obtain ⟨τ, hτ, hseq⟩ := (mem_cluster_nsr_iff_exists_walkAcc hnsr).mp hu
    exact ⟨τ, hτ, hseq⟩

/-- Every privatized pointed frame is weakly privatized (`def:privatized`,
`def:weakly_privatized`). -/
theorem IsPrivatized.isWeaklyPrivatized {R : I → SetRel W W} {w : W} {φ : Formula I P}
    {v : DBIView I P φ} (h : IsPrivatized R w v) : IsWeaklyPrivatized R w v :=
  fun σ hσ ↦ (h σ hσ).2

/-- Decomposition of `IsPrivatized` into cluster nonemptiness and `IsWeaklyPrivatized`. -/
theorem isPrivatized_iff_nonempty_and_weaklyPrivatized {R : I → SetRel W W} {w : W}
    {φ : Formula I P} (v : DBIView I P φ) :
    IsPrivatized R w v ↔
      (∀ σ ∈ rootPaths v, (cluster R w (agSeq σ)).Nonempty) ∧ IsWeaklyPrivatized R w v :=
  ⟨fun h ↦ ⟨fun σ hσ ↦ (h σ hσ).1, h.isWeaklyPrivatized⟩,
   fun ⟨hne, hw⟩ σ hσ ↦ ⟨hne σ hσ, hw σ hσ⟩⟩

end WalkAndClusterBridges

section WalkAccCharacterization

private theorem encard_eq_one_iff_subsingleton_nonempty {α : Type*} {S : Set α} :
    S.encard = 1 ↔ S.Subsingleton ∧ S.Nonempty := by
  rw [Set.encard_eq_one]
  exact ⟨by rintro ⟨a, rfl⟩; exact ⟨Set.subsingleton_singleton, Set.singleton_nonempty a⟩,
    fun ⟨hsub, ⟨a, ha⟩⟩ ↦ ⟨a, hsub.eq_singleton_of_mem ha⟩⟩

private theorem disjoint_clusters_iff_walkAcc_encard_eq_one
    {R : I → SetRel W W} {w : W} {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {σ : List (TreeEdge (ModalTreeNode v) I)}
    (hσ : σ ∈ rootPaths v) :
    (∀ s : List I, IsNsrSeq s → s ≠ agSeq σ →
      Disjoint (cluster R w (agSeq σ)) (cluster R w s)) ↔
    ∀ s ∈ cluster R w (agSeq σ), (agSeq '' walkAcc s R w).encard = 1 := by
  have hnsrσ : IsNsrSeq (agSeq σ) := isNsrSeq_agSeq_of_mem_rootPaths hφ v hσ
  constructor
  · intro hdisj s hs
    rw [Set.encard_eq_one]
    refine ⟨agSeq σ, Set.ext fun t ↦ ?_⟩
    rw [mem_agSeq_walkAcc_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, hst⟩
      by_contra hne
      exact Set.disjoint_left.mp (hdisj t ht hne) hs hst
    · rintro rfl
      exact ⟨hnsrσ, hs⟩
  · intro hcard t ht hne
    rw [Set.disjoint_left]
    intro s hs hst
    obtain ⟨a, ha⟩ := Set.encard_eq_one.mp (hcard s hs)
    have h1 : agSeq σ ∈ ({a} : Set (List I)) := ha ▸ mem_agSeq_walkAcc_iff.mpr ⟨hnsrσ, hs⟩
    have h2 : t ∈ ({a} : Set (List I)) := ha ▸ mem_agSeq_walkAcc_iff.mpr ⟨ht, hst⟩
    rw [Set.mem_singleton_iff] at h1 h2
    exact hne (h2.trans h1.symm)

/-- Walk-accessibility characterization of weak privatization (`cor:weakly_privat_via_wacc`,
intended statement for `IsWeaklyPrivatized`). -/
theorem isWeaklyPrivatized_iff_walkAcc {R : I → SetRel W W} {w : W}
    {φ : Formula I P} (hφ : IsDBINormal φ) (v : DBIView I P φ) :
    IsWeaklyPrivatized R w v ↔
      ∀ σ ∈ rootPaths v, ∀ s ∈ cluster R w (agSeq σ),
        (agSeq '' walkAcc s R w).encard = 1 := by
  constructor
  · intro h σ hσ
    exact (disjoint_clusters_iff_walkAcc_encard_eq_one hφ v hσ).mp (h σ hσ)
  · intro h σ hσ
    exact (disjoint_clusters_iff_walkAcc_encard_eq_one hφ v hσ).mpr (h σ hσ)

/-- Walk-accessibility characterization of weak privatization in `.Subsingleton ∧ .Nonempty` form
(`cor:weakly_privat_via_wacc`). -/
theorem isWeaklyPrivatized_iff_walkAcc_subsingleton {R : I → SetRel W W} {w : W}
    {φ : Formula I P} (hφ : IsDBINormal φ) (v : DBIView I P φ) :
    IsWeaklyPrivatized R w v ↔
      ∀ σ ∈ rootPaths v, ∀ s ∈ cluster R w (agSeq σ),
        (agSeq '' walkAcc s R w).Subsingleton ∧ (agSeq '' walkAcc s R w).Nonempty := by
  rw [isWeaklyPrivatized_iff_walkAcc hφ v]
  simp only [encard_eq_one_iff_subsingleton_nonempty]

/-- Walk-accessibility characterization of weak privatization using `Set.ncard`
(`cor:weakly_privat_via_wacc`). -/
theorem isWeaklyPrivatized_iff_walkAcc_ncard {R : I → SetRel W W} {w : W}
    {φ : Formula I P} (hφ : IsDBINormal φ) (v : DBIView I P φ) :
    IsWeaklyPrivatized R w v ↔
      ∀ σ ∈ rootPaths v, ∀ s ∈ cluster R w (agSeq σ),
        (agSeq '' walkAcc s R w).ncard = 1 := by
  rw [isWeaklyPrivatized_iff_walkAcc hφ v]
  simp only [Set.encard_eq_one, Set.ncard_eq_one]

/-- Walk-accessibility characterization of privatization (`cor:privat_via_wacc`). -/
theorem isPrivatized_iff_walkAcc {R : I → SetRel W W} {w : W}
    {φ : Formula I P} (hφ : IsDBINormal φ) (v : DBIView I P φ) :
    IsPrivatized R w v ↔
      ∀ σ ∈ rootPaths v,
        (cluster R w (agSeq σ)).Nonempty ∧
          ∀ s ∈ cluster R w (agSeq σ), (agSeq '' walkAcc s R w).encard = 1 := by
  rw [isPrivatized_iff_nonempty_and_weaklyPrivatized, isWeaklyPrivatized_iff_walkAcc hφ v]
  exact ⟨fun ⟨h₁, h₂⟩ σ hσ ↦ ⟨h₁ σ hσ, h₂ σ hσ⟩,
    fun h ↦ ⟨fun σ hσ ↦ (h σ hσ).1, fun σ hσ ↦ (h σ hσ).2⟩⟩

/-- Walk-accessibility characterization of privatization in `.Subsingleton ∧ .Nonempty` form
(`cor:privat_via_wacc`). -/
theorem isPrivatized_iff_walkAcc_subsingleton {R : I → SetRel W W} {w : W}
    {φ : Formula I P} (hφ : IsDBINormal φ) (v : DBIView I P φ) :
    IsPrivatized R w v ↔
      ∀ σ ∈ rootPaths v,
        (cluster R w (agSeq σ)).Nonempty ∧
          ∀ s ∈ cluster R w (agSeq σ),
            (agSeq '' walkAcc s R w).Subsingleton ∧ (agSeq '' walkAcc s R w).Nonempty := by
  rw [isPrivatized_iff_walkAcc hφ v]
  simp only [encard_eq_one_iff_subsingleton_nonempty]

/-- Walk-accessibility characterization of privatization using `Set.ncard`
(`cor:privat_via_wacc`). -/
theorem isPrivatized_iff_walkAcc_ncard {R : I → SetRel W W} {w : W}
    {φ : Formula I P} (hφ : IsDBINormal φ) (v : DBIView I P φ) :
    IsPrivatized R w v ↔
      ∀ σ ∈ rootPaths v,
        (cluster R w (agSeq σ)).Nonempty ∧
          ∀ s ∈ cluster R w (agSeq σ), (agSeq '' walkAcc s R w).ncard = 1 := by
  rw [isPrivatized_iff_walkAcc hφ v]
  simp only [Set.encard_eq_one, Set.ncard_eq_one]

end WalkAccCharacterization

section SynthesizedActionPrivatization

/-- Canonical embedding of modal syntactic tree nodes `ModalTreeNode v` into action events
`SynthEvent v`. -/
def ModalTreeNode.toSynthEvent {φ : Formula I P} {v : DBIView I P φ} :
    ModalTreeNode v → SynthEvent v
  | .root => .root
  | .node p => .node p

/-- Structural expansion of `ModalTreeNode.toSynthEvent`. -/
theorem toSynthEvent_def {φ : Formula I P} {v : DBIView I P φ} :
    (ModalTreeNode.toSynthEvent : ModalTreeNode v → SynthEvent v) =
      fun u ↦ match u with | .root => .root | .node p => .node p := by
  funext u; cases u <;> rfl

/-- Reduction of `ModalTreeNode.toSynthEvent` at `ModalTreeNode.root`. -/
@[simp] theorem toSynthEvent_root {φ : Formula I P} {v : DBIView I P φ} :
    (ModalTreeNode.root : ModalTreeNode v).toSynthEvent = .root := by rfl

/-- Reduction of `ModalTreeNode.toSynthEvent` at `ModalTreeNode.node p`. -/
@[simp] theorem toSynthEvent_node {φ : Formula I P} {v : DBIView I P φ} (p : SynthPos v) :
    (ModalTreeNode.node p).toSynthEvent = .node p := by rfl

/-- Injectivity of `ModalTreeNode.toSynthEvent`. -/
theorem toSynthEvent_inj {φ : Formula I P} {v : DBIView I P φ}
    {u₁ u₂ : ModalTreeNode v} :
    u₁.toSynthEvent = u₂.toSynthEvent ↔ u₁ = u₂ := by
  cases u₁ <;> cases u₂ <;> simp [ModalTreeNode.toSynthEvent]

/-- No tree node maps to `SynthEvent.sink` under `ModalTreeNode.toSynthEvent`. -/
theorem toSynthEvent_ne_sink {φ : Formula I P} {v : DBIView I P φ}
    (u : ModalTreeNode v) : u.toSynthEvent ≠ .sink := by
  cases u <;> simp

/-- Every non-root node `.node p` in $\mathcal{T}_\varphi$ has a unique parent node and edge
label (`def:Synthtree`). -/
theorem modalTreeEdge_parent_unique {φ : Formula I P} {v : DBIView I P φ}
    {u₁ u₂ : ModalTreeNode v} {p : SynthPos v} {j₁ j₂ : I}
    (h₁ : ModalTreeEdge u₁ (.node p) j₁) (h₂ : ModalTreeEdge u₂ (.node p) j₂) :
    u₁ = u₂ ∧ j₁ = j₂ := by
  induction v with
  | boxProp =>
    cases p; cases h₁; cases h₂; exact ⟨rfl, rfl⟩
  | boxSub v ih =>
    cases p with
    | boxSubTop =>
      cases h₁; cases h₂; exact ⟨rfl, rfl⟩
    | boxSubChild _ k =>
      cases h₁ with
      | boxSub_top_child _ hk₁ =>
        cases h₂ with
        | boxSub_top_child _ hk₂ =>
          obtain ⟨_, rfl⟩ := ih hk₁ hk₂; exact ⟨rfl, rfl⟩
        | boxSub_step _ hk₂ =>
          obtain ⟨hcontr, _⟩ := ih hk₁ hk₂; cases hcontr
      | boxSub_step _ hk₁ =>
        cases h₂ with
        | boxSub_top_child _ hk₂ =>
          obtain ⟨hcontr, _⟩ := ih hk₁ hk₂; cases hcontr
        | boxSub_step _ hk₂ =>
          obtain ⟨hp, rfl⟩ := ih hk₁ hk₂; cases hp; exact ⟨rfl, rfl⟩
  | boxAnd hξ v ih =>
    cases p with
    | boxAndTop =>
      cases h₁; cases h₂; exact ⟨rfl, rfl⟩
    | boxAndChild _ _ k =>
      cases h₁ with
      | boxAnd_top_child _ _ hk₁ =>
        cases h₂ with
        | boxAnd_top_child _ _ hk₂ =>
          obtain ⟨_, rfl⟩ := ih hk₁ hk₂; exact ⟨rfl, rfl⟩
        | boxAnd_step _ _ hk₂ =>
          obtain ⟨hcontr, _⟩ := ih hk₁ hk₂; cases hcontr
      | boxAnd_step _ _ hk₁ =>
        cases h₂ with
        | boxAnd_top_child _ _ hk₂ =>
          obtain ⟨hcontr, _⟩ := ih hk₁ hk₂; cases hcontr
        | boxAnd_step _ _ hk₂ =>
          obtain ⟨hp, rfl⟩ := ih hk₁ hk₂; cases hp; exact ⟨rfl, rfl⟩
  | and v₁ v₂ ih₁ ih₂ =>
    cases p with
    | andLeft _ _ k =>
      cases h₁ with
      | and_left_root _ _ hk₁ =>
        cases h₂ with
        | and_left_root _ _ hk₂ =>
          obtain ⟨_, rfl⟩ := ih₁ hk₁ hk₂; exact ⟨rfl, rfl⟩
        | and_left_step _ _ hk₂ =>
          obtain ⟨hcontr, _⟩ := ih₁ hk₁ hk₂; cases hcontr
      | and_left_step _ _ hk₁ =>
        cases h₂ with
        | and_left_root _ _ hk₂ =>
          obtain ⟨hcontr, _⟩ := ih₁ hk₁ hk₂; cases hcontr
        | and_left_step _ _ hk₂ =>
          obtain ⟨hp, rfl⟩ := ih₁ hk₁ hk₂; cases hp; exact ⟨rfl, rfl⟩
    | andRight _ _ k =>
      cases h₁ with
      | and_right_root _ _ hk₁ =>
        cases h₂ with
        | and_right_root _ _ hk₂ =>
          obtain ⟨_, rfl⟩ := ih₂ hk₁ hk₂; exact ⟨rfl, rfl⟩
        | and_right_step _ _ hk₂ =>
          obtain ⟨hcontr, _⟩ := ih₂ hk₁ hk₂; cases hcontr
      | and_right_step _ _ hk₁ =>
        cases h₂ with
        | and_right_root _ _ hk₂ =>
          obtain ⟨hcontr, _⟩ := ih₂ hk₁ hk₂; cases hcontr
        | and_right_step _ _ hk₂ =>
          obtain ⟨hp, rfl⟩ := ih₂ hk₁ hk₂; cases hp; exact ⟨rfl, rfl⟩

private theorem isTreePath_snoc_cases {φ : Formula I P} {v : DBIView I P φ}
    {u : ModalTreeNode v} {σ : List (TreeEdge (ModalTreeNode v) I)}
    (h : IsTreePath v u σ) :
    (σ = [] ∧ walkEnd u σ = u) ∨
      ∃ (σ' : List (TreeEdge (ModalTreeNode v) I)) (u' u'' : ModalTreeNode v) (j : I),
        σ = σ' ++ [⟨u', u'', j⟩] ∧ IsTreePath v u σ' ∧ walkEnd u σ' = u' ∧
          ModalTreeEdge u' u'' j ∧ walkEnd u σ = u'' := by
  induction h with
  | nil u => exact Or.inl ⟨rfl, rfl⟩
  | @cons u₁ u₂ i tl he htl ih =>
    rcases ih with ⟨rfl, _⟩ | ⟨tl', u', u'', j, rfl, htl', hend', he', hend''⟩
    · exact Or.inr ⟨[], u₁, u₂, i, rfl, IsTreePath.nil u₁, rfl, he, rfl⟩
    · refine Or.inr ⟨⟨u₁, u₂, i⟩ :: tl', u', u'', j, rfl, IsTreePath.cons he htl', ?_, he', ?_⟩
      · rw [walkEnd_cons_eq]; exact hend'
      · rw [walkEnd_cons_eq]; exact hend''

private theorem isTreePath_root_inj_aux {φ : Formula I P} {v : DBIView I P φ} :
    ∀ n : ℕ, ∀ {σ₁ σ₂ : List (TreeEdge (ModalTreeNode v) I)},
      σ₁.length = n →
      IsTreePath v .root σ₁ → IsTreePath v .root σ₂ →
      walkEnd .root σ₁ = walkEnd .root σ₂ → σ₁ = σ₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ₁ σ₂ hlen h₁ h₂ hend
    rcases isTreePath_snoc_cases h₁ with
        ⟨rfl, hend₁⟩ | ⟨σ₁', u₁', u₁'', j₁, rfl, h₁', hend₁', he₁, hend₁''⟩
    · rcases isTreePath_snoc_cases h₂ with
          ⟨rfl, _⟩ | ⟨σ₂', u₂', u₂'', j₂, rfl, _, _, he₂, hend₂''⟩
      · rfl
      · exfalso
        rw [hend₁, hend₂''] at hend
        exact not_modalTreeEdge_root u₂' j₂ (hend ▸ he₂)
    · rcases isTreePath_snoc_cases h₂ with
          ⟨rfl, hend₂⟩ | ⟨σ₂', u₂', u₂'', j₂, rfl, h₂', hend₂', he₂, hend₂''⟩
      · exfalso
        rw [hend₁'', hend₂] at hend
        exact not_modalTreeEdge_root u₁' j₁ (hend.symm ▸ he₁)
      · rw [hend₁'', hend₂''] at hend
        subst hend
        cases u₁'' with
        | root => exact False.elim (not_modalTreeEdge_root u₁' j₁ he₁)
        | node p =>
          obtain ⟨rfl, rfl⟩ := modalTreeEdge_parent_unique he₁ he₂
          have hlen' : σ₁'.length < n := by rw [← hlen]; simp
          have heq' := ih σ₁'.length hlen' rfl h₁' h₂' (hend₁'.trans hend₂'.symm)
          rw [heq']

/-- Two root paths in $\mathcal{T}_\varphi$ reaching the same node are identical (`def:rootp`). -/
theorem isTreePath_root_inj {φ : Formula I P} {v : DBIView I P φ}
    {σ₁ σ₂ : List (TreeEdge (ModalTreeNode v) I)}
    (h₁ : IsTreePath v .root σ₁) (h₂ : IsTreePath v .root σ₂)
    (hend : walkEnd .root σ₁ = walkEnd .root σ₂) :
    σ₁ = σ₂ :=
  isTreePath_root_inj_aux σ₁.length rfl h₁ h₂ hend

/-- Every edge of $\mathcal{T}_\varphi$ gives a transition in `synthActionRel v` under DBI normal
form (`def:synth_am1`, `def:Synthtree`). -/
theorem modalTreeEdge_mem_synthActionRel {φ : Formula I P} (hφ : IsDBINormal φ)
    {v : DBIView I P φ} {u₁ u₂ : ModalTreeNode v} {j : I}
    (he : ModalTreeEdge u₁ u₂ j) :
    (u₁.toSynthEvent, u₂.toSynthEvent) ∈ synthActionRel v j := by
  cases u₂ with
  | root => exact False.elim (not_modalTreeEdge_root u₁ j he)
  | node p₂ =>
    cases u₁ with
    | root => exact (mem_synthActionRel_root_node_iff v p₂ j).mpr he
    | node p₁ =>
      have hne : p₁ ≠ p₂ := fun h ↦ modalTreeEdge_irrefl (.node p₁) j (h ▸ he)
      exact (mem_synthActionRel_node_node_iff hφ v hne).mpr he

/-- Under DBI normal form, every cluster in `synthActionRel v` is the singleton
`{synthWalkEnd v α s}`. -/
theorem cluster_synthActionRel_eq {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) [DecidableEq I] (α : SynthEvent v) (s : List I) :
    cluster (synthActionRel v) α s = {synthWalkEnd v α s} := by
  ext β
  rw [mem_cluster_iff_relWalk, relWalk_synthActionRel_iff hφ v α s β, Set.mem_singleton_iff]

/-- Deterministic endpoint of `synthWalkEnd` along the agent sequence of a tree path. -/
theorem synthWalkEnd_agSeq_of_isTreePath {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) [DecidableEq I] {u : ModalTreeNode v}
    {σ : List (TreeEdge (ModalTreeNode v) I)} (hp : IsTreePath v u σ) :
    synthWalkEnd v u.toSynthEvent (agSeq σ) = (walkEnd u σ).toSynthEvent := by
  induction hp with
  | nil u => simp
  | @cons u₁ u₂ j tl he _ ih =>
    have hstep : synthNext v j u₁.toSynthEvent = u₂.toSynthEvent :=
      ((mem_synthActionRel_iff hφ v j u₁.toSynthEvent u₂.toSynthEvent).mp
        (modalTreeEdge_mem_synthActionRel hφ he)).symm
    rw [agSeq_cons, synthWalkEnd_cons, hstep, ih, walkEnd_cons_eq]

/-- Any non-self-repeating `synthWalkEnd` walk between tree nodes that avoids immediate self-loops
lifts back to a tree path in $\mathcal{T}_\varphi$. -/
theorem exists_isTreePath_of_synthWalkEnd {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) [DecidableEq I] :
    ∀ {s : List I}, IsNsrSeq s → ∀ {u₁ u₂ : ModalTreeNode v},
      (∀ p₁ : SynthPos v, u₁ = .node p₁ → ∀ j s', s = j :: s' → j ≠ modalTreeLabel p₁) →
      synthWalkEnd v u₁.toSynthEvent s = u₂.toSynthEvent →
      ∃ τ : List (TreeEdge (ModalTreeNode v) I),
        IsTreePath v u₁ τ ∧ agSeq τ = s ∧ walkEnd u₁ τ = u₂
  | [], _, u₁, u₂, _, hend => by
    rw [synthWalkEnd_nil, toSynthEvent_inj] at hend
    subst hend
    exact ⟨[], IsTreePath.nil u₁, rfl, rfl⟩
  | j :: s', hs, u₁, u₂, hnolabel, hend => by
    rw [synthWalkEnd_cons] at hend
    have hne_root := synthNext_root_ne_root v j u₁.toSynthEvent
    rcases hnext : synthNext v j u₁.toSynthEvent with _ | _ | p₂
    · exact False.elim (hne_root hnext)
    · exfalso
      rw [hnext, synthWalkEnd_sink] at hend
      exact toSynthEvent_ne_sink u₂ hend.symm
    · have hrel : (u₁.toSynthEvent, .node p₂) ∈ synthActionRel v j :=
        (mem_synthActionRel_iff hφ v j u₁.toSynthEvent (.node p₂)).mpr hnext.symm
      have he : ModalTreeEdge u₁ (.node p₂) j := by
        cases u₁ with
        | root => exact (mem_synthActionRel_root_node_iff v p₂ j).mp hrel
        | node p₁ =>
          have hne : p₁ ≠ p₂ := by
            rintro rfl
            exact hnolabel p₁ rfl j s' rfl ((mem_synthActionRel_node_self_iff v p₁ j).mp hrel)
          exact (mem_synthActionRel_node_node_iff hφ v hne).mp hrel
      have hs' : IsNsrSeq s' := by
        cases s' with
        | nil => exact isNsrSeq_nil
        | cons j' s'' => exact ((isNsrSeq_cons_cons j j' s'').mp hs).2
      have hnolabel' : ∀ p : SynthPos v,
          (ModalTreeNode.node p₂ : ModalTreeNode v) = .node p →
          ∀ j' s'', s' = j' :: s'' → j' ≠ modalTreeLabel p := by
        intro p hp j' s'' hs_eq
        cases hp
        subst hs_eq
        have hjj' : j ≠ j' := ((isNsrSeq_cons_cons j j' s'').mp hs).1
        rw [← modalTreeEdge_agent_eq_label he]
        exact hjj'.symm
      rw [hnext] at hend
      obtain ⟨τ', hτ', hseq', hend'⟩ :=
        exists_isTreePath_of_synthWalkEnd hφ v hs' hnolabel' hend
      refine ⟨⟨u₁, .node p₂, j⟩ :: τ', IsTreePath.cons he hτ', ?_, ?_⟩
      · simp [hseq']
      · rw [walkEnd_cons_eq]; exact hend'

/-- Any non-self-repeating sequence `s` reaching the same event in `synthActionRel v` from `.root`
as a root path `σ ∈ rootPaths v` must equal `agSeq σ`. -/
theorem agSeq_eq_of_isNsrSeq_of_synthWalkEnd_eq {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) [DecidableEq I] {σ : List (TreeEdge (ModalTreeNode v) I)}
    (hσ : σ ∈ rootPaths v) {s : List I} (hs : IsNsrSeq s)
    (hend : synthWalkEnd v .root s = synthWalkEnd v .root (agSeq σ)) :
    s = agSeq σ := by
  have hwalk := synthWalkEnd_agSeq_of_isTreePath hφ v hσ
  rw [toSynthEvent_root] at hwalk
  rw [hwalk, ← toSynthEvent_root] at hend
  obtain ⟨τ, hτ, hseq, hendτ⟩ :=
    exists_isTreePath_of_synthWalkEnd hφ v hs (u₁ := .root) (fun p hp _ _ _ ↦ by cases hp) hend
  rw [← hseq, isTreePath_root_inj hτ hσ hendτ]

/-- For any DBI normal formula $\varphi$, the synthesized pointed action frame
$(\mathcal{U}_\varphi, 0)$ is privatized w.r.t. $\varphi$ (`thm:synth_ac_privatized`). -/
theorem synth_action_isPrivatized {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) :
    IsPrivatized (synthActionRel v) .root v := by
  classical
  intro σ hσ
  rw [cluster_synthActionRel_eq hφ v .root (agSeq σ)]
  refine ⟨Set.singleton_nonempty _, fun s hs hne ↦ ?_⟩
  rw [cluster_synthActionRel_eq hφ v .root s, Set.disjoint_left]
  intro e he₁ he₂
  rw [Set.mem_singleton_iff] at he₁ he₂
  exact hne (agSeq_eq_of_isNsrSeq_of_synthWalkEnd_eq hφ v hσ hs (he₂.symm.trans he₁))

/-- In `synthActionRel v`, the cluster of any root path `σ ∈ rootPaths v` is the singleton of its
tree endpoint `(walkEnd .root σ).toSynthEvent`. -/
theorem cluster_synthActionRel_rootPath_eq {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {σ : List (TreeEdge (ModalTreeNode v) I)} (hσ : σ ∈ rootPaths v) :
    cluster (synthActionRel v) .root (agSeq σ) = {(walkEnd .root σ).toSynthEvent} := by
  classical
  rw [cluster_synthActionRel_eq hφ v .root (agSeq σ)]
  have hwalk := synthWalkEnd_agSeq_of_isTreePath hφ v hσ
  rw [toSynthEvent_root] at hwalk
  rw [hwalk]

/-- Every non-self-repeating root walk in `synthActionRel v` reaching the endpoint of a root path
`σ ∈ rootPaths v` has agent sequence `agSeq σ` (`thm:synth_ac_privatized`). -/
theorem walkAcc_synthActionRel_rootPath_eq {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {σ : List (TreeEdge (ModalTreeNode v) I)} (hσ : σ ∈ rootPaths v) :
    agSeq '' walkAcc (walkEnd .root σ).toSynthEvent (synthActionRel v) .root = {agSeq σ} := by
  classical
  ext s
  rw [mem_agSeq_walkAcc_iff, cluster_synthActionRel_eq hφ v .root s, Set.mem_singleton_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, hend⟩
    have hwalk := synthWalkEnd_agSeq_of_isTreePath hφ v hσ
    rw [toSynthEvent_root] at hwalk
    exact agSeq_eq_of_isNsrSeq_of_synthWalkEnd_eq hφ v hσ hs (hend.symm.trans hwalk.symm)
  · rintro rfl
    have hwalk := synthWalkEnd_agSeq_of_isTreePath hφ v hσ
    rw [toSynthEvent_root] at hwalk
    exact ⟨isNsrSeq_agSeq_of_mem_rootPaths hφ v hσ, hwalk.symm⟩

end SynthesizedActionPrivatization

section PointedUpdatePrivatization

/-- Projection of any pointed-update cluster starting from a reachable state `y` onto the action
and Kripke clusters (`lem:rootp_up_equiv_act`, generalized starting world). -/
theorem mem_cluster_pointedUpdate_subset_world
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    {w : W} {α : E} {hw : (pre α).KripkeSatisfies R V w}
    {y x : PointedUpdateWorld R V Q pre w α hw} {s : List I}
    (hx : x ∈ cluster (pointedUpdateRel R V Q pre w α hw) y s) :
    x.1.1.2 ∈ cluster Q y.1.1.2 s ∧ x.1.1.1 ∈ cluster R y.1.1.1 s := by
  induction s generalizing y with
  | nil =>
    rw [cluster_nil, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Set.mem_singleton _, Set.mem_singleton _⟩
  | cons i s ih =>
    rw [cluster_cons, Set.mem_ofPred_eq] at hx
    obtain ⟨z, hyz, hz⟩ := hx
    rw [mem_pointedUpdateRel_iff] at hyz
    obtain ⟨hz₂, hz₁⟩ := ih hz
    exact ⟨⟨z.1.1.2, hyz.2, hz₂⟩, ⟨z.1.1.1, hyz.1, hz₁⟩⟩

/-- Every pair `(x, β)` in the pointed-update cluster `cluster R' (w, α) s` satisfies
`β ∈ cluster Q α s` and `x ∈ cluster R w s` (`lem:rootp_up_equiv_act`). -/
theorem mem_cluster_pointedUpdate_subset
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    {w : W} {α : E} {hw : (pre α).KripkeSatisfies R V w}
    {x : PointedUpdateWorld R V Q pre w α hw} {s : List I}
    (hx : x ∈ cluster (pointedUpdateRel R V Q pre w α hw) (pointedUpdatePoint w α hw) s) :
    x.1.1.2 ∈ cluster Q α s ∧ x.1.1.1 ∈ cluster R w s := by
  simpa only [pointedUpdatePoint_fst, pointedUpdatePoint_snd] using
    mem_cluster_pointedUpdate_subset_world hx

/-- Pointed update with any weakly privatized action model yields a weakly privatized pointed
Kripke model (`thm:update_with_privatized_ac_leads_to_weakly_privatized_em`, strengthened to weak
privatization hypothesis). -/
theorem pointedUpdate_isWeaklyPrivatized_of_isWeaklyPrivatized
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    {w : W} {α : E} (hw : (pre α).KripkeSatisfies R V w)
    {φ : Formula I P} {v : DBIView I P φ} (hQ : IsWeaklyPrivatized Q α v) :
    IsWeaklyPrivatized (pointedUpdateRel R V Q pre w α hw) (pointedUpdatePoint w α hw) v := by
  intro σ hσ s hs hne
  rw [Set.disjoint_left]
  intro x hxσ hxs
  exact Set.disjoint_left.mp (hQ σ hσ s hs hne)
    (mem_cluster_pointedUpdate_subset hxσ).1 (mem_cluster_pointedUpdate_subset hxs).1

/-- Pointed update with any privatized action model yields a weakly privatized pointed Kripke
model (`thm:update_with_privatized_ac_leads_to_weakly_privatized_em`). -/
theorem pointedUpdate_isWeaklyPrivatized_of_isPrivatized
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    {w : W} {α : E} (hw : (pre α).KripkeSatisfies R V w)
    {φ : Formula I P} {v : DBIView I P φ} (hQ : IsPrivatized Q α v) :
    IsWeaklyPrivatized (pointedUpdateRel R V Q pre w α hw) (pointedUpdatePoint w α hw) v :=
  pointedUpdate_isWeaklyPrivatized_of_isWeaklyPrivatized hw hQ.isWeaklyPrivatized

/-- The precondition of the actual event `.root` (`0`) in $\mathcal{U}_\varphi$ is satisfied at
every pointed Kripke world (`thm:synth_ac_privatizing`). -/
theorem synthActionPre_root_kripkeSatisfies {φ : Formula I P} (v : DBIView I P φ)
    (R : I → SetRel W W) (V : P → Set W) (w : W) :
    (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w := by
  simp

/-- For any DBI normal formula $\varphi$ and pointed Kripke model $(R, V, w)$, the pointed
update with $(\mathcal{U}_\varphi, 0)$ is defined and weakly privatized w.r.t. $\varphi$
(`thm:synth_ac_privatizing`). -/
theorem synth_pointedUpdate_isWeaklyPrivatized {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) (R : I → SetRel W W) (V : P → Set W) (w : W) :
    ∃ hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w,
      IsWeaklyPrivatized
        (pointedUpdateRel R V (synthActionRel v) synthActionPre w (.root : SynthEvent v) hw)
        (pointedUpdatePoint w (.root : SynthEvent v) hw) v :=
  ⟨synthActionPre_root_kripkeSatisfies v R V w,
    pointedUpdate_isWeaklyPrivatized_of_isPrivatized _ (synth_action_isPrivatized hφ v)⟩

/-- Direct form of `synth_pointedUpdate_isWeaklyPrivatized` for an explicit precondition proof
`hw` (`thm:synth_ac_privatizing`). -/
theorem synth_pointedUpdate_isWeaklyPrivatized_of {φ : Formula I P} (hφ : IsDBINormal φ)
    (v : DBIView I P φ) {R : I → SetRel W W} {V : P → Set W} {w : W}
    (hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w) :
    IsWeaklyPrivatized
      (pointedUpdateRel R V (synthActionRel v) synthActionPre w (.root : SynthEvent v) hw)
      (pointedUpdatePoint w (.root : SynthEvent v) hw) v :=
  pointedUpdate_isWeaklyPrivatized_of_isPrivatized hw (synth_action_isPrivatized hφ v)

end PointedUpdatePrivatization

end Papers.arxiv_2406_10010
