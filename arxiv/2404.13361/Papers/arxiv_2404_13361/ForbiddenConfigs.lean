module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and
   posets", arXiv:2404.13361, https://arxiv.org/abs/2404.13361, DOI:
   https://doi.org/10.1007/s11083-025-09696-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13361.Defs
public import Papers.arxiv_2404_13361.PseudocomplementedPosets

/-!
# Forbidden Configurations for Pseudocomplemented Poset Skeletons

This module formalizes the second part of Section 4 of Chajda, Kolařík, and Länger,
*Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and posets*
(`arXiv:2404.13361`), under standard Lean axioms:

1. **Maximal lower bounds under ACC**: characterization `IsMaximalLowerBound` of maximal lower
   bounds and existence of maximal lower bounds above any lower bound in a poset satisfying the
   ascending chain condition (`WellFoundedGT`), yielding two distinct maximal lower bounds for any
   pair lacking a greatest lower bound in a poset with bottom.
2. **Forbidden ten-element configuration (`Fig12Config`)**: embedding of the Fig. 12 poset
   structure into a bounded pseudocomplemented poset `Q`, together with the characterization
   theorem that for `Q` satisfying the ascending chain condition, `(Skeleton Q, ≤)` is a
   meet-semilattice if and only if `IsEmpty (Fig12Config Q)` (the `⇒` direction holds without
   ACC).
3. **Inclusion in `Ex3Poset` (Fig. 10)**: explicit construction `fig12ConfigEx3` witnessing that
   the ten-element example `Ex3Poset` embeds Fig. 12 (together with `ex2_isEmpty_fig12Config`
   witnessing the positive side on `Ex2Poset`).
4. **Forbidden six-element skeleton configuration (`Fig13Config`)**: projection
   `Fig12Config.toFig13Config` and the corollary that when `Q` satisfies ACC and `(Skeleton Q, ≤)`
   is not a meet-semilattice, `Skeleton Q` contains the six-element configuration of Fig. 13.

## Main declarations

- `Papers.arxiv_2404_13361.IsMaximalLowerBound`,
  `Papers.arxiv_2404_13361.exists_le_isMaximalLowerBound`,
  `Papers.arxiv_2404_13361.exists_two_isMaximalLowerBound_of_not_exists_isGLB`:
  maximal lower bounds under ACC and existence of distinct maximal lower bounds when no GLB
  exists.
- `Papers.arxiv_2404_13361.Fig12Config`,
  `Papers.arxiv_2404_13361.isEmpty_fig12Config_of_forall_exists_isGLB`,
  `Papers.arxiv_2404_13361.skeleton_semilatticeInf_iff_isEmpty_fig12Config`,
  `Papers.arxiv_2404_13361.exists_semilatticeInf_skeleton_iff_isEmpty_fig12Config`:
  ten-element forbidden configuration and ACC meet-semilattice characterization theorem.
- `Papers.arxiv_2404_13361.fig12ConfigEx3`, `Papers.arxiv_2404_13361.ex2_isEmpty_fig12Config`:
  explicit Fig. 12 configuration inside `Ex3Poset` and emptiness in `Ex2Poset`.
- `Papers.arxiv_2404_13361.Fig13Config`, `Papers.arxiv_2404_13361.Fig12Config.toFig13Config`,
  `Papers.arxiv_2404_13361.nonempty_fig13Config_of_not_forall_exists_isGLB`,
  `Papers.arxiv_2404_13361.nonempty_fig13Config_of_not_exists_semilatticeInf`:
  six-element forbidden skeleton configuration and corollary.

## Source correspondence

- `main.tex`, Section 4 Part 2 (`L844-928`):
  - Theorem and Fig. 12 (`L846-896`): `Fig12Config`,
    `isEmpty_fig12Config_of_forall_exists_isGLB`,
    `nonempty_fig12Config_of_not_forall_exists_isGLB`,
    `skeleton_semilatticeInf_iff_isEmpty_fig12Config`,
    `exists_semilatticeInf_skeleton_iff_isEmpty_fig12Config`.
  - Observation on Fig. 10 (`L898`): `fig12ConfigEx3`.
  - Corollary and Fig. 13 (`L900-928`): `Fig13Config`, `Fig12Config.toFig13Config`,
    `nonempty_fig13Config_of_not_forall_exists_isGLB`,
    `nonempty_fig13Config_of_not_exists_semilatticeInf`, `fig13ConfigEx3`.

## Formalization Notes

None in this module; see `PseudocomplementedPosets.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_13361

section MaximalLowerBounds

/-- `m` is a maximal lower bound of `s` in `α` if `m ∈ lowerBounds s` and no strictly larger
lower bound of `s` exists. -/
def IsMaximalLowerBound {α : Type*} [PartialOrder α] (s : Set α) (m : α) : Prop :=
  Maximal (· ∈ lowerBounds s) m

/-- Definitional unfolding of `IsMaximalLowerBound`. -/
lemma isMaximalLowerBound_def {α : Type*} [PartialOrder α] (s : Set α) (m : α) :
    IsMaximalLowerBound s m = Maximal (· ∈ lowerBounds s) m := by
  rfl

/-- Characterization of `IsMaximalLowerBound` in terms of `lowerBounds`. -/
@[simp, grind =]
lemma isMaximalLowerBound_iff {α : Type*} [PartialOrder α] {s : Set α} {m : α} :
    IsMaximalLowerBound s m ↔ m ∈ lowerBounds s ∧ ∀ y ∈ lowerBounds s, m ≤ y → y = m := by
  refine ⟨fun ⟨hm, hmax⟩ ↦ ⟨hm, fun y hy hmy ↦ le_antisymm (hmax hy hmy) hmy⟩,
    fun ⟨hm, hmax⟩ ↦ ⟨hm, fun y hy hmy ↦ (hmax y hy hmy).le⟩⟩

/-- In a poset with a greatest lower bound `g` for `s`, every maximal lower bound of `s` equals
`g`. -/
theorem eq_isGLB_of_isMaximalLowerBound {α : Type*} [PartialOrder α] {s : Set α} {m g : α}
    (hm : IsMaximalLowerBound s m) (hg : IsGLB s g) : m = g :=
  (isMaximalLowerBound_iff.mp hm).2 g hg.1 (hg.2 (isMaximalLowerBound_iff.mp hm).1) |>.symm

/-- In a poset where `s` has a greatest lower bound, any two maximal lower bounds of `s`
coincide. -/
theorem eq_of_isMaximalLowerBound_of_isGLB {α : Type*} [PartialOrder α] {s : Set α}
    {w₁ w₂ g : α} (h₁ : IsMaximalLowerBound s w₁) (h₂ : IsMaximalLowerBound s w₂)
    (hg : IsGLB s g) : w₁ = w₂ :=
  (eq_isGLB_of_isMaximalLowerBound h₁ hg).trans (eq_isGLB_of_isMaximalLowerBound h₂ hg).symm

/-- Under the ascending chain condition (`WellFoundedGT`), every lower bound of `s` lies below
a maximal lower bound of `s`. -/
theorem exists_le_isMaximalLowerBound {α : Type*} [PartialOrder α] [WellFoundedGT α]
    (s : Set α) {x : α} (hx : x ∈ lowerBounds s) :
    ∃ m : α, IsMaximalLowerBound s m ∧ x ≤ m := by
  let T : Set α := {y : α | y ∈ lowerBounds s ∧ x ≤ y}
  obtain ⟨m, ⟨hm, hxm⟩, hmax⟩ :=
    (wellFounded_gt : WellFounded (fun a b : α ↦ b < a)).has_min T ⟨x, hx, le_rfl⟩
  refine ⟨m, isMaximalLowerBound_iff.mpr ⟨hm, fun y hy hmy ↦ ?_⟩, hxm⟩
  have hyx : y ≤ m := by_contra fun hny ↦
    hmax y ⟨hy, hxm.trans hmy⟩ (lt_iff_le_not_ge.mpr ⟨hmy, hny⟩)
  exact le_antisymm hyx hmy

/-- If `{u, v}` has no greatest lower bound in a poset with bottom satisfying ACC, then `{u, v}`
has two distinct maximal lower bounds. -/
theorem exists_two_isMaximalLowerBound_of_not_exists_isGLB {α : Type*} [PartialOrder α]
    [OrderBot α] [WellFoundedGT α] {u v : α} (hno : ¬ ∃ m : α, IsGLB ({u, v} : Set α) m) :
    ∃ w₁ w₂ : α, w₁ ≠ w₂ ∧ IsMaximalLowerBound ({u, v} : Set α) w₁ ∧
      IsMaximalLowerBound ({u, v} : Set α) w₂ := by
  have hbot : (⊥ : α) ∈ lowerBounds ({u, v} : Set α) := fun _ _ ↦ bot_le
  obtain ⟨w₁, hw₁, _⟩ := exists_le_isMaximalLowerBound {u, v} hbot
  have hnot_glb : ¬ IsGLB ({u, v} : Set α) w₁ := fun hglb ↦ hno ⟨w₁, hglb⟩
  have hex : ∃ x ∈ lowerBounds ({u, v} : Set α), ¬ x ≤ w₁ := by
    by_contra hcon
    push Not at hcon
    exact hnot_glb ⟨(isMaximalLowerBound_iff.mp hw₁).1, hcon⟩
  obtain ⟨x, hx, hnx⟩ := hex
  obtain ⟨w₂, hw₂, hxw₂⟩ := exists_le_isMaximalLowerBound {u, v} hx
  exact ⟨w₁, w₂, fun heq ↦ hnx (heq ▸ hxw₂), hw₁, hw₂⟩

end MaximalLowerBounds

section Fig12

/-- A configuration of the ten-element forbidden Hasse diagram inside a bounded pseudocomplemented
poset `Q`, where `ofCompl f` and `ofCompl g` are distinct maximal lower bounds of
`{ofCompl a, ofCompl d}` in `Skeleton Q` and all edges and incomparabilities match the diagram. -/
structure Fig12Config (Q : Type*) [PartialOrder Q] [BoundedOrder Q] [Compl Q]
    [IsPseudocomplemented Q] where
  /-- Parameter `a` generating `aᶜ` and `aᶜᶜ`. -/
  a : Q
  /-- Parameter `d` generating `dᶜ` and `dᶜᶜ`. -/
  d : Q
  /-- Parameter `f` generating the maximal lower bound `fᶜ` and `fᶜᶜ`. -/
  f : Q
  /-- Parameter `g` generating the maximal lower bound `gᶜ` and `gᶜᶜ`. -/
  g : Q
  /-- All ten elements `[⊥, aᶜᶜ, gᶜ, fᶜ, dᶜᶜ, dᶜ, fᶜᶜ, gᶜᶜ, aᶜ, ⊤]` are pairwise distinct. -/
  pairwise_ne : ([⊥, aᶜᶜ, gᶜ, fᶜ, dᶜᶜ, dᶜ, fᶜᶜ, gᶜᶜ, aᶜ, ⊤] : List Q).Pairwise (· ≠ ·)
  /-- Every middle element is strictly above `⊥`. -/
  bot_lt_mid : ∀ x ∈ ([aᶜᶜ, gᶜ, fᶜ, dᶜᶜ, dᶜ, fᶜᶜ, gᶜᶜ, aᶜ] : List Q), ⊥ < x
  /-- Every middle element is strictly below `⊤`. -/
  mid_lt_top : ∀ x ∈ ([aᶜᶜ, gᶜ, fᶜ, dᶜᶜ, dᶜ, fᶜᶜ, gᶜᶜ, aᶜ] : List Q), x < ⊤
  /-- `ofCompl f` is a maximal lower bound of `{ofCompl a, ofCompl d}` in `Skeleton Q`. -/
  f_maxLB : IsMaximalLowerBound {Skeleton.ofCompl a, Skeleton.ofCompl d} (Skeleton.ofCompl f)
  /-- `ofCompl g` is a maximal lower bound of `{ofCompl a, ofCompl d}` in `Skeleton Q`. -/
  g_maxLB : IsMaximalLowerBound {Skeleton.ofCompl a, Skeleton.ofCompl d} (Skeleton.ofCompl g)
  /-- Mandatory edge `aᶜᶜ < fᶜᶜ`. -/
  acc_lt_fcc : aᶜᶜ < fᶜᶜ
  /-- Mandatory edge `aᶜᶜ < gᶜᶜ`. -/
  acc_lt_gcc : aᶜᶜ < gᶜᶜ
  /-- Mandatory edge `gᶜ < dᶜ`. -/
  gc_lt_dc : gᶜ < dᶜ
  /-- Mandatory edge `gᶜ < aᶜ`. -/
  gc_lt_ac : gᶜ < aᶜ
  /-- Mandatory edge `fᶜ < dᶜ`. -/
  fc_lt_dc : fᶜ < dᶜ
  /-- Mandatory edge `fᶜ < aᶜ`. -/
  fc_lt_ac : fᶜ < aᶜ
  /-- Mandatory edge `dᶜᶜ < fᶜᶜ`. -/
  dcc_lt_fcc : dᶜᶜ < fᶜᶜ
  /-- Mandatory edge `dᶜᶜ < gᶜᶜ`. -/
  dcc_lt_gcc : dᶜᶜ < gᶜᶜ
  /-- The four lower middle elements `{aᶜᶜ, gᶜ, fᶜ, dᶜᶜ}` are pairwise incomparable. -/
  lower_incomp : ([aᶜᶜ, gᶜ, fᶜ, dᶜᶜ] : List Q).Pairwise (fun x y ↦ ¬ x ≤ y ∧ ¬ y ≤ x)
  /-- The four upper middle elements `{dᶜ, fᶜᶜ, gᶜᶜ, aᶜ}` are pairwise incomparable. -/
  upper_incomp : ([dᶜ, fᶜᶜ, gᶜᶜ, aᶜ] : List Q).Pairwise (fun x y ↦ ¬ x ≤ y ∧ ¬ y ≤ x)
  /-- No upper middle element lies below any lower middle element. -/
  not_upper_le_lower :
    ∀ u ∈ ([dᶜ, fᶜᶜ, gᶜᶜ, aᶜ] : List Q), ∀ l ∈ ([aᶜᶜ, gᶜ, fᶜ, dᶜᶜ] : List Q), ¬ u ≤ l
  /-- Missing edge `¬ aᶜᶜ ≤ aᶜ`. -/
  not_acc_le_ac : ¬ aᶜᶜ ≤ aᶜ
  /-- Missing edge `¬ dᶜᶜ ≤ dᶜ`. -/
  not_dcc_le_dc : ¬ dᶜᶜ ≤ dᶜ
  /-- Missing edge `¬ gᶜ ≤ gᶜᶜ`. -/
  not_gc_le_gcc : ¬ gᶜ ≤ gᶜᶜ
  /-- Missing edge `¬ fᶜ ≤ fᶜᶜ`. -/
  not_fc_le_fcc : ¬ fᶜ ≤ fᶜᶜ
  /-- Symmetry equivalence for the outer vertical edges `aᶜᶜ < dᶜ ↔ dᶜᶜ < aᶜ`. -/
  acc_lt_dc_iff : aᶜᶜ < dᶜ ↔ dᶜᶜ < aᶜ
  /-- Symmetry equivalence for the inner vertical edges `gᶜ < fᶜᶜ ↔ fᶜ < gᶜᶜ`. -/
  gc_lt_fcc_iff : gᶜ < fᶜᶜ ↔ fᶜ < gᶜᶜ

namespace Fig12Config

variable {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Compl Q] [IsPseudocomplemented Q]

/-- Distinctness of `gᶜ` and `fᶜ` extracted from `Fig12Config.pairwise_ne`. -/
lemma gc_ne_fc (c : Fig12Config Q) : c.gᶜ ≠ c.fᶜ := by
  have hp := c.pairwise_ne
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hp
  exact hp.2.2.1.1

/-- Incomparability of `gᶜ` and `fᶜ` in `Fig12Config`. -/
lemma not_gc_le_fc (c : Fig12Config Q) : ¬ c.gᶜ ≤ c.fᶜ := by
  have hp := c.lower_incomp
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hp
  exact hp.2.1.1.1

/-- Incomparability of `fᶜ` and `gᶜ` in `Fig12Config`. -/
lemma not_fc_le_gc (c : Fig12Config Q) : ¬ c.fᶜ ≤ c.gᶜ := by
  have hp := c.lower_incomp
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hp
  exact hp.2.1.1.2

/-- Incomparability of `dᶜ` and `aᶜ` in `Fig12Config`. -/
lemma not_dc_le_ac (c : Fig12Config Q) : ¬ c.dᶜ ≤ c.aᶜ := by
  have hp := c.upper_incomp
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hp
  exact hp.1.2.2.1

/-- Incomparability of `aᶜ` and `dᶜ` in `Fig12Config`. -/
lemma not_ac_le_dc (c : Fig12Config Q) : ¬ c.aᶜ ≤ c.dᶜ := by
  have hp := c.upper_incomp
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hp
  exact hp.1.2.2.2

/-- Any `Fig12Config Q` witnesses that `{ofCompl c.a, ofCompl c.d}` has no greatest lower bound in
`Skeleton Q`. -/
theorem not_exists_isGLB (c : Fig12Config Q) :
    ¬ ∃ m : Skeleton Q,
      IsGLB ({Skeleton.ofCompl c.a, Skeleton.ofCompl c.d} : Set (Skeleton Q)) m := by
  rintro ⟨m, hm⟩
  have hgf : Skeleton.ofCompl c.g = Skeleton.ofCompl c.f :=
    eq_of_isMaximalLowerBound_of_isGLB c.g_maxLB c.f_maxLB hm
  have hval : c.gᶜ = c.fᶜ := by
    simpa [Skeleton.coe_ofCompl] using congrArg (fun x : Skeleton Q ↦ (x : Q)) hgf
  exact c.gc_ne_fc hval

end Fig12Config

/-- Forward direction of the forbidden-configuration theorem (without requiring ACC): if
`Skeleton Q` has pairwise infima, then `Fig12Config Q` is empty. -/
theorem isEmpty_fig12Config_of_forall_exists_isGLB {Q : Type*} [PartialOrder Q] [BoundedOrder Q]
    [Compl Q] [IsPseudocomplemented Q]
    (hglb : ∀ u v : Skeleton Q, ∃ m : Skeleton Q, IsGLB ({u, v} : Set (Skeleton Q)) m) :
    IsEmpty (Fig12Config Q) :=
  ⟨fun c ↦ c.not_exists_isGLB (hglb (Skeleton.ofCompl c.a) (Skeleton.ofCompl c.d))⟩

private lemma eq_bot_of_le_of_le_compl {Q : Type*} [PartialOrder Q] [OrderBot Q] [Compl Q]
    [IsPseudocomplemented Q] {x y : Q} (h1 : x ≤ y) (h2 : x ≤ yᶜ) : x = ⊥ :=
  le_bot_iff.mp ((disjoint_compl_right y) h1 h2)

private lemma compl_compl_ne_bot_of_compl_ne_top {Q : Type*} [PartialOrder Q] [BoundedOrder Q]
    [Compl Q] [IsPseudocomplemented Q] {x : Q} (hx : xᶜ ≠ ⊤) : xᶜᶜ ≠ ⊥ := by
  intro hbot
  apply hx
  rw [← compl_compl_compl x, hbot, compl_bot]

private lemma compl_compl_ne_top_of_compl_ne_bot {Q : Type*} [PartialOrder Q] [BoundedOrder Q]
    [Compl Q] [IsPseudocomplemented Q] {x : Q} (hx : xᶜ ≠ ⊥) : xᶜᶜ ≠ ⊤ := by
  intro htop
  apply hx
  rw [← compl_compl_compl x, htop, compl_top]

private lemma not_compl_le_compl_compl {Q : Type*} [PartialOrder Q] [OrderBot Q] [Compl Q]
    [IsPseudocomplemented Q] {x : Q} (hx : xᶜ ≠ ⊥) : ¬ xᶜ ≤ xᶜᶜ :=
  fun h ↦ hx (eq_bot_of_le_of_le_compl le_rfl h)

private lemma not_compl_compl_le_compl {Q : Type*} [PartialOrder Q] [OrderBot Q] [Compl Q]
    [IsPseudocomplemented Q] {x : Q} (hx : xᶜᶜ ≠ ⊥) : ¬ xᶜᶜ ≤ xᶜ :=
  fun h ↦ hx (eq_bot_of_le_of_le_compl h le_rfl)

private lemma not_compl_compl_le_compl_compl_of {Q : Type*} [PartialOrder Q] [OrderBot Q]
    [Compl Q] [IsPseudocomplemented Q] {x y : Q} (h : ¬ yᶜ ≤ xᶜ) : ¬ xᶜᶜ ≤ yᶜᶜ := by
  intro hle
  apply h
  have h' := compl_antitone hle
  rwa [compl_compl_compl, compl_compl_compl] at h'

private lemma not_compl_le_compl_compl_of {Q : Type*} [PartialOrder Q] [OrderBot Q] [Compl Q]
    [IsPseudocomplemented Q] {x y : Q} (h : ¬ yᶜ ≤ xᶜᶜ) : ¬ xᶜ ≤ yᶜᶜ := by
  intro hle
  apply h
  have h' := compl_antitone hle
  rwa [compl_compl_compl] at h'

private lemma not_compl_compl_le_compl_of {Q : Type*} [PartialOrder Q] [OrderBot Q] [Compl Q]
    [IsPseudocomplemented Q] {x y : Q} (h : ¬ yᶜᶜ ≤ xᶜ) : ¬ xᶜᶜ ≤ yᶜ := by
  intro hle
  apply h
  have h' := compl_antitone hle
  rwa [compl_compl_compl] at h'

private def mkFig12ConfigOfMaximalLB {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Compl Q]
    [IsPseudocomplemented Q] {u v w₁ w₂ : Skeleton Q}
    (hno : ¬ ∃ m : Skeleton Q, IsGLB ({u, v} : Set (Skeleton Q)) m)
    (hwne : w₁ ≠ w₂)
    (hw₁ : IsMaximalLowerBound ({u, v} : Set (Skeleton Q)) w₁)
    (hw₂ : IsMaximalLowerBound ({u, v} : Set (Skeleton Q)) w₂) : Fig12Config Q := by
  let a : Q := (u : Q)ᶜ
  let d : Q := (v : Q)ᶜ
  let f : Q := (w₁ : Q)ᶜ
  let g : Q := (w₂ : Q)ᶜ
  have ha_sk : Skeleton.ofCompl a = u := Skeleton.ext (by simp [a])
  have hd_sk : Skeleton.ofCompl d = v := Skeleton.ext (by simp [d])
  have hf_sk : Skeleton.ofCompl f = w₁ := Skeleton.ext (by simp [f])
  have hg_sk : Skeleton.ofCompl g = w₂ := Skeleton.ext (by simp [g])
  have hnuv : ¬ u ≤ v := by
    intro huv
    refine hno ⟨u, fun z hz ↦ ?_, fun z hz ↦ hz (Set.mem_insert u {v})⟩
    rcases hz with rfl | rfl
    · exact le_rfl
    · exact huv
  have hnvu : ¬ v ≤ u := by
    intro hvu
    refine hno ⟨v, fun z hz ↦ ?_, fun z hz ↦ hz (Set.mem_insert_of_mem u rfl)⟩
    rcases hz with rfl | rfl
    · exact hvu
    · exact le_rfl
  have hnw12 : ¬ w₁ ≤ w₂ := fun h ↦
    hwne ((isMaximalLowerBound_iff.mp hw₁).2 w₂ (isMaximalLowerBound_iff.mp hw₂).1 h).symm
  have hnw21 : ¬ w₂ ≤ w₁ := fun h ↦
    hwne ((isMaximalLowerBound_iff.mp hw₂).2 w₁ (isMaximalLowerBound_iff.mp hw₁).1 h)
  have hnac_dc : ¬ aᶜ ≤ dᶜ := fun h ↦ hnuv <| by
    rw [← ha_sk, ← hd_sk, ← Skeleton.coe_le_coe, Skeleton.coe_ofCompl, Skeleton.coe_ofCompl]
    exact h
  have hndc_ac : ¬ dᶜ ≤ aᶜ := fun h ↦ hnvu <| by
    rw [← ha_sk, ← hd_sk, ← Skeleton.coe_le_coe, Skeleton.coe_ofCompl, Skeleton.coe_ofCompl]
    exact h
  have hnfc_gc : ¬ fᶜ ≤ gᶜ := fun h ↦ hnw12 <| by
    rw [← hf_sk, ← hg_sk, ← Skeleton.coe_le_coe, Skeleton.coe_ofCompl, Skeleton.coe_ofCompl]
    exact h
  have hngc_fc : ¬ gᶜ ≤ fᶜ := fun h ↦ hnw21 <| by
    rw [← hf_sk, ← hg_sk, ← Skeleton.coe_le_coe, Skeleton.coe_ofCompl, Skeleton.coe_ofCompl]
    exact h
  have hf_le_a : fᶜ ≤ aᶜ := by
    rw [← Skeleton.coe_ofCompl f, ← Skeleton.coe_ofCompl a, Skeleton.coe_le_coe, hf_sk, ha_sk]
    exact (isMaximalLowerBound_iff.mp hw₁).1 (Set.mem_insert u {v})
  have hf_le_d : fᶜ ≤ dᶜ := by
    rw [← Skeleton.coe_ofCompl f, ← Skeleton.coe_ofCompl d, Skeleton.coe_le_coe, hf_sk, hd_sk]
    exact (isMaximalLowerBound_iff.mp hw₁).1 (Set.mem_insert_of_mem u rfl)
  have hg_le_a : gᶜ ≤ aᶜ := by
    rw [← Skeleton.coe_ofCompl g, ← Skeleton.coe_ofCompl a, Skeleton.coe_le_coe, hg_sk, ha_sk]
    exact (isMaximalLowerBound_iff.mp hw₂).1 (Set.mem_insert u {v})
  have hg_le_d : gᶜ ≤ dᶜ := by
    rw [← Skeleton.coe_ofCompl g, ← Skeleton.coe_ofCompl d, Skeleton.coe_le_coe, hg_sk, hd_sk]
    exact (isMaximalLowerBound_iff.mp hw₂).1 (Set.mem_insert_of_mem u rfl)
  have ha_le_f : aᶜᶜ ≤ fᶜᶜ := compl_antitone hf_le_a
  have ha_le_g : aᶜᶜ ≤ gᶜᶜ := compl_antitone hg_le_a
  have hd_le_f : dᶜᶜ ≤ fᶜᶜ := compl_antitone hf_le_d
  have hd_le_g : dᶜᶜ ≤ gᶜᶜ := compl_antitone hg_le_d
  have hac_bot : aᶜ ≠ ⊥ := fun h ↦ hnac_dc (h ▸ bot_le)
  have hac_top : aᶜ ≠ ⊤ := fun h ↦ hndc_ac (h ▸ le_top)
  have hdc_bot : dᶜ ≠ ⊥ := fun h ↦ hndc_ac (h ▸ bot_le)
  have hdc_top : dᶜ ≠ ⊤ := fun h ↦ hnac_dc (h ▸ le_top)
  have hfc_bot : fᶜ ≠ ⊥ := fun h ↦ hnfc_gc (h ▸ bot_le)
  have hfc_top : fᶜ ≠ ⊤ := fun h ↦ hac_top (top_le_iff.mp (h ▸ hf_le_a))
  have hgc_bot : gᶜ ≠ ⊥ := fun h ↦ hngc_fc (h ▸ bot_le)
  have hgc_top : gᶜ ≠ ⊤ := fun h ↦ hac_top (top_le_iff.mp (h ▸ hg_le_a))
  have hacc_bot : aᶜᶜ ≠ ⊥ := compl_compl_ne_bot_of_compl_ne_top hac_top
  have hacc_top : aᶜᶜ ≠ ⊤ := compl_compl_ne_top_of_compl_ne_bot hac_bot
  have hdcc_bot : dᶜᶜ ≠ ⊥ := compl_compl_ne_bot_of_compl_ne_top hdc_top
  have hdcc_top : dᶜᶜ ≠ ⊤ := compl_compl_ne_top_of_compl_ne_bot hdc_bot
  have hfcc_bot : fᶜᶜ ≠ ⊥ := compl_compl_ne_bot_of_compl_ne_top hfc_top
  have hfcc_top : fᶜᶜ ≠ ⊤ := compl_compl_ne_top_of_compl_ne_bot hfc_bot
  have hgcc_bot : gᶜᶜ ≠ ⊥ := compl_compl_ne_bot_of_compl_ne_top hgc_top
  have hgcc_top : gᶜᶜ ≠ ⊤ := compl_compl_ne_top_of_compl_ne_bot hgc_bot
  have h_not_acc_ac : ¬ aᶜᶜ ≤ aᶜ := not_compl_compl_le_compl hacc_bot
  have h_not_ac_acc : ¬ aᶜ ≤ aᶜᶜ := not_compl_le_compl_compl hac_bot
  have h_not_dcc_dc : ¬ dᶜᶜ ≤ dᶜ := not_compl_compl_le_compl hdcc_bot
  have h_not_dc_dcc : ¬ dᶜ ≤ dᶜᶜ := not_compl_le_compl_compl hdc_bot
  have h_not_fc_fcc : ¬ fᶜ ≤ fᶜᶜ := not_compl_le_compl_compl hfc_bot
  have h_not_fcc_fc : ¬ fᶜᶜ ≤ fᶜ := not_compl_compl_le_compl hfcc_bot
  have h_not_gc_gcc : ¬ gᶜ ≤ gᶜᶜ := not_compl_le_compl_compl hgc_bot
  have h_not_gcc_gc : ¬ gᶜᶜ ≤ gᶜ := not_compl_compl_le_compl hgcc_bot
  have h_not_acc_gc : ¬ aᶜᶜ ≤ gᶜ := fun h ↦ h_not_acc_ac (h.trans hg_le_a)
  have h_not_gc_acc : ¬ gᶜ ≤ aᶜᶜ := fun h ↦ hgc_bot (eq_bot_of_le_of_le_compl hg_le_a h)
  have h_not_acc_fc : ¬ aᶜᶜ ≤ fᶜ := fun h ↦ h_not_acc_ac (h.trans hf_le_a)
  have h_not_fc_acc : ¬ fᶜ ≤ aᶜᶜ := fun h ↦ hfc_bot (eq_bot_of_le_of_le_compl hf_le_a h)
  have h_not_acc_dcc : ¬ aᶜᶜ ≤ dᶜᶜ := not_compl_compl_le_compl_compl_of hndc_ac
  have h_not_dcc_acc : ¬ dᶜᶜ ≤ aᶜᶜ := not_compl_compl_le_compl_compl_of hnac_dc
  have h_not_gc_dcc : ¬ gᶜ ≤ dᶜᶜ := fun h ↦ hgc_bot (eq_bot_of_le_of_le_compl hg_le_d h)
  have h_not_dcc_gc : ¬ dᶜᶜ ≤ gᶜ := fun h ↦ h_not_dcc_dc (h.trans hg_le_d)
  have h_not_fc_dcc : ¬ fᶜ ≤ dᶜᶜ := fun h ↦ hfc_bot (eq_bot_of_le_of_le_compl hf_le_d h)
  have h_not_dcc_fc : ¬ dᶜᶜ ≤ fᶜ := fun h ↦ h_not_dcc_dc (h.trans hf_le_d)
  have h_not_dc_fcc : ¬ dᶜ ≤ fᶜᶜ := not_compl_le_compl_compl_of h_not_fc_dcc
  have h_not_fcc_dc : ¬ fᶜᶜ ≤ dᶜ := not_compl_compl_le_compl_of h_not_dcc_fc
  have h_not_dc_gcc : ¬ dᶜ ≤ gᶜᶜ := not_compl_le_compl_compl_of h_not_gc_dcc
  have h_not_gcc_dc : ¬ gᶜᶜ ≤ dᶜ := not_compl_compl_le_compl_of h_not_dcc_gc
  have h_not_fcc_gcc : ¬ fᶜᶜ ≤ gᶜᶜ := not_compl_compl_le_compl_compl_of hngc_fc
  have h_not_gcc_fcc : ¬ gᶜᶜ ≤ fᶜᶜ := not_compl_compl_le_compl_compl_of hnfc_gc
  have h_not_fcc_ac : ¬ fᶜᶜ ≤ aᶜ := not_compl_compl_le_compl_of h_not_acc_fc
  have h_not_ac_fcc : ¬ aᶜ ≤ fᶜᶜ := not_compl_le_compl_compl_of h_not_fc_acc
  have h_not_gcc_ac : ¬ gᶜᶜ ≤ aᶜ := not_compl_compl_le_compl_of h_not_acc_gc
  have h_not_ac_gcc : ¬ aᶜ ≤ gᶜᶜ := not_compl_le_compl_compl_of h_not_gc_acc
  have h_not_dc_acc : ¬ dᶜ ≤ aᶜᶜ := fun h ↦ h_not_fc_acc (hf_le_d.trans h)
  have h_not_dc_gc : ¬ dᶜ ≤ gᶜ := fun h ↦ hndc_ac (h.trans hg_le_a)
  have h_not_dc_fc : ¬ dᶜ ≤ fᶜ := fun h ↦ hndc_ac (h.trans hf_le_a)
  have h_not_ac_gc : ¬ aᶜ ≤ gᶜ := fun h ↦ hnac_dc (h.trans hg_le_d)
  have h_not_ac_fc : ¬ aᶜ ≤ fᶜ := fun h ↦ hnac_dc (h.trans hf_le_d)
  have h_not_ac_dcc : ¬ aᶜ ≤ dᶜᶜ := fun h ↦ h_not_fc_dcc (hf_le_a.trans h)
  have h_not_fcc_acc : ¬ fᶜᶜ ≤ aᶜᶜ := not_compl_compl_le_compl_compl_of h_not_ac_fc
  have h_not_fcc_gc : ¬ fᶜᶜ ≤ gᶜ := fun h ↦ h_not_acc_gc (ha_le_f.trans h)
  have h_not_fcc_dcc : ¬ fᶜᶜ ≤ dᶜᶜ := not_compl_compl_le_compl_compl_of h_not_dc_fc
  have h_not_gcc_acc : ¬ gᶜᶜ ≤ aᶜᶜ := not_compl_compl_le_compl_compl_of h_not_ac_gc
  have h_not_gcc_fc : ¬ gᶜᶜ ≤ fᶜ := fun h ↦ h_not_acc_fc (ha_le_g.trans h)
  have h_not_gcc_dcc : ¬ gᶜᶜ ≤ dᶜᶜ := not_compl_compl_le_compl_compl_of h_not_dc_gc
  have h_upper_lower :
      ∀ x ∈ ([dᶜ, fᶜᶜ, gᶜᶜ, aᶜ] : List Q), ∀ y ∈ ([aᶜᶜ, gᶜ, fᶜ, dᶜᶜ] : List Q), ¬ x ≤ y := by
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have h_bot_mid : ∀ x ∈ ([aᶜᶜ, gᶜ, fᶜ, dᶜᶜ, dᶜ, fᶜᶜ, gᶜᶜ, aᶜ] : List Q), ⊥ < x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact bot_lt_iff_ne_bot.mpr (by assumption)
  have h_mid_top : ∀ x ∈ ([aᶜᶜ, gᶜ, fᶜ, dᶜᶜ, dᶜ, fᶜᶜ, gᶜᶜ, aᶜ] : List Q), x < ⊤ := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact lt_top_iff_ne_top.mpr (by assumption)
  have h_low_incomp : ([aᶜᶜ, gᶜ, fᶜ, dᶜᶜ] : List Q).Pairwise (fun x y ↦ ¬ x ≤ y ∧ ¬ y ≤ x) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_singleton _ _⟩⟩⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl; exact ⟨by assumption, by assumption⟩
  have h_upp_incomp : ([dᶜ, fᶜᶜ, gᶜᶜ, aᶜ] : List Q).Pairwise (fun x y ↦ ¬ x ≤ y ∧ ¬ y ≤ x) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_singleton _ _⟩⟩⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl; exact ⟨by assumption, by assumption⟩
  have h_ne_of_not_le : ∀ {x y : Q}, ¬ x ≤ y → x ≠ y := fun h hxy ↦ h (hxy ▸ le_rfl)
  have h_pairwise :
      ([⊥, aᶜᶜ, gᶜ, fᶜ, dᶜᶜ, dᶜ, fᶜᶜ, gᶜᶜ, aᶜ, ⊤] : List Q).Pairwise (· ≠ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hacc_bot.symm
      · exact hgc_bot.symm
      · exact hfc_bot.symm
      · exact hdcc_bot.symm
      · exact hdc_bot.symm
      · exact hfcc_bot.symm
      · exact hgcc_bot.symm
      · exact hac_bot.symm
      · exact (lt_of_lt_of_le (h_bot_mid aᶜᶜ (by simp)) le_top).ne
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩⟩⟩⟩⟩⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_ne_of_not_le h_not_acc_gc
      · exact h_ne_of_not_le h_not_acc_fc
      · exact h_ne_of_not_le h_not_acc_dcc
      · exact (h_ne_of_not_le h_not_dc_acc).symm
      · exact (h_ne_of_not_le h_not_fcc_acc).symm
      · exact (h_ne_of_not_le h_not_gcc_acc).symm
      · exact h_ne_of_not_le h_not_acc_ac
      · exact hacc_top
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_ne_of_not_le hngc_fc
      · exact h_ne_of_not_le h_not_gc_dcc
      · exact (h_ne_of_not_le h_not_dc_gc).symm
      · exact (h_ne_of_not_le h_not_fcc_gc).symm
      · exact h_ne_of_not_le h_not_gc_gcc
      · exact (h_ne_of_not_le h_not_ac_gc).symm
      · exact hgc_top
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_ne_of_not_le h_not_fc_dcc
      · exact (h_ne_of_not_le h_not_dc_fc).symm
      · exact h_ne_of_not_le h_not_fc_fcc
      · exact (h_ne_of_not_le h_not_gcc_fc).symm
      · exact (h_ne_of_not_le h_not_ac_fc).symm
      · exact hfc_top
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact h_ne_of_not_le h_not_dcc_dc
      · exact (h_ne_of_not_le h_not_fcc_dcc).symm
      · exact (h_ne_of_not_le h_not_gcc_dcc).symm
      · exact (h_ne_of_not_le h_not_ac_dcc).symm
      · exact hdcc_top
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact h_ne_of_not_le h_not_dc_fcc
      · exact h_ne_of_not_le h_not_dc_gcc
      · exact h_ne_of_not_le hndc_ac
      · exact hdc_top
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact h_ne_of_not_le h_not_fcc_gcc
      · exact h_ne_of_not_le h_not_fcc_ac
      · exact hfcc_top
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact h_ne_of_not_le h_not_gcc_ac
      · exact hgcc_top
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl
      exact hac_top
  exact
    { a := a
      d := d
      f := f
      g := g
      pairwise_ne := h_pairwise
      bot_lt_mid := h_bot_mid
      mid_lt_top := h_mid_top
      f_maxLB := ha_sk.symm ▸ hd_sk.symm ▸ hf_sk.symm ▸ hw₁
      g_maxLB := ha_sk.symm ▸ hd_sk.symm ▸ hg_sk.symm ▸ hw₂
      acc_lt_fcc := lt_iff_le_not_ge.mpr ⟨ha_le_f, h_not_fcc_acc⟩
      acc_lt_gcc := lt_iff_le_not_ge.mpr ⟨ha_le_g, h_not_gcc_acc⟩
      gc_lt_dc := lt_iff_le_not_ge.mpr ⟨hg_le_d, h_not_dc_gc⟩
      gc_lt_ac := lt_iff_le_not_ge.mpr ⟨hg_le_a, h_not_ac_gc⟩
      fc_lt_dc := lt_iff_le_not_ge.mpr ⟨hf_le_d, h_not_dc_fc⟩
      fc_lt_ac := lt_iff_le_not_ge.mpr ⟨hf_le_a, h_not_ac_fc⟩
      dcc_lt_fcc := lt_iff_le_not_ge.mpr ⟨hd_le_f, h_not_fcc_dcc⟩
      dcc_lt_gcc := lt_iff_le_not_ge.mpr ⟨hd_le_g, h_not_gcc_dcc⟩
      lower_incomp := h_low_incomp
      upper_incomp := h_upp_incomp
      not_upper_le_lower := h_upper_lower
      not_acc_le_ac := h_not_acc_ac
      not_dcc_le_dc := h_not_dcc_dc
      not_gc_le_gcc := h_not_gc_gcc
      not_fc_le_fcc := h_not_fc_fcc
      acc_lt_dc_iff := ⟨fun h ↦ lt_iff_le_not_ge.mpr
          ⟨by simpa only [compl_compl_compl] using compl_antitone h.le, h_not_ac_dcc⟩,
        fun h ↦ lt_iff_le_not_ge.mpr
          ⟨by simpa only [compl_compl_compl] using compl_antitone h.le, h_not_dc_acc⟩⟩
      gc_lt_fcc_iff := ⟨fun h ↦ lt_iff_le_not_ge.mpr
          ⟨by simpa only [compl_compl_compl] using compl_antitone h.le, h_not_gcc_fc⟩,
        fun h ↦ lt_iff_le_not_ge.mpr
          ⟨by simpa only [compl_compl_compl] using compl_antitone h.le, h_not_fcc_gc⟩⟩ }

/-- Backward direction of the forbidden-configuration theorem under ACC: if `Skeleton Q` fails to
have pairwise greatest lower bounds, then `Fig12Config Q` is inhabited. -/
theorem nonempty_fig12Config_of_not_forall_exists_isGLB {Q : Type*} [PartialOrder Q]
    [BoundedOrder Q] [Compl Q] [IsPseudocomplemented Q] [WellFoundedGT Q]
    (h : ¬ ∀ u v : Skeleton Q, ∃ m : Skeleton Q, IsGLB ({u, v} : Set (Skeleton Q)) m) :
    Nonempty (Fig12Config Q) := by
  rw [not_forall] at h
  obtain ⟨u, h⟩ := h
  rw [not_forall] at h
  obtain ⟨v, hno⟩ := h
  obtain ⟨w₁, w₂, hwne, hw₁, hw₂⟩ := exists_two_isMaximalLowerBound_of_not_exists_isGLB hno
  exact ⟨mkFig12ConfigOfMaximalLB hno hwne hw₁ hw₂⟩

/-- Forbidden-configuration characterization: for a bounded pseudocomplemented poset `Q`
satisfying ACC, `(Skeleton Q, ≤)` has all binary greatest lower bounds if and only if `Q`
contains no Fig. 12 configuration. -/
theorem skeleton_semilatticeInf_iff_isEmpty_fig12Config {Q : Type*} [PartialOrder Q]
    [BoundedOrder Q] [Compl Q] [IsPseudocomplemented Q] [WellFoundedGT Q] :
    (∀ u v : Skeleton Q, ∃ m : Skeleton Q, IsGLB ({u, v} : Set (Skeleton Q)) m) ↔
      IsEmpty (Fig12Config Q) := by
  refine ⟨isEmpty_fig12Config_of_forall_exists_isGLB, fun hempty ↦ ?_⟩
  by_contra hnot
  exact hempty.false (Classical.choice (nonempty_fig12Config_of_not_forall_exists_isGLB hnot))

private lemma partialOrder_isGLB_congr' {α : Type*} {P₁ P₂ : PartialOrder α} (h : P₁ = P₂)
    {S : Set α} {a : α} : @IsGLB α P₁.toLE S a ↔ @IsGLB α P₂.toLE S a := by
  subst h; rfl

/-- Equivalent formulation using `SemilatticeInf (Skeleton Q)` extending
`Skeleton.instPartialOrder`: `(Skeleton Q, ≤)` admits a compatible meet-semilattice structure if
and only if `IsEmpty (Fig12Config Q)`. -/
theorem exists_semilatticeInf_skeleton_iff_isEmpty_fig12Config {Q : Type*} [PartialOrder Q]
    [BoundedOrder Q] [Compl Q] [IsPseudocomplemented Q] [WellFoundedGT Q] :
    (∃ h : SemilatticeInf (Skeleton Q), h.toPartialOrder = Skeleton.instPartialOrder) ↔
      IsEmpty (Fig12Config Q) := by
  rw [← skeleton_semilatticeInf_iff_isEmpty_fig12Config]
  constructor
  · rintro ⟨h, hle⟩ u v
    refine ⟨h.inf u v, (partialOrder_isGLB_congr' hle).mp ?_⟩
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro z (rfl | rfl)
      · exact @SemilatticeInf.inf_le_left _ h _ _
      · exact @SemilatticeInf.inf_le_right _ h _ _
    · exact @SemilatticeInf.le_inf _ h _ _ _ (hw (Set.mem_insert _ _))
        (hw (Set.mem_insert_of_mem _ rfl))
  · intro hglb
    classical
    refine ⟨{ toPartialOrder := Skeleton.instPartialOrder
              inf := fun u v ↦ Classical.choose (hglb u v)
              inf_le_left := fun u v ↦
                (Classical.choose_spec (hglb u v)).1 (Set.mem_insert u {v})
              inf_le_right := fun u v ↦
                (Classical.choose_spec (hglb u v)).1 (Set.mem_insert_of_mem u rfl)
              le_inf := fun w u v hwu hwv ↦
                (Classical.choose_spec (hglb u v)).2 (by rintro z (rfl | rfl) <;> assumption) },
      rfl⟩

end Fig12

section Ex3Embedding

/-- Explicit embedding of the Fig. 12 forbidden configuration inside `Ex3Poset` (Fig. 10), using
`a = .d`, `d = .c`, `f = .h`, and `g = .g`. -/
def fig12ConfigEx3 : Fig12Config Ex3Poset where
  a := .d
  d := .c
  f := .h
  g := .g
  pairwise_ne := by
    simp only [Ex3Poset.bot_eq, Ex3Poset.top_eq, Ex3Poset.compl_c, Ex3Poset.compl_d,
      Ex3Poset.compl_e, Ex3Poset.compl_f, Ex3Poset.compl_g, Ex3Poset.compl_h, Ex3Poset.compl_a,
      Ex3Poset.compl_b]
    decide
  bot_lt_mid := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [lt_iff_le_not_ge, Ex3Poset.bot_eq, Ex3Poset.compl_c, Ex3Poset.compl_d,
        Ex3Poset.compl_e, Ex3Poset.compl_f, Ex3Poset.compl_g, Ex3Poset.compl_h, Ex3Poset.compl_a,
        Ex3Poset.compl_b] <;>
      decide
  mid_lt_top := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [lt_iff_le_not_ge, Ex3Poset.top_eq, Ex3Poset.compl_c, Ex3Poset.compl_d,
        Ex3Poset.compl_e, Ex3Poset.compl_f, Ex3Poset.compl_g, Ex3Poset.compl_h, Ex3Poset.compl_a,
        Ex3Poset.compl_b] <;>
      decide
  f_maxLB := by
    rw [isMaximalLowerBound_iff]
    refine ⟨?_, fun y hy hfy ↦ ?_⟩
    · rintro z (rfl | rfl) <;> rw [← Skeleton.coe_le_coe] <;>
        simp only [Skeleton.coe_ofCompl, Ex3Poset.compl_c, Ex3Poset.compl_d,
          Ex3Poset.compl_h] <;>
        decide
    · apply Skeleton.ext
      rcases y with ⟨y, hyex⟩
      have hye : y ≤ Ex3Poset.e := by
        simpa only [Skeleton.coe_mk, Skeleton.coe_ofCompl, Ex3Poset.compl_d] using
          Skeleton.coe_le_coe.mpr (hy (Set.mem_insert _ _))
      have hyf : y ≤ Ex3Poset.f := by
        simpa only [Skeleton.coe_mk, Skeleton.coe_ofCompl, Ex3Poset.compl_c] using
          Skeleton.coe_le_coe.mpr (hy (Set.mem_insert_of_mem _ rfl))
      have hay : Ex3Poset.a ≤ y := by
        simpa only [Skeleton.coe_mk, Skeleton.coe_ofCompl, Ex3Poset.compl_h] using
          Skeleton.coe_le_coe.mpr hfy
      simp only [Skeleton.coe_mk, Skeleton.coe_ofCompl, Ex3Poset.compl_h]
      cases y <;> revert hye hyf hay <;> decide
  g_maxLB := by
    rw [isMaximalLowerBound_iff]
    refine ⟨?_, fun y hy hgy ↦ ?_⟩
    · rintro z (rfl | rfl) <;> rw [← Skeleton.coe_le_coe] <;>
        simp only [Skeleton.coe_ofCompl, Ex3Poset.compl_c, Ex3Poset.compl_d,
          Ex3Poset.compl_g] <;>
        decide
    · apply Skeleton.ext
      rcases y with ⟨y, hyex⟩
      have hye : y ≤ Ex3Poset.e := by
        simpa only [Skeleton.coe_mk, Skeleton.coe_ofCompl, Ex3Poset.compl_d] using
          Skeleton.coe_le_coe.mpr (hy (Set.mem_insert _ _))
      have hyf : y ≤ Ex3Poset.f := by
        simpa only [Skeleton.coe_mk, Skeleton.coe_ofCompl, Ex3Poset.compl_c] using
          Skeleton.coe_le_coe.mpr (hy (Set.mem_insert_of_mem _ rfl))
      have hby : Ex3Poset.b ≤ y := by
        simpa only [Skeleton.coe_mk, Skeleton.coe_ofCompl, Ex3Poset.compl_g] using
          Skeleton.coe_le_coe.mpr hgy
      simp only [Skeleton.coe_mk, Skeleton.coe_ofCompl, Ex3Poset.compl_g]
      cases y <;> revert hye hyf hby <;> decide
  acc_lt_fcc := by
    simp only [lt_iff_le_not_ge, Ex3Poset.compl_d, Ex3Poset.compl_e, Ex3Poset.compl_h,
      Ex3Poset.compl_a]
    decide
  acc_lt_gcc := by
    simp only [lt_iff_le_not_ge, Ex3Poset.compl_d, Ex3Poset.compl_e, Ex3Poset.compl_g,
      Ex3Poset.compl_b]
    decide
  gc_lt_dc := by
    simp only [lt_iff_le_not_ge, Ex3Poset.compl_g, Ex3Poset.compl_c]
    decide
  gc_lt_ac := by
    simp only [lt_iff_le_not_ge, Ex3Poset.compl_g, Ex3Poset.compl_d]
    decide
  fc_lt_dc := by
    simp only [lt_iff_le_not_ge, Ex3Poset.compl_h, Ex3Poset.compl_c]
    decide
  fc_lt_ac := by
    simp only [lt_iff_le_not_ge, Ex3Poset.compl_h, Ex3Poset.compl_d]
    decide
  dcc_lt_fcc := by
    simp only [lt_iff_le_not_ge, Ex3Poset.compl_c, Ex3Poset.compl_f, Ex3Poset.compl_h,
      Ex3Poset.compl_a]
    decide
  dcc_lt_gcc := by
    simp only [lt_iff_le_not_ge, Ex3Poset.compl_c, Ex3Poset.compl_f, Ex3Poset.compl_g,
      Ex3Poset.compl_b]
    decide
  lower_incomp := by
    simp only [Ex3Poset.compl_c, Ex3Poset.compl_d, Ex3Poset.compl_e, Ex3Poset.compl_f,
      Ex3Poset.compl_g, Ex3Poset.compl_h]
    decide
  upper_incomp := by
    simp only [Ex3Poset.compl_c, Ex3Poset.compl_d, Ex3Poset.compl_g, Ex3Poset.compl_h,
      Ex3Poset.compl_a, Ex3Poset.compl_b]
    decide
  not_upper_le_lower := by
    intro u hu l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hl
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl | rfl <;>
      simp only [Ex3Poset.compl_c, Ex3Poset.compl_d, Ex3Poset.compl_e, Ex3Poset.compl_f,
        Ex3Poset.compl_g, Ex3Poset.compl_h, Ex3Poset.compl_a, Ex3Poset.compl_b] <;>
      decide
  not_acc_le_ac := by
    simp only [Ex3Poset.compl_d, Ex3Poset.compl_e]
    decide
  not_dcc_le_dc := by
    simp only [Ex3Poset.compl_c, Ex3Poset.compl_f]
    decide
  not_gc_le_gcc := by
    simp only [Ex3Poset.compl_g, Ex3Poset.compl_b]
    decide
  not_fc_le_fcc := by
    simp only [Ex3Poset.compl_h, Ex3Poset.compl_a]
    decide
  acc_lt_dc_iff := by
    simp only [lt_iff_le_not_ge, Ex3Poset.compl_c, Ex3Poset.compl_d, Ex3Poset.compl_e,
      Ex3Poset.compl_f]
    decide
  gc_lt_fcc_iff := by
    simp only [lt_iff_le_not_ge, Ex3Poset.compl_g, Ex3Poset.compl_h, Ex3Poset.compl_a,
      Ex3Poset.compl_b]
    decide

/-- Via `fig12ConfigEx3`, `Ex3Poset` does not have a meet-semilattice skeleton. -/
theorem ex3_not_forall_exists_isGLB_of_fig12 :
    ¬ ∀ u v : Skeleton Ex3Poset,
      ∃ m : Skeleton Ex3Poset, IsGLB ({u, v} : Set (Skeleton Ex3Poset)) m :=
  fun h ↦ (isEmpty_fig12Config_of_forall_exists_isGLB h).false fig12ConfigEx3

end Ex3Embedding

section Fig13

/-- Six-element forbidden configuration in `(Skeleton Q, ≤)` (Fig. 13), formed by
`{⊥, ofCompl g, ofCompl f, ofCompl d, ofCompl a, ⊤}`. -/
structure Fig13Config (Q : Type*) [PartialOrder Q] [BoundedOrder Q] [Compl Q]
    [IsPseudocomplemented Q] where
  /-- Parameter `a` generating `ofCompl a`. -/
  a : Q
  /-- Parameter `d` generating `ofCompl d`. -/
  d : Q
  /-- Parameter `f` generating `ofCompl f`. -/
  f : Q
  /-- Parameter `g` generating `ofCompl g`. -/
  g : Q
  /-- All six elements in `Skeleton Q` are pairwise distinct. -/
  pairwise_ne :
    ([⊥, Skeleton.ofCompl g, Skeleton.ofCompl f, Skeleton.ofCompl d,
      Skeleton.ofCompl a, ⊤] : List (Skeleton Q)).Pairwise (· ≠ ·)
  /-- `⊥ < ofCompl g`. -/
  bot_lt_gc : (⊥ : Skeleton Q) < Skeleton.ofCompl g
  /-- `⊥ < ofCompl f`. -/
  bot_lt_fc : (⊥ : Skeleton Q) < Skeleton.ofCompl f
  /-- `ofCompl g < ofCompl d`. -/
  gc_lt_dc : Skeleton.ofCompl g < Skeleton.ofCompl d
  /-- `ofCompl g < ofCompl a`. -/
  gc_lt_ac : Skeleton.ofCompl g < Skeleton.ofCompl a
  /-- `ofCompl f < ofCompl d`. -/
  fc_lt_dc : Skeleton.ofCompl f < Skeleton.ofCompl d
  /-- `ofCompl f < ofCompl a`. -/
  fc_lt_ac : Skeleton.ofCompl f < Skeleton.ofCompl a
  /-- `ofCompl d < ⊤`. -/
  dc_lt_top : Skeleton.ofCompl d < (⊤ : Skeleton Q)
  /-- `ofCompl a < ⊤`. -/
  ac_lt_top : Skeleton.ofCompl a < (⊤ : Skeleton Q)
  /-- Incomparability `¬ ofCompl g ≤ ofCompl f`. -/
  not_gc_le_fc : ¬ Skeleton.ofCompl g ≤ Skeleton.ofCompl f
  /-- Incomparability `¬ ofCompl f ≤ ofCompl g`. -/
  not_fc_le_gc : ¬ Skeleton.ofCompl f ≤ Skeleton.ofCompl g
  /-- Incomparability `¬ ofCompl d ≤ ofCompl a`. -/
  not_dc_le_ac : ¬ Skeleton.ofCompl d ≤ Skeleton.ofCompl a
  /-- Incomparability `¬ ofCompl a ≤ ofCompl d`. -/
  not_ac_le_dc : ¬ Skeleton.ofCompl a ≤ Skeleton.ofCompl d
  /-- Non-edge `¬ ofCompl d ≤ ofCompl g`. -/
  not_dc_le_gc : ¬ Skeleton.ofCompl d ≤ Skeleton.ofCompl g
  /-- Non-edge `¬ ofCompl d ≤ ofCompl f`. -/
  not_dc_le_fc : ¬ Skeleton.ofCompl d ≤ Skeleton.ofCompl f
  /-- Non-edge `¬ ofCompl a ≤ ofCompl g`. -/
  not_ac_le_gc : ¬ Skeleton.ofCompl a ≤ Skeleton.ofCompl g
  /-- Non-edge `¬ ofCompl a ≤ ofCompl f`. -/
  not_ac_le_fc : ¬ Skeleton.ofCompl a ≤ Skeleton.ofCompl f

/-- Restriction of a ten-element `Fig12Config Q` to the six-element `Fig13Config Q` inside
`Skeleton Q`. -/
def Fig12Config.toFig13Config {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Compl Q]
    [IsPseudocomplemented Q] (c : Fig12Config Q) : Fig13Config Q where
  a := c.a
  d := c.d
  f := c.f
  g := c.g
  pairwise_ne := by
    have hp := c.pairwise_ne
    have hbot_gc : (⊥ : Q) ≠ c.gᶜ := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hp.1 c.gᶜ (by simp)
    have hbot_fc : (⊥ : Q) ≠ c.fᶜ := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hp.1 c.fᶜ (by simp)
    have hbot_dc : (⊥ : Q) ≠ c.dᶜ := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hp.1 c.dᶜ (by simp)
    have hbot_ac : (⊥ : Q) ≠ c.aᶜ := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hp.1 c.aᶜ (by simp)
    have hbot_top : (⊥ : Q) ≠ ⊤ := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hp.1 ⊤ (by simp)
    have hgc_fc : c.gᶜ ≠ c.fᶜ := c.gc_ne_fc
    have hgc_dc : c.gᶜ ≠ c.dᶜ := c.gc_lt_dc.ne
    have hgc_ac : c.gᶜ ≠ c.aᶜ := c.gc_lt_ac.ne
    have hgc_top : c.gᶜ ≠ ⊤ := (c.mid_lt_top c.gᶜ (by simp)).ne
    have hfc_dc : c.fᶜ ≠ c.dᶜ := c.fc_lt_dc.ne
    have hfc_ac : c.fᶜ ≠ c.aᶜ := c.fc_lt_ac.ne
    have hfc_top : c.fᶜ ≠ ⊤ := (c.mid_lt_top c.fᶜ (by simp)).ne
    have hdc_ac : c.dᶜ ≠ c.aᶜ := fun h ↦ c.not_dc_le_ac (h ▸ le_rfl)
    have hdc_top : c.dᶜ ≠ ⊤ := (c.mid_lt_top c.dᶜ (by simp)).ne
    have hac_top : c.aᶜ ≠ ⊤ := (c.mid_lt_top c.aᶜ (by simp)).ne
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩⟩⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        intro h <;> have h' := congrArg (fun x : Skeleton Q ↦ (x : Q)) h <;>
        simp only [Skeleton.coe_bot, Skeleton.coe_ofCompl, Skeleton.coe_top] at h'
      exacts [hbot_gc h', hbot_fc h', hbot_dc h', hbot_ac h', hbot_top h']
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        intro h <;> have h' := congrArg (fun x : Skeleton Q ↦ (x : Q)) h <;>
        simp only [Skeleton.coe_ofCompl, Skeleton.coe_top] at h'
      exacts [hgc_fc h', hgc_dc h', hgc_ac h', hgc_top h']
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;>
        intro h <;> have h' := congrArg (fun x : Skeleton Q ↦ (x : Q)) h <;>
        simp only [Skeleton.coe_ofCompl, Skeleton.coe_top] at h'
      exacts [hfc_dc h', hfc_ac h', hfc_top h']
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;>
        intro h <;> have h' := congrArg (fun x : Skeleton Q ↦ (x : Q)) h <;>
        simp only [Skeleton.coe_ofCompl, Skeleton.coe_top] at h'
      exacts [hdc_ac h', hdc_top h']
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl
      intro h; have h' := congrArg (fun x : Skeleton Q ↦ (x : Q)) h
      simp only [Skeleton.coe_ofCompl, Skeleton.coe_top] at h'
      exact hac_top h'
  bot_lt_gc := Skeleton.coe_lt_coe.mp <| by
    simpa only [Skeleton.coe_bot, Skeleton.coe_ofCompl] using c.bot_lt_mid c.gᶜ (by simp)
  bot_lt_fc := Skeleton.coe_lt_coe.mp <| by
    simpa only [Skeleton.coe_bot, Skeleton.coe_ofCompl] using c.bot_lt_mid c.fᶜ (by simp)
  gc_lt_dc := Skeleton.coe_lt_coe.mp <| by
    simpa only [Skeleton.coe_ofCompl] using c.gc_lt_dc
  gc_lt_ac := Skeleton.coe_lt_coe.mp <| by
    simpa only [Skeleton.coe_ofCompl] using c.gc_lt_ac
  fc_lt_dc := Skeleton.coe_lt_coe.mp <| by
    simpa only [Skeleton.coe_ofCompl] using c.fc_lt_dc
  fc_lt_ac := Skeleton.coe_lt_coe.mp <| by
    simpa only [Skeleton.coe_ofCompl] using c.fc_lt_ac
  dc_lt_top := Skeleton.coe_lt_coe.mp <| by
    simpa only [Skeleton.coe_top, Skeleton.coe_ofCompl] using c.mid_lt_top c.dᶜ (by simp)
  ac_lt_top := Skeleton.coe_lt_coe.mp <| by
    simpa only [Skeleton.coe_top, Skeleton.coe_ofCompl] using c.mid_lt_top c.aᶜ (by simp)
  not_gc_le_fc := fun h ↦ c.not_gc_le_fc <| by
    simpa only [Skeleton.coe_ofCompl] using Skeleton.coe_le_coe.mpr h
  not_fc_le_gc := fun h ↦ c.not_fc_le_gc <| by
    simpa only [Skeleton.coe_ofCompl] using Skeleton.coe_le_coe.mpr h
  not_dc_le_ac := fun h ↦ c.not_dc_le_ac <| by
    simpa only [Skeleton.coe_ofCompl] using Skeleton.coe_le_coe.mpr h
  not_ac_le_dc := fun h ↦ c.not_ac_le_dc <| by
    simpa only [Skeleton.coe_ofCompl] using Skeleton.coe_le_coe.mpr h
  not_dc_le_gc := fun h ↦ c.not_upper_le_lower c.dᶜ (by simp) c.gᶜ (by simp) <| by
    simpa only [Skeleton.coe_ofCompl] using Skeleton.coe_le_coe.mpr h
  not_dc_le_fc := fun h ↦ c.not_upper_le_lower c.dᶜ (by simp) c.fᶜ (by simp) <| by
    simpa only [Skeleton.coe_ofCompl] using Skeleton.coe_le_coe.mpr h
  not_ac_le_gc := fun h ↦ c.not_upper_le_lower c.aᶜ (by simp) c.gᶜ (by simp) <| by
    simpa only [Skeleton.coe_ofCompl] using Skeleton.coe_le_coe.mpr h
  not_ac_le_fc := fun h ↦ c.not_upper_le_lower c.aᶜ (by simp) c.fᶜ (by simp) <| by
    simpa only [Skeleton.coe_ofCompl] using Skeleton.coe_le_coe.mpr h

/-- Corollary: if `Q` satisfies ACC and `(Skeleton Q, ≤)` is not a meet-semilattice, then
`Skeleton Q` contains the six-element configuration of Fig. 13. -/
theorem nonempty_fig13Config_of_not_forall_exists_isGLB {Q : Type*} [PartialOrder Q]
    [BoundedOrder Q] [Compl Q] [IsPseudocomplemented Q] [WellFoundedGT Q]
    (h : ¬ ∀ u v : Skeleton Q, ∃ m : Skeleton Q, IsGLB ({u, v} : Set (Skeleton Q)) m) :
    Nonempty (Fig13Config Q) :=
  let ⟨c⟩ := nonempty_fig12Config_of_not_forall_exists_isGLB h
  ⟨c.toFig13Config⟩

/-- Corollary in terms of `SemilatticeInf`: if `Q` satisfies ACC and `(Skeleton Q, ≤)` admits no
compatible `SemilatticeInf` structure, then `Skeleton Q` contains a Fig. 13 configuration. -/
theorem nonempty_fig13Config_of_not_exists_semilatticeInf {Q : Type*} [PartialOrder Q]
    [BoundedOrder Q] [Compl Q] [IsPseudocomplemented Q] [WellFoundedGT Q]
    (h : ¬ ∃ inst : SemilatticeInf (Skeleton Q),
      inst.toPartialOrder = Skeleton.instPartialOrder) :
    Nonempty (Fig13Config Q) := by
  have h12 : ¬ IsEmpty (Fig12Config Q) := fun hempty ↦
    h (exists_semilatticeInf_skeleton_iff_isEmpty_fig12Config.mpr hempty)
  rw [not_isEmpty_iff] at h12
  exact ⟨(Classical.choice h12).toFig13Config⟩

/-- Explicit six-element Fig. 13 configuration inside `Skeleton Ex3Poset`. -/
def fig13ConfigEx3 : Fig13Config Ex3Poset :=
  fig12ConfigEx3.toFig13Config

/-- Non-vacuity witness for the positive side of the characterization: `Ex2Poset` has a
meet-semilattice skeleton and therefore contains no Fig. 12 configuration. -/
theorem ex2_isEmpty_fig12Config : IsEmpty (Fig12Config Ex2Poset) := by
  refine isEmpty_fig12Config_of_forall_exists_isGLB fun u v ↦ ?_
  refine ⟨ex2SkeletonSemilatticeInf.inf u v, ?_, fun w hw ↦ ?_⟩
  · rintro z (rfl | rfl)
    · exact @SemilatticeInf.inf_le_left _ ex2SkeletonSemilatticeInf _ _
    · exact @SemilatticeInf.inf_le_right _ ex2SkeletonSemilatticeInf _ _
  · exact @SemilatticeInf.le_inf _ ex2SkeletonSemilatticeInf w u v
      (hw (Set.mem_insert _ _)) (hw (Set.mem_insert_of_mem _ rfl))

end Fig13

end Papers.arxiv_2404_13361
