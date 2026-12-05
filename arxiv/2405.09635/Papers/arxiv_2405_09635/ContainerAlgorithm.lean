module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09635.Blowup

/-!
# Deterministic Blowup Container Algorithm for Tree Posets

This module formalizes Subsection 2.2's single-phase blowup container algorithm — Lemma 2.13 and
Remark 2.14 — from `arXiv:2405.09635v2` (*On the number of $P$-free set systems for tree posets $P$*
by József Balogh, Ramon I. Garcia, and Michael C. Wigal).

## Main declarations

* `Papers.arxiv_2405_09635.exists_tree_containers`: Lemma 2.13,
  constructing for any finite tree poset $P$, center $x \in P$, positive integer $t$, and ambient
  family $\mathcal{S} \subseteq 2^{[n]}$ a finite collection $\mathcal{C}$ of certificate-container
  pairs $(\mathcal{H}, \mathcal{G})$ covering all $P$-free subfamilies $\mathcal{F} \subseteq
  \mathcal{S}$ with $\mathcal{G}$ being $P(x, t)$-free, $|\mathcal{H}| \le |P||\mathcal{S}|/t$,
  and $\mathcal{G}$ uniquely determined by $\mathcal{H}$.
* `Papers.arxiv_2405_09635.card_tree_containers_le`,
  `Papers.arxiv_2405_09635.card_tree_containers_le_div`: Remark 2.14,
  bounding $|\mathcal{C}| \le \sum_{i = 0}^{r} \binom{|\mathcal{S}|}{i}$ and specializing to
  $r = \lfloor |P||\mathcal{S}| / t \rfloor$.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * `\label{lem:algorithm}` (lines 463–499): `exists_tree_containers`.
  * `\label{rem:sizeCont}` (lines 502–507): `card_tree_containers_le`,
    `card_tree_containers_le_div`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset SimpleGraph

/-! ### Extraction of canonical $P(x, t)$ embeddings and deterministic peeling steps -/

private lemma exists_blowup_embedding_of_not_isPosetFree {Q : Type*} [Preorder Q] {n : ℕ}
    {𝒢 : Finset (Finset (Fin n))} (hnot : ¬ (𝒢 : Set (Finset (Fin n))).IsPosetFree Q) :
    ∃ π : Q → Finset (Fin n), Function.Injective π ∧ Monotone π ∧ ∀ u : Q, π u ∈ 𝒢 := by
  by_contra! hall
  exact hnot (Set.isPosetFree_iff.mpr fun π hinj hmono ↦ by
    obtain ⟨u, hu⟩ := hall π hinj hmono
    exact ⟨u, by simpa using hu⟩)

private noncomputable def chooseBlowupEmb (P : Type*) [PartialOrder P] (x : P) (t : ℕ) {n : ℕ}
    (𝒢 : Finset (Finset (Fin n)))
    (hnot : ¬ (𝒢 : Set (Finset (Fin n))).IsPosetFree (TreeBlowup P x t)) :
    TreeBlowup P x t → Finset (Fin n) :=
  (exists_blowup_embedding_of_not_isPosetFree hnot).choose

private lemma chooseBlowupEmb_spec {P : Type*} [PartialOrder P] {x : P} {t n : ℕ}
    {𝒢 : Finset (Finset (Fin n))}
    (hnot : ¬ (𝒢 : Set (Finset (Fin n))).IsPosetFree (TreeBlowup P x t)) :
    Function.Injective (chooseBlowupEmb P x t 𝒢 hnot) ∧
      Monotone (chooseBlowupEmb P x t 𝒢 hnot) ∧
      ∀ u : TreeBlowup P x t, chooseBlowupEmb P x t 𝒢 hnot u ∈ 𝒢 :=
  (exists_blowup_embedding_of_not_isPosetFree hnot).choose_spec

/-- Bounded-fuel greedy embedding step along a tree peeling order $e$: attempts to embed the
$i$-th vertex $e(i)$ into $\mathcal{F}$ by choosing the $\prec_2$-first (smallest-$r$) element
in the fiber block over $e(i)$ attached to the embedded parent. -/
private noncomputable def peelUpTo {P : Type*} [PartialOrder P] {x : P} {m : ℕ} {e : Fin m ≃ P}
    (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t n : ℕ}
    (π : TreeBlowup P x t → Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) :
    ℕ → (i : Fin m) → Option {u : TreeBlowup P x t // u.1 = e i}
  | 0, i =>
      if hi0 : i.1 = 0 then
        some ⟨treeBlowupRoot P x t, by
          obtain ⟨hm, he0, _⟩ := (isTreePeelingOrder_iff P x e).mp he
          have hidx : i = ⟨0, hm⟩ := Fin.ext hi0
          rw [hidx, he0, treeBlowupRoot_fst]⟩
      else none
  | fuel + 1, i =>
      if hi0 : i.1 = 0 then
        some ⟨treeBlowupRoot P x t, by
          obtain ⟨hm, he0, _⟩ := (isTreePeelingOrder_iff P x e).mp he
          have hidx : i = ⟨0, hm⟩ := Fin.ext hi0
          rw [hidx, he0, treeBlowupRoot_fst]⟩
      else
        have hi : 0 < i.1 := Nat.pos_of_ne_zero hi0
        match peelUpTo hP he π ℱ fuel (peelingParent he hi) with
        | none => none
        | some ⟨upar, hupar⟩ =>
            let hd : (SimpleGraph.hasse P).dist x (e i) =
                (SimpleGraph.hasse P).dist x upar.1 + 1 := by
              rw [hupar]; exact dist_eq_dist_peelingParent_add_one hP he hi
            let cand : Finset (Fin t) := by
              classical
              exact Finset.univ.filter fun r : Fin t ↦ π (treeBlowupChild upar (e i) hd r) ∈ ℱ
            if hne : cand.Nonempty then
              some ⟨treeBlowupChild upar (e i) hd (cand.min' hne),
                treeBlowupChild_fst upar (e i) hd (cand.min' hne)⟩
            else
              none

private lemma peelUpTo_eq_of_le {P : Type*} [PartialOrder P] {x : P} {m : ℕ} {e : Fin m ≃ P}
    (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t n : ℕ}
    (π : TreeBlowup P x t → Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) :
    ∀ (fuel₁ fuel₂ : ℕ) (i : Fin m), i.1 ≤ fuel₁ → i.1 ≤ fuel₂ →
      peelUpTo hP he π ℱ fuel₁ i = peelUpTo hP he π ℱ fuel₂ i
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, i, h1, _ => by
      have hi0 : i.1 = 0 := Nat.eq_zero_of_le_zero h1
      dsimp only [peelUpTo]
      simp only [hi0, ↓reduceDIte]
  | _ + 1, 0, i, _, h2 => by
      have hi0 : i.1 = 0 := Nat.eq_zero_of_le_zero h2
      dsimp only [peelUpTo]
      simp only [hi0, ↓reduceDIte]
  | fuel₁ + 1, fuel₂ + 1, i, h1, h2 => by
      by_cases hi0 : i.1 = 0
      · dsimp only [peelUpTo]
        simp only [hi0, ↓reduceDIte]
      · have hi : 0 < i.1 := Nat.pos_of_ne_zero hi0
        have hp_lt : (peelingParent he hi).1 < i.1 := peelingParent_lt he hi
        have heq := peelUpTo_eq_of_le hP he π ℱ fuel₁ fuel₂ (peelingParent he hi)
          (by omega) (by omega)
        dsimp only [peelUpTo]
        simp only [hi0, ↓reduceDIte]
        rw [heq]

private noncomputable def peelVertex {P : Type*} [PartialOrder P] {x : P} {m : ℕ} {e : Fin m ≃ P}
    (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t n : ℕ}
    (π : TreeBlowup P x t → Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) (i : Fin m) :
    Option {u : TreeBlowup P x t // u.1 = e i} :=
  peelUpTo hP he π ℱ m i

private lemma peelVertex_zero {P : Type*} [PartialOrder P] {x : P} {m : ℕ} {e : Fin m ≃ P}
    (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t n : ℕ}
    (π : TreeBlowup P x t → Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) (hm : 0 < m) :
    peelVertex hP he π ℱ ⟨0, hm⟩ =
      some ⟨treeBlowupRoot P x t, by
        obtain ⟨hm', he0, _⟩ := (isTreePeelingOrder_iff P x e).mp he
        have hzero : (⟨0, hm⟩ : Fin m) = ⟨0, hm'⟩ := rfl
        rw [hzero, he0, treeBlowupRoot_fst]⟩ := by
  rw [peelVertex, peelUpTo_eq_of_le hP he π ℱ m 0 ⟨0, hm⟩ (Nat.zero_le m) le_rfl]
  dsimp only [peelUpTo]
  simp only [↓reduceDIte]

private lemma peelVertex_pos {P : Type*} [PartialOrder P] {x : P} {m : ℕ} {e : Fin m ≃ P}
    (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t n : ℕ}
    (π : TreeBlowup P x t → Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    {i : Fin m} (hi : 0 < i.1) :
    peelVertex hP he π ℱ i =
      match peelVertex hP he π ℱ (peelingParent he hi) with
      | none => none
      | some ⟨upar, hupar⟩ =>
          let hd : (SimpleGraph.hasse P).dist x (e i) =
              (SimpleGraph.hasse P).dist x upar.1 + 1 := by
            rw [hupar]; exact dist_eq_dist_peelingParent_add_one hP he hi
          let cand : Finset (Fin t) := by
            classical
            exact Finset.univ.filter fun r : Fin t ↦ π (treeBlowupChild upar (e i) hd r) ∈ ℱ
          if hne : cand.Nonempty then
            some ⟨treeBlowupChild upar (e i) hd (cand.min' hne),
              treeBlowupChild_fst upar (e i) hd (cand.min' hne)⟩
          else
            none := by
  have hi0 : i.1 ≠ 0 := Nat.ne_of_gt hi
  have hp_lt : (peelingParent he hi).1 < i.1 := peelingParent_lt he hi
  rw [peelVertex, peelUpTo_eq_of_le hP he π ℱ m (i.1 - 1 + 1) i i.2.le (by omega)]
  dsimp only [peelUpTo]
  simp only [hi0, ↓reduceDIte]
  have heq := peelUpTo_eq_of_le hP he π ℱ (i.1 - 1) m (peelingParent he hi)
    (by omega) (peelingParent he hi).2.le
  rw [heq, ← peelVertex]

private lemma peelVertex_mem_of_eq_some {P : Type*} [PartialOrder P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t n : ℕ}
    {π : TreeBlowup P x t → Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    (hroot : π (treeBlowupRoot P x t) ∈ ℱ) {i : Fin m}
    {u : {u : TreeBlowup P x t // u.1 = e i}} (hu : peelVertex hP he π ℱ i = some u) :
    π u.1 ∈ ℱ := by
  by_cases hi0 : i.1 = 0
  · obtain ⟨hm, _, _⟩ := (isTreePeelingOrder_iff P x e).mp he
    have hidx : i = ⟨0, hm⟩ := Fin.ext hi0
    subst hidx
    rw [peelVertex_zero hP he π ℱ hm] at hu
    have heq : u.1 = treeBlowupRoot P x t := congrArg Subtype.val (Option.some.inj hu).symm
    simpa [heq] using hroot
  · have hi : 0 < i.1 := Nat.pos_of_ne_zero hi0
    rw [peelVertex_pos hP he π ℱ hi] at hu
    cases hpar : peelVertex hP he π ℱ (peelingParent he hi) with
    | none => simp [hpar] at hu
    | some upar =>
      rcases upar with ⟨upar, hupar⟩
      simp only [hpar] at hu
      classical
      let hd : (SimpleGraph.hasse P).dist x (e i) =
          (SimpleGraph.hasse P).dist x upar.1 + 1 := by
        rw [hupar]; exact dist_eq_dist_peelingParent_add_one hP he hi
      let cand : Finset (Fin t) :=
        Finset.univ.filter fun r : Fin t ↦ π (treeBlowupChild upar (e i) hd r) ∈ ℱ
      by_cases hne : cand.Nonempty
      · simp only [cand, hne, ↓reduceDIte, Option.some.injEq] at hu
        have hmem := cand.min'_mem hne
        have hu_val : u.1 = treeBlowupChild upar (e i) hd (cand.min' hne) :=
          congrArg Subtype.val hu.symm
        rw [hu_val]
        exact (Finset.mem_filter.mp hmem).2
      · simp [cand, hne] at hu

private lemma exists_peelVertex_eq_none {P : Type*} [PartialOrder P] [Finite P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t n : ℕ}
    {π : TreeBlowup P x t → Finset (Fin n)} (hπ_inj : Function.Injective π)
    (hπ_mono : Monotone π) {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).IsPosetFree P) (hroot : π (treeBlowupRoot P x t) ∈ ℱ) :
    ∃ j : Fin m, peelVertex hP he π ℱ j = none := by
  by_contra! hall
  have hsome : ∀ i : Fin m, ∃ u : {u : TreeBlowup P x t // u.1 = e i},
      peelVertex hP he π ℱ i = some u := fun i ↦ Option.ne_none_iff_exists'.mp (hall i)
  let g : Fin m → TreeBlowup P x t := fun i ↦ (hsome i).choose.1
  have hgfst : ∀ i : Fin m, (g i).1 = e i := fun i ↦ (hsome i).choose.2
  have hg_spec : ∀ i : Fin m, peelVertex hP he π ℱ i = some ⟨g i, hgfst i⟩ :=
    fun i ↦ (hsome i).choose_spec
  have hgchild : ∀ (i : Fin m) (hi : 0 < i.1),
      g i ∈ treeBlowupFiberBlock (g (peelingParent he hi)) (e i)
        (by rw [hgfst, dist_eq_dist_peelingParent_add_one hP he hi]) := by
    intro i hi
    have hi_eq := (peelVertex_pos hP he π ℱ hi).symm.trans (hg_spec i)
    rw [hg_spec (peelingParent he hi)] at hi_eq
    classical
    let hd : (SimpleGraph.hasse P).dist x (e i) =
        (SimpleGraph.hasse P).dist x (g (peelingParent he hi)).1 + 1 := by
      rw [hgfst]; exact dist_eq_dist_peelingParent_add_one hP he hi
    let cand : Finset (Fin t) :=
      Finset.univ.filter fun r : Fin t ↦
        π (treeBlowupChild (g (peelingParent he hi)) (e i) hd r) ∈ ℱ
    by_cases hne : cand.Nonempty
    · simp only [cand, hne, ↓reduceDIte, Option.some.injEq] at hi_eq
      rw [mem_treeBlowupFiberBlock]
      exact ⟨cand.min' hne, congrArg Subtype.val hi_eq⟩
    · simp [cand, hne] at hi_eq
  obtain ⟨hsec_inj, hsec_mono⟩ := peelingSection_injective_and_monotone hP he g hgfst hgchild
  obtain ⟨y, hy_not_mem⟩ := Set.isPosetFree_iff.mp hℱ (fun y ↦ π (g (e.symm y)))
    (hπ_inj.comp hsec_inj) (hπ_mono.comp hsec_mono)
  exact hy_not_mem (peelVertex_mem_of_eq_some hP he hroot (hg_spec (e.symm y)))

/-! ### Single iteration `containerStep` and fuel-bounded loop `containerLoop` -/

private noncomputable def containerStep {P : Type*} [PartialOrder P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t n : ℕ}
    (π : TreeBlowup P x t → Finset (Fin n)) (ℱ ℋ 𝒢 : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) × Finset (Finset (Fin n)) :=
  by
    classical
    let r₀ := treeBlowupRoot P x t
    exact
      if hroot : π r₀ ∈ ℱ then
        let noneSet : Finset (Fin m) :=
          Finset.univ.filter fun j : Fin m ↦ peelVertex hP he π ℱ j = none
        if hnone : noneSet.Nonempty then
          let j : Fin m := noneSet.min' hnone
          if hj0 : 0 < j.1 then
            match peelVertex hP he π ℱ (peelingParent he hj0) with
            | none => (ℋ, 𝒢)
            | some ⟨upar, hupar⟩ =>
                let hd : (SimpleGraph.hasse P).dist x (e j) =
                    (SimpleGraph.hasse P).dist x upar.1 + 1 := by
                  rw [hupar]; exact dist_eq_dist_peelingParent_add_one hP he hj0
                let Vj : Finset (Finset (Fin n)) := (treeBlowupFiberBlock upar (e j) hd).image π
                let Qj : Finset (Finset (Fin n)) :=
                  (Finset.univ.filter fun i : Fin m ↦ i < j).biUnion fun i ↦
                    match peelVertex hP he π ℱ i with
                    | none => ∅
                    | some u => {π u.1}
                (ℋ ∪ Qj, 𝒢 \ (Vj ∪ Qj))
          else (ℋ, 𝒢)
        else (ℋ, 𝒢)
      else
        (ℋ, 𝒢.erase (π r₀))

private noncomputable def containerLoop {P : Type*} [PartialOrder P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) (t : ℕ) {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) :
    ℕ → Finset (Finset (Fin n)) → Finset (Finset (Fin n)) →
      Finset (Finset (Fin n)) × Finset (Finset (Fin n))
  | 0, ℋ, 𝒢 => (ℋ, 𝒢)
  | fuel + 1, ℋ, 𝒢 =>
      by
        classical
        exact
          if hfree : (𝒢 : Set (Finset (Fin n))).IsPosetFree (TreeBlowup P x t) then
            (ℋ, 𝒢)
          else
            let π := chooseBlowupEmb P x t 𝒢 hfree
            let next := containerStep hP he π ℱ ℋ 𝒢
            containerLoop hP he t ℱ fuel next.1 next.2

private lemma containerStep_props {P : Type*} [PartialOrder P] [Finite P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t : ℕ} (ht : 0 < t)
    {n : ℕ} {π : TreeBlowup P x t → Finset (Fin n)} (hπ_inj : Function.Injective π)
    (hπ_mono : Monotone π) {𝒢 : Finset (Finset (Fin n))} (hπ_mem : ∀ u, π u ∈ 𝒢)
    {ℱ ℋ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).IsPosetFree P)
    (hℋ_sub : ℋ ⊆ ℱ) (hℱ_cov : ℱ ⊆ ℋ ∪ 𝒢) :
    let next := containerStep hP he π ℱ ℋ 𝒢
    ℋ ⊆ next.1 ∧ next.1 ⊆ ℱ ∧ next.1 ⊆ ℋ ∪ 𝒢 ∧ next.2 ⊆ 𝒢 ∧
      ℱ ⊆ next.1 ∪ next.2 ∧ #next.2 < #𝒢 ∧
      t * #next.1 + m * #next.2 ≤ t * #ℋ + m * #𝒢 := by
  classical
  let r₀ := treeBlowupRoot P x t
  by_cases hroot : π r₀ ∈ ℱ
  · obtain ⟨j₀, hj₀_none⟩ := exists_peelVertex_eq_none hP he hπ_inj hπ_mono hℱ hroot
    let noneSet : Finset (Fin m) :=
      Finset.univ.filter fun j : Fin m ↦ peelVertex hP he π ℱ j = none
    have hnone : noneSet.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_none⟩⟩
    let j : Fin m := noneSet.min' hnone
    have hj_none : peelVertex hP he π ℱ j = none :=
      (Finset.mem_filter.mp (noneSet.min'_mem hnone)).2
    have hlt_some : ∀ i : Fin m, i < j →
        ∃ u : {u : TreeBlowup P x t // u.1 = e i}, peelVertex hP he π ℱ i = some u := by
      intro i hij
      apply Option.ne_none_iff_exists'.mp
      intro hi_none
      exact hij.not_ge (noneSet.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_none⟩))
    obtain ⟨hm, _, _⟩ := (isTreePeelingOrder_iff P x e).mp he
    have hj0 : 0 < j.1 := by
      by_contra hle0
      have hj_eq0 : j = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_not_pos hle0)
      rw [hj_eq0, peelVertex_zero hP he π ℱ hm] at hj_none
      simp at hj_none
    obtain ⟨⟨upar, hupar⟩, hpar_eq⟩ := hlt_some (peelingParent he hj0) (peelingParent_lt he hj0)
    let hd : (SimpleGraph.hasse P).dist x (e j) =
        (SimpleGraph.hasse P).dist x upar.1 + 1 := by
      rw [hupar]; exact dist_eq_dist_peelingParent_add_one hP he hj0
    let Vj : Finset (Finset (Fin n)) := (treeBlowupFiberBlock upar (e j) hd).image π
    let Qj : Finset (Finset (Fin n)) :=
      (Finset.univ.filter fun i : Fin m ↦ i < j).biUnion fun i ↦
        match peelVertex hP he π ℱ i with
        | none => ∅
        | some u => {π u.1}
    have hstep_eq : containerStep hP he π ℱ ℋ 𝒢 = (ℋ ∪ Qj, 𝒢 \ (Vj ∪ Qj)) := by
      simp [containerStep, r₀, hroot, noneSet, hnone, j, hj0, hpar_eq, Vj, Qj]
    rw [hstep_eq]
    have hVj_disj : ∀ A ∈ Vj, A ∉ ℱ := by
      intro A hA hAℱ
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨r, rfl⟩ := mem_treeBlowupFiberBlock.mp hv
      have hj_unfold := hj_none
      rw [peelVertex_pos hP he π ℱ hj0, hpar_eq] at hj_unfold
      let cand : Finset (Fin t) :=
        Finset.univ.filter fun r' : Fin t ↦ π (treeBlowupChild upar (e j) hd r') ∈ ℱ
      have hcand_ne : cand.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAℱ⟩⟩
      simp [cand, hcand_ne] at hj_unfold
    have hQj_ℱ : Qj ⊆ ℱ := by
      intro A hA
      rw [Finset.mem_biUnion] at hA
      obtain ⟨i, _, hiA⟩ := hA
      cases hp : peelVertex hP he π ℱ i with
      | none => simp [hp] at hiA
      | some u =>
        simp only [hp, Finset.mem_singleton] at hiA
        exact hiA ▸ peelVertex_mem_of_eq_some hP he hroot hp
    have hQj_𝒢 : Qj ⊆ 𝒢 := by
      intro A hA
      rw [Finset.mem_biUnion] at hA
      obtain ⟨i, _, hiA⟩ := hA
      cases hp : peelVertex hP he π ℱ i with
      | none => simp [hp] at hiA
      | some u =>
        simp only [hp, Finset.mem_singleton] at hiA
        exact hiA ▸ hπ_mem u.1
    have hVj_𝒢 : Vj ⊆ 𝒢 := by
      intro A hA
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
      exact hπ_mem v
    have hVj_card : #Vj = t := by
      rw [Finset.card_image_of_injective _ hπ_inj, card_treeBlowupFiberBlock]
    have hQj_card : #Qj ≤ m := by
      calc
        #Qj ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i < j),
            #(match peelVertex hP he π ℱ i with | none => (∅ : Finset _) | some u => {π u.1}) :=
          Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ i < j), 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          cases peelVertex hP he π ℱ i <;> simp
        _ = #(Finset.univ.filter fun i : Fin m ↦ i < j) := by simp
        _ ≤ #(Finset.univ : Finset (Fin m)) := Finset.card_le_card (Finset.filter_subset _ _)
        _ = m := Finset.card_fin m
    have h𝒢_sub_card : #(𝒢 \ (Vj ∪ Qj)) ≤ #𝒢 - t := by
      have hsdiff_sub : 𝒢 \ (Vj ∪ Qj) ⊆ 𝒢 \ Vj :=
        Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left
      calc
        #(𝒢 \ (Vj ∪ Qj)) ≤ #(𝒢 \ Vj) := Finset.card_le_card hsdiff_sub
        _ = #𝒢 - #Vj := Finset.card_sdiff_of_subset hVj_𝒢
        _ = #𝒢 - t := by rw [hVj_card]
    have ht_le_𝒢 : t ≤ #𝒢 := hVj_card ▸ Finset.card_le_card hVj_𝒢
    refine ⟨Finset.subset_union_left, Finset.union_subset hℋ_sub hQj_ℱ,
      Finset.union_subset Finset.subset_union_left (hQj_𝒢.trans Finset.subset_union_right),
      Finset.sdiff_subset, ?_, show #(𝒢 \ (Vj ∪ Qj)) < #𝒢 by omega, ?_⟩
    · intro A hA
      rcases Finset.mem_union.mp (hℱ_cov hA) with hAℋ | hA𝒢
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hAℋ)
      · by_cases hAQ : A ∈ Qj
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hAQ)
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hA𝒢, ?_⟩)
          rw [Finset.mem_union, not_or]
          exact ⟨fun hAV ↦ hVj_disj A hAV hA, hAQ⟩
    · have hunion_le : #(ℋ ∪ Qj) ≤ #ℋ + m :=
        (Finset.card_union_le ℋ Qj).trans (Nat.add_le_add_left hQj_card #ℋ)
      have hmul1 : t * #(ℋ ∪ Qj) ≤ t * #ℋ + t * m := by
        calc
          t * #(ℋ ∪ Qj) ≤ t * (#ℋ + m) := Nat.mul_le_mul_left t hunion_le
          _ = t * #ℋ + t * m := Nat.mul_add t #ℋ m
      have hmul2 : m * #(𝒢 \ (Vj ∪ Qj)) + m * t ≤ m * #𝒢 := by
        calc
          m * #(𝒢 \ (Vj ∪ Qj)) + m * t ≤ m * (#𝒢 - t) + m * t :=
            Nat.add_le_add_right (Nat.mul_le_mul_left m h𝒢_sub_card) (m * t)
          _ = m * (#𝒢 - t + t) := (Nat.mul_add m (#𝒢 - t) t).symm
          _ = m * #𝒢 := by rw [Nat.sub_add_cancel ht_le_𝒢]
      linarith
  · have hstep_eq : containerStep hP he π ℱ ℋ 𝒢 = (ℋ, 𝒢.erase (π r₀)) := by
      simp [containerStep, r₀, hroot]
    rw [hstep_eq]
    have hr₀_𝒢 : π r₀ ∈ 𝒢 := hπ_mem r₀
    have herase_lt : #(𝒢.erase (π r₀)) < #𝒢 := Finset.card_erase_lt_of_mem hr₀_𝒢
    refine ⟨Subset.rfl, hℋ_sub, Finset.subset_union_left, Finset.erase_subset _ _, ?_,
      herase_lt, ?_⟩
    · intro A hA
      rcases Finset.mem_union.mp (hℱ_cov hA) with hAℋ | hA𝒢
      · exact Finset.mem_union_left _ hAℋ
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hA𝒢⟩)
        intro heq
        exact hroot (heq ▸ hA)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left m herase_lt.le) (t * #ℋ)

private lemma containerLoop_props {P : Type*} [PartialOrder P] [Finite P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t : ℕ} (ht : 0 < t)
    {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).IsPosetFree P) :
    ∀ (fuel : ℕ) (ℋ 𝒢 : Finset (Finset (Fin n))),
      #𝒢 ≤ fuel → ℋ ⊆ ℱ → ℱ ⊆ ℋ ∪ 𝒢 →
      let out := containerLoop hP he t ℱ fuel ℋ 𝒢
      ℋ ⊆ out.1 ∧ out.1 ⊆ ℱ ∧ out.1 ⊆ ℋ ∪ 𝒢 ∧ out.2 ⊆ 𝒢 ∧
        ℱ ⊆ out.1 ∪ out.2 ∧
        (out.2 : Set (Finset (Fin n))).IsPosetFree (TreeBlowup P x t) ∧
        t * #out.1 + m * #out.2 ≤ t * #ℋ + m * #𝒢
  | 0, ℋ, 𝒢, hfuel, hℋ_sub, hℱ_cov => by
      have h𝒢_empty : 𝒢 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
      have _ : Nonempty (TreeBlowup P x t) := ⟨treeBlowupRoot P x t⟩
      have hfree : ((∅ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).IsPosetFree
          (TreeBlowup P x t) := by
        simp
      refine ⟨Subset.rfl, hℋ_sub, Finset.subset_union_left, Subset.rfl, hℱ_cov, ?_, le_rfl⟩
      simp [containerLoop, h𝒢_empty]
  | fuel + 1, ℋ, 𝒢, hfuel, hℋ_sub, hℱ_cov => by
      classical
      by_cases hfree : (𝒢 : Set (Finset (Fin n))).IsPosetFree (TreeBlowup P x t)
      · have hout : containerLoop hP he t ℱ (fuel + 1) ℋ 𝒢 = (ℋ, 𝒢) := by
          dsimp only [containerLoop]
          simp only [hfree, ↓reduceDIte]
        dsimp only
        rw [hout]
        exact ⟨Subset.rfl, hℋ_sub, Finset.subset_union_left, Subset.rfl, hℱ_cov, hfree, le_rfl⟩
      · let π := chooseBlowupEmb P x t 𝒢 hfree
        let next := containerStep hP he π ℱ ℋ 𝒢
        have hout : containerLoop hP he t ℱ (fuel + 1) ℋ 𝒢 =
            containerLoop hP he t ℱ fuel next.1 next.2 := by
          dsimp only [containerLoop, π, next]
          simp only [hfree, ↓reduceDIte]
        dsimp only
        rw [hout]
        obtain ⟨hπ_inj, hπ_mono, hπ_mem⟩ := chooseBlowupEmb_spec hfree
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
          containerStep_props hP he ht hπ_inj hπ_mono hπ_mem hℱ hℋ_sub hℱ_cov
        have h6' : #next.2 < #𝒢 := h6
        obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩ :=
          containerLoop_props hP he ht hℱ fuel next.1 next.2 (by omega) h2 h5
        refine ⟨h1.trans ih1, ih2, ih3.trans (Finset.union_subset h3 (h4.trans
          Finset.subset_union_right)), ih4.trans h4, ih5, ih6, ih7.trans h7⟩

/-! ### Determinism of `containerStep` and `containerLoop` (Lemma 2.13(iii)) -/

private lemma containerStep_eq_of_cert_sub {P : Type*} [PartialOrder P] [Finite P] {x : P}
    {m : ℕ} {e : Fin m ≃ P} (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t n : ℕ}
    {π : TreeBlowup P x t → Finset (Fin n)} (hπ_inj : Function.Injective π)
    (hπ_mono : Monotone π) {ℱ₁ ℱ₂ ℋ 𝒢 ℋ_end : Finset (Finset (Fin n))}
    (hℱ₁ : (ℱ₁ : Set (Finset (Fin n))).IsPosetFree P)
    (hℱ₂ : (ℱ₂ : Set (Finset (Fin n))).IsPosetFree P)
    (hsub₁ : (containerStep hP he π ℱ₁ ℋ 𝒢).1 ⊆ ℋ_end)
    (hsub₂ : (containerStep hP he π ℱ₂ ℋ 𝒢).1 ⊆ ℋ_end)
    (hℋ₁ : ℋ_end ⊆ ℱ₁) (hℋ₂ : ℋ_end ⊆ ℱ₂) :
    containerStep hP he π ℱ₁ ℋ 𝒢 = containerStep hP he π ℱ₂ ℋ 𝒢 := by
  classical
  let r₀ := treeBlowupRoot P x t
  have hroot_iff : π r₀ ∈ ℱ₁ ↔ π r₀ ∈ ℱ₂ := by
    obtain ⟨hm, _, _⟩ := (isTreePeelingOrder_iff P x e).mp he
    have hmem_of : ∀ {ℱ : Finset (Finset (Fin n))},
        (ℱ : Set (Finset (Fin n))).IsPosetFree P →
        (containerStep hP he π ℱ ℋ 𝒢).1 ⊆ ℋ_end →
        π r₀ ∈ ℱ → π r₀ ∈ ℋ_end := by
      intro ℱ hℱ hsub hr
      obtain ⟨j₀, hj₀_none⟩ := exists_peelVertex_eq_none hP he hπ_inj hπ_mono hℱ hr
      let noneSet : Finset (Fin m) :=
        Finset.univ.filter fun j : Fin m ↦ peelVertex hP he π ℱ j = none
      have hnone : noneSet.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_none⟩⟩
      let j : Fin m := noneSet.min' hnone
      have hj_none : peelVertex hP he π ℱ j = none :=
        (Finset.mem_filter.mp (noneSet.min'_mem hnone)).2
      have hj0 : 0 < j.1 := by
        by_contra hle0
        have hj_eq0 : j = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_not_pos hle0)
        rw [hj_eq0, peelVertex_zero hP he π ℱ hm] at hj_none
        simp at hj_none
      have hp_lt : peelingParent he hj0 < j := peelingParent_lt he hj0
      have hp_some : ∃ u, peelVertex hP he π ℱ (peelingParent he hj0) = some u := by
        apply Option.ne_none_iff_exists'.mp
        intro hnp
        exact hp_lt.not_ge (noneSet.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnp⟩))
      obtain ⟨⟨upar, hupar⟩, hpar_eq⟩ := hp_some
      have hstep1 : (containerStep hP he π ℱ ℋ 𝒢).1 =
          ℋ ∪ ((Finset.univ.filter fun i : Fin m ↦ i < j).biUnion fun i ↦
            match peelVertex hP he π ℱ i with | none => ∅ | some u => {π u.1}) := by
        simp [containerStep, r₀, hr, noneSet, hnone, j, hj0, hpar_eq]
      apply hsub
      rw [hstep1]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨0, hm⟩, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
      · rw [peelVertex_zero hP he π ℱ hm]
        exact Finset.mem_singleton_self _
    exact ⟨fun h1 ↦ hℋ₂ (hmem_of hℱ₁ hsub₁ h1), fun h2 ↦ hℋ₁ (hmem_of hℱ₂ hsub₂ h2)⟩
  by_cases hroot₁ : π r₀ ∈ ℱ₁
  · have hroot₂ : π r₀ ∈ ℱ₂ := hroot_iff.mp hroot₁
    obtain ⟨hm, _, _⟩ := (isTreePeelingOrder_iff P x e).mp he
    let noneSet₁ : Finset (Fin m) :=
      Finset.univ.filter fun j : Fin m ↦ peelVertex hP he π ℱ₁ j = none
    let noneSet₂ : Finset (Fin m) :=
      Finset.univ.filter fun j : Fin m ↦ peelVertex hP he π ℱ₂ j = none
    obtain ⟨j₀₁, hj₀₁⟩ := exists_peelVertex_eq_none hP he hπ_inj hπ_mono hℱ₁ hroot₁
    obtain ⟨j₀₂, hj₀₂⟩ := exists_peelVertex_eq_none hP he hπ_inj hπ_mono hℱ₂ hroot₂
    have hnone₁ : noneSet₁.Nonempty := ⟨j₀₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀₁⟩⟩
    have hnone₂ : noneSet₂.Nonempty := ⟨j₀₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀₂⟩⟩
    let j₁ : Fin m := noneSet₁.min' hnone₁
    let j₂ : Fin m := noneSet₂.min' hnone₂
    have hj₁_none : peelVertex hP he π ℱ₁ j₁ = none :=
      (Finset.mem_filter.mp (noneSet₁.min'_mem hnone₁)).2
    have hj₂_none : peelVertex hP he π ℱ₂ j₂ = none :=
      (Finset.mem_filter.mp (noneSet₂.min'_mem hnone₂)).2
    have hj₁0 : 0 < j₁.1 := by
      by_contra h0; have hjeq : j₁ = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hjeq, peelVertex_zero hP he π ℱ₁ hm] at hj₁_none; simp at hj₁_none
    have hj₂0 : 0 < j₂.1 := by
      by_contra h0; have hjeq : j₂ = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hjeq, peelVertex_zero hP he π ℱ₂ hm] at hj₂_none; simp at hj₂_none
    have hlt₁_some : ∀ i : Fin m, i < j₁ → ∃ u, peelVertex hP he π ℱ₁ i = some u := fun i hi ↦
      Option.ne_none_iff_exists'.mp fun hn ↦
        hi.not_ge (noneSet₁.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    have hlt₂_some : ∀ i : Fin m, i < j₂ → ∃ u, peelVertex hP he π ℱ₂ i = some u := fun i hi ↦
      Option.ne_none_iff_exists'.mp fun hn ↦
        hi.not_ge (noneSet₂.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    obtain ⟨⟨upar₁, hupar₁⟩, hpar₁_eq⟩ :=
      hlt₁_some (peelingParent he hj₁0) (peelingParent_lt he hj₁0)
    obtain ⟨⟨upar₂, hupar₂⟩, hpar₂_eq⟩ :=
      hlt₂_some (peelingParent he hj₂0) (peelingParent_lt he hj₂0)
    have hQ₁_mem : ∀ i : Fin m, i < j₁ → ∀ u, peelVertex hP he π ℱ₁ i = some u →
        π u.1 ∈ ℋ_end := by
      intro i hi u hu
      apply hsub₁
      have hstep1 : (containerStep hP he π ℱ₁ ℋ 𝒢).1 =
          ℋ ∪ ((Finset.univ.filter fun k : Fin m ↦ k < j₁).biUnion fun k ↦
            match peelVertex hP he π ℱ₁ k with | none => ∅ | some v => {π v.1}) := by
        simp [containerStep, r₀, hroot₁, noneSet₁, hnone₁, j₁, hj₁0, hpar₁_eq]
      rw [hstep1]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩)
      simp [hu]
    have hQ₂_mem : ∀ i : Fin m, i < j₂ → ∀ u, peelVertex hP he π ℱ₂ i = some u →
        π u.1 ∈ ℋ_end := by
      intro i hi u hu
      apply hsub₂
      have hstep2 : (containerStep hP he π ℱ₂ ℋ 𝒢).1 =
          ℋ ∪ ((Finset.univ.filter fun k : Fin m ↦ k < j₂).biUnion fun k ↦
            match peelVertex hP he π ℱ₂ k with | none => ∅ | some v => {π v.1}) := by
        simp [containerStep, r₀, hroot₂, noneSet₂, hnone₂, j₂, hj₂0, hpar₂_eq]
      rw [hstep2]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩)
      simp [hu]
    have hagree : ∀ (k : ℕ) (i : Fin m), i.1 ≤ k → i < j₁ → i < j₂ →
        peelVertex hP he π ℱ₁ i = peelVertex hP he π ℱ₂ i := by
      intro k
      induction k with
      | zero =>
        intro i hi0 _ _
        have hidx : i = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi0)
        rw [hidx, peelVertex_zero hP he π ℱ₁ hm, peelVertex_zero hP he π ℱ₂ hm]
      | succ k ih =>
        intro i hik hij₁ hij₂
        by_cases hlt : i.1 ≤ k
        · exact ih i hlt hij₁ hij₂
        · have hi_pos : 0 < i.1 := by omega
          have hp_lt : peelingParent he hi_pos < i := peelingParent_lt he hi_pos
          have hp_eq := ih (peelingParent he hi_pos) (by omega)
            (hp_lt.trans hij₁) (hp_lt.trans hij₂)
          obtain ⟨⟨up, hup⟩, hp₁⟩ := hlt₁_some (peelingParent he hi_pos) (hp_lt.trans hij₁)
          have hp₂ : peelVertex hP he π ℱ₂ (peelingParent he hi_pos) = some ⟨up, hup⟩ :=
            hp_eq.symm.trans hp₁
          let hd : (SimpleGraph.hasse P).dist x (e i) =
              (SimpleGraph.hasse P).dist x up.1 + 1 := by
            rw [hup]; exact dist_eq_dist_peelingParent_add_one hP he hi_pos
          let c₁ : Finset (Fin t) :=
            Finset.univ.filter fun r : Fin t ↦ π (treeBlowupChild up (e i) hd r) ∈ ℱ₁
          let c₂ : Finset (Fin t) :=
            Finset.univ.filter fun r : Fin t ↦ π (treeBlowupChild up (e i) hd r) ∈ ℱ₂
          have hu₁_ex := hlt₁_some i hij₁
          have hu₂_ex := hlt₂_some i hij₂
          obtain ⟨u₁, hu₁⟩ := hu₁_ex
          obtain ⟨u₂, hu₂⟩ := hu₂_ex
          have hu₁' := hu₁
          have hu₂' := hu₂
          rw [peelVertex_pos hP he π ℱ₁ hi_pos, hp₁] at hu₁'
          rw [peelVertex_pos hP he π ℱ₂ hi_pos, hp₂] at hu₂'
          have hc₁_ne : c₁.Nonempty := by
            by_contra hc₁e
            rw [Finset.not_nonempty_iff_eq_empty] at hc₁e
            simp [c₁, hc₁e] at hu₁'
          have hc₂_ne : c₂.Nonempty := by
            by_contra hc₂e
            rw [Finset.not_nonempty_iff_eq_empty] at hc₂e
            simp [c₂, hc₂e] at hu₂'
          simp only [c₁, hc₁_ne, ↓reduceDIte, Option.some.injEq] at hu₁'
          simp only [c₂, hc₂_ne, ↓reduceDIte, Option.some.injEq] at hu₂'
          have hr₁_in_₂ : c₁.min' hc₁_ne ∈ c₂ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℋ₂ ?_⟩
            have hmem := hQ₁_mem i hij₁ u₁ hu₁
            simpa [← hu₁'] using hmem
          have hr₂_in_₁ : c₂.min' hc₂_ne ∈ c₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℋ₁ ?_⟩
            have hmem := hQ₂_mem i hij₂ u₂ hu₂
            simpa [← hu₂'] using hmem
          have hmin_eq : c₁.min' hc₁_ne = c₂.min' hc₂_ne :=
            le_antisymm (c₁.min'_le _ hr₂_in_₁) (c₂.min'_le _ hr₁_in_₂)
          rw [hu₁, hu₂, ← hu₁', ← hu₂', hmin_eq]
    have hj_eq : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
      · exfalso
        have hp_lt : peelingParent he hj₁0 < j₁ := peelingParent_lt he hj₁0
        have hp_eq := hagree _ (peelingParent he hj₁0) (peelingParent he hj₁0).2.le
          hp_lt (hp_lt.trans hlt)
        have hpar₂_j₁ : peelVertex hP he π ℱ₂ (peelingParent he hj₁0) =
            some ⟨upar₁, hupar₁⟩ := hp_eq.symm.trans hpar₁_eq
        obtain ⟨u₂, hu₂⟩ := hlt₂_some j₁ hlt
        have hu₂_mem : π u₂.1 ∈ ℱ₁ := hℋ₁ (hQ₂_mem j₁ hlt u₂ hu₂)
        have hu₂' := hu₂
        rw [peelVertex_pos hP he π ℱ₂ hj₁0, hpar₂_j₁] at hu₂'
        let hd : (SimpleGraph.hasse P).dist x (e j₁) =
            (SimpleGraph.hasse P).dist x upar₁.1 + 1 := by
          rw [hupar₁]; exact dist_eq_dist_peelingParent_add_one hP he hj₁0
        let c₂ : Finset (Fin t) :=
          Finset.univ.filter fun r : Fin t ↦ π (treeBlowupChild upar₁ (e j₁) hd r) ∈ ℱ₂
        by_cases hc₂_ne : c₂.Nonempty
        · simp only [c₂, hc₂_ne, ↓reduceDIte, Option.some.injEq] at hu₂'
          have hchild_mem : π (treeBlowupChild upar₁ (e j₁) hd (c₂.min' hc₂_ne)) ∈ ℱ₁ := by
            simpa [← hu₂'] using hu₂_mem
          have hj₁_unfold := hj₁_none
          rw [peelVertex_pos hP he π ℱ₁ hj₁0, hpar₁_eq] at hj₁_unfold
          let c₁ : Finset (Fin t) :=
            Finset.univ.filter fun r : Fin t ↦ π (treeBlowupChild upar₁ (e j₁) hd r) ∈ ℱ₁
          have hc₁_ne : c₁.Nonempty :=
            ⟨c₂.min' hc₂_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchild_mem⟩⟩
          simp [c₁, hc₁_ne] at hj₁_unfold
        · simp [c₂, hc₂_ne] at hu₂'
      · exact heq
      · exfalso
        have hp_lt : peelingParent he hj₂0 < j₂ := peelingParent_lt he hj₂0
        have hp_eq := hagree _ (peelingParent he hj₂0) (peelingParent he hj₂0).2.le
          (hp_lt.trans hgt) hp_lt
        have hpar₁_j₂ : peelVertex hP he π ℱ₁ (peelingParent he hj₂0) =
            some ⟨upar₂, hupar₂⟩ := hp_eq.trans hpar₂_eq
        obtain ⟨u₁, hu₁⟩ := hlt₁_some j₂ hgt
        have hu₁_mem : π u₁.1 ∈ ℱ₂ := hℋ₂ (hQ₁_mem j₂ hgt u₁ hu₁)
        have hu₁' := hu₁
        rw [peelVertex_pos hP he π ℱ₁ hj₂0, hpar₁_j₂] at hu₁'
        let hd : (SimpleGraph.hasse P).dist x (e j₂) =
            (SimpleGraph.hasse P).dist x upar₂.1 + 1 := by
          rw [hupar₂]; exact dist_eq_dist_peelingParent_add_one hP he hj₂0
        let c₁ : Finset (Fin t) :=
          Finset.univ.filter fun r : Fin t ↦ π (treeBlowupChild upar₂ (e j₂) hd r) ∈ ℱ₁
        by_cases hc₁_ne : c₁.Nonempty
        · simp only [c₁, hc₁_ne, ↓reduceDIte, Option.some.injEq] at hu₁'
          have hchild_mem : π (treeBlowupChild upar₂ (e j₂) hd (c₁.min' hc₁_ne)) ∈ ℱ₂ := by
            simpa [← hu₁'] using hu₁_mem
          have hj₂_unfold := hj₂_none
          rw [peelVertex_pos hP he π ℱ₂ hj₂0, hpar₂_eq] at hj₂_unfold
          let c₂ : Finset (Fin t) :=
            Finset.univ.filter fun r : Fin t ↦ π (treeBlowupChild upar₂ (e j₂) hd r) ∈ ℱ₂
          have hc₂_ne : c₂.Nonempty :=
            ⟨c₁.min' hc₁_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchild_mem⟩⟩
          simp [c₂, hc₂_ne] at hj₂_unfold
        · simp [c₁, hc₁_ne] at hu₁'
    have hstep1 : containerStep hP he π ℱ₁ ℋ 𝒢 =
        (ℋ ∪ ((Finset.univ.filter fun i : Fin m ↦ i < j₁).biUnion fun i ↦
          match peelVertex hP he π ℱ₁ i with | none => ∅ | some u => {π u.1}),
         𝒢 \ (((treeBlowupFiberBlock upar₁ (e j₁) (by
            rw [hupar₁]; exact dist_eq_dist_peelingParent_add_one hP he hj₁0)).image π) ∪
          ((Finset.univ.filter fun i : Fin m ↦ i < j₁).biUnion fun i ↦
            match peelVertex hP he π ℱ₁ i with | none => ∅ | some u => {π u.1}))) := by
      simp [containerStep, r₀, hroot₁, noneSet₁, hnone₁, j₁, hj₁0, hpar₁_eq]
    have hstep2 : containerStep hP he π ℱ₂ ℋ 𝒢 =
        (ℋ ∪ ((Finset.univ.filter fun i : Fin m ↦ i < j₂).biUnion fun i ↦
          match peelVertex hP he π ℱ₂ i with | none => ∅ | some u => {π u.1}),
         𝒢 \ (((treeBlowupFiberBlock upar₂ (e j₂) (by
            rw [hupar₂]; exact dist_eq_dist_peelingParent_add_one hP he hj₂0)).image π) ∪
          ((Finset.univ.filter fun i : Fin m ↦ i < j₂).biUnion fun i ↦
            match peelVertex hP he π ℱ₂ i with | none => ∅ | some u => {π u.1}))) := by
      simp [containerStep, r₀, hroot₂, noneSet₂, hnone₂, j₂, hj₂0, hpar₂_eq]
    have hQ_eq : ((Finset.univ.filter fun i : Fin m ↦ i < j₁).biUnion fun i ↦
        match peelVertex hP he π ℱ₁ i with | none => (∅ : Finset _) | some u => {π u.1}) =
      ((Finset.univ.filter fun i : Fin m ↦ i < j₂).biUnion fun i ↦
        match peelVertex hP he π ℱ₂ i with | none => ∅ | some u => {π u.1}) := by
      have hflt : (Finset.univ.filter fun i : Fin m ↦ i < j₁) =
          (Finset.univ.filter fun i : Fin m ↦ i < j₂) := by rw [hj_eq]
      rw [hflt]
      refine Finset.biUnion_congr rfl fun i hi ↦ ?_
      have hi₂ : i < j₂ := (Finset.mem_filter.mp hi).2
      rw [hagree _ i i.2.le (hj_eq ▸ hi₂) hi₂]
    have hV_eq : (treeBlowupFiberBlock upar₁ (e j₁) (by
        rw [hupar₁]; exact dist_eq_dist_peelingParent_add_one hP he hj₁0)) =
      (treeBlowupFiberBlock upar₂ (e j₂) (by
        rw [hupar₂]; exact dist_eq_dist_peelingParent_add_one hP he hj₂0)) := by
      have hpar_congr : ∀ {k₁ k₂ : Fin m} (hk₁ : 0 < k₁.1) (hk₂ : 0 < k₂.1),
          k₁ = k₂ → peelingParent he hk₁ = peelingParent he hk₂ := by
        rintro k _ _ _ rfl; rfl
      have hopt_val : ∀ {i₁ i₂ : Fin m} {u₁ : {u : TreeBlowup P x t // u.1 = e i₁}}
          {u₂ : {u : TreeBlowup P x t // u.1 = e i₂}},
          i₁ = i₂ → peelVertex hP he π ℱ₂ i₁ = some u₁ →
          peelVertex hP he π ℱ₂ i₂ = some u₂ → u₁.1 = u₂.1 := by
        rintro i _ u₁ u₂ rfl h₁ h₂
        exact congrArg Subtype.val (Option.some.inj (h₁.symm.trans h₂))
      have hblock_congr : ∀ {u₁ u₂ : TreeBlowup P x t} {y₁ y₂ : P}
          (hd₁ : (SimpleGraph.hasse P).dist x y₁ = (SimpleGraph.hasse P).dist x u₁.1 + 1)
          (hd₂ : (SimpleGraph.hasse P).dist x y₂ = (SimpleGraph.hasse P).dist x u₂.1 + 1),
          u₁ = u₂ → y₁ = y₂ →
          treeBlowupFiberBlock u₁ y₁ hd₁ = treeBlowupFiberBlock u₂ y₂ hd₂ := by
        rintro u _ y _ _ _ rfl rfl; rfl
      have hp_lt₁ : peelingParent he hj₁0 < j₁ := peelingParent_lt he hj₁0
      have h1 : peelVertex hP he π ℱ₂ (peelingParent he hj₁0) = some ⟨upar₁, hupar₁⟩ :=
        (hagree _ (peelingParent he hj₁0) (peelingParent he hj₁0).2.le
          hp_lt₁ (hj_eq ▸ hp_lt₁)).symm.trans hpar₁_eq
      have hp_val_eq : upar₁ = upar₂ :=
        hopt_val (hpar_congr hj₁0 hj₂0 hj_eq) h1 hpar₂_eq
      exact hblock_congr _ _ hp_val_eq (congrArg e hj_eq)
    rw [hstep1, hstep2, hQ_eq, hV_eq]
  · have hroot₂ : π r₀ ∉ ℱ₂ := fun h ↦ hroot₁ (hroot_iff.mpr h)
    simp [containerStep, r₀, hroot₁, hroot₂]

private lemma containerLoop_deterministic {P : Type*} [PartialOrder P] [Finite P] {x : P}
    {m : ℕ} {e : Fin m ≃ P} (hP : IsTreePoset P) (he : IsTreePeelingOrder P x e) {t : ℕ}
    (ht : 0 < t) {n : ℕ} {ℱ₁ ℱ₂ : Finset (Finset (Fin n))}
    (hℱ₁ : (ℱ₁ : Set (Finset (Fin n))).IsPosetFree P)
    (hℱ₂ : (ℱ₂ : Set (Finset (Fin n))).IsPosetFree P) :
    ∀ (fuel : ℕ) (ℋ 𝒢 : Finset (Finset (Fin n))),
      #𝒢 ≤ fuel → ℋ ⊆ ℱ₁ → ℱ₁ ⊆ ℋ ∪ 𝒢 → ℋ ⊆ ℱ₂ → ℱ₂ ⊆ ℋ ∪ 𝒢 →
      (containerLoop hP he t ℱ₁ fuel ℋ 𝒢).1 = (containerLoop hP he t ℱ₂ fuel ℋ 𝒢).1 →
      containerLoop hP he t ℱ₁ fuel ℋ 𝒢 = containerLoop hP he t ℱ₂ fuel ℋ 𝒢
  | 0, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, ℋ, 𝒢, hfuel, hℋ₁, hcov₁, hℋ₂, hcov₂, heq_fst => by
      classical
      by_cases hfree : (𝒢 : Set (Finset (Fin n))).IsPosetFree (TreeBlowup P x t)
      · dsimp only [containerLoop]
        simp only [hfree, ↓reduceDIte]
      · let π := chooseBlowupEmb P x t 𝒢 hfree
        let next₁ := containerStep hP he π ℱ₁ ℋ 𝒢
        let next₂ := containerStep hP he π ℱ₂ ℋ 𝒢
        have hout₁ : containerLoop hP he t ℱ₁ (fuel + 1) ℋ 𝒢 =
            containerLoop hP he t ℱ₁ fuel next₁.1 next₁.2 := by
          dsimp only [containerLoop, π, next₁]
          simp only [hfree, ↓reduceDIte]
        have hout₂ : containerLoop hP he t ℱ₂ (fuel + 1) ℋ 𝒢 =
            containerLoop hP he t ℱ₂ fuel next₂.1 next₂.2 := by
          dsimp only [containerLoop, π, next₂]
          simp only [hfree, ↓reduceDIte]
        rw [hout₁, hout₂] at heq_fst ⊢
        obtain ⟨hπ_inj, hπ_mono, hπ_mem⟩ := chooseBlowupEmb_spec hfree
        obtain ⟨_, hs₁_ℱ, _, _, hs₁_cov, hs₁_lt, _⟩ :=
          containerStep_props hP he ht hπ_inj hπ_mono hπ_mem hℱ₁ hℋ₁ hcov₁
        obtain ⟨_, hs₂_ℱ, _, _, hs₂_cov, hs₂_lt, _⟩ :=
          containerStep_props hP he ht hπ_inj hπ_mono hπ_mem hℱ₂ hℋ₂ hcov₂
        have hs₁_lt' : #next₁.2 < #𝒢 := hs₁_lt
        have hs₂_lt' : #next₂.2 < #𝒢 := hs₂_lt
        obtain ⟨hl₁_sub, hl₁_ℱ, _, _, _, _, _⟩ :=
          containerLoop_props hP he ht hℱ₁ fuel next₁.1 next₁.2 (by omega) hs₁_ℱ hs₁_cov
        obtain ⟨hl₂_sub, hl₂_ℱ, _, _, _, _, _⟩ :=
          containerLoop_props hP he ht hℱ₂ fuel next₂.1 next₂.2 (by omega) hs₂_ℱ hs₂_cov
        have hnext_eq : next₁ = next₂ :=
          containerStep_eq_of_cert_sub hP he hπ_inj hπ_mono hℱ₁ hℱ₂
            hl₁_sub (heq_fst ▸ hl₂_sub) hl₁_ℱ (heq_fst.symm ▸ hl₂_ℱ)
        rw [← hnext_eq] at heq_fst ⊢
        exact containerLoop_deterministic hP he ht hℱ₁ hℱ₂ fuel next₁.1 next₁.2
          (by omega) hs₁_ℱ hs₁_cov (hnext_eq ▸ hs₂_ℱ) (hnext_eq ▸ hs₂_cov) heq_fst

/-! ### Lemma 2.13 and Remark 2.14 -/

/-- For every finite tree poset $P$, center $x \in P$, positive integer $t$, and set system
$\mathcal{S} \subseteq 2^{[n]}$, there exists a collection $\mathcal{C}$ of
certificate-container pairs $(\mathcal{H}, \mathcal{G})$ in $\mathcal{S}$ such that:
1. Every $P$-free subfamily $\mathcal{F} \subseteq \mathcal{S}$ satisfies $\mathcal{H} \subseteq
   \mathcal{F} \subseteq \mathcal{H} \cup \mathcal{G}$ for some $(\mathcal{H}, \mathcal{G}) \in
   \mathcal{C}$.
2. Every $(\mathcal{H}, \mathcal{G}) \in \mathcal{C}$ has $\mathcal{G}$ being $P(x, t)$-free and
   $t |\mathcal{H}| \le |P||\mathcal{S}|$ (hence $|\mathcal{H}| \le |P||\mathcal{S}|/t$).
3. Every $\mathcal{H} \subseteq \mathcal{S}$ appears with at most one $\mathcal{G}$ in
   $\mathcal{C}$. -/
theorem exists_tree_containers {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (x : P) {t : ℕ} (ht : 0 < t) {n : ℕ}
    (𝒮 : Finset (Finset (Fin n))) :
    ∃ 𝒞 : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))),
      (∀ p ∈ 𝒞, p.1 ⊆ 𝒮 ∧ p.2 ⊆ 𝒮) ∧
      (∀ ℱ : Finset (Finset (Fin n)), ℱ ⊆ 𝒮 → (ℱ : Set (Finset (Fin n))).IsPosetFree P →
        ∃ p ∈ 𝒞, p.1 ⊆ ℱ ∧ ℱ ⊆ p.1 ∪ p.2) ∧
      (∀ p ∈ 𝒞, (p.2 : Set (Finset (Fin n))).IsPosetFree (TreeBlowup P x t) ∧
        t * #p.1 ≤ Nat.card P * #𝒮 ∧
        (#p.1 : ℝ) ≤ (Nat.card P : ℝ) * (#𝒮 : ℝ) / (t : ℝ)) ∧
      (∀ ℋ ⊆ 𝒮, ∀ 𝒢₁ 𝒢₂ : Finset (Finset (Fin n)),
        (ℋ, 𝒢₁) ∈ 𝒞 → (ℋ, 𝒢₂) ∈ 𝒞 → 𝒢₁ = 𝒢₂) := by
  classical
  obtain ⟨e, he⟩ := exists_tree_peeling_order hP x
  let pFreeSubs : Finset (Finset (Finset (Fin n))) :=
    𝒮.powerset.filter fun ℱ ↦ (ℱ : Set (Finset (Fin n))).IsPosetFree P
  let runAlg : Finset (Finset (Fin n)) →
      Finset (Finset (Fin n)) × Finset (Finset (Fin n)) :=
    fun ℱ ↦ containerLoop hP he t ℱ #𝒮 ∅ 𝒮
  let 𝒞 := pFreeSubs.image runAlg
  have hrun_props : ∀ {ℱ : Finset (Finset (Fin n))},
      ℱ ⊆ 𝒮 → (ℱ : Set (Finset (Fin n))).IsPosetFree P →
      (runAlg ℱ).1 ⊆ ℱ ∧ (runAlg ℱ).1 ⊆ 𝒮 ∧ (runAlg ℱ).2 ⊆ 𝒮 ∧
        ℱ ⊆ (runAlg ℱ).1 ∪ (runAlg ℱ).2 ∧
        ((runAlg ℱ).2 : Set (Finset (Fin n))).IsPosetFree (TreeBlowup P x t) ∧
        t * #(runAlg ℱ).1 ≤ Nat.card P * #𝒮 := by
    intro ℱ hℱ𝒮 hℱfree
    obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := containerLoop_props hP he ht hℱfree #𝒮 ∅ 𝒮
      le_rfl (Finset.empty_subset ℱ) (by simpa using hℱ𝒮)
    refine ⟨h1, by simpa using h2, h3, h4, h5, ?_⟩
    simp only [Finset.card_empty, mul_zero, zero_add] at h6
    dsimp only [runAlg]
    omega
  refine ⟨𝒞, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨ℱ, hℱmem, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hℱ𝒮, hℱfree⟩ := Finset.mem_filter.mp hℱmem
    rw [Finset.mem_powerset] at hℱ𝒮
    obtain ⟨_, h1, h2, _, _, _⟩ := hrun_props hℱ𝒮 hℱfree
    exact ⟨h1, h2⟩
  · intro ℱ hℱ𝒮 hℱfree
    refine ⟨runAlg ℱ, Finset.mem_image_of_mem runAlg
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hℱ𝒮, hℱfree⟩), ?_⟩
    obtain ⟨h1, _, _, h4, _, _⟩ := hrun_props hℱ𝒮 hℱfree
    exact ⟨h1, h4⟩
  · intro p hp
    obtain ⟨ℱ, hℱmem, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hℱ𝒮, hℱfree⟩ := Finset.mem_filter.mp hℱmem
    rw [Finset.mem_powerset] at hℱ𝒮
    obtain ⟨_, _, _, _, h5, h6⟩ := hrun_props hℱ𝒮 hℱfree
    refine ⟨h5, h6, ?_⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    rw [le_div_iff₀ ht_pos]
    have hcast : ((t : ℝ) * (#(runAlg ℱ).1 : ℝ)) ≤ (Nat.card P : ℝ) * (#𝒮 : ℝ) := by
      exact_mod_cast h6
    linarith
  · intro ℋ _ 𝒢₁ 𝒢₂ h1 h2
    obtain ⟨ℱ₁, hℱ₁mem, heq₁⟩ := Finset.mem_image.mp h1
    obtain ⟨ℱ₂, hℱ₂mem, heq₂⟩ := Finset.mem_image.mp h2
    obtain ⟨hℱ₁𝒮, hℱ₁free⟩ := Finset.mem_filter.mp hℱ₁mem
    obtain ⟨hℱ₂𝒮, hℱ₂free⟩ := Finset.mem_filter.mp hℱ₂mem
    rw [Finset.mem_powerset] at hℱ₁𝒮 hℱ₂𝒮
    have hfst : (runAlg ℱ₁).1 = (runAlg ℱ₂).1 := by
      rw [heq₁, heq₂]
    have hdet := containerLoop_deterministic hP he ht hℱ₁free hℱ₂free #𝒮 ∅ 𝒮 le_rfl
      (Finset.empty_subset _) (by simpa using hℱ₁𝒮)
      (Finset.empty_subset _) (by simpa using hℱ₂𝒮) hfst
    have hpair : (ℋ, 𝒢₁) = (ℋ, 𝒢₂) := heq₁.symm.trans (hdet.trans heq₂)
    exact (Prod.mk.inj hpair).2

/-- For any collection $\mathcal{C}$ of pairs $(\mathcal{H}, \mathcal{G})$ with
$\mathcal{H} \subseteq \mathcal{S}$, $|\mathcal{H}| \le r$, and at most one $\mathcal{G}$ per
certificate $\mathcal{H}$, $|\mathcal{C}| \le \sum_{i = 0}^{r} \binom{|\mathcal{S}|}{i}$. -/
theorem card_tree_containers_le {n r : ℕ} {𝒮 : Finset (Finset (Fin n))}
    (𝒞 : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))))
    (hsub : ∀ p ∈ 𝒞, p.1 ⊆ 𝒮) (hcard : ∀ p ∈ 𝒞, #p.1 ≤ r)
    (huniq : ∀ ℋ 𝒢₁ 𝒢₂ : Finset (Finset (Fin n)),
      (ℋ, 𝒢₁) ∈ 𝒞 → (ℋ, 𝒢₂) ∈ 𝒞 → 𝒢₁ = 𝒢₂) :
    #𝒞 ≤ ∑ i ∈ Finset.range (r + 1), (#𝒮).choose i := by
  classical
  have hinj : Set.InjOn Prod.fst
      (𝒞 : Set (Finset (Finset (Fin n)) × Finset (Finset (Fin n)))) := by
    rintro ⟨ℋ₁, 𝒢₁⟩ h₁ ⟨ℋ₂, 𝒢₂⟩ h₂ (rfl : ℋ₁ = ℋ₂)
    exact Prod.ext rfl (huniq ℋ₁ 𝒢₁ 𝒢₂ h₁ h₂)
  let ball : Finset (Finset (Finset (Fin n))) :=
    (Finset.range (r + 1)).biUnion fun i ↦ 𝒮.powersetCard i
  have himg_sub : 𝒞.image Prod.fst ⊆ ball := by
    intro ℋ hℋ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hℋ
    refine Finset.mem_biUnion.mpr ⟨#p.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard p hp)), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨hsub p hp, rfl⟩
  have hball_card : #ball = ∑ i ∈ Finset.range (r + 1), (#𝒮).choose i := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.card_powersetCard i 𝒮
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun A hAi hAj ↦ hij ?_
      rw [← (Finset.mem_powersetCard.mp hAi).2, (Finset.mem_powersetCard.mp hAj).2]
  calc
    #𝒞 = #(𝒞.image Prod.fst) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #ball := Finset.card_le_card himg_sub
    _ = ∑ i ∈ Finset.range (r + 1), (#𝒮).choose i := hball_card

/-- Specialization of `card_tree_containers_le` to $r = \lfloor |P||\mathcal{S}| / t \rfloor$
for container collections satisfying $t |\mathcal{H}| \le |P||\mathcal{S}|$ with $t > 0$. -/
theorem card_tree_containers_le_div {P : Type*} {t : ℕ} (ht : 0 < t) {n : ℕ}
    {𝒮 : Finset (Finset (Fin n))}
    (𝒞 : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))))
    (hsub : ∀ p ∈ 𝒞, p.1 ⊆ 𝒮)
    (hcard : ∀ p ∈ 𝒞, t * #p.1 ≤ Nat.card P * #𝒮)
    (huniq : ∀ ℋ ⊆ 𝒮, ∀ 𝒢₁ 𝒢₂ : Finset (Finset (Fin n)),
      (ℋ, 𝒢₁) ∈ 𝒞 → (ℋ, 𝒢₂) ∈ 𝒞 → 𝒢₁ = 𝒢₂) :
    #𝒞 ≤ ∑ i ∈ Finset.range (Nat.card P * #𝒮 / t + 1), (#𝒮).choose i := by
  refine card_tree_containers_le 𝒞 hsub (fun p hp ↦ ?_) (fun ℋ 𝒢₁ 𝒢₂ h₁ h₂ ↦ ?_)
  · rw [Nat.le_div_iff_mul_le ht, mul_comm]
    exact hcard p hp
  · exact huniq ℋ (hsub (ℋ, 𝒢₁) h₁) 𝒢₁ 𝒢₂ h₁ h₂

end Papers.arxiv_2405_09635
