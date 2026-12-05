module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyễn Duy Tân,
   "On the gcd-graphs over polynomial rings", arXiv:2409.01929,
   https://arxiv.org/abs/2409.01929, DOI: https://doi.org/10.4153/s0008414x25101673. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Graph Perfection Infrastructure and Unitary Cayley Graphs over `ZMod n`

This module develops graph perfection helpers under standard Lean axioms (without the Strong
Perfect Graph Theorem) and proves Corollary 7.1 of Mináč, Nguyen, and Tân (*On the gcd-graphs
over polynomial rings*, arXiv:2409.01929):

* Blow-up preservation of perfection (`isPerfect_of_map_adj_iff`), perfection of `2`-colorable
  graphs (`isPerfect_of_colorable_two`), non-perfection of odd cycles of length at least `5`
  (`not_isPerfect_cycleGraph_of_odd_five_le`), Kőnig's minimax theorem for perfection of `⊤ × ⊤`
  (`isPerfect_top_tensorProd_top`), Kőnig's line-coloring theorem (via Kempe chains) for
  perfection of `(⊤ × ⊤)ᶜ` (`isPerfect_compl_top_tensorProd_top`), and non-perfection of tensor
  products of three graphs each containing `K₃` (`not_isPerfect_tensorProd_three_of_top_fin3`).
* Corollary 7.1 (`unitaryCayleyGraph_zmod_isPerfect_iff`): characterization of perfection for
  unitary Cayley graphs on `ZMod n`.
-/

public section

namespace Papers.arxiv_2409_01929

/-! ### Graph Perfection Infrastructure (Standard Lean Axioms) -/

section GraphPerfectionHelpers

/-- Pulling back a graph along a map that preserves and reflects adjacency preserves perfection. -/
theorem isPerfect_of_map_adj_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (π : V → W) (hπ : ∀ u v, G.Adj u v ↔ H.Adj (π u) (π v)) (hH : H.IsPerfect) :
    G.IsPerfect := by
  classical
  intro S hS; have : Finite S := hS.to_subtype
  let T : Set W := π '' S; have hT : T.Finite := hS.image π; have : Finite T := hT.to_subtype
  have hHeq : (H.induce T).chromaticNumber = (H.induce T).cliqueNum := hH hT
  have hle_chr : (G.induce S).chromaticNumber ≤ (H.induce T).cliqueNum := by
    let φ : G.induce S →g H.induce T := ⟨fun x ↦ ⟨π x.1, x.1, x.2, rfl⟩, fun h ↦ (hπ _ _).mp h⟩
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hHeq.le
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨c.comp φ⟩
  have hle_clq : (H.induce T).cliqueNum ≤ (G.induce S).cliqueNum := by
    obtain ⟨t, ht⟩ := (H.induce T).exists_isNClique_cliqueNum
    let σ : T → S := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
    have hπσ : ∀ y : T, π (σ y).1 = y.1 := fun y ↦ y.2.choose_spec.2
    have hσ_inj : Function.Injective σ :=
      fun y₁ y₂ h ↦ Subtype.ext (by rw [← hπσ y₁, ← hπσ y₂, h])
    have hcl : (G.induce S).IsClique ((t.image σ : Finset S) : Set S) := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hadj : (H.induce T).Adj a b := ht.isClique ha hb fun h ↦ hxy (congrArg σ h)
      change G.Adj (σ a).1 (σ b).1; rw [hπ, hπσ a, hπσ b]; exact hadj
    simpa [Finset.card_image_of_injective _ hσ_inj, ht.card_eq] using hcl.card_le_cliqueNum
  exact le_antisymm (hle_chr.trans (Nat.cast_le.mpr hle_clq))
    (G.induce S).cliqueNum_le_chromaticNumber

/-- Every `2`-colorable simple graph is perfect (under standard Lean axioms). -/
theorem isPerfect_of_colorable_two {V : Type*} {G : SimpleGraph V} (hG : G.Colorable 2) :
    G.IsPerfect := by
  intro S hS; have : Finite S := hS.to_subtype; obtain ⟨c⟩ := hG
  let H := G.induce S; change H.chromaticNumber = H.cliqueNum
  have hle2 : H.chromaticNumber ≤ (2 : ℕ) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨c.comp (SimpleGraph.Embedding.induce S).toHom⟩
  by_cases hempty : IsEmpty S
  · rw [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty, H.cliqueNum_of_isEmpty, Nat.cast_zero]
  · have : Nonempty S := not_isEmpty_iff.mp hempty
    by_cases hbot : H = ⊥
    · rw [hbot, SimpleGraph.chromaticNumber_bot, SimpleGraph.cliqueNum_bot, Nat.cast_one]
    · obtain ⟨u, v, hadj⟩ : ∃ u v : S, H.Adj u v := by
        by_contra! hall
        exact hbot (SimpleGraph.ext (funext₂ fun x y ↦
          propext ⟨fun h ↦ (hall x y h).elim, False.elim⟩))
      have h2le : 2 ≤ H.cliqueNum := by
        classical
        have hcl : H.IsClique (({u, v} : Finset S) : Set S) := by
          rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_insert]
          exact ⟨SimpleGraph.isClique_singleton _,
            fun w hw _ ↦ (Set.mem_singleton_iff.mp hw) ▸ hadj⟩
        simpa [Finset.card_pair hadj.ne] using hcl.card_le_cliqueNum
      exact le_antisymm (hle2.trans (Nat.cast_le.mpr h2le)) H.cliqueNum_le_chromaticNumber

/-- An odd cycle `cycleGraph n` (`Odd n`, `5 ≤ n`) is not perfect (under standard Lean axioms). -/
theorem not_isPerfect_cycleGraph_of_odd_five_le {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    ¬ (SimpleGraph.cycleGraph n).IsPerfect := by
  intro h; have huniv := h (Set.toFinite Set.univ)
  have hclq_le : (SimpleGraph.cycleGraph n).cliqueNum ≤ 2 := by
    obtain ⟨s, hs⟩ := (SimpleGraph.cycleGraph n).exists_isNClique_cliqueNum
    rw [← hs.card_eq]; by_contra! hgt
    obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have : NeZero n := ⟨by omega⟩
    have h1n : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hval {x y : Fin n} (hadj : (SimpleGraph.cycleGraph n).Adj x y) :
        y.val = (x.val + 1) % n ∨ x.val = (y.val + 1) % n :=
      (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj).imp
        (fun h' ↦ by rw [h', Fin.val_add, h1n]) (fun h' ↦ by rw [h', Fin.val_add, h1n])
    have step_mod {x y : Fin n} (hm : y.val = (x.val + 1) % n) :
        y.val = x.val + 1 ∨ (x.val = n - 1 ∧ y.val = 0) := by
      by_cases hlast : x.val + 1 = n
      · exact .inr ⟨by omega, by rwa [hlast, Nat.mod_self] at hm⟩
      · exact .inl (by rwa [Nat.mod_eq_of_lt (by omega)] at hm)
    have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne hbc
    have := a.isLt; have := b.isLt; have := c.isLt
    have hab' := (hval (hs.isClique (hts (by simp)) (hts (by simp)) hab)).imp step_mod step_mod
    have hac' := (hval (hs.isClique (hts (by simp)) (hts (by simp)) hac)).imp step_mod step_mod
    have hbc' := (hval (hs.isClique (hts (by simp)) (hts (by simp)) hbc)).imp step_mod step_mod
    rcases hab' with _ | _ <;> rcases hac' with _ | _ <;> rcases hbc' with _ | _ <;> omega
  rw [SimpleGraph.chromaticNumber_congr (SimpleGraph.induceUnivIso _),
    SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso _),
    SimpleGraph.chromaticNumber_cycleGraph_of_odd n (by omega) hodd] at huniv
  have h3 : 3 = (SimpleGraph.cycleGraph n).cliqueNum := by simpa using congrArg ENat.toNat huniv
  omega

/-- Hall matching from `U` into `B \ W` for a minimum vertex cover `(U, W)` of `S ⊆ A × B`. -/
private lemma hall_matching_of_min_cover {A B : Type*}
    (S : Finset (A × B)) (U : Finset A) (W : Finset B)
    (hcov : ∀ p ∈ S, p.1 ∈ U ∨ p.2 ∈ W)
    (hmin : ∀ (U' : Finset A) (W' : Finset B),
      (∀ p ∈ S, p.1 ∈ U' ∨ p.2 ∈ W') → U.card + W.card ≤ U'.card + W'.card) :
    ∃ f : U → B, Function.Injective f ∧ ∀ u : U, (u.1, f u) ∈ S ∧ f u ∉ W := by
  classical
  let t : U → Finset B := fun u ↦ (S.filter fun p ↦ p.1 = u.1 ∧ p.2 ∉ W).image Prod.snd
  have hHall : ∀ X : Finset U, X.card ≤ (X.biUnion t).card := fun X ↦ by
    let X' : Finset A := X.image Subtype.val; let Y : Finset B := X.biUnion t
    have hX'sub : X' ⊆ U := fun a ha ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha; exact u.2
    have hX'card : X'.card = X.card := Finset.card_image_of_injective X Subtype.val_injective
    have hdisj : Disjoint W Y := Finset.disjoint_right.mpr fun b hb ↦ by
      obtain ⟨u, _, hbu⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hbu; exact (Finset.mem_filter.mp hp).2.2
    have hcov' : ∀ p ∈ S, p.1 ∈ U \ X' ∨ p.2 ∈ W ∪ Y := fun p hp ↦ by
      by_cases hb : p.2 ∈ W
      · exact Or.inr (Finset.mem_union_left Y hb)
      · have ha : p.1 ∈ U := (hcov p hp).resolve_right hb
        by_cases haX : p.1 ∈ X'
        · obtain ⟨u, huX, hua⟩ := Finset.mem_image.mp haX
          exact Or.inr (Finset.mem_union_right W (Finset.mem_biUnion.mpr
            ⟨u, huX, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hua.symm, hb⟩, rfl⟩⟩))
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha, haX⟩)
    have := hmin (U \ X') (W ∪ Y) hcov'
    have := Finset.card_sdiff_add_card_eq_card hX'sub
    have := Finset.card_union_of_disjoint hdisj
    change X.card ≤ Y.card; omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  refine ⟨f, hf_inj, fun u ↦ ?_⟩
  obtain ⟨p, hp, hpf⟩ := Finset.mem_image.mp (hf_mem u)
  obtain ⟨hpS, hp1, hp2⟩ := Finset.mem_filter.mp hp
  exact ⟨(Prod.ext hp1 hpf : p = (u.1, f u)) ▸ hpS, hpf ▸ hp2⟩

/-- Kőnig's minimax theorem for a finite bipartite relation `S ⊆ A × B`. -/
private theorem exists_bipartite_cover_matching {A B : Type*} (S : Finset (A × B)) :
    ∃ (U : Finset A) (W : Finset B) (M : Finset (A × B)),
      (∀ p ∈ S, p.1 ∈ U ∨ p.2 ∈ W) ∧ M ⊆ S ∧ M.card = U.card + W.card ∧
      ∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁ ≠ p₂ → p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
  classical
  have hex : ∃ k : ℕ, ∃ U : Finset A, ∃ W : Finset B,
      (∀ p ∈ S, p.1 ∈ U ∨ p.2 ∈ W) ∧ U.card + W.card = k :=
    ⟨(S.image Prod.fst).card, S.image Prod.fst, ∅,
      fun p hp ↦ Or.inl (Finset.mem_image_of_mem Prod.fst hp), by simp⟩
  obtain ⟨U, W, hcov, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ (U' : Finset A) (W' : Finset B),
      (∀ p ∈ S, p.1 ∈ U' ∨ p.2 ∈ W') → U.card + W.card ≤ U'.card + W'.card :=
    fun U' W' h' ↦ by rw [hcard]; exact Nat.find_min' hex ⟨U', W', h', rfl⟩
  obtain ⟨f, hf_inj, hf_spec⟩ := hall_matching_of_min_cover S U W hcov hmin
  have hcov_sw : ∀ p ∈ S.image Prod.swap, p.1 ∈ W ∨ p.2 ∈ U := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp; exact (hcov q hq).symm
  have hmin_sw : ∀ (W' : Finset B) (U' : Finset A), (∀ p ∈ S.image Prod.swap, p.1 ∈ W' ∨ p.2 ∈ U') →
      W.card + U.card ≤ W'.card + U'.card := fun W' U' h' ↦ by
    have := hmin U' W' fun p hp ↦ (h' p.swap (Finset.mem_image_of_mem _ hp)).symm; omega
  obtain ⟨g, hg_inj, hg_spec'⟩ :=
    hall_matching_of_min_cover (S.image Prod.swap) W U hcov_sw hmin_sw
  have hg_spec : ∀ w : W, (g w, w.1) ∈ S ∧ g w ∉ U := fun w ↦ by
    obtain ⟨hmem, hnot⟩ := hg_spec' w; obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hmem
    exact ⟨(Prod.ext (congrArg Prod.snd hqeq) (congrArg Prod.fst hqeq) : q = (g w, w.1)) ▸ hq,
      hnot⟩
  let M₁ : Finset (A × B) := Finset.univ.image fun u : U ↦ (u.1, f u)
  let M₂ : Finset (A × B) := Finset.univ.image fun w : W ↦ (g w, w.1)
  have hMdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp1; obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hp2
    exact (hg_spec w).2 (by have h := congrArg Prod.fst hw; dsimp only at h; exact h ▸ u.2)
  refine ⟨U, W, M₁ ∪ M₂, hcov, fun p hp ↦ ?_, ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
  · rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp h; exact (hf_spec u).1
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp h; exact (hg_spec w).1
  · rw [Finset.card_union_of_disjoint hMdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)),
      Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Prod.snd h)),
      Finset.card_univ, Finset.card_univ, Fintype.card_coe, Fintype.card_coe]
  · rcases Finset.mem_union.mp hp₁ with h1 | h1 <;> rcases Finset.mem_union.mp hp₂ with h2 | h2
    · obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp h2
      have hu : u₁ ≠ u₂ := fun h ↦ hne (by rw [h])
      exact ⟨Subtype.coe_ne_coe.mpr hu, hf_inj.ne hu⟩
    · obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨fun h ↦ (hg_spec w₂).2 (by dsimp only at h; exact h ▸ u₁.2),
        fun h ↦ (hf_spec u₁).2 (by dsimp only at h; exact h ▸ w₂.2)⟩
    · obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨fun h ↦ (hg_spec w₁).2 (by dsimp only at h; exact h ▸ u₂.2),
        fun h ↦ (hf_spec u₂).2 (by dsimp only at h; exact h ▸ w₁.2)⟩
    · obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp h2
      have hw : w₁ ≠ w₂ := fun h ↦ hne (by rw [h])
      exact ⟨hg_inj.ne hw, Subtype.coe_ne_coe.mpr hw⟩

/-- The tensor product `(⊤ : SimpleGraph A).tensorProd (⊤ : SimpleGraph B)` is perfect under
standard Lean axioms (via Kőnig's minimax theorem). -/
theorem isPerfect_top_tensorProd_top (A B : Type*) :
    ((⊤ : SimpleGraph A).tensorProd (⊤ : SimpleGraph B)).IsPerfect := by
  classical
  intro S hS; have : Finite S := hS.to_subtype
  let G := (⊤ : SimpleGraph A).tensorProd (⊤ : SimpleGraph B); let H := G.induce S
  obtain ⟨U, W, M, hcov, hMS, hMcard, hMmatch⟩ := exists_bipartite_cover_matching hS.toFinset
  have hcol_sum : H.Coloring (U ⊕ W) := SimpleGraph.Coloring.mk
    (fun x ↦ if hx : x.1.1 ∈ U then Sum.inl ⟨x.1.1, hx⟩
      else Sum.inr ⟨x.1.2, (hcov x.1 (hS.mem_toFinset.mpr x.2)).resolve_left hx⟩)
    (fun {x y} hadj heq ↦ by
      split_ifs at heq with hx hy hy
      · exact hadj.1 (congrArg Subtype.val (Sum.inl.inj heq))
      · exact hadj.2 (congrArg Subtype.val (Sum.inr.inj heq)))
  let e : (U ⊕ W) ≃ Fin (U.card + W.card) :=
    (Fintype.equivFin (U ⊕ W)).trans (Fin.castOrderIso (by simp)).toEquiv
  have hchr_le : H.chromaticNumber ≤ (U.card + W.card : ℕ) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr
      ⟨SimpleGraph.Coloring.mk (e ∘ hcol_sum) (fun hadj ↦ e.injective.ne (hcol_sum.valid hadj))⟩
  let ι : {p : A × B // p ∈ M} → S := fun p ↦ ⟨p.1, hS.mem_toFinset.mp (hMS p.2)⟩
  have hι_inj : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → A × B) h)
  have hcl : H.IsClique ((M.attach.image ι : Finset S) : Set S) := by
    intro x hx y hy hxy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hMmatch a.1 a.2 b.1 b.2 fun h ↦ hxy (Subtype.ext h)
  have hle_clq : U.card + W.card ≤ H.cliqueNum := by
    simpa [Finset.card_image_of_injective _ hι_inj, Finset.card_attach, hMcard] using
      hcl.card_le_cliqueNum
  exact le_antisymm (hchr_le.trans (Nat.cast_le.mpr hle_clq)) H.cliqueNum_le_chromaticNumber

/-- Kőnig's line-coloring theorem for a finite bipartite relation `S ⊆ A × B` with `0 < k` colors,
proved via Kempe chain switching under standard Lean axioms. -/
private theorem exists_bipartite_edge_coloring {A B : Type*} [DecidableEq A] [DecidableEq B]
    {k : ℕ} (hk : 0 < k) (S : Finset (A × B))
    (hdegA : ∀ a : A, (S.filter fun p ↦ p.1 = a).card ≤ k)
    (hdegB : ∀ b : B, (S.filter fun p ↦ p.2 = b).card ≤ k) :
    ∃ c : A × B → Fin k,
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 = q.1 → c p ≠ c q) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 = q.2 → c p ≠ c q) := by
  classical
  induction hn : S.card generalizing S with
  | zero =>
    have hS := Finset.card_eq_zero.mp hn; subst hS; exact ⟨fun _ ↦ ⟨0, hk⟩, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨⟨a₀, b₀⟩, he₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' := S.erase (a₀, b₀); have hS'_sub : S' ⊆ S := Finset.erase_subset _ _
    obtain ⟨c, hcA, hcB⟩ := ih S'
      (fun a ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)).trans (hdegA a))
      (fun b ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)).trans (hdegB b))
      (by rw [Finset.card_erase_of_mem he₀, hn]; omega)
    have hex_free : ∀ (P : A × B → Prop) [DecidablePred P], P (a₀, b₀) →
        (S.filter P).card ≤ k → ∃ γ : Fin k, ∀ p ∈ S', P p → c p ≠ γ := fun P _ hP hle ↦ by
      have hss : S'.filter P ⊂ S.filter P := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset_filter _ hS'_sub, fun heq ↦ Finset.notMem_erase _ _
          (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨he₀, hP⟩)).1⟩
      have hlt : ((S'.filter P).image c).card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Finset.card_image_le.trans_lt ((Finset.card_lt_card hss).trans_le hle)
      obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨γ, fun p hp hPp hcp ↦
        hγ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hPp⟩, hcp⟩)⟩
    obtain ⟨α, hα⟩ := hex_free (fun p ↦ p.1 = a₀) rfl (hdegA a₀)
    obtain ⟨β, hβ⟩ := hex_free (fun p ↦ p.2 = b₀) rfl (hdegB b₀)
    let K : SimpleGraph (A ⊕ B) :=
      { Adj := fun x y ↦ match x, y with
          | Sum.inl a, Sum.inr b | Sum.inr b, Sum.inl a =>
            (a, b) ∈ S' ∧ (c (a, b) = α ∨ c (a, b) = β)
          | _, _ => False
        symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
        loopless := ⟨by rintro (a | b) h <;> exact h⟩ }
    have hpath_col : ∀ {x y : A ⊕ B} (w : K.Walk x y), y = Sum.inr b₀ → w.IsPath →
        (∀ a : A, x = Sum.inl a → ∃ b : B, Sum.inr b ∈ w.support ∧ (a, b) ∈ S' ∧ c (a, b) = α) ∧
        (∀ b : B, x = Sum.inr b → b ≠ b₀ →
          ∃ a : A, Sum.inl a ∈ w.support ∧ (a, b) ∈ S' ∧ c (a, b) = β) := fun w hy hw ↦ by
      induction w with
      | nil => exact ⟨fun _ h ↦ absurd (h.symm.trans hy) (by simp),
          fun _ h hb ↦ absurd (Sum.inr.inj (h.symm.trans hy)) hb⟩
      | @cons u v _ hadj p ih =>
        have hu_nm : u ∉ p.support := (List.nodup_cons.mp hw.support_nodup).1
        have hih := ih hy hw.of_cons; refine ⟨?_, ?_⟩
        · rintro a rfl; rcases v with a' | b
          · exact False.elim hadj
          · obtain ⟨hab, hca | hcb⟩ := hadj
            · exact ⟨b, List.mem_cons_of_mem _ p.start_mem_support, hab, hca⟩
            · by_cases hb0 : b = b₀
              · exact absurd hcb (hβ (a, b) hab hb0)
              · obtain ⟨a', ha'm, ha'S, ha'β⟩ := hih.2 b rfl hb0
                exact absurd (hcb.trans ha'β.symm) (hcB (a, b) hab (a', b) ha'S
                  (by simp [show a ≠ a' from fun h ↦ hu_nm (h.symm ▸ ha'm)]) rfl)
        · rintro b rfl _; rcases v with a | b'
          · obtain ⟨hab, hca | hcb⟩ := hadj
            · obtain ⟨b', hb'm, hb'S, hb'α⟩ := hih.1 a rfl
              exact absurd (hca.trans hb'α.symm) (hcA (a, b) hab (a, b') hb'S
                (by simp [show b ≠ b' from fun h ↦ hu_nm (h.symm ▸ hb'm)]) rfl)
            · exact ⟨a, List.mem_cons_of_mem _ p.start_mem_support, hab, hcb⟩
          · exact False.elim hadj
    have hnot_reach : ¬ K.Reachable (Sum.inl a₀) (Sum.inr b₀) := fun hreach ↦ by
      obtain ⟨w, hw⟩ := hreach.exists_isPath
      obtain ⟨b, -, hab, hca⟩ := (hpath_col w rfl hw).1 a₀ rfl; exact hα (a₀, b) hab rfl hca
    let sw := Equiv.swap α β
    let c' : A × B → Fin k := fun p ↦
      if p = (a₀, b₀) then α
      else if K.Reachable (Sum.inl p.1) (Sum.inr b₀) then sw (c p) else c p
    have hc'_other : ∀ p ∈ S', c' p = if K.Reachable (Sum.inl p.1) (Sum.inr b₀) then
        sw (c p) else c p := fun p hp ↦ by
      have hne0 : p ≠ (a₀, b₀) := fun h ↦ by subst h; exact Finset.notMem_erase (a₀, b₀) S hp
      simp [c', hne0]
    have hswap_eq_iff : ∀ {a b}, (a, b) ∈ S' →
        c' (a, b) = if K.Reachable (Sum.inr b) (Sum.inr b₀) then sw (c (a, b)) else c (a, b) := by
      intro a b hab; rw [hc'_other (a, b) hab]
      by_cases hcol : c (a, b) = α ∨ c (a, b) = β
      · have hadj : K.Adj (Sum.inl a) (Sum.inr b) := ⟨hab, hcol⟩
        rw [show K.Reachable (Sum.inl a) (Sum.inr b₀) ↔ K.Reachable (Sum.inr b) (Sum.inr b₀) from
          ⟨fun h ↦ hadj.symm.reachable.trans h, fun h ↦ hadj.reachable.trans h⟩]
      · push Not at hcol; simp [sw, Equiv.swap_apply_of_ne_of_ne hcol.1 hcol.2]
    have hA_one : ∀ {p}, p ∈ S' → p.1 = a₀ → c' p ≠ α := fun hp h1 ↦ by
      simp only [hc'_other _ hp, h1, hnot_reach, ↓reduceIte]; exact hα _ hp h1
    have hB_one : ∀ {p}, p ∈ S' → p.2 = b₀ → c' p ≠ α := fun {p} hp h2 ↦ by
      rcases p with ⟨pa, pb⟩; dsimp only at h2; subst h2
      rw [hswap_eq_iff hp]; simp only [SimpleGraph.Reachable.refl, ↓reduceIte]
      intro h; exact hβ (pa, pb) hp rfl (sw.injective (h.trans (Equiv.swap_apply_right α β).symm))
    refine ⟨c', fun p hp q hq hpq h1 ↦ ?_, fun p hp q hq hpq h2 ↦ ?_⟩
    · by_cases hp0 : p = (a₀, b₀)
      · subst hp0; simpa [c'] using (hA_one (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩) h1.symm).symm
      · by_cases hq0 : q = (a₀, b₀)
        · subst hq0; simpa [c'] using hA_one (Finset.mem_erase.mpr ⟨hpq, hp⟩) h1
        · have hpS' := Finset.mem_erase.mpr ⟨hp0, hp⟩; have hqS' := Finset.mem_erase.mpr ⟨hq0, hq⟩
          rw [hc'_other p hpS', hc'_other q hqS', h1]; split_ifs
          · exact sw.injective.ne (hcA p hpS' q hqS' hpq h1)
          · exact hcA p hpS' q hqS' hpq h1
    · by_cases hp0 : p = (a₀, b₀)
      · subst hp0; simpa [c'] using (hB_one (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩) h2.symm).symm
      · by_cases hq0 : q = (a₀, b₀)
        · subst hq0; simpa [c'] using hB_one (Finset.mem_erase.mpr ⟨hpq, hp⟩) h2
        · have hpS' := Finset.mem_erase.mpr ⟨hp0, hp⟩; have hqS' := Finset.mem_erase.mpr ⟨hq0, hq⟩
          rcases p with ⟨pa, pb⟩; rcases q with ⟨qa, qb⟩; dsimp only at h2; subst h2
          rw [hswap_eq_iff hpS', hswap_eq_iff hqS']; split_ifs
          · exact sw.injective.ne (hcB (pa, pb) hpS' (qa, pb) hqS' hpq rfl)
          · exact hcB (pa, pb) hpS' (qa, pb) hqS' hpq rfl

/-- The complement `((⊤ : SimpleGraph A).tensorProd (⊤ : SimpleGraph B))ᶜ` is perfect under
standard Lean axioms (via Kőnig's line-coloring theorem). -/
theorem isPerfect_compl_top_tensorProd_top (A B : Type*) :
    ((⊤ : SimpleGraph A).tensorProd (⊤ : SimpleGraph B))ᶜ.IsPerfect := by
  classical
  intro S hS; have : Finite S := hS.to_subtype
  let G := ((⊤ : SimpleGraph A).tensorProd (⊤ : SimpleGraph B))ᶜ
  let H := G.induce S; let Sf := hS.toFinset
  by_cases hempty : Sf = ∅
  · have : IsEmpty S := by rw [show S = ∅ by simpa [Sf] using hempty]; infer_instance
    rw [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty, H.cliqueNum_of_isEmpty, Nat.cast_zero]
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    let k := max ((Sf.image Prod.fst).sup fun a ↦ (Sf.filter fun p ↦ p.1 = a).card)
      ((Sf.image Prod.snd).sup fun b ↦ (Sf.filter fun p ↦ p.2 = b).card)
    have hdegA : ∀ a : A, (Sf.filter fun p ↦ p.1 = a).card ≤ k := fun a ↦ by
      by_cases ha : a ∈ Sf.image Prod.fst
      · exact (Finset.le_sup (f := fun a ↦ (Sf.filter fun p ↦ p.1 = a).card) ha).trans
          (le_max_left _ _)
      · simp [Finset.filter_eq_empty_iff.mpr fun p hp hpa ↦ ha (Finset.mem_image.mpr ⟨p, hp, hpa⟩)]
    have hdegB : ∀ b : B, (Sf.filter fun p ↦ p.2 = b).card ≤ k := fun b ↦ by
      by_cases hb : b ∈ Sf.image Prod.snd
      · exact (Finset.le_sup (f := fun b ↦ (Sf.filter fun p ↦ p.2 = b).card) hb).trans
          (le_max_right _ _)
      · simp [Finset.filter_eq_empty_iff.mpr fun p hp hpb ↦ hb (Finset.mem_image.mpr ⟨p, hp, hpb⟩)]
    have hk_pos : 0 < k := by
      have hmem : p₀ ∈ Sf.filter (fun p ↦ p.1 = p₀.1) := Finset.mem_filter.mpr ⟨hp₀, rfl⟩
      exact Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨p₀, hmem⟩) (hdegA p₀.1)
    obtain ⟨c, hcA, hcB⟩ := exists_bipartite_edge_coloring hk_pos Sf hdegA hdegB
    have hchr_le : H.chromaticNumber ≤ (k : ℕ) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨SimpleGraph.Coloring.mk (fun x ↦ c x.1)
        fun {x y} hadj ↦ by
          by_cases h1 : x.1.1 = y.1.1
          · exact hcA x.1 (hS.mem_toFinset.mpr x.2) y.1 (hS.mem_toFinset.mpr y.2) hadj.1 h1
          · exact hcB x.1 (hS.mem_toFinset.mpr x.2) y.1 (hS.mem_toFinset.mpr y.2) hadj.1
              (by by_contra h2; exact hadj.2 ⟨h1, h2⟩)⟩
    have hclq_sub : ∀ (T : Finset (A × B)), T ⊆ Sf →
        (∀ u ∈ T, ∀ v ∈ T, u.1 = v.1 ∨ u.2 = v.2) → T.card ≤ H.cliqueNum := fun T hTS hT ↦ by
      let ι : {p : A × B // p ∈ T} → S := fun p ↦ ⟨p.1, hS.mem_toFinset.mp (hTS p.2)⟩
      have hι_inj : Function.Injective ι :=
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → A × B) h)
      have hcl : H.IsClique ((T.attach.image ι : Finset S) : Set S) := by
        intro x hx y hy hxy
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact ⟨fun h ↦ hxy (Subtype.ext h),
          fun h ↦ (hT u.1 u.2 v.1 v.2).elim (fun h1 ↦ h.1 h1) (fun h2 ↦ h.2 h2)⟩
      simpa [Finset.card_image_of_injective _ hι_inj, Finset.card_attach] using
        hcl.card_le_cliqueNum
    have hk_le_clq : k ≤ H.cliqueNum := max_le
      (Finset.sup_le fun a _ ↦ hclq_sub _ (Finset.filter_subset _ _) fun u hu v hv ↦
        Or.inl ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      (Finset.sup_le fun b _ ↦ hclq_sub _ (Finset.filter_subset _ _) fun u hu v hv ↦
        Or.inr ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
    exact le_antisymm (hchr_le.trans (Nat.cast_le.mpr hk_le_clq)) H.cliqueNum_le_chromaticNumber

/-- Vertices of an explicit induced `5`-cycle in `K₃ × (K₃ × K₃)`. -/
private def cycleFiveVert : Fin 5 → Fin 3 × Fin 3 × Fin 3
  | 0 => (0, 0, 0) | 1 => (1, 1, 1) | 2 => (2, 2, 0) | 3 => (0, 1, 2) | 4 => (1, 2, 1)

/-- Explicit induced `5`-cycle in `K₃ × (K₃ × K₃)`. -/
private def cycleFiveEmbTopFinThreeCube :
    SimpleGraph.cycleGraph 5 ↪g
      (⊤ : SimpleGraph (Fin 3)).tensorProd
        ((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3))) :=
  ⟨⟨cycleFiveVert, by decide⟩, by intro i j; fin_cases i <;> fin_cases j <;> decide⟩

/-- A tensor product of three graphs each containing a triangle (`K₃`) is not perfect. -/
theorem not_isPerfect_tensorProd_three_of_top_fin3
    {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (e₁ : (⊤ : SimpleGraph (Fin 3)) ↪g G₁) (e₂ : (⊤ : SimpleGraph (Fin 3)) ↪g G₂)
    (e₃ : (⊤ : SimpleGraph (Fin 3)) ↪g G₃) :
    ¬ (G₁.tensorProd (G₂.tensorProd G₃)).IsPerfect := fun hperf ↦
  not_isPerfect_cycleGraph_of_odd_five_le ⟨2, rfl⟩ le_rfl
    (((e₁.tensorProdMap (e₂.tensorProdMap e₃)).comp cycleFiveEmbTopFinThreeCube).isPerfect hperf)

end GraphPerfectionHelpers

/-! ### Unitary Cayley Graphs over `ZMod n` (Corollary 7.1) -/

section ZModUnitaryCayley

/-- Prime-power unitary Cayley graph `X_{p^e}` is a blow-up of `⊤` on `ZMod p`. -/
private theorem unitaryCayleyGraph_prime_pow_adj_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (x y : ZMod (p ^ e)) :
    (SimpleGraph.unitaryCayleyGraph (p ^ e)).Adj x y ↔
      (⊤ : SimpleGraph (ZMod p)).Adj
        (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x)
        (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) y) := by
  have hpe2 : 2 ≤ p ^ e := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have : NeZero (p ^ e) := ⟨by omega⟩
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
  rw [SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega), SimpleGraph.top_adj,
    ← sub_ne_zero, ← map_sub,
    show IsUnit (x - y) ↔ (x - y).val.Coprime (p ^ e) by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val],
    Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.coprime_iff_not_dvd,
    show ZMod.castHom hdvd (ZMod p) (x - y) = ((x - y).val : ZMod p) by
      rw [← map_natCast (ZMod.castHom hdvd (ZMod p)), ZMod.natCast_zmod_val],
    ne_eq, ZMod.natCast_eq_zero_iff]

/-- If `n ≥ 3` is odd, `{0, 1, 2}` embeds `K₃` into `unitaryCayleyGraph n`. -/
private def topFinThreeEmbUnitaryCayleyZMod {n : ℕ} (hn : 3 ≤ n) (hodd : ¬ 2 ∣ n) :
    (⊤ : SimpleGraph (Fin 3)) ↪g SimpleGraph.unitaryCayleyGraph n := by
  have : NeZero n := ⟨by omega⟩; have : Fact (1 < n) := ⟨by omega⟩
  have hu2 : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
  let f : Fin 3 → ZMod n := fun i ↦ (i.val : ZMod n)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hval : i.val % n = j.val % n := by
      simpa [f, ZMod.val_natCast] using congrArg ZMod.val hij
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; exact Fin.ext hval
  refine ⟨⟨f, hf_inj⟩, fun {i j} ↦ ?_⟩
  rw [SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega), SimpleGraph.top_adj]
  refine ⟨fun hu hij ↦ not_isUnit_zero (by rw [hij, sub_self] at hu; exact hu), fun hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
  all_goals try exact absurd rfl hij
  · simp
  · simpa using hu2.neg
  · simp
  · simp [show (1 : ZMod n) - 2 = -1 by rw [← one_add_one_eq_two, sub_add_eq_sub_sub, sub_self,
      zero_sub]]
  · simpa using hu2
  · simp [show (2 : ZMod n) - 1 = 1 by rw [← one_add_one_eq_two, add_sub_cancel_right]]

/-- Factoring out the `p`-primary part of `n ≥ 1`. -/
private lemma nat_factor_out_prime_pow {n : ℕ} (p : ℕ) (hn : 1 ≤ n) (hp : p ∈ n.primeFactors) :
    p.Prime ∧ 1 ≤ n.factorization p ∧ n = p ^ n.factorization p * (n / p ^ n.factorization p) ∧
      (p ^ n.factorization p).Coprime (n / p ^ n.factorization p) ∧
      1 ≤ n / p ^ n.factorization p ∧
      (n / p ^ n.factorization p).primeFactors = n.primeFactors.erase p := by
  have hn0 : n ≠ 0 := by omega
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p := by
    have := (hp_prime.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hp); omega
  have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hmul : n = p ^ n.factorization p * (n / p ^ n.factorization p) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hcop : (p ^ n.factorization p).Coprime (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp_prime hn0).pow_left _
  have hq_pos : 1 ≤ n / p ^ n.factorization p := by
    by_contra hq0; rw [Nat.lt_one_iff.mp (Nat.not_le.mp hq0), mul_zero] at hmul; exact hn0 hmul
  refine ⟨hp_prime, he, hmul, hcop, hq_pos, ?_⟩
  ext r; simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
  refine ⟨fun ⟨hrp, hrq, _⟩ ↦ ⟨fun h ↦ ?_, hrp, dvd_trans hrq (Nat.div_dvd_of_dvd hdvd), hn0⟩,
    fun ⟨hrne, hrp, hrn, _⟩ ↦ ⟨hrp, ?_, by omega⟩⟩
  · subst h
    have h1 : r ∣ (r ^ n.factorization r).gcd (n / r ^ n.factorization r) :=
      Nat.dvd_gcd (dvd_pow_self r (by omega)) hrq
    rw [hcop.gcd_eq_one] at h1; exact hrp.not_dvd_one h1
  · rw [hmul] at hrn
    exact ((hrp.coprime_iff_not_dvd.mpr fun h ↦
      hrne ((hp_prime.dvd_iff_eq hrp.ne_one).mp h).symm).pow_right _).dvd_of_dvd_mul_left hrn

/-- A positive natural number with empty `primeFactors` equals `1`. -/
private lemma eq_one_of_primeFactors_empty {n : ℕ} (hn : 1 ≤ n) (h : n.primeFactors = ∅) :
    n = 1 := by
  by_contra hne1; obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  rw [h] at hmem; exact Finset.notMem_empty p hmem

/-- The unitary Cayley graph on `ZMod n` (`1 ≤ n`) is perfect if and only if `2 ∣ n` or `n` has
at most `2` distinct prime factors. -/
theorem unitaryCayleyGraph_zmod_isPerfect_iff {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.unitaryCayleyGraph n).IsPerfect ↔ 2 ∣ n ∨ n.primeFactors.card ≤ 2 := by
  constructor
  · intro hperf; by_contra hnot; push Not at hnot; obtain ⟨hodd, hcard⟩ := hnot
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨p₁, p₂, p₃, hp12, hp13, hp23, ht_eq⟩ := Finset.card_eq_three.mp ht_card
    have hp1 : p₁ ∈ n.primeFactors := ht_sub (by simp [ht_eq])
    have hp2 : p₂ ∈ n.primeFactors := ht_sub (by simp [ht_eq])
    have hp3 : p₃ ∈ n.primeFactors := ht_sub (by simp [ht_eq])
    obtain ⟨_, he2, hmul2, hcop2, hq2_pos, hq2_pf⟩ := nat_factor_out_prime_pow p₂ hn hp2
    set a₂ := p₂ ^ n.factorization p₂; set m₂ := n / a₂
    have hp3_m2 : p₃ ∈ m₂.primeFactors := hq2_pf ▸ Finset.mem_erase.mpr ⟨hp23.symm, hp3⟩
    have hp1_m2 : p₁ ∈ m₂.primeFactors := hq2_pf ▸ Finset.mem_erase.mpr ⟨hp12, hp1⟩
    obtain ⟨_, he3, hmul3, hcop3, hq3_pos, hq3_pf⟩ := nat_factor_out_prime_pow p₃ hq2_pos hp3_m2
    set a₃ := p₃ ^ m₂.factorization p₃; set m := m₂ / a₃
    have hp1_m : p₁ ∈ m.primeFactors := hq3_pf ▸ Finset.mem_erase.mpr ⟨hp13, hp1_m2⟩
    have hp_ge3 : ∀ {p}, p ∈ n.primeFactors → 3 ≤ p := fun {p} hp ↦ by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      have : p ≠ 2 := fun h ↦ hodd (h ▸ Nat.dvd_of_mem_primeFactors hp); omega
    have ha2_ge3 : 3 ≤ a₂ := (hp_ge3 hp2).trans (Nat.le_self_pow (by omega) p₂)
    have ha3_ge3 : 3 ≤ a₃ := (hp_ge3 hp3).trans (Nat.le_self_pow (by omega) p₃)
    have hm_ge3 : 3 ≤ m :=
      (hp_ge3 hp1).trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp1_m))
    have hm2_ge2 : 2 ≤ m₂ := by
      rw [hmul3]
      exact (by omega : 2 ≤ a₃).trans (Nat.le_mul_of_pos_right a₃ (by omega))
    have hiso : SimpleGraph.unitaryCayleyGraph n ≃g
        (SimpleGraph.unitaryCayleyGraph a₂).tensorProd
          ((SimpleGraph.unitaryCayleyGraph a₃).tensorProd (SimpleGraph.unitaryCayleyGraph m)) :=
      (hmul2 ▸ SimpleGraph.unitaryCayleyGraphMulIso hcop2 (by omega) hm2_ge2).trans
        (SimpleGraph.Iso.tensorProdCongr SimpleGraph.Iso.refl
          (hmul3 ▸ SimpleGraph.unitaryCayleyGraphMulIso hcop3 (by omega) (by omega)))
    have hodd_m2 : ¬ 2 ∣ m₂ := fun h ↦ hodd (dvd_trans h (hmul2 ▸ dvd_mul_left _ _))
    exact not_isPerfect_tensorProd_three_of_top_fin3
      (topFinThreeEmbUnitaryCayleyZMod ha2_ge3
        fun h ↦ hodd (dvd_trans h (hmul2 ▸ dvd_mul_right _ _)))
      (topFinThreeEmbUnitaryCayleyZMod ha3_ge3
        fun h ↦ hodd_m2 (dvd_trans h (hmul3 ▸ dvd_mul_right _ _)))
      (topFinThreeEmbUnitaryCayleyZMod hm_ge3
        fun h ↦ hodd_m2 (dvd_trans h (hmul3 ▸ dvd_mul_left _ _)))
      (hiso.isPerfect_iff.mp hperf)
  · rintro (heven | hle)
    · exact isPerfect_of_colorable_two
        (SimpleGraph.unitaryCayleyGraph_isBipartite_of_even (even_iff_two_dvd.mpr heven))
    · rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
          n.primeFactors.card = 2 by omega) with h0 | h1 | h2
      · rw [eq_one_of_primeFactors_empty hn (Finset.card_eq_zero.mp h0),
          SimpleGraph.unitaryCayleyGraph_one]; exact SimpleGraph.isCograph_bot.isPerfect
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
        obtain ⟨hp_prime, _, hmul, _, hq_pos, hq_pf⟩ :=
          nat_factor_out_prime_pow p hn (by rw [hp_eq]; simp)
        rw [eq_one_of_primeFactors_empty hq_pos (by rw [hq_pf, hp_eq, Finset.erase_singleton]),
          mul_one] at hmul
        rw [hmul]; exact (SimpleGraph.unitaryCayleyGraph_prime_pow_isCograph hp_prime _).isPerfect
      · obtain ⟨p₁, p₂, hp12, hp_eq⟩ := Finset.card_eq_two.mp h2
        obtain ⟨hp1_p, he1, hmul1, hcop1, hq1_pos, hq1_pf⟩ :=
          nat_factor_out_prime_pow p₁ hn (by rw [hp_eq]; simp)
        set a₁ := p₁ ^ n.factorization p₁; set q₁ := n / a₁
        have hq1_pf' : q₁.primeFactors = {p₂} := by
          rw [hq1_pf, hp_eq]; ext r
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨h ▸ hp12.symm, Or.inr h⟩⟩
        obtain ⟨hp2_p, he2, hmul2, _, hq2_pos, hq2_pf⟩ :=
          nat_factor_out_prime_pow p₂ hq1_pos (by rw [hq1_pf']; simp)
        rw [eq_one_of_primeFactors_empty hq2_pos (by rw [hq2_pf, hq1_pf', Finset.erase_singleton]),
          mul_one] at hmul2
        set a₂ := p₂ ^ q₁.factorization p₂
        have hiso : SimpleGraph.unitaryCayleyGraph n ≃g
            (SimpleGraph.unitaryCayleyGraph a₁).tensorProd
              (SimpleGraph.unitaryCayleyGraph a₂) := by
          rw [hmul1, hmul2]
          exact SimpleGraph.unitaryCayleyGraphMulIso (hmul2 ▸ hcop1)
            (hp1_p.two_le.trans (Nat.le_self_pow (by omega) p₁))
            (hp2_p.two_le.trans (Nat.le_self_pow (by omega) p₂))
        rw [hiso.isPerfect_iff]
        have hdvd1 : p₁ ∣ a₁ := dvd_pow_self p₁ (by omega)
        have hdvd2 : p₂ ∣ a₂ := dvd_pow_self p₂ (by omega)
        let π₁ := ZMod.castHom hdvd1 (ZMod p₁)
        let π₂ := ZMod.castHom hdvd2 (ZMod p₂)
        exact isPerfect_of_map_adj_iff (fun x : ZMod a₁ × ZMod a₂ ↦ (π₁ x.1, π₂ x.2))
          (fun u v ↦ by
            simp only [SimpleGraph.tensorProd_adj]
            exact and_congr (unitaryCayleyGraph_prime_pow_adj_iff hp1_p he1 u.1 v.1)
              (unitaryCayleyGraph_prime_pow_adj_iff hp2_p he2 u.2 v.2))
          (isPerfect_top_tensorProd_top (ZMod p₁) (ZMod p₂))

end ZModUnitaryCayley

end Papers.arxiv_2409_01929
