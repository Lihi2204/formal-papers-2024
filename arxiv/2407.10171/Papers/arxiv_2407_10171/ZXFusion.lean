module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2407_10171.GraphWidths
public import Papers.arxiv_2407_10171.ZXDiagrams

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
# ZX-Diagram Spider Fusion and Pathwidth Lower Bound (Theorem 4)

This module formalizes spider fusion equivalence and Theorem 4 of Vivien Vandaele,
*"Qubit-count optimization using ZX-calculus"* (`arXiv:2407.10171`, `main.tex:211-224, 611-628`):

* `IsZXIso`: diagram isomorphism ("only connectivity matters", `main.tex:211-212`).
* `IsFusionStep`: fusing two same-color regular-wire-connected spiders (`main.tex:217-224`).
* `IsFusionEquiv`: full bidirectional equivalence closure under isomorphism and spider fusion.
* **Theorem 4 (`pathwidth_lower_bound`, `main.tex:611-628`)**: if `D` has no two spiders of the
  same color connected by a regular wire and `IsFusionEquiv D' D`, then every 2D no-vertical-wire
  layout `L'` of `D'` satisfies `D.pathwidth ≤ L'.maxVerticalCut`.
* Boundary bounds `numIn_le_pathwidth` (`|I| ≤ pw(D)`) and `numOut_le_maxVerticalCut`
  (`|O| ≤ L.maxVerticalCut`).

## Main definitions

* `Papers.arxiv_2407_10171.IsZXIso`, `IsFusionStep`, `IsFusionEquiv`.

## Main results

* `Papers.arxiv_2407_10171.fixedEndbagsPathwidth_congr_iso`: isomorphism invariance of
  fixed-endbags pathwidth.
* `Papers.arxiv_2407_10171.pathwidth_le_of_isFusionEquiv`: spider fusion monotonicity on
  maximally fused ZX-diagrams.
* `Papers.arxiv_2407_10171.pathwidth_lower_bound`: Theorem 4 (`main.tex:611-628`).
* `Papers.arxiv_2407_10171.numIn_le_pathwidth`,
  `Papers.arxiv_2407_10171.numOut_le_maxVerticalCut`.
-/

public section

namespace Papers.arxiv_2407_10171

/-! ### Fixed-endbags pathwidth invariance and quotient contraction monotonicity -/

section QuotientContraction

/-- Graph isomorphism invariance of `fixedEndbagsPathwidth`. -/
theorem fixedEndbagsPathwidth_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    {U₁ W₁ : Set V} {U₂ W₂ : Set W}
    (hdisj₁ : Disjoint U₁ W₁)
    (hU : ∀ v, e v ∈ U₂ ↔ v ∈ U₁) (hW : ∀ v, e v ∈ W₂ ↔ v ∈ W₁) :
    fixedEndbagsPathwidth G₁ U₁ W₁ = fixedEndbagsPathwidth G₂ U₂ W₂ := by
  have hdisj₂ : Disjoint U₂ W₂ := by
    rw [Set.disjoint_left]
    intro x hxU hxW
    have h1 : e.symm x ∈ U₁ := (hU (e.symm x)).mp (by simpa using hxU)
    have h2 : e.symm x ∈ W₁ := (hW (e.symm x)).mp (by simpa using hxW)
    exact Set.disjoint_left.mp hdisj₁ h1 h2
  apply le_antisymm
  · obtain ⟨f, hfix, hle⟩ := (fixedEndbagsPathwidth_le_iff (G := G₂) hdisj₂).mp le_rfl
    obtain ⟨h1, h2, h3⟩ := isFixedEndbagsOrdering_iff.mp hfix
    refine (fixedEndbagsPathwidth_le_iff (G := G₁) hdisj₁).mpr
      ⟨f.congr e.symm.toEquiv, isFixedEndbagsOrdering_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu v hvU hvW
      rw [VertexOrdering.congr_lt_iff]
      exact h1 (e u) ((hU u).mpr hu) (e v) (fun h ↦ hvU ((hU v).mp h)) (fun h ↦ hvW ((hW v).mp h))
    · intro v hvU hvW w hw
      rw [VertexOrdering.congr_lt_iff]
      exact h2 (e v) (fun h ↦ hvU ((hU v).mp h)) (fun h ↦ hvW ((hW v).mp h)) (e w) ((hW w).mpr hw)
    · intro u hu w hw
      rw [VertexOrdering.congr_lt_iff]
      exact h3 (e u) ((hU u).mpr hu) (e w) ((hW w).mpr hw)
    · rwa [pathwidthOfOrdering_congr_iso e.symm f]
  · obtain ⟨f, hfix, hle⟩ := (fixedEndbagsPathwidth_le_iff (G := G₁) hdisj₁).mp le_rfl
    obtain ⟨h1, h2, h3⟩ := isFixedEndbagsOrdering_iff.mp hfix
    refine (fixedEndbagsPathwidth_le_iff (G := G₂) hdisj₂).mpr
      ⟨f.congr e.toEquiv, isFixedEndbagsOrdering_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu v hvU hvW
      rw [VertexOrdering.congr_lt_iff]
      exact h1 (e.symm u) ((hU _).mp (by simpa using hu)) (e.symm v)
        (fun h ↦ hvU (by simpa using (hU _).mpr h)) (fun h ↦ hvW (by simpa using (hW _).mpr h))
    · intro v hvU hvW w hw
      rw [VertexOrdering.congr_lt_iff]
      exact h2 (e.symm v) (fun h ↦ hvU (by simpa using (hU _).mpr h))
        (fun h ↦ hvW (by simpa using (hW _).mpr h)) (e.symm w) ((hW _).mp (by simpa using hw))
    · intro u hu w hw
      rw [VertexOrdering.congr_lt_iff]
      exact h3 (e.symm u) ((hU _).mp (by simpa using hu)) (e.symm w) ((hW _).mp (by simpa using hw))
    · rwa [pathwidthOfOrdering_congr_iso e f]

/-- Simple quotient graph obtained by identifying `s`-equivalent vertices and removing self-loops.
-/
private def quotientGraph {V : Type*} (G : SimpleGraph V) (s : Setoid V) :
    SimpleGraph (Quotient s) where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ u v, Quotient.mk s u = q₁ ∧ Quotient.mk s v = q₂ ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def reflTransSetoid {V : Type*} (R : V → V → Prop) (hsym : ∀ {a b}, R a b → R b a) :
    Setoid V where
  r := Relation.ReflTransGen R
  iseqv :=
    ⟨fun _ ↦ Relation.ReflTransGen.refl,
     fun h ↦ by
       induction h with
       | refl => exact Relation.ReflTransGen.refl
       | tail _ hab ih => exact Relation.ReflTransGen.head (hsym hab) ih,
     fun h1 h2 ↦ Relation.ReflTransGen.trans h1 h2⟩

@[implicit_reducible]
private noncomputable def fintypeQuot {V : Type*} [Fintype V] (s : Setoid V) :
    Fintype (Quotient s) := by
  classical exact Fintype.ofFinite _

private theorem fixedEndbagsPathwidth_quotient_le :
    ∀ (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) (U W : Set V)
      (_hdisj : Disjoint U W) (E₀ : V → V → Prop) (hsym : ∀ {a b}, E₀ a b → E₀ b a)
      (_hE : ∀ x y, E₀ x y → G.Adj x y ∧ x ∉ U ∧ x ∉ W ∧ y ∉ U ∧ y ∉ W),
      let s := reflTransSetoid E₀ hsym
      let _ : Fintype (Quotient s) := fintypeQuot s
      Fintype.card V - Fintype.card (Quotient s) = k →
      fixedEndbagsPathwidth (quotientGraph G s) (Quotient.mk s '' U) (Quotient.mk s '' W) ≤
        fixedEndbagsPathwidth G U W := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V _ G U W hdisj E₀ hsym hE s _ hdiff
    classical
    let _ : Fintype (Quotient s) := fintypeQuot s
    have hcard_le : Fintype.card (Quotient s) ≤ Fintype.card V :=
      Fintype.card_le_of_surjective (Quotient.mk s) Quotient.mk_surjective
    have hU_eq : ∀ u ∈ U, ∀ v, Relation.ReflTransGen E₀ u v → u = v := by
      intro u hu v hab
      cases hab using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hxy _ _ => exact absurd hu (hE _ _ hxy).2.1
    have hW_eq : ∀ w ∈ W, ∀ v, Relation.ReflTransGen E₀ w v → w = v := by
      intro w hw v hab
      cases hab using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hxy _ _ => exact absurd hw (hE _ _ hxy).2.2.1
    by_cases hk0 : k = 0
    · have hcard_eq : Fintype.card (Quotient s) = Fintype.card V := by omega
      have hbij : Function.Bijective (Quotient.mk s) :=
        (Fintype.bijective_iff_surjective_and_card (Quotient.mk s)).mpr
          ⟨Quotient.mk_surjective, hcard_eq.symm⟩
      let eqv : V ≃ Quotient s := Equiv.ofBijective (Quotient.mk s) hbij
      let iso : G ≃g quotientGraph G s :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro a b
            constructor
            · rintro ⟨_, u, v, hu, hv, hadj⟩
              have hua : u = a := eqv.injective hu
              have hvb : v = b := eqv.injective hv
              rwa [← hua, ← hvb]
            · intro hadj
              exact ⟨eqv.injective.ne hadj.ne, a, b, rfl, rfl, hadj⟩ }
      have hEq := fixedEndbagsPathwidth_congr_iso iso hdisj
        (U₂ := Quotient.mk s '' U) (W₂ := Quotient.mk s '' W)
        (fun v ↦ ⟨fun ⟨u, hu, heq⟩ ↦ eqv.injective heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩)
        (fun v ↦ ⟨fun ⟨w, hw, heq⟩ ↦ eqv.injective heq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩)
      exact hEq.symm.le
    · have hnot_inj : ¬ Function.Injective (Quotient.mk s) := by
        intro hinj
        have hge : Fintype.card V ≤ Fintype.card (Quotient s) :=
          Fintype.card_le_of_injective _ hinj
        omega
      have hex_edge : ∃ x y : V, E₀ x y := by
        by_contra hno
        push Not at hno
        apply hnot_inj
        intro a b hab
        have hrel : Relation.ReflTransGen E₀ a b := Quotient.exact hab
        cases hrel with
        | refl => rfl
        | tail _ hstep => exact absurd hstep (hno _ _)
      obtain ⟨x, y, hxyE⟩ := hex_edge
      have ⟨hxy_adj, hxU, hxW, hyU, hyW⟩ := hE x y hxyE
      have hxy_ne : x ≠ y := hxy_adj.ne
      let V' := {v : V // v ≠ y}
      let G' := contractEdge G x y
      let U' : Set V' := Subtype.val ⁻¹' U
      let W' : Set V' := Subtype.val ⁻¹' W
      have hdisj' : Disjoint U' W' := hdisj.preimage _
      let E₀' : V' → V' → Prop := fun a b ↦
        a ≠ b ∧ (E₀ a.1 b.1 ∨ (a.1 = x ∧ E₀ y b.1) ∨ (b.1 = x ∧ E₀ a.1 y))
      have hsym' : ∀ {a b}, E₀' a b → E₀' b a := fun ⟨hne, h⟩ ↦ by
        refine ⟨hne.symm, ?_⟩
        rcases h with h1 | ⟨hax, hyb⟩ | ⟨hbx, hay⟩
        · exact Or.inl (hsym h1)
        · exact Or.inr (Or.inr ⟨hax, hsym hyb⟩)
        · exact Or.inr (Or.inl ⟨hbx, hsym hay⟩)
      have hE' : ∀ a b : V', E₀' a b → G'.Adj a b ∧ a ∉ U' ∧ a ∉ W' ∧ b ∉ U' ∧ b ∉ W' := by
        intro a b ⟨hne, h⟩
        rcases h with h1 | ⟨hax, hyb⟩ | ⟨hbx, hay⟩
        · have h1' := hE _ _ h1
          exact ⟨(contractEdge_adj_iff G x y a b).mpr ⟨hne, Or.inl h1'.1⟩,
            h1'.2.1, h1'.2.2.1, h1'.2.2.2.1, h1'.2.2.2.2⟩
        · have h2 := hE _ _ hyb
          exact ⟨(contractEdge_adj_iff G x y a b).mpr ⟨hne, Or.inr (Or.inl ⟨hax, h2.1⟩)⟩,
            by simpa [U', hax] using hxU, by simpa [W', hax] using hxW,
            h2.2.2.2.1, h2.2.2.2.2⟩
        · have h2 := hE _ _ hay
          exact ⟨(contractEdge_adj_iff G x y a b).mpr ⟨hne, Or.inr (Or.inr ⟨hbx, h2.1⟩)⟩,
            h2.2.1, h2.2.2.1, by simpa [U', hbx] using hxU, by simpa [W', hbx] using hxW⟩
      let s' := reflTransSetoid E₀' hsym'
      let _ : Fintype (Quotient s') := fintypeQuot s'
      let φ : V → V' := fun v ↦ if hv : v = y then ⟨x, hxy_ne⟩ else ⟨v, hv⟩
      have hφ_rel : ∀ a b : V, Relation.ReflTransGen E₀ a b →
          Relation.ReflTransGen E₀' (φ a) (φ b) := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | @tail b' c' _ hbc ih' =>
          by_cases heq : φ b' = φ c'
          · exact heq ▸ ih'
          · refine ih'.tail ⟨heq, ?_⟩
            by_cases hb : b' = y <;> by_cases hc : c' = y
            · exact absurd (by simp [φ, hb, hc]) heq
            · exact Or.inr (Or.inl ⟨by simp [φ, hb],
                by simp only [φ, hc, ↓reduceDIte]; rwa [← hb]⟩)
            · exact Or.inr (Or.inr ⟨by simp [φ, hc],
                by simp only [φ, hb, ↓reduceDIte]; rwa [← hc]⟩)
            · exact Or.inl (by simp only [φ, hb, hc, ↓reduceDIte]; exact hbc)
      have hval_rel : ∀ a b : V', Relation.ReflTransGen E₀' a b →
          Relation.ReflTransGen E₀ a.1 b.1 := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | tail _ hbc ih' =>
          rcases hbc.2 with h1 | ⟨hbx, hyc⟩ | ⟨hcx, hby⟩
          · exact ih'.tail h1
          · exact ((ih'.trans (by rw [hbx]; exact .single hxyE)).tail hyc)
          · exact (ih'.tail hby).trans (by rw [hcx]; exact .single (hsym hxyE))
      have hφ_val : ∀ a : V', φ a.1 = a := fun a ↦ by simp [φ, a.2]
      have hφ_s : ∀ v : V, s.r (φ v).1 v := fun v ↦ by
        by_cases hv : v = y
        · subst hv; simp only [φ, ↓reduceDIte]; exact .single hxyE
        · simp only [φ, hv, ↓reduceDIte]; exact .refl
      let eqQ : Quotient s' ≃ Quotient s :=
        { toFun := Quotient.lift (fun a : V' ↦ Quotient.mk s a.1)
            (fun a b hab ↦ Quotient.sound (hval_rel a b hab))
          invFun := Quotient.lift (fun v : V ↦ Quotient.mk s' (φ v))
            (fun a b hab ↦ Quotient.sound (hφ_rel a b hab))
          left_inv := fun q ↦ Quotient.inductionOn q fun a ↦ by
            change Quotient.mk s' (φ a.1) = Quotient.mk s' a
            rw [hφ_val]
          right_inv := fun q ↦ Quotient.inductionOn q fun v ↦ by
            change Quotient.mk s (φ v).1 = Quotient.mk s v
            exact Quotient.sound (hφ_s v) }
      let isoQ : quotientGraph G' s' ≃g quotientGraph G s :=
        { toEquiv := eqQ
          map_rel_iff' := by
            intro q₁ q₂
            refine Quotient.inductionOn₂ q₁ q₂ fun a b ↦ ?_
            change (quotientGraph G s).Adj (Quotient.mk s a.1) (Quotient.mk s b.1) ↔
              (quotientGraph G' s').Adj (Quotient.mk s' a) (Quotient.mk s' b)
            have hne_iff : Quotient.mk s a.1 ≠ Quotient.mk s b.1 ↔
                Quotient.mk s' a ≠ Quotient.mk s' b :=
              ⟨fun h heq ↦ h (congrArg eqQ heq), fun h heq ↦ h (eqQ.injective heq)⟩
            constructor
            · rintro ⟨hne, u, v, hu, hv, hadj⟩
              refine ⟨hne_iff.mp hne, φ u, φ v, ?_, ?_, ?_⟩
              · exact eqQ.injective (by
                  change Quotient.mk s (φ u).1 = Quotient.mk s a.1
                  exact (Quotient.sound (hφ_s u)).trans hu)
              · exact eqQ.injective (by
                  change Quotient.mk s (φ v).1 = Quotient.mk s b.1
                  exact (Quotient.sound (hφ_s v)).trans hv)
              · have hneφ : φ u ≠ φ v := by
                  intro heq
                  apply hne
                  have h1 : Quotient.mk s u = Quotient.mk s (φ u).1 :=
                    (Quotient.sound (hφ_s u)).symm
                  have h2 : Quotient.mk s v = Quotient.mk s (φ v).1 :=
                    (Quotient.sound (hφ_s v)).symm
                  rw [← hu, ← hv, h1, h2, heq]
                rw [contractEdge_adj_iff]
                refine ⟨hneφ, ?_⟩
                by_cases hu' : u = y <;> by_cases hv' : v = y
                · exact absurd (hu'.trans hv'.symm) hadj.ne
                · exact Or.inr (Or.inl ⟨by simp [φ, hu'],
                    by simp only [φ, hv', ↓reduceDIte]; rwa [← hu']⟩)
                · exact Or.inr (Or.inr ⟨by simp [φ, hv'],
                    by simp only [φ, hu', ↓reduceDIte]; rwa [← hv']⟩)
                · exact Or.inl (by simp only [φ, hu', hv', ↓reduceDIte]; exact hadj)
            · rintro ⟨hne, u, v, hu, hv, hadj⟩
              refine ⟨hne_iff.mpr hne, ?_⟩
              have hu' : Quotient.mk s u.1 = Quotient.mk s a.1 := congrArg eqQ hu
              have hv' : Quotient.mk s v.1 = Quotient.mk s b.1 := congrArg eqQ hv
              rw [contractEdge_adj_iff] at hadj
              rcases hadj.2 with h1 | ⟨hux, hyv⟩ | ⟨hvx, huy⟩
              · exact ⟨u.1, v.1, hu', hv', h1⟩
              · refine ⟨y, v.1, ?_, hv', hyv⟩
                exact (Quotient.sound (s.symm (.single hxyE))).trans (hux ▸ hu')
              · refine ⟨u.1, y, hu', ?_, huy⟩
                exact (Quotient.sound (s.symm (.single hxyE))).trans (hvx ▸ hv') }
      have hdisjQ' : Disjoint (Quotient.mk s' '' U') (Quotient.mk s' '' W') := by
        rw [Set.disjoint_left]
        rintro q ⟨u, hu, rfl⟩ ⟨w, hw, heq⟩
        have hrel : Relation.ReflTransGen E₀ u.1 w.1 := hval_rel u w (Quotient.exact heq.symm)
        have huw : u.1 = w.1 := hU_eq u.1 hu w.1 hrel
        exact Set.disjoint_left.mp hdisj hu (huw ▸ hw)
      have hIsoEq := fixedEndbagsPathwidth_congr_iso isoQ hdisjQ'
        (U₂ := Quotient.mk s '' U) (W₂ := Quotient.mk s '' W)
        (fun q ↦ Quotient.inductionOn q fun a ↦ by
          change Quotient.mk s a.1 ∈ Quotient.mk s '' U ↔ Quotient.mk s' a ∈ Quotient.mk s' '' U'
          constructor
          · rintro ⟨u, hu, heq⟩
            have hua : u = a.1 := hU_eq u hu a.1 (Quotient.exact heq)
            exact ⟨a, by simpa [U', ← hua] using hu, rfl⟩
          · rintro ⟨u, hu, heq⟩
            exact ⟨u.1, hu, congrArg eqQ heq⟩)
        (fun q ↦ Quotient.inductionOn q fun a ↦ by
          change Quotient.mk s a.1 ∈ Quotient.mk s '' W ↔ Quotient.mk s' a ∈ Quotient.mk s' '' W'
          constructor
          · rintro ⟨w, hw, heq⟩
            have hwa : w = a.1 := hW_eq w hw a.1 (Quotient.exact heq)
            exact ⟨a, by simpa [W', ← hwa] using hw, rfl⟩
          · rintro ⟨w, hw, heq⟩
            exact ⟨w.1, hw, congrArg eqQ heq⟩)
      have hcardV' : Fintype.card V' = Fintype.card V - 1 := by
        simp [V']
      have hcardQ' : Fintype.card (Quotient s') = Fintype.card (Quotient s) :=
        Fintype.card_congr eqQ
      have hlt_k : Fintype.card V' - Fintype.card (Quotient s') < k := by
        have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨y⟩
        omega
      have hIH := ih (Fintype.card V' - Fintype.card (Quotient s')) hlt_k G' U' W' hdisj'
        E₀' hsym' hE' rfl
      have hstep := fixedEndbagsPathwidth_contractEdge_le hdisj hxy_adj hxU hxW hyU hyW
      exact (hIsoEq.symm.le.trans hIH).trans hstep

end QuotientContraction

/-! ### Spider fusion, diagram isomorphism, and Theorem 4 (`main.tex:611-628`) -/

section FusionAndLowerBound

/-- Two ZX-diagrams are isomorphic ("only connectivity matters", `main.tex:211-212`) when they
have the same open input and output ports and bijections on internal spiders and wires preserving
colors, phases, wire kinds, and incidence. -/
def IsZXIso (D₁ D₂ : ZXDiagram) : Prop :=
  ∃ (hIn : D₁.numIn = D₂.numIn) (hOut : D₁.numOut = D₂.numOut)
    (σ : Fin D₁.numSpiders ≃ Fin D₂.numSpiders)
    (ω : Fin D₁.numWires ≃ Fin D₂.numWires),
    let φ : D₁.Node → D₂.Node := fun
      | .input i => .input (Fin.cast hIn i)
      | .spider s => .spider (σ s)
      | .output o => .output (Fin.cast hOut o)
    (∀ s, D₂.color (σ s) = D₁.color s) ∧
    (∀ s, D₂.phase (σ s) = D₁.phase s) ∧
    (∀ e, D₂.wireKind (ω e) = D₁.wireKind e ∧
      ((D₂.src (ω e) = φ (D₁.src e) ∧ D₂.tgt (ω e) = φ (D₁.tgt e)) ∨
       (D₂.src (ω e) = φ (D₁.tgt e) ∧ D₂.tgt (ω e) = φ (D₁.src e))))

/-- Single spider fusion step (`main.tex:217-224`): fusing two distinct same-color spiders
`s₁ ≠ s₂` connected by a regular wire `e₀` removes regular wires between them, adds their phases,
and redirects all remaining wires to the fused spider. -/
def IsFusionStep (D₁ D₂ : ZXDiagram) : Prop :=
  ∃ (hIn : D₁.numIn = D₂.numIn) (hOut : D₁.numOut = D₂.numOut)
    (s₁ s₂ : Fin D₁.numSpiders) (hs : s₁ ≠ s₂),
    D₁.color s₁ = D₁.color s₂ ∧
    (∃ e₀ : Fin D₁.numWires, D₁.wireKind e₀ = .regular ∧
      ((D₁.src e₀ = .spider s₁ ∧ D₁.tgt e₀ = .spider s₂) ∨
       (D₁.src e₀ = .spider s₂ ∧ D₁.tgt e₀ = .spider s₁))) ∧
    ∃ (σ : {s : Fin D₁.numSpiders // s ≠ s₂} ≃ Fin D₂.numSpiders),
      let φ : D₁.Node → D₂.Node := fun
        | .input i => .input (Fin.cast hIn i)
        | .spider s => if h : s = s₂ then .spider (σ ⟨s₁, hs⟩) else .spider (σ ⟨s, h⟩)
        | .output o => .output (Fin.cast hOut o)
      (∀ e, φ (D₁.src e) = φ (D₁.tgt e) → D₁.wireKind e = .regular) ∧
      (∀ s : {s : Fin D₁.numSpiders // s ≠ s₂}, D₂.color (σ s) = D₁.color s.1) ∧
      (∀ s : {s : Fin D₁.numSpiders // s ≠ s₂},
        D₂.phase (σ s) = if s.1 = s₁ then D₁.phase s₁ + D₁.phase s₂ else D₁.phase s.1) ∧
      ∃ (ω : {e : Fin D₁.numWires // φ (D₁.src e) ≠ φ (D₁.tgt e)} ≃ Fin D₂.numWires),
        ∀ e, D₂.wireKind (ω e) = D₁.wireKind e.1 ∧
          ((D₂.src (ω e) = φ (D₁.src e.1) ∧ D₂.tgt (ω e) = φ (D₁.tgt e.1)) ∨
           (D₂.src (ω e) = φ (D₁.tgt e.1) ∧ D₂.tgt (ω e) = φ (D₁.src e.1)))

/-- Equivalence of ZX-diagrams under the spider fusion rule (both fusion and unfusion) and diagram
isomorphism ("moving spiders and bending wires", `main.tex:211-224, 613`). -/
def IsFusionEquiv (D₁ D₂ : ZXDiagram) : Prop :=
  Relation.EqvGen (fun X Y ↦ IsZXIso X Y ∨ IsFusionStep X Y) D₁ D₂

/-- Unfolding characterization of `IsZXIso`. -/
theorem isZXIso_iff {D₁ D₂ : ZXDiagram} :
    IsZXIso D₁ D₂ ↔
      ∃ (hIn : D₁.numIn = D₂.numIn) (hOut : D₁.numOut = D₂.numOut)
        (σ : Fin D₁.numSpiders ≃ Fin D₂.numSpiders)
        (ω : Fin D₁.numWires ≃ Fin D₂.numWires),
        let φ : D₁.Node → D₂.Node := fun
          | .input i => .input (Fin.cast hIn i)
          | .spider s => .spider (σ s)
          | .output o => .output (Fin.cast hOut o)
        (∀ s, D₂.color (σ s) = D₁.color s) ∧
        (∀ s, D₂.phase (σ s) = D₁.phase s) ∧
        (∀ e, D₂.wireKind (ω e) = D₁.wireKind e ∧
          ((D₂.src (ω e) = φ (D₁.src e) ∧ D₂.tgt (ω e) = φ (D₁.tgt e)) ∨
           (D₂.src (ω e) = φ (D₁.tgt e) ∧ D₂.tgt (ω e) = φ (D₁.src e)))) := by
  rfl

/-- Unfolding characterization of `IsFusionStep`. -/
theorem isFusionStep_iff {D₁ D₂ : ZXDiagram} :
    IsFusionStep D₁ D₂ ↔
      ∃ (hIn : D₁.numIn = D₂.numIn) (hOut : D₁.numOut = D₂.numOut)
        (s₁ s₂ : Fin D₁.numSpiders) (hs : s₁ ≠ s₂),
        D₁.color s₁ = D₁.color s₂ ∧
        (∃ e₀ : Fin D₁.numWires, D₁.wireKind e₀ = .regular ∧
          ((D₁.src e₀ = .spider s₁ ∧ D₁.tgt e₀ = .spider s₂) ∨
           (D₁.src e₀ = .spider s₂ ∧ D₁.tgt e₀ = .spider s₁))) ∧
        ∃ (σ : {s : Fin D₁.numSpiders // s ≠ s₂} ≃ Fin D₂.numSpiders),
          let φ : D₁.Node → D₂.Node := fun
            | .input i => .input (Fin.cast hIn i)
            | .spider s => if h : s = s₂ then .spider (σ ⟨s₁, hs⟩) else .spider (σ ⟨s, h⟩)
            | .output o => .output (Fin.cast hOut o)
          (∀ e, φ (D₁.src e) = φ (D₁.tgt e) → D₁.wireKind e = .regular) ∧
          (∀ s : {s : Fin D₁.numSpiders // s ≠ s₂}, D₂.color (σ s) = D₁.color s.1) ∧
          (∀ s : {s : Fin D₁.numSpiders // s ≠ s₂},
            D₂.phase (σ s) = if s.1 = s₁ then D₁.phase s₁ + D₁.phase s₂ else D₁.phase s.1) ∧
          ∃ (ω : {e : Fin D₁.numWires // φ (D₁.src e) ≠ φ (D₁.tgt e)} ≃ Fin D₂.numWires),
            ∀ e, D₂.wireKind (ω e) = D₁.wireKind e.1 ∧
              ((D₂.src (ω e) = φ (D₁.src e.1) ∧ D₂.tgt (ω e) = φ (D₁.tgt e.1)) ∨
               (D₂.src (ω e) = φ (D₁.tgt e.1) ∧ D₂.tgt (ω e) = φ (D₁.src e.1))) := by
  rfl

/-- `IsFusionEquiv` is reflexive. -/
theorem isFusionEquiv_refl (D : ZXDiagram) : IsFusionEquiv D D :=
  Relation.EqvGen.refl D

/-- `IsFusionEquiv` is symmetric. -/
theorem isFusionEquiv_symm {D₁ D₂ : ZXDiagram} (h : IsFusionEquiv D₁ D₂) :
    IsFusionEquiv D₂ D₁ :=
  Relation.EqvGen.symm _ _ h

/-- `IsFusionEquiv` is transitive. -/
theorem isFusionEquiv_trans {D₁ D₂ D₃ : ZXDiagram}
    (h1 : IsFusionEquiv D₁ D₂) (h2 : IsFusionEquiv D₂ D₃) : IsFusionEquiv D₁ D₃ :=
  Relation.EqvGen.trans _ _ _ h1 h2

/-- `IsZXIso` implies `IsFusionEquiv`. -/
theorem isFusionEquiv_of_isZXIso {D₁ D₂ : ZXDiagram} (h : IsZXIso D₁ D₂) :
    IsFusionEquiv D₁ D₂ :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- `IsFusionStep` implies `IsFusionEquiv`. -/
theorem isFusionEquiv_of_isFusionStep {D₁ D₂ : ZXDiagram} (h : IsFusionStep D₁ D₂) :
    IsFusionEquiv D₁ D₂ :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- `IsFusionEquiv` preserves the number of open inputs and outputs. -/
theorem isFusionEquiv_numIn_numOut {D₁ D₂ : ZXDiagram} (h : IsFusionEquiv D₁ D₂) :
    D₁.numIn = D₂.numIn ∧ D₁.numOut = D₂.numOut := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with ⟨hIn, hOut, _⟩ | ⟨hIn, hOut, _⟩ <;> exact ⟨hIn, hOut⟩
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩

private def sameColorRegAdj (D : ZXDiagram) (u v : D.Node) : Prop :=
  ∃ s₁ s₂ : Fin D.numSpiders, u = .spider s₁ ∧ v = .spider s₂ ∧ D.color s₁ = D.color s₂ ∧
    ∃ e : Fin D.numWires, D.wireKind e = .regular ∧
      ((D.src e = .spider s₁ ∧ D.tgt e = .spider s₂) ∨
       (D.src e = .spider s₂ ∧ D.tgt e = .spider s₁))

private theorem sameColorRegAdj_symm (D : ZXDiagram) {u v : D.Node}
    (h : sameColorRegAdj D u v) : sameColorRegAdj D v u := by
  obtain ⟨s₁, s₂, rfl, rfl, hcol, e, hreg, he⟩ := h
  exact ⟨s₂, s₁, rfl, rfl, hcol.symm, e, hreg, he.symm⟩

private def sameColorRegSetoid (D : ZXDiagram) : Setoid D.Node :=
  reflTransSetoid (sameColorRegAdj D) (sameColorRegAdj_symm D)

private noncomputable def quotientPathwidth (D : ZXDiagram) : ℕ :=
  let s := sameColorRegSetoid D
  let _ : Fintype (Quotient s) := fintypeQuot s
  fixedEndbagsPathwidth (quotientGraph D.signatureGraph s)
    (Quotient.mk s '' D.inputNodes) (Quotient.mk s '' D.outputNodes)

private theorem quotientPathwidth_le_pathwidth (D : ZXDiagram) :
    quotientPathwidth D ≤ D.pathwidth := by
  rw [ZXDiagram.pathwidth_eq]
  unfold quotientPathwidth
  refine fixedEndbagsPathwidth_quotient_le _ D.signatureGraph D.inputNodes D.outputNodes
    D.disjoint_inputNodes_outputNodes (sameColorRegAdj D) (sameColorRegAdj_symm D) ?_ rfl
  rintro x y ⟨s₁, s₂, rfl, rfl, _, e, _, he⟩
  refine ⟨(D.signatureGraph_adj_iff _ _).mpr ⟨e, he⟩, ?_, ?_, ?_, ?_⟩
  · intro h; obtain ⟨_, h'⟩ := (D.mem_inputNodes_iff _).mp h; cases h'
  · intro h; obtain ⟨_, h'⟩ := (D.mem_outputNodes_iff _).mp h; cases h'
  · intro h; obtain ⟨_, h'⟩ := (D.mem_inputNodes_iff _).mp h; cases h'
  · intro h; obtain ⟨_, h'⟩ := (D.mem_outputNodes_iff _).mp h; cases h'

private theorem quotientPathwidth_eq_pathwidth_of_hasNoAdjacentSameColor {D : ZXDiagram}
    (hno : D.HasNoAdjacentSameColor) : quotientPathwidth D = D.pathwidth := by
  rw [ZXDiagram.pathwidth_eq]
  unfold quotientPathwidth
  let s := sameColorRegSetoid D
  let _ : Fintype (Quotient s) := fintypeQuot s
  have hrel_eq : ∀ u v : D.Node, s.r u v ↔ u = v := by
    intro u v
    constructor
    · intro h
      cases h with
      | refl => rfl
      | tail _ hstep =>
        obtain ⟨s₁, s₂, _, _, hcol, e, hreg, he⟩ := hstep
        exact absurd hcol ((D.hasNoAdjacentSameColor_iff.mp hno) e s₁ s₂ he hreg)
    · rintro rfl; exact .refl
  let eqv : D.Node ≃ Quotient s :=
    Equiv.ofBijective (Quotient.mk s)
      ⟨fun _ _ h ↦ (hrel_eq _ _).mp (Quotient.exact h), Quotient.mk_surjective⟩
  let iso : D.signatureGraph ≃g quotientGraph D.signatureGraph s :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro a b
        constructor
        · rintro ⟨_, u, v, hu, hv, hadj⟩
          have hua : u = a := eqv.injective hu
          have hvb : v = b := eqv.injective hv
          rwa [← hua, ← hvb]
        · intro hadj
          exact ⟨eqv.injective.ne hadj.ne, a, b, rfl, rfl, hadj⟩ }
  exact (fixedEndbagsPathwidth_congr_iso iso D.disjoint_inputNodes_outputNodes
    (U₂ := Quotient.mk s '' D.inputNodes) (W₂ := Quotient.mk s '' D.outputNodes)
    (fun v ↦ ⟨fun ⟨u, hu, heq⟩ ↦ eqv.injective heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩)
    (fun v ↦ ⟨fun ⟨w, hw, heq⟩ ↦ eqv.injective heq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩)).symm

private theorem disjoint_quotient_in_out (D : ZXDiagram) :
    let s := sameColorRegSetoid D
    Disjoint (Quotient.mk s '' D.inputNodes) (Quotient.mk s '' D.outputNodes) := by
  intro s
  rw [Set.disjoint_left]
  rintro q ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
  obtain ⟨i, rfl⟩ := (D.mem_inputNodes_iff u).mp hu
  obtain ⟨o, rfl⟩ := (D.mem_outputNodes_iff v).mp hv
  have hrel : Relation.ReflTransGen (sameColorRegAdj D) (.output o) (.input i) :=
    Quotient.exact heq
  cases hrel using Relation.ReflTransGen.head_induction_on with
  | head hstep _ _ => obtain ⟨_, _, hcontra, _⟩ := hstep; cases hcontra

private theorem quotientPathwidth_eq_of_isZXIso {D₁ D₂ : ZXDiagram} (h : IsZXIso D₁ D₂) :
    quotientPathwidth D₁ = quotientPathwidth D₂ := by
  obtain ⟨hIn, hOut, σ, ω, hcol, _, hwire⟩ := h
  let φ : D₁.Node → D₂.Node := fun
    | .input i => .input (Fin.cast hIn i)
    | .spider s => .spider (σ s)
    | .output o => .output (Fin.cast hOut o)
  let φInv : D₂.Node → D₁.Node := fun
    | .input i => .input (Fin.cast hIn.symm i)
    | .spider s => .spider (σ.symm s)
    | .output o => .output (Fin.cast hOut.symm o)
  let eNode : D₁.Node ≃ D₂.Node :=
    { toFun := φ
      invFun := φInv
      left_inv := fun v ↦ by cases v <;> simp [φ, φInv]
      right_inv := fun v ↦ by cases v <;> simp [φ, φInv] }
  have hφ_inv : ∀ x, φ (φInv x) = x := eNode.right_inv
  have hinv_φ : ∀ u, φInv (φ u) = u := eNode.left_inv
  have hadj_iff : ∀ u v, D₁.signatureGraph.Adj u v ↔ D₂.signatureGraph.Adj (φ u) (φ v) := by
    intro u v
    rw [D₁.signatureGraph_adj_iff, D₂.signatureGraph_adj_iff]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨ω e, ?_⟩
      have hw := (hwire e).2
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw
      · exact hw.symm
    · rintro ⟨e₂, he⟩
      refine ⟨ω.symm e₂, ?_⟩
      have hw := (hwire (ω.symm e₂)).2
      rw [Equiv.apply_symm_apply] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨eNode.injective (h1.symm.trans h3), eNode.injective (h2.symm.trans h4)⟩
      · exact Or.inr ⟨eNode.injective (h1.symm.trans h3), eNode.injective (h2.symm.trans h4)⟩
      · exact Or.inr ⟨eNode.injective (h2.symm.trans h4), eNode.injective (h1.symm.trans h3)⟩
      · exact Or.inl ⟨eNode.injective (h2.symm.trans h4), eNode.injective (h1.symm.trans h3)⟩
  have hreg_iff : ∀ u v, sameColorRegAdj D₁ u v ↔ sameColorRegAdj D₂ (φ u) (φ v) := by
    intro u v
    constructor
    · rintro ⟨s₁, s₂, rfl, rfl, hc, e, hreg, he⟩
      refine ⟨σ s₁, σ s₂, rfl, rfl, by rw [hcol, hcol, hc], ω e, by rw [(hwire e).1, hreg], ?_⟩
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa [φ, h1, h2] using (hwire e).2
      · simpa [φ, h1, h2] using (hwire e).2.symm
    · rintro ⟨t₁, t₂, hu, hv, hc, e₂, hreg, he⟩
      have hu' : u = .spider (σ.symm t₁) := eNode.injective (by simp [eNode, φ, hu])
      have hv' : v = .spider (σ.symm t₂) := eNode.injective (by simp [eNode, φ, hv])
      subst hu'; subst hv'
      have hw := hwire (ω.symm e₂)
      rw [Equiv.apply_symm_apply] at hw
      refine ⟨σ.symm t₁, σ.symm t₂, rfl, rfl, ?_, ω.symm e₂, by rw [← hw.1, hreg], ?_⟩
      · have h1 := hcol (σ.symm t₁); have h2 := hcol (σ.symm t₂)
        simp only [Equiv.apply_symm_apply] at h1 h2; rw [← h1, ← h2, hc]
      · rcases hw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨eNode.injective (by simpa [eNode, φ] using h1.symm.trans h3),
            eNode.injective (by simpa [eNode, φ] using h2.symm.trans h4)⟩
        · exact Or.inr ⟨eNode.injective (by simpa [eNode, φ] using h1.symm.trans h3),
            eNode.injective (by simpa [eNode, φ] using h2.symm.trans h4)⟩
        · exact Or.inr ⟨eNode.injective (by simpa [eNode, φ] using h2.symm.trans h4),
            eNode.injective (by simpa [eNode, φ] using h1.symm.trans h3)⟩
        · exact Or.inl ⟨eNode.injective (by simpa [eNode, φ] using h2.symm.trans h4),
            eNode.injective (by simpa [eNode, φ] using h1.symm.trans h3)⟩
  let s₁ := sameColorRegSetoid D₁
  let s₂ := sameColorRegSetoid D₂
  let _ : Fintype (Quotient s₁) := fintypeQuot s₁
  let _ : Fintype (Quotient s₂) := fintypeQuot s₂
  have hrel_fwd : ∀ u v, s₁.r u v → s₂.r (φ u) (φ v) := by
    intro u v hrel
    induction hrel with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ((hreg_iff _ _).mp hstep)
  have hrel_bwd : ∀ x y, s₂.r x y → s₁.r (φInv x) (φInv y) := by
    intro x y hrel
    induction hrel with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine ih.tail ((hreg_iff _ _).mpr ?_)
      rwa [hφ_inv, hφ_inv]
  let eqQ : Quotient s₁ ≃ Quotient s₂ :=
    { toFun := Quotient.lift (fun u ↦ Quotient.mk s₂ (φ u))
        (fun _ _ h ↦ Quotient.sound (hrel_fwd _ _ h))
      invFun := Quotient.lift (fun x ↦ Quotient.mk s₁ (φInv x))
        (fun _ _ h ↦ Quotient.sound (hrel_bwd _ _ h))
      left_inv := fun q ↦ Quotient.inductionOn q fun u ↦ by
        change Quotient.mk s₁ (φInv (φ u)) = Quotient.mk s₁ u
        rw [hinv_φ]
      right_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        change Quotient.mk s₂ (φ (φInv x)) = Quotient.mk s₂ x
        rw [hφ_inv] }
  let isoQ : quotientGraph D₁.signatureGraph s₁ ≃g quotientGraph D₂.signatureGraph s₂ :=
    { toEquiv := eqQ
      map_rel_iff' := by
        intro q₁ q₂
        refine Quotient.inductionOn₂ q₁ q₂ fun a b ↦ ?_
        change (quotientGraph D₂.signatureGraph s₂).Adj (Quotient.mk s₂ (φ a))
            (Quotient.mk s₂ (φ b)) ↔
          (quotientGraph D₁.signatureGraph s₁).Adj (Quotient.mk s₁ a) (Quotient.mk s₁ b)
        have hne_iff : Quotient.mk s₂ (φ a) ≠ Quotient.mk s₂ (φ b) ↔
            Quotient.mk s₁ a ≠ Quotient.mk s₁ b :=
          ⟨fun h heq ↦ h (congrArg eqQ heq), fun h heq ↦ h (eqQ.injective heq)⟩
        constructor
        · rintro ⟨hne, u, v, hu, hv, hadj⟩
          refine ⟨hne_iff.mp hne, φInv u, φInv v, ?_, ?_, ?_⟩
          · exact eqQ.injective (by
              change Quotient.mk s₂ (φ (φInv u)) = Quotient.mk s₂ (φ a)
              rw [hφ_inv]; exact hu)
          · exact eqQ.injective (by
              change Quotient.mk s₂ (φ (φInv v)) = Quotient.mk s₂ (φ b)
              rw [hφ_inv]; exact hv)
          · exact (hadj_iff _ _).mpr (by rw [hφ_inv, hφ_inv]; exact hadj)
        · rintro ⟨hne, u, v, hu, hv, hadj⟩
          exact ⟨hne_iff.mpr hne, φ u, φ v, congrArg eqQ hu, congrArg eqQ hv,
            (hadj_iff _ _).mp hadj⟩ }
  unfold quotientPathwidth
  refine fixedEndbagsPathwidth_congr_iso isoQ (disjoint_quotient_in_out D₁)
    (U₂ := Quotient.mk s₂ '' D₂.inputNodes) (W₂ := Quotient.mk s₂ '' D₂.outputNodes) ?_ ?_
  · intro q; refine Quotient.inductionOn q fun u ↦ ?_
    change Quotient.mk s₂ (φ u) ∈ Quotient.mk s₂ '' D₂.inputNodes ↔
      Quotient.mk s₁ u ∈ Quotient.mk s₁ '' D₁.inputNodes
    constructor
    · rintro ⟨x, hx, heq⟩
      obtain ⟨i, rfl⟩ := (D₂.mem_inputNodes_iff x).mp hx
      refine ⟨.input (Fin.cast hIn.symm i), (D₁.mem_inputNodes_iff _).mpr ⟨_, rfl⟩,
        eqQ.injective ?_⟩
      simpa [eqQ, φ] using heq
    · rintro ⟨x, hx, heq⟩
      obtain ⟨i, rfl⟩ := (D₁.mem_inputNodes_iff x).mp hx
      exact ⟨.input (Fin.cast hIn i), (D₂.mem_inputNodes_iff _).mpr ⟨_, rfl⟩, congrArg eqQ heq⟩
  · intro q; refine Quotient.inductionOn q fun u ↦ ?_
    change Quotient.mk s₂ (φ u) ∈ Quotient.mk s₂ '' D₂.outputNodes ↔
      Quotient.mk s₁ u ∈ Quotient.mk s₁ '' D₁.outputNodes
    constructor
    · rintro ⟨x, hx, heq⟩
      obtain ⟨o, rfl⟩ := (D₂.mem_outputNodes_iff x).mp hx
      refine ⟨.output (Fin.cast hOut.symm o), (D₁.mem_outputNodes_iff _).mpr ⟨_, rfl⟩,
        eqQ.injective ?_⟩
      simpa [eqQ, φ] using heq
    · rintro ⟨x, hx, heq⟩
      obtain ⟨o, rfl⟩ := (D₁.mem_outputNodes_iff x).mp hx
      exact ⟨.output (Fin.cast hOut o), (D₂.mem_outputNodes_iff _).mpr ⟨_, rfl⟩, congrArg eqQ heq⟩

private theorem quotientPathwidth_eq_of_isFusionStep {D₁ D₂ : ZXDiagram} (h : IsFusionStep D₁ D₂) :
    quotientPathwidth D₁ = quotientPathwidth D₂ := by
  obtain ⟨hIn, hOut, t₁, t₂, hts, htcol, ⟨e₀, he₀reg, he₀end⟩, σ, _, hcol, _, ω, hwire⟩ := h
  let φ : D₁.Node → D₂.Node := fun
    | .input i => .input (Fin.cast hIn i)
    | .spider s => if h : s = t₂ then .spider (σ ⟨t₁, hts⟩) else .spider (σ ⟨s, h⟩)
    | .output o => .output (Fin.cast hOut o)
  let ψ : D₂.Node → D₁.Node := fun
    | .input i => .input (Fin.cast hIn.symm i)
    | .spider s => .spider (σ.symm s).1
    | .output o => .output (Fin.cast hOut.symm o)
  have hφψ : ∀ x : D₂.Node, φ (ψ x) = x := fun x ↦ by
    cases x with
    | input i => simp [φ, ψ]
    | spider s => simp [φ, ψ, (σ.symm s).2]
    | output o => simp [φ, ψ]
  have ht₁₂_adj : sameColorRegAdj D₁ (.spider t₁) (.spider t₂) :=
    ⟨t₁, t₂, rfl, rfl, htcol, e₀, he₀reg, he₀end⟩
  have hφ_eq_rel : ∀ a b : D₁.Node, φ a = φ b →
      Relation.ReflTransGen (sameColorRegAdj D₁) a b := by
    intro a b heq
    cases a <;> cases b <;> simp only [φ] at heq
    · have hi := Fin.cast_injective hIn (ZXNode.input.inj heq); subst hi; exact .refl
    · split_ifs at heq
    · cases heq
    · split_ifs at heq
    · split_ifs at heq with ha hb hb
      · subst ha; subst hb; exact .refl
      · subst ha
        have h1 := σ.injective (ZXNode.spider.inj heq)
        have h2 : t₁ = _ := congrArg Subtype.val h1
        dsimp only at h2
        rw [← h2]; exact .single (sameColorRegAdj_symm D₁ ht₁₂_adj)
      · subst hb
        have h1 := σ.injective (ZXNode.spider.inj heq)
        have h2 : _ = t₁ := congrArg Subtype.val h1
        dsimp only at h2
        rw [h2]; exact .single ht₁₂_adj
      · have h1 := σ.injective (ZXNode.spider.inj heq)
        have h2 := congrArg Subtype.val h1
        dsimp only at h2
        exact h2 ▸ .refl
    · split_ifs at heq
    · cases heq
    · split_ifs at heq
    · have ho := Fin.cast_injective hOut (ZXNode.output.inj heq); subst ho; exact .refl
  have hcolor_φ : ∀ s : Fin D₁.numSpiders,
      D₂.color (if h : s = t₂ then σ ⟨t₁, hts⟩ else σ ⟨s, h⟩) = D₁.color s := fun s ↦ by
    split_ifs with hs
    · subst hs; rw [hcol, htcol]
    · rw [hcol]
  let s₁ := sameColorRegSetoid D₁
  let s₂ := sameColorRegSetoid D₂
  let _ : Fintype (Quotient s₁) := fintypeQuot s₁
  let _ : Fintype (Quotient s₂) := fintypeQuot s₂
  have hrel_fwd : ∀ u v : D₁.Node, s₁.r u v → s₂.r (φ u) (φ v) := by
    intro u v hrel
    induction hrel with
    | refl => exact .refl
    | @tail u' v' _ hstep ih =>
      obtain ⟨a, b, ha, hb, hc, e, hreg, he⟩ := hstep
      subst ha; subst hb
      by_cases hφeq : φ (.spider a) = φ (.spider b)
      · exact hφeq ▸ ih
      · have hne : φ (D₁.src e) ≠ φ (D₁.tgt e) := by
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hφeq
          · rw [h1, h2]; exact Ne.symm hφeq
        have hw := hwire ⟨e, hne⟩
        refine ih.tail ⟨if h : a = t₂ then σ ⟨t₁, hts⟩ else σ ⟨a, h⟩,
          if h : b = t₂ then σ ⟨t₁, hts⟩ else σ ⟨b, h⟩, ?_, ?_, ?_, ω ⟨e, hne⟩,
          by rw [hw.1, hreg], ?_⟩
        · dsimp only [φ]; split_ifs <;> rfl
        · dsimp only [φ]; split_ifs <;> rfl
        · rw [hcolor_φ, hcolor_φ, hc]
        · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases ha' : a = t₂ <;> by_cases hb' : b = t₂ <;>
              simpa [φ, h1, h2, ha', hb'] using hw.2
          · by_cases ha' : a = t₂ <;> by_cases hb' : b = t₂ <;>
              simpa [φ, h1, h2, ha', hb'] using hw.2.symm
  have hrel_bwd : ∀ x y : D₂.Node, s₂.r x y → s₁.r (ψ x) (ψ y) := by
    intro x y hrel
    induction hrel with
    | refl => exact .refl
    | @tail u' v' _ hstep ih =>
      obtain ⟨a, b, ha, hb, hc, e₂, hreg, he⟩ := hstep
      subst ha; subst hb
      let e₁ := ω.symm e₂
      have hw := hwire e₁
      rw [Equiv.apply_symm_apply] at hw
      have hreg₁ : D₁.wireKind e₁.1 = .regular := by rw [← hw.1, hreg]
      have hnode_sp : ∀ (v : D₁.Node) (t : Fin D₂.numSpiders),
          φ v = .spider t → ∃ p : Fin D₁.numSpiders, v = .spider p := by
        intro v t hv; cases v with
        | input _ => cases hv
        | spider p => exact ⟨p, rfl⟩
        | output _ => cases hv
      have hsrc_sp : ∃ p₁ p₂ : Fin D₁.numSpiders,
          ((D₁.src e₁.1 = .spider p₁ ∧ D₁.tgt e₁.1 = .spider p₂) ∨
           (D₁.src e₁.1 = .spider p₂ ∧ D₁.tgt e₁.1 = .spider p₁)) ∧
          φ (.spider p₁) = .spider a ∧ φ (.spider p₂) = .spider b := by
        rcases hw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · obtain ⟨p₁, hp₁⟩ := hnode_sp _ a (h1.symm.trans h3)
          obtain ⟨p₂, hp₂⟩ := hnode_sp _ b (h2.symm.trans h4)
          exact ⟨p₁, p₂, Or.inl ⟨hp₁, hp₂⟩, hp₁ ▸ h1.symm.trans h3, hp₂ ▸ h2.symm.trans h4⟩
        · obtain ⟨p₁, hp₁⟩ := hnode_sp _ b (h1.symm.trans h3)
          obtain ⟨p₂, hp₂⟩ := hnode_sp _ a (h2.symm.trans h4)
          exact ⟨p₂, p₁, Or.inr ⟨hp₁, hp₂⟩, hp₂ ▸ h2.symm.trans h4, hp₁ ▸ h1.symm.trans h3⟩
        · obtain ⟨p₁, hp₁⟩ := hnode_sp _ a (h1.symm.trans h3)
          obtain ⟨p₂, hp₂⟩ := hnode_sp _ b (h2.symm.trans h4)
          exact ⟨p₁, p₂, Or.inr ⟨hp₂, hp₁⟩, hp₁ ▸ h1.symm.trans h3, hp₂ ▸ h2.symm.trans h4⟩
        · obtain ⟨p₂, hp₂⟩ := hnode_sp _ b (h1.symm.trans h3)
          obtain ⟨p₁, hp₁⟩ := hnode_sp _ a (h2.symm.trans h4)
          exact ⟨p₁, p₂, Or.inl ⟨hp₁, hp₂⟩, hp₁ ▸ h2.symm.trans h4, hp₂ ▸ h1.symm.trans h3⟩
      obtain ⟨p₁, p₂, hp_end, hp₁φ, hp₂φ⟩ := hsrc_sp
      have hp_col : D₁.color p₁ = D₁.color p₂ := by
        have h1 : (if h : p₁ = t₂ then σ ⟨t₁, hts⟩ else σ ⟨p₁, h⟩) = a := by
          by_cases h : p₁ = t₂ <;> simp only [φ, h, ↓reduceDIte] at hp₁φ ⊢ <;>
            exact ZXNode.spider.inj hp₁φ
        have h2 : (if h : p₂ = t₂ then σ ⟨t₁, hts⟩ else σ ⟨p₂, h⟩) = b := by
          by_cases h : p₂ = t₂ <;> simp only [φ, h, ↓reduceDIte] at hp₂φ ⊢ <;>
            exact ZXNode.spider.inj hp₂φ
        rw [← hcolor_φ p₁, ← hcolor_φ p₂, h1, h2, hc]
      have hmid : sameColorRegAdj D₁ (.spider p₁) (.spider p₂) :=
        ⟨p₁, p₂, rfl, rfl, hp_col, e₁.1, hreg₁, hp_end⟩
      have h1 : s₁.r (ψ (.spider a)) (.spider p₁) :=
        hφ_eq_rel _ _ ((hφψ (.spider a)).trans hp₁φ.symm)
      have h2 : s₁.r (.spider p₂) (ψ (.spider b)) :=
        hφ_eq_rel _ _ (hp₂φ.trans (hφψ (.spider b)).symm)
      exact ((ih.trans h1).tail hmid).trans h2
  let eqQ : Quotient s₁ ≃ Quotient s₂ :=
    { toFun := Quotient.lift (fun u ↦ Quotient.mk s₂ (φ u))
        (fun _ _ h ↦ Quotient.sound (hrel_fwd _ _ h))
      invFun := Quotient.lift (fun x ↦ Quotient.mk s₁ (ψ x))
        (fun _ _ h ↦ Quotient.sound (hrel_bwd _ _ h))
      left_inv := fun q ↦ Quotient.inductionOn q fun u ↦
        Quotient.sound (hφ_eq_rel (ψ (φ u)) u (hφψ (φ u)))
      right_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        change Quotient.mk s₂ (φ (ψ x)) = Quotient.mk s₂ x
        rw [hφψ] }
  let isoQ : quotientGraph D₁.signatureGraph s₁ ≃g quotientGraph D₂.signatureGraph s₂ :=
    { toEquiv := eqQ
      map_rel_iff' := by
        intro q₁ q₂
        refine Quotient.inductionOn₂ q₁ q₂ fun a b ↦ ?_
        change (quotientGraph D₂.signatureGraph s₂).Adj (Quotient.mk s₂ (φ a))
            (Quotient.mk s₂ (φ b)) ↔
          (quotientGraph D₁.signatureGraph s₁).Adj (Quotient.mk s₁ a) (Quotient.mk s₁ b)
        have hne_iff : Quotient.mk s₂ (φ a) ≠ Quotient.mk s₂ (φ b) ↔
            Quotient.mk s₁ a ≠ Quotient.mk s₁ b :=
          ⟨fun h heq ↦ h (congrArg eqQ heq), fun h heq ↦ h (eqQ.injective heq)⟩
        constructor
        · rintro ⟨hne, u, v, hu, hv, hadj⟩
          obtain ⟨e₂, he₂⟩ := (D₂.signatureGraph_adj_iff u v).mp hadj
          let e₁ := ω.symm e₂
          have hw := (hwire e₁).2
          rw [Equiv.apply_symm_apply] at hw
          refine ⟨hne_iff.mp hne, ?_⟩
          have hlift : ∀ p x, φ p = x → Quotient.mk s₂ x = Quotient.mk s₂ (φ a) →
              Quotient.mk s₁ p = Quotient.mk s₁ a := fun p x hpx hq ↦
            eqQ.injective (by change Quotient.mk s₂ (φ p) = Quotient.mk s₂ (φ a); rw [hpx, hq])
          have hliftb : ∀ p x, φ p = x → Quotient.mk s₂ x = Quotient.mk s₂ (φ b) →
              Quotient.mk s₁ p = Quotient.mk s₁ b := fun p x hpx hq ↦
            eqQ.injective (by change Quotient.mk s₂ (φ p) = Quotient.mk s₂ (φ b); rw [hpx, hq])
          have hadj₁ : D₁.signatureGraph.Adj (D₁.src e₁.1) (D₁.tgt e₁.1) :=
            (D₁.signatureGraph_adj_iff _ _).mpr ⟨e₁.1, Or.inl ⟨rfl, rfl⟩⟩
          rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact ⟨D₁.src e₁.1, D₁.tgt e₁.1, hlift _ u (h1.symm.trans h3) hu,
              hliftb _ v (h2.symm.trans h4) hv, hadj₁⟩
          · exact ⟨D₁.tgt e₁.1, D₁.src e₁.1, hlift _ u (h2.symm.trans h4) hu,
              hliftb _ v (h1.symm.trans h3) hv, hadj₁.symm⟩
          · exact ⟨D₁.tgt e₁.1, D₁.src e₁.1, hlift _ u (h1.symm.trans h3) hu,
              hliftb _ v (h2.symm.trans h4) hv, hadj₁.symm⟩
          · exact ⟨D₁.src e₁.1, D₁.tgt e₁.1, hlift _ u (h2.symm.trans h4) hu,
              hliftb _ v (h1.symm.trans h3) hv, hadj₁⟩
        · rintro ⟨hne, u, v, hu, hv, hadj⟩
          obtain ⟨e₁, he₁⟩ := (D₁.signatureGraph_adj_iff u v).mp hadj
          have hφne : φ u ≠ φ v := by
            intro heq
            apply hne
            rw [← hu, ← hv]
            exact Quotient.sound (hφ_eq_rel u v heq)
          have hne_e : φ (D₁.src e₁) ≠ φ (D₁.tgt e₁) := by
            rcases he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hφne
            · exact hφne.symm
          refine ⟨hne_iff.mpr hne, φ u, φ v, congrArg eqQ hu, congrArg eqQ hv, ?_⟩
          rw [D₂.signatureGraph_adj_iff]
          refine ⟨ω ⟨e₁, hne_e⟩, ?_⟩
          have hw := (hwire ⟨e₁, hne_e⟩).2
          rcases he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw
          · exact hw.symm }
  unfold quotientPathwidth
  refine fixedEndbagsPathwidth_congr_iso isoQ (disjoint_quotient_in_out D₁)
    (U₂ := Quotient.mk s₂ '' D₂.inputNodes) (W₂ := Quotient.mk s₂ '' D₂.outputNodes) ?_ ?_
  · intro q; refine Quotient.inductionOn q fun u ↦ ?_
    change Quotient.mk s₂ (φ u) ∈ Quotient.mk s₂ '' D₂.inputNodes ↔
      Quotient.mk s₁ u ∈ Quotient.mk s₁ '' D₁.inputNodes
    constructor
    · rintro ⟨x, hx, heq⟩
      obtain ⟨i, rfl⟩ := (D₂.mem_inputNodes_iff x).mp hx
      refine ⟨.input (Fin.cast hIn.symm i), (D₁.mem_inputNodes_iff _).mpr ⟨_, rfl⟩,
        eqQ.injective ?_⟩
      simpa [eqQ, φ] using heq
    · rintro ⟨x, hx, heq⟩
      obtain ⟨i, rfl⟩ := (D₁.mem_inputNodes_iff x).mp hx
      exact ⟨.input (Fin.cast hIn i), (D₂.mem_inputNodes_iff _).mpr ⟨_, rfl⟩, congrArg eqQ heq⟩
  · intro q; refine Quotient.inductionOn q fun u ↦ ?_
    change Quotient.mk s₂ (φ u) ∈ Quotient.mk s₂ '' D₂.outputNodes ↔
      Quotient.mk s₁ u ∈ Quotient.mk s₁ '' D₁.outputNodes
    constructor
    · rintro ⟨x, hx, heq⟩
      obtain ⟨o, rfl⟩ := (D₂.mem_outputNodes_iff x).mp hx
      refine ⟨.output (Fin.cast hOut.symm o), (D₁.mem_outputNodes_iff _).mpr ⟨_, rfl⟩,
        eqQ.injective ?_⟩
      simpa [eqQ, φ] using heq
    · rintro ⟨x, hx, heq⟩
      obtain ⟨o, rfl⟩ := (D₁.mem_outputNodes_iff x).mp hx
      exact ⟨.output (Fin.cast hOut o), (D₂.mem_outputNodes_iff _).mpr ⟨_, rfl⟩, congrArg eqQ heq⟩

/-- Spider fusion monotonicity: if `D` has no adjacent same-color spiders and `IsFusionEquiv D' D`,
then `D.pathwidth ≤ D'.pathwidth` (`main.tex:624-626`). -/
theorem pathwidth_le_of_isFusionEquiv {D D' : ZXDiagram}
    (hno : D.HasNoAdjacentSameColor) (heq : IsFusionEquiv D' D) :
    D.pathwidth ≤ D'.pathwidth := by
  have hq : ∀ {A B : ZXDiagram}, IsFusionEquiv A B → quotientPathwidth A = quotientPathwidth B := by
    intro A B h
    induction h with
    | rel _ _ hstep =>
      rcases hstep with hiso | hf
      · exact quotientPathwidth_eq_of_isZXIso hiso
      · exact quotientPathwidth_eq_of_isFusionStep hf
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  rw [← quotientPathwidth_eq_pathwidth_of_hasNoAdjacentSameColor hno, ← hq heq]
  exact quotientPathwidth_le_pathwidth D'

/-- For any ZX-diagram `D` and any fixed-endvertices ordering `f_m` of `G'_D`,
`D.pathwidth ≤ multiCutwidthOfOrdering D.mergedSignatureGraph f_m` (`main.tex:621-623`). -/
theorem pathwidth_le_multiCutwidth (D : ZXDiagram)
    (fm : VertexOrdering (ZXDiagram.MergedNode D.numSpiders))
    (hfix : IsFixedEndverticesOrdering .inputMerged .outputMerged fm) :
    D.pathwidth ≤ multiCutwidthOfOrdering D.mergedSignatureGraph fm := by
  classical
  rw [ZXDiagram.pathwidth_eq, fixedEndbagsPathwidth_le_iff D.disjoint_inputNodes_outputNodes]
  have hfix' := isFixedEndverticesOrdering_iff.mp hfix
  let key : D.Node → ℕ := fun
    | .input i => i.1
    | .spider s => D.numIn + (fm (.spider s)).1
    | .output o => D.numIn + Fintype.card (ZXDiagram.MergedNode D.numSpiders) + o.1
  have hkey_inj : Function.Injective key := by
    intro a b heq
    cases a <;> cases b <;> dsimp [key] at heq
    · exact congrArg ZXNode.input (Fin.ext heq)
    · have := (‹Fin D.numIn›).isLt; omega
    · have := (‹Fin D.numIn›).isLt; omega
    · have := (‹Fin D.numIn›).isLt; omega
    · rename_i s₁ s₂
      have hfm : fm (.spider s₁) = fm (.spider s₂) := Fin.ext (by omega)
      exact congrArg ZXNode.spider (ZXDiagram.MergedNode.spider.inj (fm.injective hfm))
    · have := (fm (.spider ‹_›)).isLt; omega
    · have := (‹Fin D.numIn›).isLt; omega
    · have := (fm (.spider ‹_›)).isLt; omega
    · exact congrArg ZXNode.output (Fin.ext (by omega))
  obtain ⟨f, hf_mono⟩ := exists_vertexOrdering_monotone key
  have hf_lt : ∀ a b : D.Node, f a < f b ↔ key a < key b := by
    intro a b; constructor
    · intro hlt; by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
      · exact not_lt_of_gt hlt (hf_mono b a hgt)
      · exact lt_irrefl _ (hkey_inj heq ▸ hlt)
    · exact fun hlt ↦ hf_mono a b hlt
  have hf_le : ∀ a b : D.Node, f a ≤ f b ↔ key a ≤ key b := fun a b ↦ by
    rw [← not_lt, ← not_lt, hf_lt]
  have hfm_in : ∀ s : Fin D.numSpiders, fm .inputMerged < fm (.spider s) := fun s ↦
    lt_of_le_of_ne (hfix' (.spider s)).1 (fm.injective.ne (fun h ↦ by cases h))
  have hfm_out : ∀ s : Fin D.numSpiders, fm (.spider s) < fm .outputMerged := fun s ↦
    lt_of_le_of_ne (hfix' (.spider s)).2 (fm.injective.ne (fun h ↦ by cases h))
  have hfm_io : fm .inputMerged < fm .outputMerged :=
    lt_of_le_of_ne (hfix' .outputMerged).1 (fm.injective.ne (fun h ↦ by cases h))
  refine ⟨f, isFixedEndbagsOrdering_iff.mpr ⟨?_, ?_, ?_⟩, pathwidthOfOrdering_le_iff.mpr fun v ↦ ?_⟩
  · intro u hu v hvI hvO
    obtain ⟨i, rfl⟩ := (D.mem_inputNodes_iff u).mp hu
    rw [hf_lt]
    cases v with
    | input j => exact absurd ((D.mem_inputNodes_iff _).mpr ⟨j, rfl⟩) hvI
    | spider s => dsimp [key]; have := i.isLt; omega
    | output o => exact absurd ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩) hvO
  · intro v hvI hvO w hw
    obtain ⟨o, rfl⟩ := (D.mem_outputNodes_iff w).mp hw
    rw [hf_lt]
    cases v with
    | input j => exact absurd ((D.mem_inputNodes_iff _).mpr ⟨j, rfl⟩) hvI
    | spider s => dsimp [key]; have := (fm (.spider s)).isLt; omega
    | output o' => exact absurd ((D.mem_outputNodes_iff _).mpr ⟨o', rfl⟩) hvO
  · intro u hu w hw
    obtain ⟨i, rfl⟩ := (D.mem_inputNodes_iff u).mp hu
    obtain ⟨o, rfl⟩ := (D.mem_outputNodes_iff w).mp hw
    rw [hf_lt]; dsimp [key]; have := i.isLt; omega
  · have hbound_at : ∀ vm : ZXDiagram.MergedNode D.numSpiders,
        (∀ u w : D.Node, f u ≤ f v → f v < f w → D.signatureGraph.Adj u w →
          (fm (D.mergeNode u) ≤ fm vm ∧ fm vm < fm (D.mergeNode w))) →
        pathwidthAt D.signatureGraph f v ≤ multiCutwidthAt D.mergedSignatureGraph fm vm := by
      intro vm hmap
      rw [pathwidthAt_eq_card, multiCutwidthAt_eq_sum]
      let S := Finset.univ.filter fun u : D.Node ↦
        f u ≤ f v ∧ ∃ w : D.Node, f v < f w ∧ D.signatureGraph.Adj u w
      let T := Finset.univ.filter fun e : Fin D.numWires ↦
        D.mergedSignatureGraph.edgeCrosses fm vm e
      have hT : ∑ e : Fin D.numWires,
          (if D.mergedSignatureGraph.edgeCrosses fm vm e then 1 else 0) = T.card := by
        simp [T, Finset.sum_boole]
      rw [hT]
      have hex_wire : ∀ u ∈ S, ∃ e : Fin D.numWires,
          ∃ w : D.Node, f v < f w ∧
            ((D.src e = u ∧ D.tgt e = w) ∨ (D.src e = w ∧ D.tgt e = u)) := by
        intro u hu
        obtain ⟨_, w, hvw, hadj⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨e, he⟩ := (D.signatureGraph_adj_iff u w).mp hadj
        exact ⟨e, w, hvw, he⟩
      by_cases hS : S.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hS
        obtain ⟨e₀, _⟩ := hex_wire u₀ hu₀
        let pick : D.Node → Fin D.numWires := fun u ↦
          if hu : u ∈ S then Classical.choose (hex_wire u hu) else e₀
        refine Finset.card_le_card_of_injOn pick ?_ ?_
        · intro u hu
          have huS : u ∈ S := hu
          simp only [pick, huS, ↓reduceDIte, Finset.mem_coe, T, Finset.mem_filter,
            Finset.mem_univ, true_and, MultiGraph.edgeCrosses_iff,
            D.mergedSignatureGraph_src, D.mergedSignatureGraph_tgt]
          obtain ⟨w, hvw, he⟩ := Classical.choose_spec (hex_wire u huS)
          have hu_le : f u ≤ f v := (Finset.mem_filter.mp huS).2.1
          have hadj : D.signatureGraph.Adj u w :=
            (D.signatureGraph_adj_iff u w).mpr ⟨Classical.choose (hex_wire u huS), he⟩
          have hm := hmap u w hu_le hvw hadj
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [h1]; exact hm.1, by rw [h2]; exact hm.2⟩
          · exact Or.inr ⟨by rw [h2]; exact hm.1, by rw [h1]; exact hm.2⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          have hu₁S : u₁ ∈ S := hu₁
          have hu₂S : u₂ ∈ S := hu₂
          simp only [pick, hu₁S, hu₂S, ↓reduceDIte] at heq
          obtain ⟨w₁, hvw₁, he₁⟩ := Classical.choose_spec (hex_wire u₁ hu₁S)
          obtain ⟨w₂, hvw₂, he₂⟩ := Classical.choose_spec (hex_wire u₂ hu₂S)
          rw [heq] at he₁
          have hu₁_le : f u₁ ≤ f v := (Finset.mem_filter.mp hu₁S).2.1
          have hu₂_le : f u₂ ≤ f v := (Finset.mem_filter.mp hu₂S).2.1
          rcases he₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases he₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact h1a.symm.trans h2a
          · exact absurd (h1a.symm.trans h2a ▸ hu₁_le) (not_le_of_gt hvw₂)
          · exact absurd (h1b.symm.trans h2b ▸ hu₁_le) (not_le_of_gt hvw₂)
          · exact h1b.symm.trans h2b
      · change S.card ≤ T.card
        rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
        exact Nat.zero_le _
    cases v with
    | input i =>
      refine (hbound_at .inputMerged ?_).trans (multiCutwidthAt_le_multiCutwidthOfOrdering _ _ _)
      intro u w huv hvw hadj
      rw [hf_le] at huv; rw [hf_lt] at hvw
      have hu_in : ∃ i', u = .input i' := by
        cases u with
        | input i' => exact ⟨i', rfl⟩
        | spider s => dsimp [key] at huv; have := i.isLt; omega
        | output o => dsimp [key] at huv; have := i.isLt; omega
      obtain ⟨i', rfl⟩ := hu_in
      rw [D.mergeNode_input]
      refine ⟨le_rfl, ?_⟩
      cases w with
      | input j =>
        obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (D.signatureGraph_adj_iff _ _).mp hadj
        · exact absurd ⟨h1, h2⟩ (D.no_in_in e i' j)
        · exact absurd ⟨h1, h2⟩ (D.no_in_in e j i')
      | spider s => rw [D.mergeNode_spider]; exact hfm_in s
      | output o => rw [D.mergeNode_output]; exact hfm_io
    | spider s =>
      refine (hbound_at (.spider s) ?_).trans (multiCutwidthAt_le_multiCutwidthOfOrdering _ _ _)
      intro u w huv hvw _
      rw [hf_le] at huv; rw [hf_lt] at hvw
      constructor
      · cases u with
        | input i => rw [D.mergeNode_input]; exact (hfm_in s).le
        | spider s' =>
          rw [D.mergeNode_spider]; dsimp [key] at huv; exact Fin.le_def.mpr (by omega)
        | output o => dsimp [key] at huv; have := (fm (.spider s)).isLt; omega
      · cases w with
        | input i => dsimp [key] at hvw; have := i.isLt; omega
        | spider s' =>
          rw [D.mergeNode_spider]; dsimp [key] at hvw; exact Fin.lt_def.mpr (by omega)
        | output o => rw [D.mergeNode_output]; exact hfm_out s
    | output o =>
      have hcard_ge : 2 ≤ Fintype.card (ZXDiagram.MergedNode D.numSpiders) := by
        have hne : (ZXDiagram.MergedNode.inputMerged : ZXDiagram.MergedNode D.numSpiders) ≠
            .outputMerged := fun h ↦ by cases h
        exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
      have hfm_out_eq : (fm .outputMerged).1 =
          Fintype.card (ZXDiagram.MergedNode D.numSpiders) - 1 := by
        have h1 := (hfix' (fm.symm ⟨Fintype.card (ZXDiagram.MergedNode D.numSpiders) - 1,
          by omega⟩)).2
        rw [Equiv.apply_symm_apply] at h1
        have h1' : Fintype.card (ZXDiagram.MergedNode D.numSpiders) - 1 ≤ (fm .outputMerged).1 := h1
        have hlt := (fm .outputMerged).isLt; omega
      let vprev : ZXDiagram.MergedNode D.numSpiders :=
        fm.symm ⟨Fintype.card (ZXDiagram.MergedNode D.numSpiders) - 2, by omega⟩
      have hvprev : (fm vprev).1 = Fintype.card (ZXDiagram.MergedNode D.numSpiders) - 2 := by
        simp [vprev]
      refine (hbound_at vprev ?_).trans (multiCutwidthAt_le_multiCutwidthOfOrdering _ _ _)
      intro u w _ hvw hadj
      rw [hf_lt] at hvw
      have hw_out : ∃ o', w = .output o' := by
        cases w with
        | input i => dsimp [key] at hvw; have := i.isLt; omega
        | spider s => dsimp [key] at hvw; have := (fm (.spider s)).isLt; omega
        | output o' => exact ⟨o', rfl⟩
      obtain ⟨o', rfl⟩ := hw_out
      rw [D.mergeNode_output]
      refine ⟨?_, Fin.lt_def.mpr (by omega)⟩
      cases u with
      | input i =>
        rw [D.mergeNode_input]
        have hne : fm .inputMerged ≠ fm .outputMerged := fm.injective.ne (fun h ↦ by cases h)
        have hlt : (fm .inputMerged).1 < (fm .outputMerged).1 :=
          lt_of_le_of_ne (Fin.le_def.mp (hfix' .outputMerged).1) (fun h ↦ hne (Fin.ext h))
        exact Fin.le_def.mpr (by omega)
      | spider s =>
        rw [D.mergeNode_spider]
        have hlt : (fm (.spider s)).1 < (fm .outputMerged).1 := Fin.lt_def.mp (hfm_out s)
        exact Fin.le_def.mpr (by omega)
      | output o'' =>
        obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (D.signatureGraph_adj_iff _ _).mp hadj
        · exact absurd ⟨h1, h2⟩ (D.no_out_out e o'' o')
        · exact absurd ⟨h1, h2⟩ (D.no_out_out e o' o'')

/-- Every 2D no-vertical-wire layout `L` of `D` has `D.pathwidth ≤ L.maxVerticalCut`. -/
theorem pathwidth_le_maxVerticalCut {D : ZXDiagram} (L : ZXLayout D) :
    D.pathwidth ≤ L.maxVerticalCut := by
  obtain ⟨fm, hfix, hcw⟩ := L.exists_fixedEndverticesOrdering_le_maxVerticalCut
  exact (pathwidth_le_multiCutwidth D fm hfix).trans hcw

/-- **Theorem 4 (`\label{thm:pathwidth_lower_bound}`, `main.tex:611-628`)**:
Let `D` be a ZX-diagram in which no two spiders of the same color are connected by a regular wire,
and let `D'` be any ZX-diagram equivalent to `D` under the spider fusion rule (and diagram
isomorphism). Then every 2D no-vertical-wire layout `L'` of `D'` satisfies
`D.pathwidth ≤ L'.maxVerticalCut`. -/
theorem pathwidth_lower_bound {D D' : ZXDiagram}
    (hno : D.HasNoAdjacentSameColor) (heq : IsFusionEquiv D' D) (L' : ZXLayout D') :
    D.pathwidth ≤ L'.maxVerticalCut :=
  (pathwidth_le_of_isFusionEquiv hno heq).trans (pathwidth_le_maxVerticalCut L')

/-- For every ZX-diagram `D`, the number of open inputs is at most `D.pathwidth` (every input port
has degree 1 and connects to a non-input vertex). -/
theorem numIn_le_pathwidth (D : ZXDiagram) : D.numIn ≤ D.pathwidth := by
  classical
  rw [ZXDiagram.pathwidth_eq]
  obtain ⟨f, hfix, hpw⟩ := exists_fixedEndbagsPathwidth_eq (G := D.signatureGraph)
    D.disjoint_inputNodes_outputNodes
  rw [← hpw]
  by_cases h0 : D.numIn = 0
  · omega
  · obtain ⟨h1, _, h3⟩ := isFixedEndbagsOrdering_iff.mp hfix
    let ins : Finset D.Node := Finset.univ.image ZXNode.input
    have hins_ne : ins.Nonempty :=
      ⟨.input ⟨0, by omega⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨v_last, hv_mem, hv_max⟩ := Finset.exists_max_image ins f hins_ne
    obtain ⟨i_last, _, rfl⟩ := Finset.mem_image.mp hv_mem
    refine le_trans ?_ (pathwidthAt_le_pathwidthOfOrdering D.signatureGraph f (.input i_last))
    rw [pathwidthAt_eq_card]
    have hcard_ins : ins.card = D.numIn := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ ZXNode.input.inj h), Finset.card_univ,
        Fintype.card_fin]
    calc D.numIn = ins.card := hcard_ins.symm
      _ ≤ _ := Finset.card_le_card fun u hu ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hv_max (.input i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), ?_⟩
    obtain ⟨e, he, _⟩ := D.input_deg_one i
    have hnb : ∃ w : D.Node, D.signatureGraph.Adj (.input i) w ∧ ∀ j, w ≠ .input j := by
      rcases he with hsrc | htgt
      · refine ⟨D.tgt e, (D.signatureGraph_adj_iff _ _).mpr ⟨e, Or.inl ⟨hsrc, rfl⟩⟩, fun j hj ↦
          D.no_in_in e i j ⟨hsrc, hj⟩⟩
      · refine ⟨D.src e, (D.signatureGraph_adj_iff _ _).mpr ⟨e, Or.inr ⟨rfl, htgt⟩⟩, fun j hj ↦
          D.no_in_in e j i ⟨hj, htgt⟩⟩
    obtain ⟨w, hadj, hw_not_in⟩ := hnb
    refine ⟨w, ?_, hadj⟩
    cases w with
    | input j => exact absurd rfl (hw_not_in j)
    | spider s =>
      exact h1 (.input i_last) ((D.mem_inputNodes_iff _).mpr ⟨i_last, rfl⟩) (.spider s)
        (fun h ↦ by obtain ⟨_, h'⟩ := (D.mem_inputNodes_iff _).mp h; cases h')
        (fun h ↦ by obtain ⟨_, h'⟩ := (D.mem_outputNodes_iff _).mp h; cases h')
    | output o =>
      exact h3 (.input i_last) ((D.mem_inputNodes_iff _).mpr ⟨i_last, rfl⟩) (.output o)
        ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩)

/-- Every 2D no-vertical-wire layout `L` of `D` crosses at least `D.numOut` wires immediately before
the right boundary `x = L.width`. -/
theorem numOut_le_maxVerticalCut {D : ZXDiagram} (L : ZXLayout D) :
    D.numOut ≤ L.maxVerticalCut := by
  classical
  have hc : L.width - 1 < L.width := by have := L.width_pos; omega
  refine le_trans ?_ (L.verticalCutCount_le_maxVerticalCut hc)
  rw [L.verticalCutCount_eq_sum]
  let pickE : Fin D.numOut → Fin D.numWires := fun o ↦ Classical.choose (D.output_deg_one o)
  have hpick_spec : ∀ o : Fin D.numOut,
      D.src (pickE o) = .output o ∨ D.tgt (pickE o) = .output o :=
    fun o ↦ (Classical.choose_spec (D.output_deg_one o)).1
  have hpick_inj : Function.Injective pickE := by
    intro o₁ o₂ heq
    have h1 := hpick_spec o₁
    have h2 := hpick_spec o₂
    rw [heq] at h1
    rcases h1 with hs1 | ht1 <;> rcases h2 with hs2 | ht2
    · exact ZXNode.output.inj (hs1.symm.trans hs2)
    · exact absurd ⟨hs1, ht2⟩ (D.no_out_out (pickE o₂) o₁ o₂)
    · exact absurd ⟨hs2, ht1⟩ (D.no_out_out (pickE o₂) o₂ o₁)
    · exact ZXNode.output.inj (ht1.symm.trans ht2)
  have hcross : ∀ o : Fin D.numOut, 1 ≤ segCrossCount (L.wirePath (pickE o)) (L.width - 1) := by
    intro o
    have hne_out : ∀ v : D.Node, (∀ o', v ≠ .output o') → L.xCoord v < L.width := fun v hv ↦ by
      cases v with
      | input i => rw [L.input_x]; exact L.width_pos
      | spider s => exact L.spider_x_lt s
      | output o' => exact absurd rfl (hv o')
    rcases hpick_spec o with hsrc | htgt
    · have ht_lt : L.xCoord (D.tgt (pickE o)) < L.width :=
        hne_out _ fun o' ho' ↦ D.no_out_out _ o o' ⟨hsrc, ho'⟩
      have hs_eq : L.xCoord (D.src (pickE o)) = L.width := by rw [hsrc, L.output_x]
      exact segCrossCount_ge_one_of_between (L.wirePath_head _) (L.wirePath_last _)
        (by rw [hs_eq]; omega) (by rw [hs_eq]; omega)
    · have hs_lt : L.xCoord (D.src (pickE o)) < L.width :=
        hne_out _ fun o' ho' ↦ D.no_out_out _ o' o ⟨ho', htgt⟩
      have ht_eq : L.xCoord (D.tgt (pickE o)) = L.width := by rw [htgt, L.output_x]
      exact segCrossCount_ge_one_of_between (L.wirePath_head _) (L.wirePath_last _)
        (by rw [ht_eq]; omega) (by rw [ht_eq]; omega)
  calc D.numOut = (Finset.univ : Finset (Fin D.numOut)).card := by simp
    _ = ∑ _o : Fin D.numOut, (1 : ℕ) := by simp
    _ ≤ ∑ o : Fin D.numOut, segCrossCount (L.wirePath (pickE o)) (L.width - 1) :=
        Finset.sum_le_sum fun o _ ↦ hcross o
    _ = ∑ e ∈ Finset.univ.image pickE, segCrossCount (L.wirePath e) (L.width - 1) :=
        (Finset.sum_image (f := fun e ↦ segCrossCount (L.wirePath e) (L.width - 1))
          fun _ _ _ _ h ↦ hpick_inj h).symm
    _ ≤ ∑ e : Fin D.numWires, segCrossCount (L.wirePath e) (L.width - 1) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

end FusionAndLowerBound

end Papers.arxiv_2407_10171
