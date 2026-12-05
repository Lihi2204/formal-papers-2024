module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tan's Stable Half-Matching Algorithm for Multigraphs and Meta-Algorithm Projection

Formalizes:
1. **Tan (1991) / Cechlárová–Fleiner (2005)** (`exists_stable_halfMatching`, `tanHalfMatching`,
   cited at `main.tex:294-295, 315`): every finite strict stable roommates instance on a loopless
   multigraph admits a stable half-matching, constructed via Irving/Tan Phase 1 (proposal-rejection
   table reduction) followed by Phase 2 (non-singular rotation elimination, handling parallel edges
   and self-dual rotations).
2. **Meta-Algorithm Copy Multigraph & Projection** (`copyMultigraph`, `metaProjection`,
   `main.tex:305-321`): lifting a multigraph `G` to a parallel-copy multigraph `G'` and projecting
   any half-matching `M'` of `G'` back to a half-matching `M` of `G` with identical vertex loads,
   saturation, and total size, together with the strict-stability domination lemma
   `StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint`.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v w

/-! ### Strict-Preference Table Reduction (Tan 1991 / Cechlárová–Fleiner 2005) -/

section TanAlgorithm

variable {V : Type u} {E : Type v}

/-- Surviving edges of `S` incident to vertex `u`. -/
noncomputable def survInc (I : StrictRoommatesInstance V E) (S : Finset E) (u : V) :
    Finset E := by
  classical
  exact S.filter fun e => I.graph.Inc e u

theorem mem_survInc {I : StrictRoommatesInstance V E} {S : Finset E} {u : V} {e : E} :
    e ∈ survInc I S u ↔ e ∈ S ∧ I.graph.Inc e u := by
  classical
  simp [survInc]

/-- `e` is the most preferred surviving incident edge of `u` in `S`. -/
@[expose] def IsFirst (I : StrictRoommatesInstance V E) (S : Finset E) (u : V) (e : E) : Prop :=
  e ∈ S ∧ I.graph.Inc e u ∧ ∀ g ∈ S, I.graph.Inc g u → I.pref u g ≤ I.pref u e

/-- `e` is the least preferred surviving incident edge of `u` in `S`. -/
@[expose] def IsLast (I : StrictRoommatesInstance V E) (S : Finset E) (u : V) (e : E) : Prop :=
  e ∈ S ∧ I.graph.Inc e u ∧ ∀ g ∈ S, I.graph.Inc g u → I.pref u e ≤ I.pref u g

/-- `e` is the second most preferred surviving incident edge of `u` in `S`. -/
@[expose] def IsSecond (I : StrictRoommatesInstance V E) (S : Finset E) (u : V) (e : E) : Prop :=
  e ∈ S ∧ I.graph.Inc e u ∧
    (∃ f, IsFirst I S u f ∧ f ≠ e) ∧
    ∀ g ∈ S, I.graph.Inc g u → ¬ IsFirst I S u g → I.pref u g ≤ I.pref u e

theorem isFirst_unique {I : StrictRoommatesInstance V E} {S : Finset E} {u : V} {e₁ e₂ : E}
    (h₁ : IsFirst I S u e₁) (h₂ : IsFirst I S u e₂) : e₁ = e₂ := by
  by_contra hne
  have h12 := h₂.2.2 e₁ h₁.1 h₁.2.1
  have h21 := h₁.2.2 e₂ h₂.1 h₂.2.1
  exact I.pref_strict u e₁ e₂ h₁.2.1 h₂.2.1 hne (le_antisymm h12 h21)

theorem isLast_unique {I : StrictRoommatesInstance V E} {S : Finset E} {u : V} {e₁ e₂ : E}
    (h₁ : IsLast I S u e₁) (h₂ : IsLast I S u e₂) : e₁ = e₂ := by
  by_contra hne
  have h12 := h₁.2.2 e₂ h₂.1 h₂.2.1
  have h21 := h₂.2.2 e₁ h₁.1 h₁.2.1
  exact I.pref_strict u e₁ e₂ h₁.2.1 h₂.2.1 hne (le_antisymm h12 h21)

theorem isSecond_unique {I : StrictRoommatesInstance V E} {S : Finset E} {u : V} {e₁ e₂ : E}
    (h₁ : IsSecond I S u e₁) (h₂ : IsSecond I S u e₂) : e₁ = e₂ := by
  by_contra hne
  have hn1 : ¬ IsFirst I S u e₁ := by
    obtain ⟨f, hf, hfe⟩ := h₁.2.2.1
    intro hf1; exact hfe (isFirst_unique hf hf1)
  have hn2 : ¬ IsFirst I S u e₂ := by
    obtain ⟨f, hf, hfe⟩ := h₂.2.2.1
    intro hf2; exact hfe (isFirst_unique hf hf2)
  have h12 := h₂.2.2.2 e₁ h₁.1 h₁.2.1 hn1
  have h21 := h₁.2.2.2 e₂ h₂.1 h₂.2.1 hn2
  exact I.pref_strict u e₁ e₂ h₁.2.1 h₂.2.1 hne (le_antisymm h12 h21)

private lemma isFirst_lt_of_ne {I : StrictRoommatesInstance V E} {S : Finset E} {u : V} {e g : E}
    (he : IsFirst I S u e) (hgS : g ∈ S) (hgu : I.graph.Inc g u) (hne : g ≠ e) :
    I.pref u g < I.pref u e :=
  lt_of_le_of_ne (he.2.2 g hgS hgu) (I.pref_strict u g e hgu he.2.1 hne)

private lemma isLast_lt_of_ne {I : StrictRoommatesInstance V E} {S : Finset E} {u : V} {e g : E}
    (he : IsLast I S u e) (hgS : g ∈ S) (hgu : I.graph.Inc g u) (hne : e ≠ g) :
    I.pref u e < I.pref u g :=
  lt_of_le_of_ne (he.2.2 g hgS hgu) (I.pref_strict u e g he.2.1 hgu hne)

private lemma exists_isFirst {I : StrictRoommatesInstance V E} {S : Finset E} {u : V}
    (hne : (survInc I S u).Nonempty) : ∃ e, IsFirst I S u e := by
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image (survInc I S u) (I.pref u) hne
  have hmem := mem_survInc.mp he
  exact ⟨e, hmem.1, hmem.2, fun g hgS hgu => hmax g (mem_survInc.mpr ⟨hgS, hgu⟩)⟩

private lemma exists_isLast {I : StrictRoommatesInstance V E} {S : Finset E} {u : V}
    (hne : (survInc I S u).Nonempty) : ∃ e, IsLast I S u e := by
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image (survInc I S u) (I.pref u) hne
  have hmem := mem_survInc.mp he
  exact ⟨e, hmem.1, hmem.2, fun g hgS hgu => hmin g (mem_survInc.mpr ⟨hgS, hgu⟩)⟩

private lemma exists_isSecond {I : StrictRoommatesInstance V E} {S : Finset E} {u : V}
    (h2 : 2 ≤ (survInc I S u).card) : ∃ e, IsSecond I S u e := by
  classical
  have hne : (survInc I S u).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨f, hf⟩ := exists_isFirst hne
  have hf_mem : f ∈ survInc I S u := mem_survInc.mpr ⟨hf.1, hf.2.1⟩
  have herase_ne : ((survInc I S u).erase f).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hf_mem]
    omega
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image ((survInc I S u).erase f) (I.pref u) herase_ne
  obtain ⟨hne_ef, he_mem⟩ := Finset.mem_erase.mp he
  have hem := mem_survInc.mp he_mem
  refine ⟨e, hem.1, hem.2, ⟨f, hf, hne_ef.symm⟩, fun g hgS hgu hng => ?_⟩
  have hne_gf : g ≠ f := fun h => hng (h ▸ hf)
  exact hmax g (Finset.mem_erase.mpr ⟨hne_gf, mem_survInc.mpr ⟨hgS, hgu⟩⟩)

/-- Phase-1 domination invariant: every deleted edge `e ∉ S` is strictly dominated at one of its
endpoints by the `first` surviving edge of some neighbor. -/
@[expose] def DomByFirst (I : StrictRoommatesInstance V E) (S : Finset E) : Prop :=
  ∀ e u w, I.graph.IsLink e u w → e ∉ S →
    (∃ x f, I.graph.IsLink f x u ∧ IsFirst I S x f ∧ I.pref u e < I.pref u f) ∨
    (∃ x f, I.graph.IsLink f x w ∧ IsFirst I S x f ∧ I.pref w e < I.pref w f)

/-- First-Last symmetry property of a reduced table `S`: every vertex's best surviving edge is
its partner's worst surviving edge. -/
@[expose] def FirstLast (I : StrictRoommatesInstance V E) (S : Finset E) : Prop :=
  ∀ e u w, I.graph.IsLink e u w → IsFirst I S u e → IsLast I S w e

/-- Domination invariant for Phase 2: every deleted edge `e ∉ S` is strictly worse than the `last`
surviving edge of at least one endpoint. -/
@[expose] def DomDeleted (I : StrictRoommatesInstance V E) (S : Finset E) : Prop :=
  ∀ e u w, I.graph.IsLink e u w → e ∉ S →
    (∃ f, IsLast I S u f ∧ I.pref u e < I.pref u f) ∨
    (∃ f, IsLast I S w f ∧ I.pref w e < I.pref w f)

/-- Once `FirstLast` holds, `DomByFirst` immediately upgrades to `DomDeleted`. -/
theorem domDeleted_of_firstLast_domByFirst {I : StrictRoommatesInstance V E} {S : Finset E}
    (hfl : FirstLast I S) (hdom : DomByFirst I S) : DomDeleted I S := by
  intro e u w hlink he
  rcases hdom e u w hlink he with ⟨x, f, hfx, hxf, hlt⟩ | ⟨x, f, hfx, hxf, hlt⟩
  · exact Or.inl ⟨f, hfl f x u hfx hxf, hlt⟩
  · exact Or.inr ⟨f, hfl f x w hfx hxf, hlt⟩

/-- Single Phase-1 deletion step: erasing any surviving edge `f₀` strictly worse at `w₀` than
some neighbor `x₀`'s first surviving edge `e₀ = (x₀, w₀)` strictly decreases `S.card` and preserves
`DomByFirst`. -/
theorem tanPhase1_erase_step [DecidableEq E] {I : StrictRoommatesInstance V E} {S : Finset E}
    (hdom : DomByFirst I S) {e₀ f₀ : E} {x₀ w₀ : V}
    (hlink0 : I.graph.IsLink e₀ x₀ w₀) (hx0_first : IsFirst I S x₀ e₀)
    (hf0S : f₀ ∈ S) (hf0w0 : I.graph.Inc f₀ w₀) (hf0_lt : I.pref w₀ f₀ < I.pref w₀ e₀) :
    (S.erase f₀).card < S.card ∧ DomByFirst I (S.erase f₀) := by
  have he0S : e₀ ∈ S := hx0_first.1
  have he0w0 : I.graph.Inc e₀ w₀ := inc_right_of_isLink hlink0
  have hf0_ne_e0 : f₀ ≠ e₀ := fun h => by subst h; exact lt_irrefl _ hf0_lt
  let S' := S.erase f₀
  have hcard_lt : S'.card < S.card := Finset.card_erase_lt_of_mem hf0S
  have he0_first' : IsFirst I S' x₀ e₀ := by
    refine ⟨Finset.mem_erase.mpr ⟨hf0_ne_e0.symm, he0S⟩, hx0_first.2.1, fun g hg hgx => ?_⟩
    exact hx0_first.2.2 g (Finset.mem_of_mem_erase hg) hgx
  have hf0_not_first_w0 : ¬ IsFirst I S w₀ f₀ := fun h =>
    not_le_of_gt hf0_lt (h.2.2 e₀ he0S he0w0)
  refine ⟨hcard_lt, fun e u w hlink he_notS' => ?_⟩
  by_cases he_eq : e = f₀
  · subst he_eq
    have hmem : w₀ ∈ I.graph.ends e := (Multigraph.inc_iff _).mp hf0w0
    rw [hlink.ends_eq, Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl ⟨x₀, e₀, hlink0, he0_first', hf0_lt⟩
    · exact Or.inr ⟨x₀, e₀, hlink0, he0_first', hf0_lt⟩
  · have he_notS : e ∉ S := fun h => he_notS' (Finset.mem_erase.mpr ⟨he_eq, h⟩)
    have hlift : ∀ z, (∃ x f, I.graph.IsLink f x z ∧ IsFirst I S x f ∧
          I.pref z e < I.pref z f) →
        ∃ x f, I.graph.IsLink f x z ∧ IsFirst I S' x f ∧ I.pref z e < I.pref z f := by
      rintro z ⟨x, f, hfxz, hxf, hlt⟩
      by_cases hf_eq : f = f₀
      · subst hf_eq
        have hmem : w₀ ∈ I.graph.ends f := (Multigraph.inc_iff _).mp hf0w0
        rw [hfxz.ends_eq, Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl
        · exact absurd hxf hf0_not_first_w0
        · exact ⟨x₀, e₀, hlink0, he0_first', lt_trans hlt hf0_lt⟩
      · refine ⟨x, f, hfxz, ?_, hlt⟩
        exact ⟨Finset.mem_erase.mpr ⟨hf_eq, hxf.1⟩, hxf.2.1,
          fun g hg hgx => hxf.2.2 g (Finset.mem_of_mem_erase hg) hgx⟩
    rcases hdom e u w hlink he_notS with h | h
    · exact Or.inl (hlift u h)
    · exact Or.inr (hlift w h)

/-- Phase 1 (Irving / Tan proposal-rejection reduction): starting from all edges, repeatedly
delete any edge `f₀` worse at `w₀` than some neighbor `x₀`'s first edge `e₀ = (x₀, w₀)`. -/
private lemma exists_phase1_table [Finite E] (I : StrictRoommatesInstance V E) :
    ∃ S : Finset E, FirstLast I S ∧ DomDeleted I S := by
  classical
  have : Fintype E := Fintype.ofFinite E
  suffices h : ∀ n (S : Finset E), S.card ≤ n → DomByFirst I S →
      ∃ S' : Finset E, FirstLast I S' ∧ DomDeleted I S' by
    exact h (Finset.univ : Finset E).card Finset.univ (le_refl _) (fun e _ _ _ hnot =>
      absurd (Finset.mem_univ e) hnot)
  intro n
  induction n with
  | zero =>
    intro S hcard hdom
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨S, fun e u w _ hf => absurd hf.1 (by simp [hS]), fun e u w hlink he => ?_⟩
    rcases hdom e u w hlink he with ⟨x, f, _, hf, _⟩ | ⟨x, f, _, hf, _⟩ <;>
      exact absurd hf.1 (by simp [hS])
  | succ n ih =>
    intro S hcard hdom
    by_cases hfl : FirstLast I S
    · exact ⟨S, hfl, domDeleted_of_firstLast_domByFirst hfl hdom⟩
    · unfold FirstLast IsLast at hfl
      push Not at hfl
      obtain ⟨e₀, x₀, w₀, hlink0, hx0_first, hnotlast⟩ := hfl
      have he0S : e₀ ∈ S := hx0_first.1
      have he0w0 : I.graph.Inc e₀ w₀ := inc_right_of_isLink hlink0
      obtain ⟨f₀, hf0S, hf0w0, hf0_lt⟩ := hnotlast he0S he0w0
      obtain ⟨hcard_lt, hdom'⟩ := tanPhase1_erase_step hdom hlink0 hx0_first hf0S hf0w0 hf0_lt
      exact ih (S.erase f₀) (by omega) hdom'

/-- Converse of `FirstLast` on finite graphs: every vertex's `last` edge is its partner's `first`
edge (since `u ↦ otherEnd (first u) u` is injective on the finite set of active vertices). -/
theorem isFirst_of_isLast [Finite V] {I : StrictRoommatesInstance V E} {S : Finset E}
    (hfl : FirstLast I S) {e : E} {u w : V} (hlink : I.graph.IsLink e u w)
    (hlast : IsLast I S w e) : IsFirst I S u e := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let A := {x : V // (survInc I S x).Nonempty}
  let fEdge : A → E := fun x => (exists_isFirst x.2).choose
  have hfEdge_first : ∀ x : A, IsFirst I S x.1 (fEdge x) := fun x =>
    (exists_isFirst x.2).choose_spec
  let partner : A → A := fun x =>
    ⟨otherEnd I.graph (fEdge x) x.1,
     ⟨fEdge x, mem_survInc.mpr ⟨(hfEdge_first x).1,
       inc_right_of_isLink (isLink_otherEnd (hfEdge_first x).2.1)⟩⟩⟩
  have hpartner_link : ∀ x : A, I.graph.IsLink (fEdge x) x.1 (partner x).1 := fun x =>
    isLink_otherEnd (hfEdge_first x).2.1
  have hpartner_last : ∀ x : A, IsLast I S (partner x).1 (fEdge x) := fun x =>
    hfl (fEdge x) x.1 (partner x).1 (hpartner_link x) (hfEdge_first x)
  have hpartner_inj : Function.Injective partner := by
    intro x₁ x₂ hpeq
    have hv : (partner x₁).1 = (partner x₂).1 := congrArg Subtype.val hpeq
    have hlast₂ : IsLast I S (partner x₁).1 (fEdge x₂) := hv ▸ hpartner_last x₂
    have heq_e : fEdge x₁ = fEdge x₂ := isLast_unique (hpartner_last x₁) hlast₂
    have hl₁ := hpartner_link x₁
    have hl₂ := hv ▸ (heq_e ▸ hpartner_link x₂)
    have h12 := hl₁.ends_eq.symm.trans hl₂.ends_eq
    rcases Sym2.eq_iff.mp h12 with ⟨hx, _⟩ | ⟨hxp, _⟩
    · exact Subtype.ext hx
    · exact absurd hxp (I.loopless.ne_of_isLink hl₁)
  have hpartner_surj : Function.Surjective partner :=
    Finite.surjective_of_injective hpartner_inj
  have hw_ne : (survInc I S w).Nonempty := ⟨e, mem_survInc.mpr ⟨hlast.1, hlast.2.1⟩⟩
  obtain ⟨x, hx⟩ := hpartner_surj ⟨w, hw_ne⟩
  have hxw : (partner x).1 = w := congrArg Subtype.val hx
  have hlast_x : IsLast I S w (fEdge x) := hxw ▸ hpartner_last x
  have heq : fEdge x = e := isLast_unique hlast_x hlast
  have hl_x : I.graph.IsLink e x.1 w := hxw ▸ (heq ▸ hpartner_link x)
  have hxu : x.1 = u := by
    have h12 := hl_x.ends_eq.symm.trans hlink.ends_eq
    rcases Sym2.eq_iff.mp h12 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (I.loopless.ne_of_isLink hl_x)
  exact hxu ▸ (heq ▸ hfEdge_first x)

theorem card_eq_one_partner [Finite V] {I : StrictRoommatesInstance V E} {S : Finset E}
    (hfl : FirstLast I S) {e : E} {u w : V} (hlink : I.graph.IsLink e u w)
    (heS : e ∈ S) (hcard : (survInc I S u).card = 1) :
    (survInc I S w).card = 1 := by
  have hsing : survInc I S u = {e} :=
    Finset.card_eq_one.mp hcard |>.elim fun f hf => by
      have he_mem : e ∈ survInc I S u := mem_survInc.mpr ⟨heS, inc_left_of_isLink hlink⟩
      rw [hf, Finset.mem_singleton] at he_mem
      exact he_mem ▸ hf
  have hfirst_u : IsFirst I S u e := ⟨heS, inc_left_of_isLink hlink, fun g hgS hgu => by
    have : g ∈ survInc I S u := mem_survInc.mpr ⟨hgS, hgu⟩
    rw [hsing, Finset.mem_singleton] at this; subst this; exact le_refl _⟩
  have hlast_u : IsLast I S u e := ⟨heS, inc_left_of_isLink hlink, fun g hgS hgu => by
    have : g ∈ survInc I S u := mem_survInc.mpr ⟨hgS, hgu⟩
    rw [hsing, Finset.mem_singleton] at this; subst this; exact le_refl _⟩
  have hlast_w : IsLast I S w e := hfl e u w hlink hfirst_u
  have hfirst_w : IsFirst I S w e := isFirst_of_isLast hfl hlink.symm hlast_u
  have hsing_w : survInc I S w = {e} := by
    ext g
    simp only [mem_survInc, Finset.mem_singleton]
    constructor
    · rintro ⟨hgS, hgw⟩
      by_contra hne
      have h1 := hlast_w.2.2 g hgS hgw
      have h2 := hfirst_w.2.2 g hgS hgw
      exact I.pref_strict w e g hlast_w.2.1 hgw (Ne.symm hne) (le_antisymm h1 h2)
    · rintro rfl; exact ⟨heS, inc_right_of_isLink hlink⟩
  rw [hsing_w, Finset.card_singleton]

/-- A rotation cycle in `S` over `ZMod r` (`r ≥ 1`): distinct vertices `x t` with `|S_{x t}| ≥ 2`,
distinct `y t = otherEnd (first (x t)) (x t)`, `a t = first (x t) = last (y t)` linking `x t`
and `y t`, and `b t = second (x t)` linking `x t` and `y (t + 1)`. -/
structure TanRotation (I : StrictRoommatesInstance V E) (S : Finset E) where
  /-- Length of the rotation cycle. -/
  r : ℕ
  /-- Positivity of the rotation length. -/
  hr : 0 < r
  /-- Primary vertices of the rotation cycle. -/
  x : ZMod r → V
  /-- Partner vertices of the rotation cycle. -/
  y : ZMod r → V
  /-- First surviving edges `a t = (x t, y t)`. -/
  a : ZMod r → E
  /-- Second surviving edges `b t = (x t, y (t + 1))`. -/
  b : ZMod r → E
  /-- Primary vertices are pairwise distinct. -/
  x_inj : Function.Injective x
  /-- Partner vertices are pairwise distinct. -/
  y_inj : Function.Injective y
  /-- Endpoint relation for `a t`. -/
  a_link : ∀ t, I.graph.IsLink (a t) (x t) (y t)
  /-- Endpoint relation for `b t`. -/
  b_link : ∀ t, I.graph.IsLink (b t) (x t) (y (t + 1))
  /-- `a t` is the first surviving edge at `x t`. -/
  a_first : ∀ t, IsFirst I S (x t) (a t)
  /-- `a t` is the last surviving edge at `y t`. -/
  a_last : ∀ t, IsLast I S (y t) (a t)
  /-- `b t` is the second surviving edge at `x t`. -/
  b_second : ∀ t, IsSecond I S (x t) (b t)

/-- Edges deleted by eliminating rotation `ρ` from `S`: all edges incident to `ρ.y t` that `ρ.y t`
strictly prefers `ρ.b (t - 1)` over. -/
noncomputable def tanRotationElimSet {I : StrictRoommatesInstance V E} {S : Finset E}
    (ρ : TanRotation I S) : Finset E := by
  classical
  exact S.filter fun e =>
    ∃ t : ZMod ρ.r, I.graph.Inc e (ρ.y t) ∧ I.pref (ρ.y t) e < I.pref (ρ.y t) (ρ.b (t - 1))

theorem mem_tanRotationElimSet {I : StrictRoommatesInstance V E} {S : Finset E}
    (ρ : TanRotation I S) {e : E} :
    e ∈ tanRotationElimSet ρ ↔ e ∈ S ∧
      ∃ t : ZMod ρ.r, I.graph.Inc e (ρ.y t) ∧ I.pref (ρ.y t) e < I.pref (ρ.y t) (ρ.b (t - 1)) := by
  classical
  simp [tanRotationElimSet]

/-- Explicit elimination of a non-singular rotation (`∀ s t, ρ.a s ≠ ρ.b t`) deletes
`tanRotationElimSet ρ` from `S`, strictly decreasing `S.card` while preserving `FirstLast` and
`DomDeleted`. -/
theorem eliminate_nonsingular_rotation_sdiff [Finite V] [DecidableEq E]
    {I : StrictRoommatesInstance V E} {S : Finset E}
    (hfl : FirstLast I S) (hdom : DomDeleted I S)
    (ρ : TanRotation I S) (hnonsing : ∀ s t, ρ.a s ≠ ρ.b t) :
    (S \ tanRotationElimSet ρ).card < S.card ∧
      FirstLast I (S \ tanRotationElimSet ρ) ∧
      DomDeleted I (S \ tanRotationElimSet ρ) := by
  classical
  have : NeZero ρ.r := ⟨Nat.ne_of_gt ρ.hr⟩
  let D : Finset E := tanRotationElimSet ρ
  have hD_def : D = S.filter (fun e =>
      ∃ t : ZMod ρ.r, I.graph.Inc e (ρ.y t) ∧ I.pref (ρ.y t) e < I.pref (ρ.y t) (ρ.b (t - 1))) := by
    ext e; simp [D, tanRotationElimSet]
  let S' : Finset E := S \ D
  have ha_mem_D : ∀ t, ρ.a t ∈ D := by
    intro t
    rw [hD_def]
    refine Finset.mem_filter.mpr ⟨(ρ.a_first t).1, t, (ρ.a_last t).2.1, ?_⟩
    have hb_inc : I.graph.Inc (ρ.b (t - 1)) (ρ.y t) := by
      have hl := ρ.b_link (t - 1)
      rw [sub_add_cancel] at hl
      exact inc_right_of_isLink hl
    exact isLast_lt_of_ne (ρ.a_last t) (ρ.b_second (t - 1)).1 hb_inc (hnonsing t (t - 1))
  have hcard_lt : S'.card < S.card := by
    have hsub : S' ⊆ S := Finset.sdiff_subset
    have hne : S' ≠ S := fun heq => by
      have h0S : ρ.a 0 ∈ S := (ρ.a_first 0).1
      have h0D : ρ.a 0 ∈ D := ha_mem_D 0
      have h0not : ρ.a 0 ∉ S' := fun h => (Finset.mem_sdiff.mp h).2 h0D
      exact h0not (heq.symm ▸ h0S)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hb_mem_S' : ∀ s, ρ.b s ∈ S' := by
    intro s
    refine Finset.mem_sdiff.mpr ⟨(ρ.b_second s).1, fun hD => ?_⟩
    rw [hD_def] at hD
    obtain ⟨_, t, hinc, hlt⟩ := Finset.mem_filter.mp hD
    have hmem : ρ.y t ∈ I.graph.ends (ρ.b s) := (Multigraph.inc_iff _).mp hinc
    rw [(ρ.b_link s).ends_eq, Sym2.mem_iff] at hmem
    rcases hmem with hyx | hyy
    · have hb_inc_xs : I.graph.Inc (ρ.b (t - 1)) (ρ.x s) := by
        have hl := ρ.b_link (t - 1)
        rw [sub_add_cancel, hyx] at hl
        exact inc_right_of_isLink hl
      have hlt_xs : I.pref (ρ.x s) (ρ.b s) < I.pref (ρ.x s) (ρ.b (t - 1)) := hyx ▸ hlt
      have hbfirst : IsFirst I S (ρ.x s) (ρ.b (t - 1)) := by
        by_contra hnf
        have hle := (ρ.b_second s).2.2.2 (ρ.b (t - 1)) (ρ.b_second (t - 1)).1 hb_inc_xs hnf
        linarith
      exact hnonsing s (t - 1) (isFirst_unique (ρ.a_first s) hbfirst)
    · have ht : t = s + 1 := ρ.y_inj hyy
      have hts : t - 1 = s := by rw [ht, add_sub_cancel_right]
      rw [hts] at hlt
      exact lt_irrefl _ hlt
  have hb_first' : ∀ s, IsFirst I S' (ρ.x s) (ρ.b s) := by
    intro s
    refine ⟨hb_mem_S' s, (ρ.b_second s).2.1, fun g hgS' hgx => ?_⟩
    have hgS : g ∈ S := (Finset.mem_sdiff.mp hgS').1
    have hng : ¬ IsFirst I S (ρ.x s) g := fun hgf => by
      have heq : g = ρ.a s := isFirst_unique hgf (ρ.a_first s)
      exact (Finset.mem_sdiff.mp hgS').2 (heq ▸ ha_mem_D s)
    exact (ρ.b_second s).2.2.2 g hgS hgx hng
  have hb_last' : ∀ t, IsLast I S' (ρ.y t) (ρ.b (t - 1)) := by
    intro t
    have hl := ρ.b_link (t - 1)
    rw [sub_add_cancel] at hl
    refine ⟨hb_mem_S' (t - 1), inc_right_of_isLink hl, fun g hgS' hgy => ?_⟩
    have hgS : g ∈ S := (Finset.mem_sdiff.mp hgS').1
    have hgnotD : g ∉ D := (Finset.mem_sdiff.mp hgS').2
    by_contra hlt
    exact hgnotD ((mem_tanRotationElimSet ρ).mpr ⟨hgS, t, hgy, not_le.mp hlt⟩)
  have houtside_first : ∀ u e, (∀ t, u ≠ ρ.x t) → IsFirst I S u e → e ∈ S' := by
    intro u e hnotx hfirst
    refine Finset.mem_sdiff.mpr ⟨hfirst.1, fun hD => ?_⟩
    obtain ⟨_, t, hinc, hlt⟩ := (mem_tanRotationElimSet ρ).mp hD
    let w := otherEnd I.graph e u
    have hlink : I.graph.IsLink e u w := isLink_otherEnd hfirst.2.1
    have hmem : ρ.y t ∈ I.graph.ends e := (Multigraph.inc_iff _).mp hinc
    rw [hlink.ends_eq, Sym2.mem_iff] at hmem
    rcases hmem with hyu | hyw
    · have hb_inc : I.graph.Inc (ρ.b (t - 1)) u := by
        have hl := ρ.b_link (t - 1)
        rw [sub_add_cancel, hyu] at hl
        exact inc_right_of_isLink hl
      have hle := hfirst.2.2 (ρ.b (t - 1)) (ρ.b_second (t - 1)).1 hb_inc
      rw [hyu] at hlt
      linarith
    · have hlast_yt : IsLast I S (ρ.y t) e := hyw ▸ hfl e u w hlink hfirst
      have heq : e = ρ.a t := isLast_unique hlast_yt (ρ.a_last t)
      have hl' : I.graph.IsLink (ρ.a t) u (ρ.y t) := hyw ▸ (heq ▸ hlink)
      have h12 := hl'.ends_eq.symm.trans (ρ.a_link t).ends_eq
      rcases Sym2.eq_iff.mp h12 with ⟨hux, _⟩ | ⟨huy, _⟩
      · exact hnotx t hux
      · exact I.loopless.ne_of_isLink hl' huy
  have hfl' : FirstLast I S' := by
    intro e u w hlink hfirst'
    by_cases hx : ∃ t, u = ρ.x t
    · obtain ⟨t, rfl⟩ := hx
      have heq : e = ρ.b t := isFirst_unique hfirst' (hb_first' t)
      subst heq
      have hwy : w = ρ.y (t + 1) := by
        have h12 := hlink.ends_eq.symm.trans (ρ.b_link t).ends_eq
        rcases Sym2.eq_iff.mp h12 with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h.symm (I.loopless.ne_of_isLink hlink)
      subst hwy
      have hbl := hb_last' (t + 1)
      rwa [add_sub_cancel_right] at hbl
    · push Not at hx
      have hu_ne : (survInc I S u).Nonempty :=
        ⟨e, mem_survInc.mpr ⟨(Finset.mem_sdiff.mp hfirst'.1).1, hfirst'.2.1⟩⟩
      obtain ⟨f, hf⟩ := exists_isFirst hu_ne
      have hfS' : f ∈ S' := houtside_first u f hx hf
      have hf_first' : IsFirst I S' u f :=
        ⟨hfS', hf.2.1, fun g hgS' hgu => hf.2.2 g (Finset.mem_sdiff.mp hgS').1 hgu⟩
      have heq : e = f := isFirst_unique hfirst' hf_first'
      subst heq
      have hlast_w := hfl e u w hlink hf
      exact ⟨hfS', hlast_w.2.1, fun g hgS' hgw => hlast_w.2.2 g (Finset.mem_sdiff.mp hgS').1 hgw⟩
  have hlast_monotone : ∀ z f, IsLast I S z f →
      ∃ f', IsLast I S' z f' ∧ I.pref z f ≤ I.pref z f' := by
    intro z f hlast
    by_cases hy : ∃ t, z = ρ.y t
    · obtain ⟨t, rfl⟩ := hy
      have hl := ρ.b_link (t - 1)
      rw [sub_add_cancel] at hl
      exact ⟨ρ.b (t - 1), hb_last' t,
        hlast.2.2 (ρ.b (t - 1)) (ρ.b_second (t - 1)).1 (inc_right_of_isLink hl)⟩
    · push Not at hy
      let u := otherEnd I.graph f z
      have hlink : I.graph.IsLink f u z := (isLink_otherEnd hlast.2.1).symm
      have hfirst_u : IsFirst I S u f := isFirst_of_isLast hfl hlink hlast
      have hnotx : ∀ t, u ≠ ρ.x t := by
        intro t hu
        have hfirst_xt : IsFirst I S (ρ.x t) f := hu ▸ hfirst_u
        have heq : f = ρ.a t := isFirst_unique hfirst_xt (ρ.a_first t)
        have hlink' : I.graph.IsLink (ρ.a t) (ρ.x t) z := hu ▸ (heq ▸ hlink)
        have h12 := hlink'.ends_eq.symm.trans (ρ.a_link t).ends_eq
        rcases Sym2.eq_iff.mp h12 with ⟨_, hzy⟩ | ⟨_, hzx⟩
        · exact hy t hzy
        · exact I.loopless.ne_of_isLink hlink' hzx.symm
      have hfS' : f ∈ S' := houtside_first u f hnotx hfirst_u
      exact ⟨f, ⟨hfS', hlast.2.1, fun g hgS' hgz =>
        hlast.2.2 g (Finset.mem_sdiff.mp hgS').1 hgz⟩, le_refl _⟩
  have hdom' : DomDeleted I S' := by
    intro e u w hlink he_notS'
    by_cases heS : e ∈ S
    · have heD : e ∈ D := by
        by_contra hnD; exact he_notS' (Finset.mem_sdiff.mpr ⟨heS, hnD⟩)
      rw [hD_def] at heD
      obtain ⟨_, t, hinc, hlt⟩ := Finset.mem_filter.mp heD
      have hmem : ρ.y t ∈ I.graph.ends e := (Multigraph.inc_iff _).mp hinc
      rw [hlink.ends_eq, Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl ⟨ρ.b (t - 1), hb_last' t, hlt⟩
      · exact Or.inr ⟨ρ.b (t - 1), hb_last' t, hlt⟩
    · rcases hdom e u w hlink heS with ⟨f, hlast, hlt⟩ | ⟨f, hlast, hlt⟩
      · obtain ⟨f', hlast', hle⟩ := hlast_monotone u f hlast
        exact Or.inl ⟨f', hlast', lt_of_lt_of_le hlt hle⟩
      · obtain ⟨f', hlast', hle⟩ := hlast_monotone w f hlast
        exact Or.inr ⟨f', hlast', lt_of_lt_of_le hlt hle⟩
  exact ⟨hcard_lt, hfl', hdom'⟩

private lemma eliminate_nonsingular_rotation [Finite V] {I : StrictRoommatesInstance V E}
    {S : Finset E} (hfl : FirstLast I S) (hdom : DomDeleted I S)
    (ρ : TanRotation I S) (hnonsing : ∀ s t, ρ.a s ≠ ρ.b t) :
    ∃ S' : Finset E, S'.card < S.card ∧ FirstLast I S' ∧ DomDeleted I S' := by
  classical
  exact ⟨S \ tanRotationElimSet ρ, eliminate_nonsingular_rotation_sdiff hfl hdom ρ hnonsing⟩

/-- Characterization of a singular rotation (`∃ s t, ρ.a s = ρ.b t`): every vertex on the rotation
has surviving degree exactly `2`, with `survInc I S (ρ.x i) = {ρ.a i, ρ.b i}`, and the vertex set
`{ρ.x i}` is closed under all edges of `S`. -/
theorem singular_rotation_closed [DecidableEq E] {I : StrictRoommatesInstance V E}
    {S : Finset E} (ρ : TanRotation I S) {s₀ t₀ : ZMod ρ.r} (hsing : ρ.a s₀ = ρ.b t₀) :
    (∀ i : ZMod ρ.r, survInc I S (ρ.x i) = {ρ.a i, ρ.b i}) ∧
    (∀ i : ZMod ρ.r, ∃ j : ZMod ρ.r, ρ.y i = ρ.x j) ∧
    (∀ i : ZMod ρ.r, ∀ e ∈ S, ∀ z : V, I.graph.IsLink e (ρ.x i) z → ∃ j : ZMod ρ.r, z = ρ.x j) := by
  classical
  have : NeZero ρ.r := ⟨Nat.ne_of_gt ρ.hr⟩
  have hstep : ∀ i j : ZMod ρ.r, ρ.a i = ρ.b j →
      ρ.x i = ρ.y (j + 1) ∧ ρ.y i = ρ.x j ∧
      survInc I S (ρ.x j) = {ρ.a j, ρ.b j} ∧
      ρ.a j = ρ.b (i - 1) := by
    intro i j hij
    have hne_ij : ρ.x i ≠ ρ.x j := by
      intro hx
      have heq : i = j := ρ.x_inj hx
      subst heq
      obtain ⟨f, hf, hfb⟩ := (ρ.b_second i).2.2.1
      exact hfb ((isFirst_unique hf (ρ.a_first i)).trans hij)
    have h12 := (ρ.a_link i).ends_eq.symm.trans (hij ▸ (ρ.b_link j).ends_eq)
    have hxy : ρ.x i = ρ.y (j + 1) ∧ ρ.y i = ρ.x j := by
      rcases Sym2.eq_iff.mp h12 with ⟨hx, _⟩ | ⟨h1, h2⟩
      · exact absurd hx hne_ij
      · exact ⟨h1, h2⟩
    have hlast_xj : IsLast I S (ρ.x j) (ρ.b j) := hxy.2 ▸ (hij ▸ ρ.a_last i)
    have hsurv_xj : survInc I S (ρ.x j) = {ρ.a j, ρ.b j} := by
      ext g
      simp only [mem_survInc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hgS, hgx⟩
        by_cases hga : g = ρ.a j
        · exact Or.inl hga
        · right
          have hng : ¬ IsFirst I S (ρ.x j) g := fun h => hga (isFirst_unique h (ρ.a_first j))
          have h1 := (ρ.b_second j).2.2.2 g hgS hgx hng
          have h2 := hlast_xj.2.2 g hgS hgx
          by_contra hgb
          exact I.pref_strict (ρ.x j) g (ρ.b j) hgx (ρ.b_second j).2.1 hgb (le_antisymm h1 h2)
      · rintro (rfl | rfl)
        · exact ⟨(ρ.a_first j).1, (ρ.a_first j).2.1⟩
        · exact ⟨(ρ.b_second j).1, (ρ.b_second j).2.1⟩
    have hbm_mem : ρ.b (i - 1) ∈ survInc I S (ρ.x j) := by
      have hl := ρ.b_link (i - 1)
      rw [sub_add_cancel, hxy.2] at hl
      exact mem_survInc.mpr ⟨(ρ.b_second (i - 1)).1, inc_right_of_isLink hl⟩
    rw [hsurv_xj, Finset.mem_insert, Finset.mem_singleton] at hbm_mem
    have hbm_eq : ρ.a j = ρ.b (i - 1) := by
      rcases hbm_mem with h | h
      · exact h.symm
      · exfalso
        have hba : ρ.b (i - 1) = ρ.a i := h.trans hij.symm
        have hl1 := ρ.b_link (i - 1)
        rw [sub_add_cancel, hba] at hl1
        have h12' := hl1.ends_eq.symm.trans (ρ.a_link i).ends_eq
        rcases Sym2.eq_iff.mp h12' with ⟨hxm, _⟩ | ⟨hxy', _⟩
        · have him : i - 1 = i := ρ.x_inj hxm
          have h10 : (1 : ZMod ρ.r) = 0 := by
            have := congrArg (fun z => i - z) him
            simpa using this
          have hne_ab : ρ.a i ≠ ρ.b i := by
            obtain ⟨f, hf, hfb⟩ := (ρ.b_second i).2.2.1
            exact fun heq => hfb ((isFirst_unique hf (ρ.a_first i)).trans heq)
          have him' : i - 1 = i := him
          rw [him'] at hba
          exact hne_ab hba.symm
        · exact I.loopless.ne_of_isLink hl1 hxy'
    exact ⟨hxy.1, hxy.2, hsurv_xj, hbm_eq⟩
  have hshift : ∀ k : ℕ, ρ.a (s₀ - (k : ZMod ρ.r)) = ρ.b (t₀ - (k : ZMod ρ.r)) := by
    intro k
    induction k with
    | zero => simpa using hsing
    | succ k ih =>
      have h1 := (hstep _ _ ih).2.2.2
      have h2 := (hstep _ _ h1).2.2.2
      simpa [Nat.cast_add, Nat.cast_one, sub_sub] using h2
  have hall_ab : ∀ j : ZMod ρ.r, ∃ i : ZMod ρ.r, ρ.a i = ρ.b j := by
    intro j
    let d : ZMod ρ.r := t₀ - j
    let k : ℕ := d.val
    have hk : (k : ZMod ρ.r) = d := ZMod.natCast_zmod_val d
    refine ⟨s₀ - (k : ZMod ρ.r), ?_⟩
    have := hshift k
    rw [hk] at this
    simpa [d, hk] using this
  have hsurv_all : ∀ j : ZMod ρ.r, survInc I S (ρ.x j) = {ρ.a j, ρ.b j} := by
    intro j
    obtain ⟨i, hij⟩ := hall_ab j
    exact (hstep i j hij).2.2.1
  have hy_all : ∀ i : ZMod ρ.r, ∃ j : ZMod ρ.r, ρ.y i = ρ.x j := by
    intro i
    let d : ZMod ρ.r := s₀ - i
    let k : ℕ := d.val
    have hk : (k : ZMod ρ.r) = d := ZMod.natCast_zmod_val d
    have h1 := hshift k
    rw [hk] at h1
    have hi : s₀ - d = i := by simp [d]
    rw [hi] at h1
    exact ⟨t₀ - d, (hstep i (t₀ - d) h1).2.1⟩
  refine ⟨hsurv_all, hy_all, fun i e heS z hlink => ?_⟩
  have he_mem : e ∈ survInc I S (ρ.x i) := mem_survInc.mpr ⟨heS, inc_left_of_isLink hlink⟩
  rw [hsurv_all i, Finset.mem_insert, Finset.mem_singleton] at he_mem
  rcases he_mem with rfl | rfl
  · have hzy : z = ρ.y i := by
      have h12 := hlink.ends_eq.symm.trans (ρ.a_link i).ends_eq
      rcases Sym2.eq_iff.mp h12 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h.symm (I.loopless.ne_of_isLink hlink)
    rw [hzy]; exact hy_all i
  · have hzy : z = ρ.y (i + 1) := by
      have h12 := hlink.ends_eq.symm.trans (ρ.b_link i).ends_eq
      rcases Sym2.eq_iff.mp h12 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h.symm (I.loopless.ne_of_isLink hlink)
    rw [hzy]; exact hy_all (i + 1)

/-- Phase 2 (non-singular rotation elimination): given a table satisfying `FirstLast` and
`DomDeleted`, repeatedly eliminate non-singular rotations until every vertex has surviving degree
at most `2`. -/
private lemma exists_phase2_table [Finite V] {I : StrictRoommatesInstance V E}
    {S₀ : Finset E} (hfl₀ : FirstLast I S₀) (hdom₀ : DomDeleted I S₀) :
    ∃ S : Finset E, FirstLast I S ∧ DomDeleted I S ∧
      ∀ u : V, (survInc I S u).card ≤ 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ n (S : Finset E), S.card ≤ n → FirstLast I S → DomDeleted I S →
      ∃ S' : Finset E, FirstLast I S' ∧ DomDeleted I S' ∧
        ∀ u : V, (survInc I S' u).card ≤ 2 by
    exact h S₀.card S₀ (le_refl _) hfl₀ hdom₀
  intro n
  induction n with
  | zero =>
    intro S hcard hfl hdom
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨S, hfl, hdom, fun u => by
      have : survInc I S u = ∅ := by ext e; simp [mem_survInc, hS]
      simp [this]⟩
  | succ n ih =>
    intro S hcard hfl hdom
    by_cases hns : ∃ ρ : TanRotation I S, ∀ s t, ρ.a s ≠ ρ.b t
    · obtain ⟨ρ, hρ⟩ := hns
      obtain ⟨S', hlt, hfl', hdom'⟩ := eliminate_nonsingular_rotation hfl hdom ρ hρ
      exact ih S' (by omega) hfl' hdom'
    · push Not at hns
      refine ⟨S, hfl, hdom, fun u₀ => ?_⟩
      by_cases hu0_ge2 : 2 ≤ (survInc I S u₀).card
      · let B := {x : V // 2 ≤ (survInc I S x).card}
        let secEdge : B → E := fun x => (exists_isSecond x.2).choose
        have hsec : ∀ x : B, IsSecond I S x.1 (secEdge x) := fun x =>
          (exists_isSecond x.2).choose_spec
        let yOf : B → V := fun x => otherEnd I.graph (secEdge x) x.1
        have hyOf_link : ∀ x : B, I.graph.IsLink (secEdge x) x.1 (yOf x) := fun x =>
          isLink_otherEnd (hsec x).2.1
        have hyOf_ne : ∀ x : B, (survInc I S (yOf x)).Nonempty := fun x =>
          ⟨secEdge x, mem_survInc.mpr ⟨(hsec x).1, inc_right_of_isLink (hyOf_link x)⟩⟩
        let lastY : B → E := fun x => (exists_isLast (hyOf_ne x)).choose
        have hlastY : ∀ x : B, IsLast I S (yOf x) (lastY x) := fun x =>
          (exists_isLast (hyOf_ne x)).choose_spec
        let nextV : B → B := fun x =>
          ⟨otherEnd I.graph (lastY x) (yOf x), by
            have hl := isLink_otherEnd (hlastY x).2.1
            have hne : (survInc I S (otherEnd I.graph (lastY x) (yOf x))).Nonempty :=
              ⟨lastY x, mem_survInc.mpr ⟨(hlastY x).1, inc_right_of_isLink hl⟩⟩
            have hpos := Finset.card_pos.mpr hne
            by_contra hlt2
            have h1 : (survInc I S (otherEnd I.graph (lastY x) (yOf x))).card = 1 := by
              omega
            have hy1 : (survInc I S (yOf x)).card = 1 :=
              card_eq_one_partner hfl hl.symm (hlastY x).1 h1
            have hx1 : (survInc I S x.1).card = 1 :=
              card_eq_one_partner hfl (hyOf_link x).symm (hsec x).1 hy1
            have := x.2
            omega⟩
        have hnext_link : ∀ x : B, I.graph.IsLink (lastY x) (nextV x).1 (yOf x) := fun x =>
          (isLink_otherEnd (hlastY x).2.1).symm
        have hnext_first : ∀ x : B, IsFirst I S (nextV x).1 (lastY x) := fun x =>
          isFirst_of_isLast hfl (hnext_link x) (hlastY x)
        let seq : ℕ → B := fun k => nextV^[k] ⟨u₀, hu0_ge2⟩
        have hseq_step : ∀ k, seq (k + 1) = nextV (seq k) := fun k =>
          Function.iterate_succ_apply' nextV k ⟨u₀, hu0_ge2⟩
        have hrepeat : ∃ p q, p < q ∧ seq p = seq q := by
          have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card B + 1) => seq k.val) := by
            intro hinj
            have hle := Fintype.card_le_of_injective _ hinj
            simp only [Fintype.card_fin] at hle
            omega
          unfold Function.Injective at hnotinj
          push Not at hnotinj
          obtain ⟨i, j, hij, hne⟩ := hnotinj
          rcases lt_trichotomy i.val j.val with hlt | heq | hgt
          · exact ⟨i.val, j.val, hlt, hij⟩
          · exact absurd (Fin.ext heq) hne
          · exact ⟨j.val, i.val, hgt, hij.symm⟩
        let P_rep : ℕ → Prop := fun q => ∃ p < q, seq p = seq q
        have hPrep : ∃ q, P_rep q := by
          obtain ⟨p, q, hpq, heq⟩ := hrepeat; exact ⟨q, p, hpq, heq⟩
        let q₀ := Nat.find hPrep
        obtain ⟨p₀, hp₀_lt, hpq_eq⟩ := Nat.find_spec hPrep
        have hmin_q : ∀ i j, i < j → j < q₀ → seq i ≠ seq j := fun i j hij hjq heq =>
          Nat.find_min hPrep hjq ⟨i, hij, heq⟩
        let r : ℕ := q₀ - p₀
        have hr_pos : 0 < r := by omega
        have : NeZero r := ⟨Nat.ne_of_gt hr_pos⟩
        have hseq_period : ∀ k, seq (p₀ + k + r) = seq (p₀ + k) := by
          intro k
          induction k with
          | zero =>
            have hpr : p₀ + 0 + r = q₀ := by omega
            rw [hpr, add_zero]
            exact hpq_eq.symm
          | succ k ih =>
            have h1 : p₀ + (k + 1) + r = (p₀ + k + r) + 1 := by omega
            have h2 : p₀ + (k + 1) = (p₀ + k) + 1 := by omega
            rw [h1, h2, hseq_step, hseq_step, ih]
        have hseq_zmod_succ : ∀ t : ZMod r,
            nextV (seq (p₀ + t.val)) = seq (p₀ + (t + 1).val) := by
          intro t
          rw [← hseq_step]
          have hlt : t.val < r := ZMod.val_lt t
          by_cases hlast : t.val + 1 = r
          · have ht1 : t + 1 = 0 := by
              rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add, hlast,
                ZMod.natCast_self]
            rw [ht1, ZMod.val_zero, add_zero]
            have h1 : p₀ + t.val + 1 = p₀ + 0 + r := by omega
            rw [h1, hseq_period 0, add_zero]
          · have hlt' : t.val + 1 < r := by omega
            have hval : (t + 1).val = t.val + 1 := by
              rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
              have h1mod : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1mod, Nat.mod_eq_of_lt hlt']
            rw [hval, add_assoc]
        let xV : ZMod r → V := fun t => (seq (p₀ + t.val)).1
        let aE : ZMod r → E := fun t => lastY (seq (p₀ + (t - 1).val))
        let bE : ZMod r → E := fun t => secEdge (seq (p₀ + t.val))
        let yV : ZMod r → V := fun t => yOf (seq (p₀ + (t - 1).val))
        have hx_inj : Function.Injective xV := by
          intro s t hst
          have hseq_eq : seq (p₀ + s.val) = seq (p₀ + t.val) := Subtype.ext hst
          have hs_lt : p₀ + s.val < q₀ := by have := ZMod.val_lt s; omega
          have ht_lt : p₀ + t.val < q₀ := by have := ZMod.val_lt t; omega
          have hval_eq : s.val = t.val := by
            rcases lt_trichotomy s.val t.val with h | h | h
            · exact absurd hseq_eq (hmin_q _ _ (by omega) ht_lt)
            · exact h
            · exact absurd hseq_eq.symm (hmin_q _ _ (by omega) hs_lt)
          exact (ZMod.val_injective r) hval_eq
        have ha_link : ∀ t, I.graph.IsLink (aE t) (xV t) (yV t) := by
          intro t
          have hst := hseq_zmod_succ (t - 1)
          rw [sub_add_cancel] at hst
          have hl := hnext_link (seq (p₀ + (t - 1).val))
          simpa [aE, xV, yV, hst] using hl
        have ha_first : ∀ t, IsFirst I S (xV t) (aE t) := by
          intro t
          have hst := hseq_zmod_succ (t - 1)
          rw [sub_add_cancel] at hst
          have hf := hnext_first (seq (p₀ + (t - 1).val))
          simpa [aE, xV, hst] using hf
        have ha_last : ∀ t, IsLast I S (yV t) (aE t) := fun t =>
          hlastY (seq (p₀ + (t - 1).val))
        have hy_inj : Function.Injective yV := by
          intro s t hst
          have ha_eq : aE s = aE t := isLast_unique (ha_last s) (hst ▸ ha_last t)
          have hl1 := ha_link s
          have hl2 := hst ▸ (ha_eq ▸ ha_link t)
          have h12 := hl1.ends_eq.symm.trans hl2.ends_eq
          rcases Sym2.eq_iff.mp h12 with ⟨hx, _⟩ | ⟨hxy, _⟩
          · exact hx_inj hx
          · exact absurd hxy (I.loopless.ne_of_isLink hl1)
        have hb_link : ∀ t, I.graph.IsLink (bE t) (xV t) (yV (t + 1)) := by
          intro t
          dsimp only [bE, xV, yV]
          rw [add_sub_cancel_right]
          exact hyOf_link (seq (p₀ + t.val))
        have hb_second : ∀ t, IsSecond I S (xV t) (bE t) := fun t =>
          hsec (seq (p₀ + t.val))
        let ρ : TanRotation I S :=
          ⟨r, hr_pos, xV, yV, aE, bE, hx_inj, hy_inj, ha_link, hb_link,
           ha_first, ha_last, hb_second⟩
        obtain ⟨s₀, t₀, hsing⟩ := hns ρ
        obtain ⟨hsurv_all, hy_all, hclosed⟩ := singular_rotation_closed ρ hsing
        have hback : ∀ k ≤ p₀, ∃ i : ZMod r, (seq (p₀ - k)).1 = ρ.x i := by
          intro k
          induction k with
          | zero =>
            intro _
            refine ⟨0, ?_⟩
            simp [ρ, xV]
          | succ k ih =>
            intro hle
            obtain ⟨i, hi⟩ := ih (by omega)
            have hstep' : nextV (seq (p₀ - (k + 1))) = seq (p₀ - k) := by
              rw [← hseq_step (p₀ - (k + 1))]
              congr 1; omega
            have hl_next := hnext_link (seq (p₀ - (k + 1)))
            rw [hstep', hi] at hl_next
            have hfl_next := hnext_first (seq (p₀ - (k + 1)))
            rw [hstep', hi] at hfl_next
            have hya : yOf (seq (p₀ - (k + 1))) = ρ.y i := by
              have ha_eq : lastY (seq (p₀ - (k + 1))) = ρ.a i :=
                isFirst_unique hfl_next (ρ.a_first i)
              rw [ha_eq] at hl_next
              have h12 := hl_next.ends_eq.symm.trans (ρ.a_link i).ends_eq
              rcases Sym2.eq_iff.mp h12 with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact absurd h.symm (I.loopless.ne_of_isLink hl_next)
            obtain ⟨j, hj⟩ := hy_all i
            have hl_sec := hyOf_link (seq (p₀ - (k + 1)))
            rw [hya, hj] at hl_sec
            exact hclosed j (secEdge (seq (p₀ - (k + 1)))) (hsec _).1 _ hl_sec.symm
        obtain ⟨i₀, hi₀⟩ := hback p₀ (le_refl p₀)
        have hu0_eq : u₀ = ρ.x i₀ := by simpa [seq] using hi₀
        rw [hu0_eq, hsurv_all i₀]
        exact Finset.card_le_two
      · omega

/-- Extracting a stable half-matching from any reduced Tan table `S` satisfying `FirstLast`,
`DomDeleted`, and surviving degree at most `2` at every vertex: any `M` assigning `0` outside `S`,
`1` to edges at degree-`1` vertices, and `1/2` to edges at degree-`2` vertices is a weakly stable
half-matching. -/
theorem tanExtract_isHalfMatching_and_weaklyStable [Fintype E]
    {I : StrictRoommatesInstance V E} {S : Finset E}
    (hfl : FirstLast I S) (hdom : DomDeleted I S)
    (hdeg : ∀ u : V, (survInc I S u).card ≤ 2) {M : E → ℝ}
    (hM_zero : ∀ e, e ∉ S → M e = 0)
    (hM_val1 : ∀ e u, e ∈ S → I.graph.Inc e u → (survInc I S u).card = 1 → M e = 1)
    (hM_val2 : ∀ e u, e ∈ S → I.graph.Inc e u → (survInc I S u).card = 2 → M e = 1 / 2) :
    IsHalfMatching I.graph M ∧ I.toRoommatesInstance.IsWeaklyStable M := by
  classical
  have hM_load : ∀ u : V, vertexLoad I.graph M u = if (survInc I S u).Nonempty then 1 else 0 := by
    intro u
    rw [vertexLoad_eq]
    have hsub : survInc I S u ⊆ incEdges I.graph u := fun e he =>
      (mem_incEdges I.graph).mpr (mem_survInc.mp he).2
    have hzero : ∀ e ∈ incEdges I.graph u, e ∉ survInc I S u → M e = 0 := by
      intro e he hns
      exact hM_zero e (fun h => hns (mem_survInc.mpr ⟨h, (mem_incEdges I.graph).mp he⟩))
    rw [← Finset.sum_subset hsub hzero]
    have hle2 := hdeg u
    have hcases : (survInc I S u).card = 0 ∨ (survInc I S u).card = 1 ∨
        (survInc I S u).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hempty : survInc I S u = ∅ := Finset.card_eq_zero.mp h0
      simp [hempty]
    · have hne : (survInc I S u).Nonempty := Finset.card_pos.mp (by omega)
      simp only [hne, ↓reduceIte]
      rw [Finset.sum_congr rfl fun e he =>
        hM_val1 e u (mem_survInc.mp he).1 (mem_survInc.mp he).2 h1,
        Finset.sum_const, h1]
      norm_num
    · have hne : (survInc I S u).Nonempty := Finset.card_pos.mp (by omega)
      simp only [hne, ↓reduceIte]
      rw [Finset.sum_congr rfl fun e he =>
        hM_val2 e u (mem_survInc.mp he).1 (mem_survInc.mp he).2 h2,
        Finset.sum_const, h2]
      norm_num
  have hM_cases : ∀ e, M e = 0 ∨ M e = 1 / 2 ∨ M e = 1 := by
    intro e
    by_cases heS : e ∈ S
    · obtain ⟨u, _, hlink⟩ := I.graph.exists_isLink e
      have hu_inc := inc_left_of_isLink hlink
      have hpos : 1 ≤ (survInc I S u).card :=
        Finset.card_pos.mpr ⟨e, mem_survInc.mpr ⟨heS, hu_inc⟩⟩
      have hle2 := hdeg u
      have h12 : (survInc I S u).card = 1 ∨ (survInc I S u).card = 2 := by omega
      rcases h12 with h1 | h2
      · exact Or.inr (Or.inr (hM_val1 e u heS hu_inc h1))
      · exact Or.inr (Or.inl (hM_val2 e u heS hu_inc h2))
    · exact Or.inl (hM_zero e heS)
  have hM_half : IsHalfMatching I.graph M := by
    refine ⟨⟨fun e => ?_, fun u => ?_⟩, hM_cases⟩
    · rcases hM_cases e with h | h | h <;> rw [h] <;> norm_num
    · rw [hM_load u]; split_ifs <;> norm_num
  have hM_pos_iff : ∀ e, 0 < M e ↔ e ∈ S := by
    intro e
    by_cases heS : e ∈ S
    · simp only [heS, iff_true]
      obtain ⟨u, _, hlink⟩ := I.graph.exists_isLink e
      have hu_inc := inc_left_of_isLink hlink
      have hpos : 1 ≤ (survInc I S u).card :=
        Finset.card_pos.mpr ⟨e, mem_survInc.mpr ⟨heS, hu_inc⟩⟩
      have hle2 := hdeg u
      have h12 : (survInc I S u).card = 1 ∨ (survInc I S u).card = 2 := by omega
      rcases h12 with h1 | h2
      · rw [hM_val1 e u heS hu_inc h1]; norm_num
      · rw [hM_val2 e u heS hu_inc h2]; norm_num
    · simp [heS, hM_zero e heS]
  have hM_worst : ∀ u f, IsLast I S u f → I.toRoommatesInstance.worstPref M u = I.pref u f := by
    intro u f hlast
    have hne : (survInc I S u).Nonempty := ⟨f, mem_survInc.mpr ⟨hlast.1, hlast.2.1⟩⟩
    have hsat : IsSaturated I.graph M u := by rw [isSaturated_iff, hM_load u]; simp [hne]
    rw [I.toRoommatesInstance.worstPref_of_saturated hM_half.toFractional hsat]
    have hpos_eq : posIncEdges I.graph M u = survInc I S u := by
      ext e; simp [mem_posIncEdges, mem_survInc, hM_pos_iff, and_comm]
    refine le_antisymm ?_ ?_
    · exact Finset.inf'_le (I.pref u) (by rw [hpos_eq]; exact mem_survInc.mpr ⟨hlast.1, hlast.2.1⟩)
    · rw [Finset.le_inf'_iff]
      intro g hg
      rw [hpos_eq, mem_survInc] at hg
      exact hlast.2.2 g hg.1 hg.2
  refine ⟨hM_half, hM_half.toFractional, fun e hblock => ?_⟩
  obtain ⟨_, u, w, hlink, hpu, hpw⟩ := (I.toRoommatesInstance.isBlockingEdge_iff M e).mp hblock
  by_cases heS : e ∈ S
  · have hu_ne : (survInc I S u).Nonempty :=
      ⟨e, mem_survInc.mpr ⟨heS, inc_left_of_isLink hlink⟩⟩
    have hw_ne : (survInc I S w).Nonempty :=
      ⟨e, mem_survInc.mpr ⟨heS, inc_right_of_isLink hlink⟩⟩
    obtain ⟨lu, hlu⟩ := exists_isLast hu_ne
    obtain ⟨lw, hlw⟩ := exists_isLast hw_ne
    rw [hM_worst u lu hlu] at hpu
    rw [hM_worst w lw hlw] at hpw
    have he_ne_lu : e ≠ lu := fun h => by subst h; exact lt_irrefl _ hpu
    have he_first_u : IsFirst I S u e := by
      have hsub : ({e, lu} : Finset E) ⊆ survInc I S u := by
        intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact mem_survInc.mpr ⟨heS, inc_left_of_isLink hlink⟩
        · exact mem_survInc.mpr ⟨hlu.1, hlu.2.1⟩
      have hcard_eq : ({e, lu} : Finset E).card = (survInc I S u).card := by
        have h1 : ({e, lu} : Finset E).card = 2 := Finset.card_pair he_ne_lu
        have h2 := Finset.card_le_card hsub
        have h3 := hdeg u
        omega
      have heq_set : survInc I S u = {e, lu} :=
        (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      refine ⟨heS, inc_left_of_isLink hlink, fun g hgS hgu => ?_⟩
      have hg_mem : g ∈ survInc I S u := mem_survInc.mpr ⟨hgS, hgu⟩
      rw [heq_set, Finset.mem_insert, Finset.mem_singleton] at hg_mem
      rcases hg_mem with rfl | rfl
      · exact le_refl _
      · exact le_of_lt hpu
    have he_last_w : IsLast I S w e := hfl e u w hlink he_first_u
    have he_eq_lw : e = lw := isLast_unique he_last_w hlw
    subst he_eq_lw
    exact lt_irrefl _ hpw
  · rcases hdom e u w hlink heS with ⟨f, hlast, hlt⟩ | ⟨f, hlast, hlt⟩
    · rw [hM_worst u f hlast] at hpu; linarith
    · rw [hM_worst w f hlast] at hpw; linarith

/-- **Tan (1991) / Cechlárová–Fleiner (2005)** (`main.tex:294-295, 315`):
every finite strict stable roommates instance on a loopless multigraph admits a stable
half-matching. -/
theorem exists_stable_halfMatching [Finite V] [Fintype E] (I : StrictRoommatesInstance V E) :
    ∃ M : E → ℝ, IsHalfMatching I.graph M ∧ I.toRoommatesInstance.IsWeaklyStable M := by
  classical
  obtain ⟨S₀, hfl₀, hdom₀⟩ := exists_phase1_table I
  obtain ⟨S, hfl, hdom, hdeg⟩ := exists_phase2_table hfl₀ hdom₀
  let endL : E → V := fun e => (I.graph.exists_isLink e).choose
  let endR : E → V := fun e => (I.graph.exists_isLink e).choose_spec.choose
  have hend_link : ∀ e, I.graph.IsLink e (endL e) (endR e) := fun e =>
    (I.graph.exists_isLink e).choose_spec.choose_spec
  let M : E → ℝ := fun e =>
    if e ∉ S then 0
    else if (survInc I S (endL e)).card = 1 then 1
    else 1 / 2
  have hM_val_of_card1 : ∀ e u, e ∈ S → I.graph.Inc e u → (survInc I S u).card = 1 → M e = 1 := by
    intro e u heS heu hcard1
    have hmem : u ∈ I.graph.ends e := (Multigraph.inc_iff _).mp heu
    rw [(hend_link e).ends_eq, Sym2.mem_iff] at hmem
    have hL1 : (survInc I S (endL e)).card = 1 := by
      rcases hmem with rfl | rfl
      · exact hcard1
      · exact card_eq_one_partner hfl (hend_link e).symm heS hcard1
    simp [M, heS, hL1]
  have hM_val_of_card2 : ∀ e u, e ∈ S → I.graph.Inc e u → (survInc I S u).card = 2 →
      M e = 1 / 2 := by
    intro e u heS heu hcard2
    have hmem : u ∈ I.graph.ends e := (Multigraph.inc_iff _).mp heu
    rw [(hend_link e).ends_eq, Sym2.mem_iff] at hmem
    have hLne1 : (survInc I S (endL e)).card ≠ 1 := by
      rcases hmem with rfl | rfl
      · omega
      · intro hL1
        have hR1 := card_eq_one_partner hfl (hend_link e) heS hL1
        omega
    simp [M, heS, hLne1]
  exact ⟨M, tanExtract_isHalfMatching_and_weaklyStable hfl hdom hdeg
    (fun e he => by simp [M, he]) hM_val_of_card1 hM_val_of_card2⟩

/-- Tan's (1991) / Cechlárová–Fleiner's (2005) stable half-matching for a finite strict stable
roommates instance (`main.tex:294-295, 315`). -/
noncomputable def tanHalfMatching [Finite V] [Fintype E] (I : StrictRoommatesInstance V E) :
    E → ℝ :=
  (exists_stable_halfMatching I).choose

theorem tanHalfMatching_isHalfMatching [Finite V] [Fintype E] (I : StrictRoommatesInstance V E) :
    IsHalfMatching I.graph (tanHalfMatching I) :=
  (exists_stable_halfMatching I).choose_spec.1

theorem tanHalfMatching_isWeaklyStable [Finite V] [Fintype E] (I : StrictRoommatesInstance V E) :
    I.toRoommatesInstance.IsWeaklyStable (tanHalfMatching I) :=
  (exists_stable_halfMatching I).choose_spec.2

/-- Key domination consequence of weak stability on a `StrictRoommatesInstance`:
if `e = (u, w)` satisfies `M e < 1`, then at least one endpoint `x ∈ {u, w}` is saturated in `M`
and weakly prefers every positive edge of `M` at `x` to `e` (strictly for edges `≠ e`). -/
theorem StrictRoommatesInstance.IsWeaklyStable.dominated_at_endpoint [Fintype E]
    {I : StrictRoommatesInstance V E} {M : E → ℝ} (hM : I.toRoommatesInstance.IsWeaklyStable M)
    {e : E} {u w : V} (hlink : I.graph.IsLink e u w) (hlt : M e < 1) :
    (IsSaturated I.graph M u ∧ ∀ c, I.graph.Inc c u → 0 < M c → I.pref u e ≤ I.pref u c) ∨
    (IsSaturated I.graph M w ∧ ∀ c, I.graph.Inc c w → 0 < M c → I.pref w e ≤ I.pref w c) := by
  have hnb := hM.no_blocking e
  rw [I.toRoommatesInstance.isBlockingEdge_iff] at hnb
  have hnot : ¬ (I.toRoommatesInstance.worstPref M u < I.pref u e ∧
      I.toRoommatesInstance.worstPref M w < I.pref w e) := fun h =>
    hnb ⟨hlt, u, w, hlink, h.1, h.2⟩
  by_cases hu : I.pref u e ≤ I.toRoommatesInstance.worstPref M u
  · left
    have hsat : IsSaturated I.graph M u := by
      by_contra hns
      have hunsat := (hM.toFractional.isUnsaturated_iff_not_isSaturated u).mpr hns
      rw [I.toRoommatesInstance.worstPref_of_unsaturated hM.toFractional hunsat] at hu
      linarith [I.prefEmpty_lt_pref u e (inc_left_of_isLink hlink)]
    exact ⟨hsat, fun c hc hpos =>
      le_trans hu (I.toRoommatesInstance.worstPref_le_of_pos hM.toFractional hc hpos)⟩
  · right
    have hw : I.pref w e ≤ I.toRoommatesInstance.worstPref M w := by
      by_contra hnw
      exact hnot ⟨not_le.mp hu, not_le.mp hnw⟩
    have hsat : IsSaturated I.graph M w := by
      by_contra hns
      have hunsat := (hM.toFractional.isUnsaturated_iff_not_isSaturated w).mpr hns
      rw [I.toRoommatesInstance.worstPref_of_unsaturated hM.toFractional hunsat] at hw
      linarith [I.prefEmpty_lt_pref w e (inc_right_of_isLink hlink)]
    exact ⟨hsat, fun c hc hpos =>
      le_trans hw (I.toRoommatesInstance.worstPref_le_of_pos hM.toFractional hc hpos)⟩

end TanAlgorithm

/-! ### Meta-Algorithm Parallel-Copy Multigraph and Projection (`main.tex:305-321`) -/

section MetaProjection

variable {V : Type u} {E : Type v} {E' : Type w}

/-- Parallel-copy multigraph `G'` obtained from `G` via a copy-to-edge projection `proj : E' → E`
(`main.tex:312-314`). -/
def copyMultigraph (G : Multigraph V E) (proj : E' → E) : Multigraph V E' where
  ends e' := G.ends (proj e')

theorem copyMultigraph_isLink (G : Multigraph V E) (proj : E' → E) (e' : E') (u w : V) :
    (copyMultigraph G proj).IsLink e' u w ↔ G.IsLink (proj e') u w := by
  simp only [Multigraph.isLink_iff, copyMultigraph]

theorem copyMultigraph_inc (G : Multigraph V E) (proj : E' → E) (e' : E') (w : V) :
    (copyMultigraph G proj).Inc e' w ↔ G.Inc (proj e') w := by
  simp only [Multigraph.inc_iff, copyMultigraph]

theorem copyMultigraph_isLoopless {G : Multigraph V E} (hG : G.IsLoopless) (proj : E' → E) :
    (copyMultigraph G proj).IsLoopless := by
  rw [Multigraph.isLoopless_iff]
  intro e'
  exact (Multigraph.isLoopless_iff G).mp hG (proj e')

/-- Projection step of Csáji's meta-algorithm (`main.tex:316-318`): sum the weights of all parallel
copies `e'` of each original edge `e`. -/
noncomputable def metaProjection [Fintype E'] (proj : E' → E) (M' : E' → ℝ) (e : E) : ℝ := by
  classical
  exact ∑ e' ∈ Finset.univ.filter fun x => proj x = e, M' e'

theorem metaProjection_eq [Fintype E'] (proj : E' → E) (M' : E' → ℝ) (e : E)
    [∀ x, Decidable (proj x = e)] :
    metaProjection proj M' e = ∑ e' ∈ Finset.univ.filter fun x => proj x = e, M' e' := by
  classical
  simp only [metaProjection]
  congr 1
  ext x
  simp

theorem metaProjection_nonneg [Fintype E'] (proj : E' → E) {M' : E' → ℝ}
    (hnn : ∀ e', 0 ≤ M' e') (e : E) : 0 ≤ metaProjection proj M' e := by
  classical
  rw [metaProjection_eq]
  exact Finset.sum_nonneg fun e' _ => hnn e'

theorem le_metaProjection [Fintype E'] (proj : E' → E) {M' : E' → ℝ}
    (hnn : ∀ c, 0 ≤ M' c) (e' : E') : M' e' ≤ metaProjection proj M' (proj e') := by
  classical
  rw [metaProjection_eq]
  exact Finset.single_le_sum (fun c _ => hnn c) (Finset.mem_filter.mpr ⟨Finset.mem_univ e', rfl⟩)

theorem pos_metaProjection_iff [Fintype E'] (proj : E' → E) {M' : E' → ℝ}
    (hnn : ∀ c, 0 ≤ M' c) (e : E) :
    0 < metaProjection proj M' e ↔ ∃ e', proj e' = e ∧ 0 < M' e' := by
  classical
  rw [metaProjection_eq, Finset.sum_pos_iff_of_nonneg (fun c _ => hnn c)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem vertexLoad_metaProjection [Fintype E] [Fintype E'] (G : Multigraph V E) (proj : E' → E)
    (M' : E' → ℝ) (w : V) :
    vertexLoad G (metaProjection proj M') w = vertexLoad (copyMultigraph G proj) M' w := by
  classical
  simp only [vertexLoad_eq, metaProjection_eq]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e'
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_incEdges,
      copyMultigraph_inc]
    constructor
    · rintro ⟨e, he, rfl⟩; exact he
    · intro h; exact ⟨proj e', h, rfl⟩
  · intro e₁ _ e₂ _ hne
    change Disjoint (Finset.univ.filter fun x => proj x = e₁)
      (Finset.univ.filter fun x => proj x = e₂)
    rw [Finset.disjoint_filter]
    intro e' _ h1 h2; exact hne (h1.symm.trans h2)

theorem matchingSize_metaProjection [Fintype E] [Fintype E'] (proj : E' → E) (M' : E' → ℝ) :
    matchingSize (metaProjection proj M') = matchingSize M' := by
  classical
  simp only [matchingSize_eq, metaProjection_eq]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e'; simp
  · intro e₁ _ e₂ _ hne
    change Disjoint (Finset.univ.filter fun x => proj x = e₁)
      (Finset.univ.filter fun x => proj x = e₂)
    rw [Finset.disjoint_filter]
    intro e' _ h1 h2; exact hne (h1.symm.trans h2)

theorem isSaturated_metaProjection_iff [Fintype E] [Fintype E'] (G : Multigraph V E)
    (proj : E' → E) (M' : E' → ℝ) (w : V) :
    IsSaturated G (metaProjection proj M') w ↔ IsSaturated (copyMultigraph G proj) M' w := by
  simp only [isSaturated_iff, vertexLoad_metaProjection]

theorem isUnsaturated_metaProjection_iff [Fintype E] [Fintype E'] (G : Multigraph V E)
    (proj : E' → E) (M' : E' → ℝ) (w : V) :
    IsUnsaturated G (metaProjection proj M') w ↔ IsUnsaturated (copyMultigraph G proj) M' w := by
  simp only [isUnsaturated_iff, vertexLoad_metaProjection]

theorem isFractionalMatching_metaProjection [Fintype E] [Fintype E'] (G : Multigraph V E)
    (proj : E' → E) {M' : E' → ℝ} (hM' : IsFractionalMatching (copyMultigraph G proj) M') :
    IsFractionalMatching G (metaProjection proj M') := by
  refine ⟨metaProjection_nonneg proj hM'.nonneg, fun w => ?_⟩
  rw [vertexLoad_metaProjection]
  exact hM'.vertexLoad_le_one w

/-- Projection of any half-matching on the parallel-copy multigraph is again a half-matching on `G`
(`main.tex:318`). -/
theorem isHalfMatching_metaProjection [Fintype E] [Fintype E'] (G : Multigraph V E)
    (proj : E' → E) {M' : E' → ℝ} (hM' : IsHalfMatching (copyMultigraph G proj) M') :
    IsHalfMatching G (metaProjection proj M') := by
  classical
  have hfrac := isFractionalMatching_metaProjection G proj hM'.toFractional
  refine ⟨hfrac, fun e => ?_⟩
  have hle1 : metaProjection proj M' e ≤ 1 := hfrac.le_one e
  have h2nat : ∃ k : ℕ, 2 * metaProjection proj M' e = (k : ℝ) := by
    rw [metaProjection_eq, Finset.mul_sum]
    have hterm : ∀ c : E', ∃ k : ℕ, 2 * M' c = (k : ℝ) := fun c => by
      rcases hM'.half_integral c with h | h | h
      · exact ⟨0, by rw [h]; norm_num⟩
      · exact ⟨1, by rw [h]; norm_num⟩
      · exact ⟨2, by rw [h]; norm_num⟩
    refine ⟨∑ c ∈ Finset.univ.filter fun x => proj x = e, (hterm c).choose, ?_⟩
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun c _ => (hterm c).choose_spec
  obtain ⟨k, hk⟩ := h2nat
  have hk_le : k ≤ 2 := by
    have : (k : ℝ) ≤ 2 := by linarith
    exact_mod_cast this
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · left; simp at hk; linarith
  · right; left; simp at hk; linarith
  · right; right; norm_num at hk; linarith

/-- Rank embedding of a strict total order on a finite type into `ℝ` with values `≥ 1`
(strictly positive, preserving strict order `lt x y ↔ ordRank lt x < ordRank lt y`). -/
noncomputable def ordRank {α : Type u} [Fintype α] (lt : α → α → Prop) (x : α) : ℝ := by
  classical
  exact 1 + ((Finset.univ.filter fun y => lt y x).card : ℝ)

theorem one_le_ordRank {α : Type u} [Fintype α] (lt : α → α → Prop) (x : α) :
    1 ≤ ordRank lt x := by
  classical
  unfold ordRank
  have : (0 : ℝ) ≤ ((Finset.univ.filter fun y => lt y x).card : ℝ) := Nat.cast_nonneg _
  linarith

theorem ordRank_pos {α : Type u} [Fintype α] (lt : α → α → Prop) (x : α) :
    0 < ordRank lt x := by
  linarith [one_le_ordRank lt x]

theorem ordRank_lt_iff {α : Type u} [Fintype α] {lt : α → α → Prop}
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (htrich : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (x y : α) : ordRank lt x < ordRank lt y ↔ lt x y := by
  classical
  have hmono : ∀ a b, lt a b → ordRank lt a < ordRank lt b := by
    intro a b hab
    unfold ordRank
    have hsub : (Finset.univ.filter fun z => lt z a) ⊂ (Finset.univ.filter fun z => lt z b) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, by simp [hab], by simp [hirr a]⟩
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact htrans z a b hz hab
    have hcard : (Finset.univ.filter fun z => lt z a).card <
        (Finset.univ.filter fun z => lt z b).card := Finset.card_lt_card hsub
    have hcast : ((Finset.univ.filter fun z => lt z a).card : ℝ) <
        ((Finset.univ.filter fun z => lt z b).card : ℝ) := by exact_mod_cast hcard
    linarith
  constructor
  · intro hlt
    rcases htrich x y with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (hmono y x h)) (lt_irrefl _)
  · exact hmono x y

theorem ordRank_ne_of_ne {α : Type u} [Fintype α] {lt : α → α → Prop}
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (htrich : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    {x y : α} (hne : x ≠ y) : ordRank lt x ≠ ordRank lt y := by
  rcases htrich x y with h | heq | h
  · exact ne_of_lt ((ordRank_lt_iff hirr htrans htrich x y).mpr h)
  · exact absurd heq hne
  · exact ne_of_gt ((ordRank_lt_iff hirr htrans htrich y x).mpr h)

/-- Transferring `IsHalfMatching`, weak stability, and `metaProjection` across an edge-set
equivalence `eIso : E₁ ≃ E₂` that preserves incidence and strict preference ordering at every
vertex. -/
theorem StrictRoommatesInstance.isWeaklyStable_of_orderIso
    {V : Type u} {E₁ : Type v} {E₂ : Type w} [Fintype E₁] [Fintype E₂]
    {I₁ : StrictRoommatesInstance V E₁} {I₂ : StrictRoommatesInstance V E₂}
    (eIso : E₁ ≃ E₂)
    (hlink : ∀ e u v, I₁.graph.IsLink e u v ↔ I₂.graph.IsLink (eIso e) u v)
    (hord : ∀ v e₁ e₂, I₁.graph.Inc e₁ v → I₁.graph.Inc e₂ v →
      (I₁.pref v e₁ < I₁.pref v e₂ ↔ I₂.pref v (eIso e₁) < I₂.pref v (eIso e₂)))
    {M₁ : E₁ → ℝ}
    (hM₁_half : IsHalfMatching I₁.graph M₁)
    (hM₁_stab : I₁.toRoommatesInstance.IsWeaklyStable M₁) :
    let M₂ : E₂ → ℝ := fun e₂ => M₁ (eIso.symm e₂)
    IsHalfMatching I₂.graph M₂ ∧ I₂.toRoommatesInstance.IsWeaklyStable M₂ := by
  classical
  let M₂ : E₂ → ℝ := fun e₂ => M₁ (eIso.symm e₂)
  have hinc : ∀ e v, I₁.graph.Inc e v ↔ I₂.graph.Inc (eIso e) v := fun e v => by
    constructor
    · intro h; exact inc_left_of_isLink ((hlink e v _).mp (isLink_otherEnd h))
    · intro h; exact inc_left_of_isLink ((hlink e v _).mpr (isLink_otherEnd h))
  have hload : ∀ v, vertexLoad I₂.graph M₂ v = vertexLoad I₁.graph M₁ v := fun v => by
    rw [vertexLoad_eq, vertexLoad_eq]
    refine Finset.sum_bij (fun e₂ _ => eIso.symm e₂)
      (fun e₂ he₂ => (mem_incEdges I₁.graph).mpr
        ((hinc (eIso.symm e₂) v).mpr (by simpa using (mem_incEdges I₂.graph).mp he₂)))
      (fun _ _ _ _ h => eIso.symm.injective h)
      (fun e₁ he₁ => ⟨eIso e₁,
        (mem_incEdges I₂.graph).mpr ((hinc e₁ v).mp ((mem_incEdges I₁.graph).mp he₁)),
        eIso.symm_apply_apply e₁⟩)
      (fun _ _ => rfl)
  have hM₂_frac : IsFractionalMatching I₂.graph M₂ :=
    ⟨fun e => hM₁_half.toFractional.nonneg _,
     fun v => by rw [hload v]; exact hM₁_half.toFractional.vertexLoad_le_one v⟩
  have hM₂_half : IsHalfMatching I₂.graph M₂ := ⟨hM₂_frac, fun e => hM₁_half.half_integral _⟩
  refine ⟨hM₂_half, hM₂_frac, fun e₂ hblk => ?_⟩
  obtain ⟨hM₂_lt, u, w, hlink₂, hu_lt, hw_lt⟩ :=
    (I₂.toRoommatesInstance.isBlockingEdge_iff M₂ e₂).mp hblk
  let e₁ := eIso.symm e₂
  have heq₂ : eIso e₁ = e₂ := eIso.apply_symm_apply e₂
  have hlink₁ : I₁.graph.IsLink e₁ u w := (hlink e₁ u w).mpr (heq₂.symm ▸ hlink₂)
  have hM₁_lt : M₁ e₁ < 1 := hM₂_lt
  have hworst_lt : ∀ v, I₁.graph.Inc e₁ v →
      I₂.toRoommatesInstance.worstPref M₂ v < I₂.pref v e₂ →
      I₁.toRoommatesInstance.worstPref M₁ v < I₁.pref v e₁ := by
    intro v hv₁ hlt₂
    by_cases hsat₁ : IsSaturated I₁.graph M₁ v
    · have hsat₂ : IsSaturated I₂.graph M₂ v := by
        rw [isSaturated_iff, hload v]; exact (isSaturated_iff ..).mp hsat₁
      obtain ⟨f₂, hf₂_inc, hf₂_pos, hf₂_eq⟩ :=
        I₂.toRoommatesInstance.exists_pos_edge_worstPref hM₂_frac hsat₂
      let f₁ := eIso.symm f₂
      have hf₁_inc : I₁.graph.Inc f₁ v := (hinc f₁ v).mpr (by simpa [f₁] using hf₂_inc)
      have hf₁_lt : I₁.pref v f₁ < I₁.pref v e₁ :=
        (hord v f₁ e₁ hf₁_inc hv₁).mpr (by simpa [f₁, heq₂, hf₂_eq] using hlt₂)
      exact lt_of_le_of_lt
        (I₁.toRoommatesInstance.worstPref_le_of_pos hM₁_half.toFractional hf₁_inc hf₂_pos) hf₁_lt
    · have hunsat₁ := (hM₁_half.toFractional.isUnsaturated_iff_not_isSaturated v).mpr hsat₁
      rw [I₁.toRoommatesInstance.worstPref_of_unsaturated hM₁_half.toFractional hunsat₁]
      exact I₁.prefEmpty_lt_pref v e₁ hv₁
  exact hM₁_stab.no_blocking e₁ ((I₁.toRoommatesInstance.isBlockingEdge_iff M₁ e₁).mpr
    ⟨hM₁_lt, u, w, hlink₁, hworst_lt u (inc_left_of_isLink hlink₁) hu_lt,
      hworst_lt w (inc_right_of_isLink hlink₁) hw_lt⟩)

end MetaProjection

end Papers.arxiv_2409_16173
