module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Laura Bussi, Vincenzo
   Ciancia, David Fernández-Duque, David Gabelaia, "Logics of polyhedral reachability",
   arXiv:2406.16056, https://arxiv.org/abs/2406.16056. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16056.Polyhedra
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

/-!
# The Nerve of a Kripke Model and Kripke–Polyhedral Equivalence

This module formalizes Section 4 of *Logics of polyhedral reachability* (`arXiv:2406.16056`):
the nerve poset `N(W)` of finite nonempty chains (`NerveChain`), the nerve model `N(ℳ)`
(`nerveModel`), geometric realization of `N(ℳ)` as the Kripke companion of a polyhedral model
(Theorem `theoNerve`, `main.tex:477-479`), up-down morphisms (`IsUpDownMorphism`,
`main.tex:484-495`) with a counterexample to the literal one-directional `(atom)` clause,
formula preservation along up-down morphisms (Lemma `lemmPmorphPreserve`, `main.tex:500-509`),
the fact that `max : N(W) → W` is an up-down morphism (Lemma `lemmNerveMorph`, `main.tex:513-522`),
and the equivalence of finite poset and polyhedral satisfiability/validity
(Theorem `theoKripkePoly`, `main.tex:526-535`).

## Main definitions

- `NerveChain` and `NerveChain.maxElem`: finite nonempty chains in a poset `W` ordered by
  inclusion, with maximal element `max : N(W) → W`.
- `nerveModel`: the nerve Alexandroff model `N(ℳ)`.
- `IsUpDownMorphism`: up-down morphisms between Alexandroff / poset models.

## Main results

- `exists_polyhedralModel_nerve`: Theorem `theoNerve` (`main.tex:477-479`).
- `upDownMorphism_literal_counterexample`: counterexample showing Lemma `lemmPmorphPreserve` fails
  under the one-directional `(atom)` condition at `main.tex:487`.
- `IsUpDownMorphism.eval_eq_preimage`: Lemma `lemmPmorphPreserve` (`main.tex:500-502`).
- `nerveModel_isUpDownMorphism_maxElem`: Lemma `lemmNerveMorph` (`main.tex:513-515`).
- `satisfiable_finitePoset_iff_polyhedral` and `valid_finitePoset_iff_polyhedral`:
  Theorem `theoKripkePoly` (`main.tex:526-528`).
-/

public section

namespace Papers.arxiv_2406_16056

open Set

/-- An element of the nerve `N(W)` of a poset `W` (`main.tex:469-472`): a finite nonempty chain
in `W`, ordered by inclusion. -/
@[ext]
structure NerveChain (W : Type*) [PartialOrder W] where
  /-- Underlying finite set of elements of the chain. -/
  carrier : Finset W
  /-- The chain is nonempty. -/
  nonempty : carrier.Nonempty
  /-- Every pair of elements in `carrier` is comparable. -/
  isChain : IsChain (· ≤ ·) (carrier : Set W)

namespace NerveChain

variable {W : Type*} [PartialOrder W]

instance : PartialOrder (NerveChain W) :=
  PartialOrder.lift NerveChain.carrier (fun _ _ h => NerveChain.ext h)

theorem le_iff {c₁ c₂ : NerveChain W} : c₁ ≤ c₂ ↔ c₁.carrier ⊆ c₂.carrier := Iff.rfl

theorem lt_iff {c₁ c₂ : NerveChain W} : c₁ < c₂ ↔ c₁.carrier ⊂ c₂.carrier := Iff.rfl

instance [Finite W] : Finite (NerveChain W) :=
  Finite.of_injective NerveChain.carrier (fun _ _ h => NerveChain.ext h)

private lemma exists_max_of_chain (s : Finset W) (hne : s.Nonempty)
    (hch : IsChain (· ≤ ·) (s : Set W)) :
    ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hch_s : IsChain (· ≤ ·) (s : Set W) :=
        hch.mono (by intro x hx; exact Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
      obtain ⟨m, hms, hm⟩ := ih hs hch_s
      have hcmp : a ≤ m ∨ m ≤ a := by
        have h1 : a ∈ ((insert a s : Finset W) : Set W) :=
          Finset.mem_coe.2 (Finset.mem_insert_self a s)
        have h2 : m ∈ ((insert a s : Finset W) : Set W) :=
          Finset.mem_coe.2 (Finset.mem_insert_of_mem hms)
        rcases eq_or_ne a m with rfl | hne_am
        · exact Or.inl le_rfl
        · exact hch h1 h2 hne_am
      rcases hcmp with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hms, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hxs
        · exact ham
        · exact hm x hxs
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hxs
        · exact le_rfl
        · exact (hm x hxs).trans hma
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, by simp, fun x hx => (Finset.mem_singleton.1 hx).le⟩

/-- The maximal element `max(c) ∈ W` of a finite nonempty chain `c ∈ N(W)` (`main.tex:470`). -/
noncomputable def maxElem (c : NerveChain W) : W :=
  Classical.choose (exists_max_of_chain c.carrier c.nonempty c.isChain)

/-- `maxElem c` belongs to `c.carrier`. -/
theorem maxElem_mem (c : NerveChain W) : c.maxElem ∈ c.carrier :=
  (Classical.choose_spec (exists_max_of_chain c.carrier c.nonempty c.isChain)).1

/-- Every element of `c.carrier` is `≤ maxElem c`. -/
theorem le_maxElem (c : NerveChain W) {x : W} (hx : x ∈ c.carrier) : x ≤ c.maxElem :=
  (Classical.choose_spec (exists_max_of_chain c.carrier c.nonempty c.isChain)).2 x hx

/-- Uniqueness characterization of `maxElem c`. -/
theorem maxElem_eq_iff (c : NerveChain W) (m : W) :
    c.maxElem = m ↔ m ∈ c.carrier ∧ ∀ x ∈ c.carrier, x ≤ m := by
  constructor
  · rintro rfl
    exact ⟨c.maxElem_mem, fun x hx => c.le_maxElem hx⟩
  · rintro ⟨hm, hle⟩
    exact le_antisymm (hle c.maxElem c.maxElem_mem) (c.le_maxElem hm)

/-- `maxElem` is monotone with respect to chain inclusion. -/
theorem maxElem_mono {c₁ c₂ : NerveChain W} (h : c₁ ≤ c₂) : c₁.maxElem ≤ c₂.maxElem :=
  c₂.le_maxElem (h c₁.maxElem_mem)

/-- Singleton chain `{w}` in `N(W)`. -/
def singleton (w : W) : NerveChain W where
  carrier := {w}
  nonempty := Finset.singleton_nonempty w
  isChain := by
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy

@[simp] theorem maxElem_singleton (w : W) : (singleton w).maxElem = w := by
  rw [maxElem_eq_iff]
  exact ⟨Finset.mem_singleton_self w, fun x hx => by
    simp only [singleton, Finset.mem_singleton] at hx; exact hx.le⟩

/-- Adjoining an upper bound `u ≥ max(c)` to a chain `c` yields a chain `c ∪ {u}`. -/
noncomputable def insertTop (c : NerveChain W) (u : W) (hu : c.maxElem ≤ u) : NerveChain W := by
  classical
  refine ⟨insert u c.carrier, ⟨u, Finset.mem_insert_self _ _⟩, ?_⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact Or.inr ((c.le_maxElem hy).trans hu)
  · exact Or.inl ((c.le_maxElem hx).trans hu)
  · exact c.isChain hx hy hxy

theorem le_insertTop (c : NerveChain W) (u : W) (hu : c.maxElem ≤ u) :
    c ≤ c.insertTop u hu := by
  classical
  intro x hx
  exact Finset.mem_insert_of_mem hx

theorem singleton_le_insertTop (c : NerveChain W) (u : W) (hu : c.maxElem ≤ u) :
    singleton u ≤ c.insertTop u hu := by
  classical
  intro x hx
  simp only [singleton, Finset.mem_singleton] at hx
  exact hx ▸ Finset.mem_insert_self u c.carrier

theorem maxElem_insertTop (c : NerveChain W) (u : W) (hu : c.maxElem ≤ u) :
    (c.insertTop u hu).maxElem = u := by
  classical
  rw [maxElem_eq_iff]
  refine ⟨Finset.mem_insert_self _ _, fun x hx => ?_⟩
  rcases Finset.mem_insert.1 hx with rfl | hxc
  · exact le_rfl
  · exact (c.le_maxElem hxc).trans hu

/-- Two-element chain `{v, u}` for `v ≤ u`. -/
noncomputable def pair {v u : W} (hvu : v ≤ u) : NerveChain W :=
  (singleton v).insertTop u (by simpa using hvu)

theorem singleton_left_le_pair {v u : W} (hvu : v ≤ u) : singleton v ≤ pair hvu :=
  le_insertTop _ _ _

theorem singleton_right_le_pair {v u : W} (hvu : v ≤ u) : singleton u ≤ pair hvu :=
  singleton_le_insertTop _ _ _

theorem maxElem_pair {v u : W} (hvu : v ≤ u) : (pair hvu).maxElem = u :=
  maxElem_insertTop _ _ _

end NerveChain

/-- The nerve model `N(ℳ) = (N(W), ⊆, ⟦·⟧^N)` of a poset model `ℳ` (`main.tex:470-472`). -/
def nerveModel {W : Type*} [PartialOrder W] {α : Type*}
    (M : AlexandroffModel W α) : AlexandroffModel (NerveChain W) α where
  val p := {c : NerveChain W | c.maxElem ∈ M.val p}

/-- **Theorem `theoNerve`** (`main.tex:477-479`): for every finite poset model `ℳ = (W, ≼, ⟦·⟧)`,
there exists a polyhedral model `𝒳` (in `EuclideanSpace ℝ (Fin n)` with `n = |W|`) whose Kripke
companion `ℳ(𝒳)` is isomorphic to `N(ℳ)` via an order isomorphism preserving all valuations. -/
theorem exists_polyhedralModel_nerve {W : Type*} [PartialOrder W] [Finite W] {α : Type*}
    (M : AlexandroffModel W α) :
    ∃ (n : ℕ) (X : PolyhedralModel n α) (e : NerveChain W ≃o X.complex.faces),
      ∀ p c, c ∈ (nerveModel M).val p ↔ e c ∈ X.kripkeCompanion.val p := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let n : ℕ := Fintype.card W
  let eW : W ≃ Fin n := Fintype.equivFin W
  let emb : W → EuclideanSpace ℝ (Fin n) := fun w =>
    WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => ℝ) (eW w) (1 : ℝ))
  have hemb_coord : ∀ w i, emb w i = Pi.single (M := fun _ : Fin n => ℝ) (eW w) (1 : ℝ) i :=
    fun _ _ => rfl
  have hemb_inj : Function.Injective emb := by
    intro w₁ w₂ h
    have hc : emb w₁ (eW w₁) = emb w₂ (eW w₁) :=
      congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin n) => ⇑v) h) (eW w₁)
    rw [hemb_coord, hemb_coord, Pi.single_eq_same] at hc
    by_contra hne
    have hne' : eW w₁ ≠ eW w₂ := fun h' => hne (eW.injective h')
    rw [Pi.single_eq_of_ne hne'] at hc
    norm_num at hc
  have hlin : LinearIndependent ℝ emb := by
    rw [Fintype.linearIndependent_iff]
    intro g hg w₀
    have hcoord : (∑ w : W, g w • emb w) (eW w₀) = 0 := by
      rw [hg]; rfl
    have hsum : (∑ w : W, g w • emb w) (eW w₀) = ∑ w : W, g w * emb w (eW w₀) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    rw [hsum] at hcoord
    rw [Finset.sum_eq_single w₀] at hcoord
    · rw [hemb_coord, Pi.single_eq_same, mul_one] at hcoord
      exact hcoord
    · intro w _ hww₀
      rw [hemb_coord, Pi.single_eq_of_ne (fun h' => hww₀ (eW.injective h').symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ w₀) h
  let abst : PreAbstractSimplicialComplex (EuclideanSpace ℝ (Fin n)) :=
    { faces := {s | ∃ c : NerveChain W, c.carrier.image emb = s}
      isRelLowerSet_faces := by
        rintro s ⟨c, rfl⟩
        refine ⟨c.nonempty.image emb, fun t hts htne => ?_⟩
        let sub : Finset W := c.carrier.filter (fun w => emb w ∈ t)
        have hsub_sub : sub ⊆ c.carrier := Finset.filter_subset _ _
        have hsub_ne : sub.Nonempty := by
          obtain ⟨y, hyt⟩ := htne
          obtain ⟨w, hwc, rfl⟩ := Finset.mem_image.1 (hts hyt)
          exact ⟨w, Finset.mem_filter.2 ⟨hwc, hyt⟩⟩
        have hsub_chain : IsChain (· ≤ ·) (sub : Set W) :=
          c.isChain.mono (Finset.coe_subset.2 hsub_sub)
        refine ⟨⟨sub, hsub_ne, hsub_chain⟩, ?_⟩
        ext y
        simp only [Finset.mem_image, sub, Finset.mem_filter]
        constructor
        · rintro ⟨w, ⟨_, hwy⟩, rfl⟩; exact hwy
        · intro hyt
          obtain ⟨w, hwc, rfl⟩ := Finset.mem_image.1 (hts hyt)
          exact ⟨w, ⟨hwc, hyt⟩, rfl⟩ }
  have hsub_range : (⋃ s ∈ abst.faces, (s : Set (EuclideanSpace ℝ (Fin n)))) ⊆
      Set.range emb := by
    intro y hy
    simp only [abst, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe] at hy
    obtain ⟨_, ⟨c, rfl⟩, hyc⟩ := hy
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hyc
    exact ⟨w, rfl⟩
  let K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)) :=
    Geometry.SimplicialComplex.ofAffineIndependent abst
      (hlin.affineIndependent.range.mono hsub_range)
  have hK_fin : K.faces.Finite := by
    have hfaces_eq : K.faces = Set.range (fun c : NerveChain W => c.carrier.image emb) := by
      ext s
      change (∃ c : NerveChain W, c.carrier.image emb = s) ↔ _
      rfl
    rw [hfaces_eq]
    exact Set.finite_range _
  let e : NerveChain W ≃o K.faces :=
    { toFun := fun c => ⟨c.carrier.image emb, ⟨c, rfl⟩⟩
      invFun := fun s => Classical.choose s.2
      left_inv := fun c => by
        have hspec : (Classical.choose (⟨c, rfl⟩ : ∃ c' : NerveChain W,
            c'.carrier.image emb = c.carrier.image emb)).carrier.image emb = c.carrier.image emb :=
          Classical.choose_spec (⟨c, rfl⟩ : ∃ c' : NerveChain W,
            c'.carrier.image emb = c.carrier.image emb)
        exact NerveChain.ext (Finset.image_injective hemb_inj hspec)
      right_inv := fun s => Subtype.ext (Classical.choose_spec s.2)
      map_rel_iff' := by
        intro c₁ c₂
        change c₁.carrier.image emb ⊆ c₂.carrier.image emb ↔ c₁.carrier ⊆ c₂.carrier
        exact Finset.image_subset_image_iff hemb_inj }
  let X : PolyhedralModel n α :=
    { complex := K
      finite_faces := hK_fin
      val := fun p => e '' (nerveModel M).val p }
  refine ⟨n, X, e, fun p c => ?_⟩
  rw [X.kripkeCompanion_val]
  exact e.injective.mem_set_image.symm

/-- An **up-down morphism** between Alexandroff / poset models (`main.tex:484-495`, with the
standard biconditional atomic clause `(atom)`; see `upDownMorphism_literal_counterexample`). -/
structure IsUpDownMorphism {W W' : Type*} [Preorder W] [Preorder W'] {α : Type*}
    (M : AlexandroffModel W α) (M' : AlexandroffModel W' α) (f : W → W') : Prop where
  /-- Atomic preservation and reflection: `w ∈ ⟦p⟧ ↔ f(w) ∈ ⟦p⟧'`. -/
  atom : ∀ p w, w ∈ M.val p ↔ f w ∈ M'.val p
  /-- Forth clause: `w ≼ u ≽ v → f(w) ≼' f(u) ≽' f(v)`. -/
  forth : ∀ {w u v}, w ≤ u → v ≤ u → f w ≤ f u ∧ f v ≤ f u
  /-- Back clause: `f(w) ≼' u' ≽' v'` lifts to an up-down path from `w` to some `v` with
  `f(v) = v'` and all interior points mapping to `u'`. -/
  back : ∀ {w u' v'}, f w ≤ u' → v' ≤ u' →
    ∃ (v : W) (p : UpDownPath w v), f v = v' ∧ p.InteriorIn (f ⁻¹' {u'})

/-- **Counterexample to the literal one-directional `(atom)` clause** (`main.tex:487`): if `(atom)`
requires only `w ∈ ⟦p⟧ → f(w) ∈ ⟦p⟧'`, then the identity map on a 1-point poset with `⟦p⟧ = ∅` and
`⟦p⟧' = {()}` satisfies `(atom)`, `(forth)`, and `(back)`, yet violates Lemma `lemmPmorphPreserve`
(`⟦p⟧ = f⁻¹[⟦p⟧']`). -/
theorem upDownMorphism_literal_counterexample :
    ∃ (M M' : AlexandroffModel Unit Unit) (f : Unit → Unit),
      (∀ p w, w ∈ M.val p → f w ∈ M'.val p) ∧
      (∀ {w u v : Unit}, w ≤ u → v ≤ u → f w ≤ f u ∧ f v ≤ f u) ∧
      (∀ {w u' v' : Unit}, f w ≤ u' → v' ≤ u' →
        ∃ (v : Unit) (p : UpDownPath w v), f v = v' ∧ p.InteriorIn (f ⁻¹' {u'})) ∧
      M.eval (.atom ()) ≠ f ⁻¹' (M'.eval (.atom ())) := by
  let M : AlexandroffModel Unit Unit := ⟨fun _ => ∅⟩
  let M' : AlexandroffModel Unit Unit := ⟨fun _ => Set.univ⟩
  refine ⟨M, M', id, fun _ _ hw => False.elim hw, fun _ _ => ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
  · intro w u' v' _ _
    refine ⟨v', UpDownPath.single (u := u') le_rfl le_rfl, rfl,
      (UpDownPath.interiorIn_iff_forall _ _).2 fun i _ _ => ?_⟩
    simp
  · intro hEq
    have hmem : () ∈ id ⁻¹' (M'.eval (.atom ())) := by
      rw [Set.mem_preimage, AlexandroffModel.mem_eval, AlexandroffModel.sat_atom]
      trivial
    rw [← hEq, AlexandroffModel.mem_eval, AlexandroffModel.sat_atom] at hmem
    exact hmem

namespace IsUpDownMorphism

variable {W W' : Type*} [Preorder W] [Preorder W'] {α : Type*}
variable {M : AlexandroffModel W α} {M' : AlexandroffModel W' α} {f : W → W'}

/-- Every up-down morphism is monotone (the forth condition for p-morphisms, `main.tex:497`). -/
theorem monotone (hf : IsUpDownMorphism M M' f) : Monotone f :=
  fun _ _ h => (hf.forth h le_rfl).1

/-- Every up-down morphism satisfies the p-morphism back condition (`main.tex:498`). -/
theorem pMorphism_back (hf : IsUpDownMorphism M M' f) {w : W} {v' : W'} (h : f w ≤ v') :
    ∃ v : W, w ≤ v ∧ f v = v' := by
  obtain ⟨_, p, -, hp⟩ := hf.back h le_rfl
  refine ⟨p.pts ⟨1, by have := p.halfLen_pos; omega⟩,
    le_of_eq_of_le p.start_eq.symm p.first_le, ?_⟩
  exact (p.interiorIn_iff_forall _).1 hp ⟨1, by have := p.halfLen_pos; omega⟩
    (by dsimp; omega) (by have := p.halfLen_pos; dsimp; omega)

/-- **Lemma `lemmPmorphPreserve`** (`main.tex:500-509`): an up-down morphism preserves and reflects
every formula `φ ∈ ℒ_γ`, i.e., `⟦φ⟧ = f⁻¹[⟦φ⟧']`. -/
theorem eval_eq_preimage (hf : IsUpDownMorphism M M' f) (φ : Formula α) :
    M.eval φ = f ⁻¹' (M'.eval φ) := by
  suffices hsat : ∀ (ψ : Formula α) (w : W), M.Sat w ψ ↔ M'.Sat (f w) ψ by
    ext w
    rw [AlexandroffModel.mem_eval, Set.mem_preimage, AlexandroffModel.mem_eval]
    exact hsat φ w
  intro ψ
  induction ψ with
  | atom p =>
    intro w
    rw [AlexandroffModel.sat_atom, AlexandroffModel.sat_atom]
    exact hf.atom p w
  | neg ψ ih =>
    intro w
    rw [AlexandroffModel.sat_neg, AlexandroffModel.sat_neg]
    exact not_congr (ih w)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro w
    rw [AlexandroffModel.sat_and, AlexandroffModel.sat_and]
    exact and_congr (ih₁ w) (ih₂ w)
  | box ψ ih =>
    intro w
    rw [AlexandroffModel.sat_box, AlexandroffModel.sat_box]
    constructor
    · intro h v' hwv'
      obtain ⟨v, hwv, rfl⟩ := hf.pMorphism_back hwv'
      exact (ih v).1 (h v hwv)
    · intro h v hwv
      exact (ih v).2 (h (f v) (hf.monotone hwv))
  | reach ψ₁ ψ₂ ih₁ ih₂ =>
    have hforth_rel : ∀ {a b : W}, M.ReachRel ψ₁ a b → M'.ReachRel ψ₁ (f a) (f b) := by
      intro a b hab
      rw [M.reachRel_iff_preorderReachRel] at hab
      rw [M'.reachRel_iff_preorderReachRel]
      induction hab with
      | base hu hau hbu =>
        have hfu : f _ ∈ M'.eval ψ₁ :=
          (AlexandroffModel.mem_eval _ _ _).2 ((ih₁ _).1 ((AlexandroffModel.mem_eval _ _ _).1 hu))
        exact .base hfu (hf.forth hau hbu).1 (hf.forth hau hbu).2
      | trans hu _ _ iha ihb =>
        have hfu : f _ ∈ M'.eval ψ₁ :=
          (AlexandroffModel.mem_eval _ _ _).2 ((ih₁ _).1 ((AlexandroffModel.mem_eval _ _ _).1 hu))
        exact .trans hfu iha ihb
    have hback_rel : ∀ {a' b' : W'}, M'.ReachRel ψ₁ a' b' →
        ∀ a : W, f a = a' → ∃ b : W, M.ReachRel ψ₁ a b ∧ f b = b' := by
      intro a' b' hab'
      rw [M'.reachRel_iff_preorderReachRel] at hab'
      induction hab' with
      | @base a' u' b' hu' hau' hbu' =>
        intro a ha
        subst ha
        obtain ⟨b, p, rfl, hp⟩ := hf.back hau' hbu'
        refine ⟨b, ?_, rfl⟩
        have hiff : M.ReachRel ψ₁ a b ↔ ∃ q : UpDownPath a b, q.InteriorIn (M.eval ψ₁) :=
          (M.reachRel_tfae a b ψ₁).out 1 2
        refine hiff.2 ⟨p, (p.interiorIn_iff_forall _).2 fun i hi0 hi1 => ?_⟩
        have hfi : f (p.pts i) = u' := (p.interiorIn_iff_forall _).1 hp i hi0 hi1
        rw [AlexandroffModel.mem_eval, ih₁, hfi]
        exact (AlexandroffModel.mem_eval _ _ _).1 hu'
      | @trans a' u' b' hu' _ _ iha ihb =>
        intro a ha
        obtain ⟨u, hau, hfu⟩ := iha a ha
        obtain ⟨b, hub, hfb⟩ := ihb u hfu
        have hu_mem : u ∈ M.eval ψ₁ := by
          rw [AlexandroffModel.mem_eval, ih₁, hfu]
          exact (AlexandroffModel.mem_eval _ _ _).1 hu'
        rw [M.reachRel_iff_preorderReachRel] at hau hub
        exact ⟨b, (M.reachRel_iff_preorderReachRel _ _ _).2 (.trans hu_mem hau hub), hfb⟩
    intro w
    rw [AlexandroffModel.sat_reach, AlexandroffModel.sat_reach]
    constructor
    · rintro ⟨v, hrel, hv⟩
      exact ⟨f v, hforth_rel hrel, (ih₂ v).1 hv⟩
    · rintro ⟨v', hrel', hv'⟩
      obtain ⟨v, hrel, rfl⟩ := hback_rel hrel' w rfl
      exact ⟨v, hrel, (ih₂ v).2 hv'⟩

end IsUpDownMorphism

/-- **Lemma `lemmNerveMorph`** (`main.tex:513-522`): for any poset model `ℳ = (W, ≼, ⟦·⟧)`, the
map `max : N(W) → W` is an up-down morphism from `N(ℳ)` to `ℳ`. -/
theorem nerveModel_isUpDownMorphism_maxElem {W : Type*} [PartialOrder W] {α : Type*}
    (M : AlexandroffModel W α) :
    IsUpDownMorphism (nerveModel M) M NerveChain.maxElem where
  atom _ _ := Iff.rfl
  forth h1 h2 := ⟨NerveChain.maxElem_mono h1, NerveChain.maxElem_mono h2⟩
  back := by
    intro c u v hcu hvu
    -- Case split to ensure strict interior alternation when `j = 2`, or a single peak when `j = 1`.
    by_cases hc : c = NerveChain.singleton u
    · refine ⟨NerveChain.singleton v,
        UpDownPath.single (u := NerveChain.pair hvu)
          (hc ▸ NerveChain.singleton_right_le_pair hvu)
          (NerveChain.singleton_left_le_pair hvu),
        NerveChain.maxElem_singleton v,
        (UpDownPath.interiorIn_iff_subset _ _).2 ?_⟩
      rw [UpDownPath.interiorSet_single, Set.singleton_subset_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact NerveChain.maxElem_pair hvu
    · by_cases hvu_eq : v = u
      · subst hvu_eq
        refine ⟨NerveChain.singleton v,
          UpDownPath.single (u := c.insertTop v hcu)
            (c.le_insertTop v hcu) (c.singleton_le_insertTop v hcu),
          NerveChain.maxElem_singleton v,
          (UpDownPath.interiorIn_iff_subset _ _).2 ?_⟩
        rw [UpDownPath.interiorSet_single, Set.singleton_subset_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact c.maxElem_insertTop v hcu
      · let c₁ : NerveChain W := c.insertTop u hcu
        let c₂ : NerveChain W := NerveChain.singleton u
        let c₃ : NerveChain W := NerveChain.pair hvu
        let c₄ : NerveChain W := NerveChain.singleton v
        have hlt₁ : c₂ < c₁ := by
          refine lt_of_le_of_ne (c.singleton_le_insertTop u hcu) ?_
          intro heq
          apply hc
          have hsub : c ≤ c₂ := (c.le_insertTop u hcu).trans heq.symm.le
          apply le_antisymm hsub
          intro x hx
          have hxu : x = u := Finset.mem_singleton.1 hx
          obtain ⟨y, hy⟩ := c.nonempty
          have hyu : y = u := Finset.mem_singleton.1 (hsub hy)
          exact hxu ▸ hyu ▸ hy
        have hlt₂ : c₂ < c₃ := by
          refine lt_of_le_of_ne (NerveChain.singleton_right_le_pair hvu) ?_
          intro heq
          apply hvu_eq
          have hsub := (NerveChain.singleton_left_le_pair hvu).trans heq.symm.le
          have hv_mem : v ∈ c₂.carrier := hsub (Finset.mem_singleton_self v)
          simpa [c₂, NerveChain.singleton] using hv_mem
        let p : UpDownPath c c₄ :=
          { halfLen := 2
            halfLen_pos := by omega
            pts
              | ⟨0, _⟩ => c
              | ⟨1, _⟩ => c₁
              | ⟨2, _⟩ => c₂
              | ⟨3, _⟩ => c₃
              | ⟨4, _⟩ => c₄
            start_eq := rfl
            end_eq := rfl
            first_le := c.le_insertTop u hcu
            last_le := NerveChain.singleton_left_le_pair hvu
            step_down := fun i hi0 hi2 => by
              have : i = 1 := by omega
              subst this; exact hlt₁
            step_up := fun i hi0 hi2 => by
              have : i = 1 := by omega
              subst this; exact hlt₂ }
        refine ⟨c₄, p, NerveChain.maxElem_singleton v,
          (p.interiorIn_iff_forall _).2 fun i hi0 hi1 => ?_⟩
        rcases i with ⟨i, hi⟩
        change 0 < i at hi0
        change i < 2 * 2 at hi1
        interval_cases i
        · exact c.maxElem_insertTop u hcu
        · exact NerveChain.maxElem_singleton u
        · exact NerveChain.maxElem_pair hvu

/-- **Theorem `theoKripkePoly`** (`main.tex:526-535`): a formula `φ ∈ ℒ_γ` is satisfiable on the
class of finite poset models if and only if it is satisfiable on the class of polyhedral models. -/
theorem satisfiable_finitePoset_iff_polyhedral.{u, v} {α : Type u} (φ : Formula α) :
    (∃ (W : Type v) (_ : PartialOrder W) (_ : Finite W)
        (M : AlexandroffModel W α) (w : W), M.Sat w φ) ↔
      ∃ (n : ℕ) (X : PolyhedralModel n α) (x : X.complex.space), X.Sat x φ := by
  constructor
  · rintro ⟨W, _, _, M, w, hw⟩
    have hnerve : (nerveModel M).Sat (NerveChain.singleton w) φ := by
      have heq := (nerveModel_isUpDownMorphism_maxElem M).eval_eq_preimage φ
      have hmem : NerveChain.singleton w ∈ (nerveModel M).eval φ := by
        rw [heq, Set.mem_preimage, NerveChain.maxElem_singleton, AlexandroffModel.mem_eval]
        exact hw
      exact (AlexandroffModel.mem_eval _ _ _).1 hmem
    obtain ⟨n, X, e, hval⟩ := exists_polyhedralModel_nerve M
    have hcomp : X.kripkeCompanion.Sat (e (NerveChain.singleton w)) φ :=
      (AlexandroffModel.sat_of_orderIso (nerveModel M) X.kripkeCompanion e hval φ
        (NerveChain.singleton w)).1 hnerve
    obtain ⟨x, hx⟩ := X.faceMap_surjective (e (NerveChain.singleton w))
    exact ⟨n, X, x, (X.sat_iff_kripkeCompanion x φ).2 (hx.symm ▸ hcomp)⟩
  · rintro ⟨n, X, x, hx⟩
    have hcomp : X.kripkeCompanion.Sat (X.faceMap x) φ :=
      (X.sat_iff_kripkeCompanion x φ).1 hx
    have : Finite X.complex.faces := X.finite_faceType
    let eO : X.complex.faces ≃o ULift.{v} X.complex.faces :=
      { toEquiv := Equiv.ulift.symm
        map_rel_iff' := Iff.rfl }
    let M : AlexandroffModel (ULift.{v} X.complex.faces) α :=
      ⟨fun p => ULift.down ⁻¹' X.kripkeCompanion.val p⟩
    have hval : ∀ p a, a ∈ X.kripkeCompanion.val p ↔ eO a ∈ M.val p := fun _ _ => Iff.rfl
    refine ⟨ULift.{v} X.complex.faces, inferInstance, inferInstance, M, eO (X.faceMap x), ?_⟩
    exact (AlexandroffModel.sat_of_orderIso X.kripkeCompanion M eO hval φ (X.faceMap x)).1 hcomp

/-- Validity form of Theorem `theoKripkePoly`: a formula `φ ∈ ℒ_γ` is valid over all finite poset
models if and only if it is valid over all polyhedral models. -/
theorem valid_finitePoset_iff_polyhedral.{u, v} {α : Type u} (φ : Formula α) :
    (∀ (W : Type v) [PartialOrder W] [Finite W] (M : AlexandroffModel W α), M.Valid φ) ↔
      ∀ (n : ℕ) (X : PolyhedralModel n α), X.Valid φ := by
  constructor
  · intro h n X
    rw [X.valid_iff]
    intro x
    by_contra hnot
    have hsat : ∃ (n : ℕ) (X : PolyhedralModel n α) (x : X.complex.space), X.Sat x φ.neg :=
      ⟨n, X, x, (X.sat_neg x φ).2 hnot⟩
    obtain ⟨W, instPO, instFin, M, w, hw⟩ :=
      (satisfiable_finitePoset_iff_polyhedral.{u, v} φ.neg).2 hsat
    rw [AlexandroffModel.sat_neg] at hw
    exact hw ((M.valid_iff φ).1 (h W M) w)
  · intro h W instPO instFin M
    rw [M.valid_iff]
    intro w
    by_contra hnot
    have hsat : ∃ (W : Type v) (_ : PartialOrder W) (_ : Finite W)
        (M : AlexandroffModel W α) (w : W), M.Sat w φ.neg :=
      ⟨W, instPO, instFin, M, w, by rw [AlexandroffModel.sat_neg]; exact hnot⟩
    obtain ⟨n, X, x, hx⟩ := (satisfiable_finitePoset_iff_polyhedral.{u, v} φ.neg).1 hsat
    rw [X.sat_neg] at hx
    exact hx ((X.valid_iff φ).1 (h n X) x)

end Papers.arxiv_2406_16056
