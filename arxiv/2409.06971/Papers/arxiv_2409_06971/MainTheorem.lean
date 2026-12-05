module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Carolina Haase, Stefan
   Hoffmann, Mikhail Volkov, "Winning Strategies for the Synchronization Game on Subclasses of
   Finite Automata", arXiv:2409.06971, https://arxiv.org/abs/2409.06971, DOI:
   https://doi.org/10.4204/EPTCS.407.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06971.Automata
public import Papers.arxiv_2409_06971.DSDecomp

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-! # Winning Strategy in Synchronization Games on DS-Automata (Section 3)

This module formalizes Section 3 of Fernau, Haase, Hoffmann, and Volkov, *Winning Strategies for
the Synchronization Game on Subclasses of Finite Automata* (`arXiv:2409.06971`, DOI
`10.4204/EPTCS.407.6`).

## Main definitions

* `semilatticeLE`: the natural partial order `x ≤ y ↔ x * y = x` on a semilattice.
* `section3Example`: the 3-state, 2-letter synchronizing DFA of Section 3 on which Bob has a
  copycat winning strategy.
* `bobCopycatStrategy`: Bob's strategy of repeating Alice's previous letter.

## Main results

* `exists_least_of_isSemilattice`: every finite nonempty semilattice has a least element `z`.
* `isSemigroupIdeal_component_least`, `subtype_val_image_semigroupKernel_component_least_eq`:
  the least component `S_z` is an ideal of `S`, and `Ker S_z = Ker S`.
* `isAAutomaton_of_isDSAutomaton`, `exists_winningStrategy_of_isDSAutomaton`
  (**Theorem 1**, `thm:main`): Alice has a winning strategy on every synchronizing DS-automaton.
* `section3Example_hasSyncTrace`, `bobWinningStrategy_section3Example`,
  `not_isAAutomaton_section3Example`, `not_isDSAutomaton_section3Example`: complete verification
  of the Section 3 counterexample showing that not every synchronizing DFA is an A-automaton.
-/

public section

namespace Papers.arxiv_2409_06971

universe u v

/-! ### Semilattice Partial Order and Least Component -/

section SemilatticeOrder

variable {Y : Type v} [Semigroup Y]

/-- The natural partial order on a semilattice: `x ≤ y ↔ x * y = x`. -/
def semilatticeLE (x y : Y) : Prop :=
  x * y = x

/-- Characterization of `semilatticeLE`. -/
theorem semilatticeLE_iff {x y : Y} : semilatticeLE x y ↔ x * y = x := by rfl

/-- Reflexivity of `semilatticeLE`. -/
theorem semilatticeLE_refl (hY : IsSemilattice Y) (x : Y) : semilatticeLE x x :=
  hY.mul_self x

/-- Antisymmetry of `semilatticeLE`. -/
theorem semilatticeLE_antisymm (hY : IsSemilattice Y) {x y : Y}
    (hxy : semilatticeLE x y) (hyx : semilatticeLE y x) : x = y := by
  rw [semilatticeLE_iff] at hxy hyx
  rw [← hxy, hY.mul_comm, hyx]

/-- Transitivity of `semilatticeLE`. -/
theorem semilatticeLE_trans {x y z : Y}
    (hxy : semilatticeLE x y) (hyz : semilatticeLE y z) : semilatticeLE x z := by
  rw [semilatticeLE_iff] at hxy hyz ⊢
  calc
    x * z = (x * y) * z := by rw [hxy]
    _ = x * (y * z) := by rw [mul_assoc]
    _ = x * y := by rw [hyz]
    _ = x := hxy

/-- `x * y ≤ x` in any semilattice. -/
theorem semilatticeLE_mul_left (hY : IsSemilattice Y) (x y : Y) : semilatticeLE (x * y) x := by
  rw [semilatticeLE_iff, mul_assoc, hY.mul_comm y x, ← mul_assoc, hY.mul_self]

/-- `x * y ≤ y` in any semilattice. -/
theorem semilatticeLE_mul_right (hY : IsSemilattice Y) (x y : Y) : semilatticeLE (x * y) y := by
  rw [semilatticeLE_iff, mul_assoc, hY.mul_self]

/-- `w ≤ x` and `w ≤ y` imply `w ≤ x * y`. -/
theorem semilatticeLE_mul_of_le {w x y : Y}
    (hx : semilatticeLE w x) (hy : semilatticeLE w y) : semilatticeLE w (x * y) := by
  rw [semilatticeLE_iff] at hx hy ⊢
  rw [← mul_assoc, hx, hy]

private theorem semigroupProd_mul_mem_of_isSemilattice (hY : IsSemilattice Y) (a : Y) (l : List Y)
    {y : Y} (hy : y = a ∨ y ∈ l) : semigroupProd a l * y = semigroupProd a l := by
  induction l generalizing a with
  | nil =>
    rcases hy with rfl | hmem
    · simp [semigroupProd_nil, hY.mul_self]
    · simp at hmem
  | cons b l ih =>
    simp only [semigroupProd_cons]
    rcases hy with rfl | hmem
    · have h1 : semigroupProd (y * b) l = y * semigroupProd b l := semigroupProd_mul_left y b l
      calc
        semigroupProd (y * b) l * y = (y * semigroupProd b l) * y := by rw [h1]
        _ = y * (semigroupProd b l * y) := by rw [mul_assoc]
        _ = y * (y * semigroupProd b l) := by rw [hY.mul_comm (semigroupProd b l) y]
        _ = (y * y) * semigroupProd b l := by rw [← mul_assoc]
        _ = y * semigroupProd b l := by rw [hY.mul_self]
        _ = semigroupProd (y * b) l := h1.symm
    · rcases List.mem_cons.mp hmem with rfl | htail
      · have h1 : semigroupProd (a * y) l = y * semigroupProd a l := by
          rw [hY.mul_comm a y, semigroupProd_mul_left]
        calc
          semigroupProd (a * y) l * y = (y * semigroupProd a l) * y := by rw [h1]
          _ = y * (semigroupProd a l * y) := by rw [mul_assoc]
          _ = y * (y * semigroupProd a l) := by rw [hY.mul_comm (semigroupProd a l) y]
          _ = (y * y) * semigroupProd a l := by rw [← mul_assoc]
          _ = y * semigroupProd a l := by rw [hY.mul_self]
          _ = semigroupProd (a * y) l := h1.symm
      · exact ih (a * b) (Or.inr htail)

/-- Every finite nonempty semilattice has a least element `z` satisfying `y * z = z` and
`z * y = z` for all `y`. -/
theorem exists_least_of_isSemilattice [Finite Y] [Nonempty Y] (hY : IsSemilattice Y) :
    ∃ z : Y, ∀ y : Y, y * z = z ∧ z * y = z := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have hne : (Finset.univ : Finset Y).toList ≠ [] := by
    intro hnil
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hmem : y₀ ∈ (Finset.univ : Finset Y).toList :=
      Finset.mem_toList.mpr (Finset.mem_univ y₀)
    rw [hnil] at hmem
    simp at hmem
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨semigroupProd a l, fun y ↦ ?_⟩
  have hmem : y = a ∨ y ∈ l := by
    have : y ∈ a :: l := by
      rw [← hl]
      exact Finset.mem_toList.mpr (Finset.mem_univ y)
    exact List.mem_cons.mp this
  have hzy : semigroupProd a l * y = semigroupProd a l :=
    semigroupProd_mul_mem_of_isSemilattice hY a l hmem
  exact ⟨(hY.mul_comm y _).trans hzy, hzy⟩

/-- In a semilattice decomposition, the component `D.components z` over the least element `z` is
a two-sided ideal of `S`. -/
theorem isSemigroupIdeal_component_least {S : Type u} [Semigroup S]
    (D : SemilatticeDecomp S Y) {z : Y} (hz : ∀ y : Y, y * z = z ∧ z * y = z) :
    IsSemigroupIdeal (D.components z : Set S) := by
  refine ⟨D.nonempty z, ?_, ?_⟩
  · intro s i hi
    obtain ⟨y, hy⟩ := D.cover s
    have hmul := D.mul_mem_mul hy hi
    rwa [(hz y).1] at hmul
  · intro s i hi
    obtain ⟨y, hy⟩ := D.cover s
    have hmul := D.mul_mem_mul hi hy
    rwa [(hz y).2] at hmul

/-- Equality `Ker S_z = Ker S` for the least component `S_z` of a finite semilattice
decomposition (remark in the proof of Theorem 1). -/
theorem subtype_val_image_semigroupKernel_component_least_eq {S : Type u} [Semigroup S]
    [Finite S] [Nonempty S] (D : SemilatticeDecomp S Y) {z : Y}
    (hz : ∀ y : Y, y * z = z ∧ z * y = z) :
    (Subtype.val '' semigroupKernel (D.components z)) = semigroupKernel S := by
  have hSz_ideal : IsSemigroupIdeal (D.components z : Set S) :=
    isSemigroupIdeal_component_least D hz
  apply Set.Subset.antisymm (subtype_val_image_semigroupKernel_subset (D.components z) hSz_ideal)
  have : Nonempty (D.components z) := by
    obtain ⟨x, hx⟩ := D.nonempty z
    exact ⟨⟨x, hx⟩⟩
  have hKz_ideal : IsSemigroupIdeal (semigroupKernel (D.components z)) :=
    isSemigroupIdeal_semigroupKernel
  -- Show `K_z * K_z = K_z` via minimality, so `Subtype.val '' K_z` is an ideal of `S`.
  let Kprod : Set (D.components z) :=
    {x : D.components z | ∃ a : D.components z, ∃ b ∈ semigroupKernel (D.components z), x = a * b}
  have hKprod_ideal : IsSemigroupIdeal Kprod := by
    obtain ⟨k₀, hk₀⟩ := hKz_ideal.nonempty
    refine ⟨⟨k₀ * k₀, k₀, k₀, hk₀, rfl⟩, ?_, ?_⟩
    · rintro s _ ⟨a, b, hb, rfl⟩
      exact ⟨s * a, b, hb, by rw [mul_assoc]⟩
    · rintro s _ ⟨a, b, hb, rfl⟩
      exact ⟨a, b * s, hKz_ideal.mul_mem_right s b hb, by rw [mul_assoc]⟩
  have hKprod_sub : semigroupKernel (D.components z) ⊆ Kprod :=
    semigroupKernel_subset_of_isSemigroupIdeal hKprod_ideal
  let KprodR : Set (D.components z) :=
    {x : D.components z | ∃ a ∈ semigroupKernel (D.components z), ∃ b : D.components z, x = a * b}
  have hKprodR_ideal : IsSemigroupIdeal KprodR := by
    obtain ⟨k₀, hk₀⟩ := hKz_ideal.nonempty
    refine ⟨⟨k₀ * k₀, k₀, hk₀, k₀, rfl⟩, ?_, ?_⟩
    · rintro s _ ⟨a, ha, b, rfl⟩
      exact ⟨s * a, hKz_ideal.mul_mem_left s a ha, b, by rw [mul_assoc]⟩
    · rintro s _ ⟨a, ha, b, rfl⟩
      exact ⟨a, ha, b * s, by rw [mul_assoc]⟩
  have hKprodR_sub : semigroupKernel (D.components z) ⊆ KprodR :=
    semigroupKernel_subset_of_isSemigroupIdeal hKprodR_ideal
  have hImg_ideal : IsSemigroupIdeal (Subtype.val '' semigroupKernel (D.components z)) := by
    obtain ⟨k₀, hk₀⟩ := hKz_ideal.nonempty
    refine ⟨⟨k₀.1, k₀, hk₀, rfl⟩, ?_, ?_⟩
    · rintro s _ ⟨k, hk, rfl⟩
      obtain ⟨a, b, hb, rfl⟩ := hKprod_sub hk
      have hsa : s * a.1 ∈ D.components z := hSz_ideal.mul_mem_left s a.1 a.2
      refine ⟨(⟨s * a.1, hsa⟩ : D.components z) * b, hKz_ideal.mul_mem_left _ b hb, ?_⟩
      change (s * a.1) * b.1 = s * (a.1 * b.1)
      rw [mul_assoc]
    · rintro s _ ⟨k, hk, rfl⟩
      obtain ⟨a, ha, b, rfl⟩ := hKprodR_sub hk
      have hbs : b.1 * s ∈ D.components z := hSz_ideal.mul_mem_right s b.1 b.2
      refine ⟨a * (⟨b.1 * s, hbs⟩ : D.components z), hKz_ideal.mul_mem_right _ a ha, ?_⟩
      change a.1 * (b.1 * s) = (a.1 * b.1) * s
      rw [mul_assoc]
  exact semigroupKernel_subset_of_isSemigroupIdeal hImg_ideal

end SemilatticeOrder

/-! ### Proof of Theorem 1 (`thm:main`) -/

section MainTheorem

variable {Q : Type u} {α : Type v}

private noncomputable def parseRoundsWords (inSz : List α → Prop) [DecidablePred inSz]
    (vs : List (List α)) (u : List α) : List α → List (List α) × List α
  | a :: b :: rest =>
    let u' := u ++ [a, b]
    if inSz u' then parseRoundsWords inSz (vs ++ [u']) [] rest
    else parseRoundsWords inSz vs u' rest
  | _ => (vs, u)

private theorem parseRoundsWords_append_pair (inSz : List α → Prop) [DecidablePred inSz]
    (vs : List (List α)) (u w : List α) (heven : Even w.length) (a b : α) :
    parseRoundsWords inSz vs u (w ++ [a, b]) =
      let st := parseRoundsWords inSz vs u w
      let u' := st.2 ++ [a, b]
      if inSz u' then (st.1 ++ [u'], []) else (st.1, u') := by
  induction w using List.twoStepInduction generalizing vs u with
  | nil =>
    by_cases h : inSz (u ++ [a, b]) <;> simp [parseRoundsWords, h]
  | singleton x =>
    simp at heven
  | cons_cons x y rest ih =>
    have hrest : Even rest.length := by
      simp only [List.length_cons] at heven
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    simp only [List.cons_append, parseRoundsWords]
    by_cases hxy : inSz (u ++ [x, y])
    · simpa [hxy] using ih (vs ++ [u ++ [x, y]]) [] hrest
    · simpa [hxy] using ih vs (u ++ [x, y]) hrest

private theorem parseRoundsWords_invariants (inSz : List α → Prop) [DecidablePred inSz]
    (vs : List (List α)) (u w : List α) (heven : Even w.length)
    (hvs : ∀ v ∈ vs, inSz v) (hu : u ≠ [] → ¬ inSz u) :
    let st := parseRoundsWords inSz vs u w
    st.1.flatten ++ st.2 = vs.flatten ++ u ++ w ∧
      (∀ v ∈ st.1, inSz v) ∧
      (st.2 ≠ [] → ¬ inSz st.2) := by
  induction w using List.twoStepInduction generalizing vs u with
  | nil =>
    exact ⟨by simp [parseRoundsWords], hvs, hu⟩
  | singleton x =>
    simp at heven
  | cons_cons x y rest ih =>
    have hrest : Even rest.length := by
      simp only [List.length_cons] at heven
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    simp only [parseRoundsWords]
    split_ifs with hxy
    · have h1 := ih (vs ++ [u ++ [x, y]]) [] hrest
        (fun v hv ↦ by
          rcases List.mem_append.mp hv with hv | hv
          · exact hvs v hv
          · rw [List.mem_singleton.mp hv]; exact hxy)
        (fun hne ↦ absurd rfl hne)
      refine ⟨?_, h1.2.1, h1.2.2⟩
      rw [h1.1]
      simp [List.append_assoc]
    · have h1 := ih vs (u ++ [x, y]) hrest hvs (fun _ ↦ hxy)
      refine ⟨?_, h1.2.1, h1.2.2⟩
      rw [h1.1]
      simp [List.append_assoc]

private theorem exists_descending_letter {Y : Type*} [Semigroup Y]
    (A : Cslib.FLTS Q α) (D : SemilatticeDecomp (transitionMonoid A) Y)
    {z : Y} (hz : ∀ y : Y, y * z = z ∧ z * y = z) {y : Y} (hyz : y ≠ z) :
    ∃ a : α,
      ¬ semilatticeLE y
          (D.indexOf
            ⟨letterTransformation A a, letterTransformation_mem_transitionMonoid A a⟩) := by
  have hY := D.isSemilattice
  obtain ⟨τ, hτz⟩ := D.nonempty z
  obtain ⟨w, hw⟩ := (mem_transitionMonoid_iff_exists_word A).mp τ.2
  have hw_ne : w ≠ [] := by
    intro hnil
    subst hnil
    have hτ1 : τ = 1 := Subtype.ext (by rw [← hw, wordTransformation_nil]; rfl)
    have hidx1 : D.indexOf (1 : transitionMonoid A) = z := by
      rw [← hτ1]
      exact D.indexOf_eq_of_mem hτz
    obtain ⟨s, hs⟩ := D.nonempty y
    have hsy : D.indexOf s = y := D.indexOf_eq_of_mem hs
    have h1s : D.indexOf (1 * s) = D.indexOf (1 : transitionMonoid A) * D.indexOf s :=
      D.indexOf_mul 1 s
    rw [one_mul, hsy, hidx1, (hz y).2] at h1s
    exact hyz h1s
  by_contra hall
  push Not at hall
  have hle_word : ∀ (u : List α), u ≠ [] →
      semilatticeLE y
        (D.indexOf ⟨wordTransformation A u, wordTransformation_mem_transitionMonoid A u⟩) := by
    intro u hu
    induction u with
    | nil => exact absurd rfl hu
    | cons a rest ih =>
      cases rest with
      | nil =>
        have hsing : (⟨wordTransformation A [a],
            wordTransformation_mem_transitionMonoid A [a]⟩ : transitionMonoid A) =
            ⟨letterTransformation A a, letterTransformation_mem_transitionMonoid A a⟩ :=
          Subtype.ext (wordTransformation_singleton A a)
        rw [hsing]
        exact hall a
      | cons b rest' =>
        have hcons : (⟨wordTransformation A (a :: b :: rest'),
            wordTransformation_mem_transitionMonoid A (a :: b :: rest')⟩ : transitionMonoid A) =
            ⟨letterTransformation A a, letterTransformation_mem_transitionMonoid A a⟩ *
              ⟨wordTransformation A (b :: rest'),
                wordTransformation_mem_transitionMonoid A (b :: rest')⟩ :=
          Subtype.ext (wordTransformation_cons A a (b :: rest'))
        rw [hcons, D.indexOf_mul]
        exact semilatticeLE_mul_of_le (hall a) (ih (List.cons_ne_nil b rest'))
  have hy_le_z : semilatticeLE y z := by
    have hτ_eq : (⟨wordTransformation A w, wordTransformation_mem_transitionMonoid A w⟩ :
        transitionMonoid A) = τ := Subtype.ext hw
    have h1 := hle_word w hw_ne
    rw [hτ_eq, D.indexOf_eq_of_mem hτz] at h1
    exact h1
  have hz_le_y : semilatticeLE z y := (hz y).2
  exact hyz (semilatticeLE_antisymm hY hy_le_z hz_le_y)

private theorem wordTransformation_flatten_eq_semigroupProd (A : Cslib.FLTS Q α)
    (v : List α) (vs : List (List α)) :
    (⟨wordTransformation A (v :: vs).flatten,
        wordTransformation_mem_transitionMonoid A _⟩ : transitionMonoid A) =
      semigroupProd
        ⟨wordTransformation A v, wordTransformation_mem_transitionMonoid A v⟩
        (vs.map fun u ↦ ⟨wordTransformation A u, wordTransformation_mem_transitionMonoid A u⟩) := by
  induction vs generalizing v with
  | nil =>
    apply Subtype.ext
    simp [semigroupProd_nil]
  | cons v' vs ih =>
    simp only [List.flatten_cons, List.map_cons, semigroupProd_cons]
    have hstep := ih (v ++ v')
    simp only [List.flatten_cons, List.append_assoc] at hstep ⊢
    rw [hstep]
    congr 1
    exact Subtype.ext (wordTransformation_append A v v')

/-- **Theorem 1 (`thm:main`)** (strategy form on a nonempty alphabet): Alice has a winning strategy
in the synchronization game on every synchronizing DS-automaton with finite state set and nonempty
input alphabet. -/
theorem exists_winningStrategy_of_isDSAutomaton [Finite Q] [Nonempty α]
    (A : Cslib.FLTS Q α) (hsync : A.HasSyncTrace) (hDS : IsDSAutomaton A) :
    ∃ σA : List α → α, AliceWinningStrategy A σA := by
  classical
  have : Finite (Function.End Q)ᵐᵒᵖ := Finite.of_equiv (Q → Q) MulOpposite.opEquiv
  have : Finite (transitionMonoid A) := inferInstance
  have : Nonempty (transitionMonoid A) := ⟨1⟩
  obtain ⟨Y, _, D, hnil⟩ := exists_semilatticeDecomp_of_isDS (isDSAutomaton_iff A |>.mp hDS)
  have : Finite Y := D.finite_index
  have : Nonempty Y := D.nonempty_index
  let _ : Fintype Y := Fintype.ofFinite Y
  have hY := D.isSemilattice
  obtain ⟨z, hz⟩ := exists_least_of_isSemilattice hY
  have hSz_ideal : IsSemigroupIdeal (D.components z : Set (transitionMonoid A)) :=
    isSemigroupIdeal_component_least D hz
  have hKz_sub : Subtype.val '' semigroupKernel (D.components z) ⊆
      semigroupKernel (transitionMonoid A) :=
    subtype_val_image_semigroupKernel_subset (D.components z) hSz_ideal
  obtain ⟨m, hm⟩ := isNilpotentOverKernel_iff.mp (hnil z)
  obtain ⟨hmpos, hnil_m⟩ := isNilpotentOverKernelAt_iff.mp hm
  let wordElem : List α → transitionMonoid A :=
    fun u ↦ ⟨wordTransformation A u, wordTransformation_mem_transitionMonoid A u⟩
  let idxW : List α → Y := fun u ↦ D.indexOf (wordElem u)
  let inSz : List α → Prop := fun u ↦ wordElem u ∈ D.components z
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let chooseLetter : Y → α := fun y ↦
    if hyz : y = z then a₀
    else Classical.choose (exists_descending_letter A D hz hyz)
  have hchoose_spec : ∀ {y : Y}, y ≠ z →
      ¬ semilatticeLE y (D.indexOf ⟨letterTransformation A (chooseLetter y),
          letterTransformation_mem_transitionMonoid A _⟩) := by
    intro y hyz
    simpa [chooseLetter, hyz] using Classical.choose_spec (exists_descending_letter A D hz hyz)
  let σA : List α → α := fun w ↦
    let u := (parseRoundsWords inSz [] [] w).2
    if u = [] then a₀ else chooseLetter (idxW u)
  refine ⟨σA, aliceWinningStrategy_iff A σA |>.mpr fun σB ↦ ?_⟩
  let rank : Y → ℕ := fun y ↦ (Finset.univ.filter fun x : Y ↦ semilatticeLE x y ∧ x ≠ y).card
  have hrank_lt : ∀ {x y : Y}, semilatticeLE x y → x ≠ y → rank x < rank y := by
    intro x y hxy hne
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy, hne⟩, ?_⟩
      simp
    · intro w hw
      obtain ⟨_, hwx, hwx_ne⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, semilatticeLE_trans hwx hxy, ?_⟩
      intro hwy
      subst hwy
      exact hwx_ne (semilatticeLE_antisymm hY hwx hxy)
  -- Step 1: from any even step with nonempty `u`, the current round finishes cleanly.
  have hfinish_nonempty : ∀ (r : ℕ) (t : ℕ) (vs : List (List α)) (u : List α),
      parseRoundsWords inSz [] [] (playWord σA σB (2 * t)) = (vs, u) →
      u ≠ [] → ¬ inSz u → rank (idxW u) ≤ r →
      ∃ t' : ℕ, ∃ v : List α,
        parseRoundsWords inSz [] [] (playWord σA σB (2 * t')) = (vs ++ [v], []) := by
    intro r
    induction r with
    | zero =>
      intro t vs u hst hu_ne hu_not hrank0
      have hyz : idxW u ≠ z := by
        intro hEq
        apply hu_not
        have hmem := D.mem_component_indexOf (wordElem u)
        change wordElem u ∈ D.components (idxW u) at hmem
        rwa [hEq] at hmem
      let w := playWord σA σB (2 * t)
      have heven : Even w.length := ⟨t, by simp [w]; omega⟩
      have hσA : σA w = chooseLetter (idxW u) := by
        simp [σA, w, hst, hu_ne]
      let a := chooseLetter (idxW u)
      let b := σB (w ++ [a])
      have hnext : playWord σA σB (2 * (t + 1)) = w ++ [a, b] := by
        have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
        rw [h2, playWord_two_mul_add_two]
        simp [w, hσA, a, b]
      have hparse := parseRoundsWords_append_pair inSz [] [] w heven a b
      rw [← hnext, hst] at hparse
      dsimp only at hparse
      by_cases hin : inSz (u ++ [a, b])
      · refine ⟨t + 1, u ++ [a, b], ?_⟩
        simpa [hin] using hparse
      · exfalso
        have hle_a : semilatticeLE (idxW (u ++ [a, b]))
            (D.indexOf
              ⟨letterTransformation A a, letterTransformation_mem_transitionMonoid A a⟩) := by
          have heq_w : wordElem (u ++ [a, b]) = wordElem u *
              ⟨letterTransformation A a, letterTransformation_mem_transitionMonoid A a⟩ *
              ⟨letterTransformation A b, letterTransformation_mem_transitionMonoid A b⟩ := by
            apply Subtype.ext
            simp [wordElem, wordTransformation_append, wordTransformation_cons, mul_assoc]
          change semilatticeLE (D.indexOf (wordElem (u ++ [a, b]))) _
          rw [heq_w, D.indexOf_mul, D.indexOf_mul]
          exact semilatticeLE_trans (semilatticeLE_mul_left hY _ _) (semilatticeLE_mul_right hY _ _)
        have hle_u : semilatticeLE (idxW (u ++ [a, b])) (idxW u) := by
          have heq_w : wordElem (u ++ [a, b]) = wordElem u * wordElem [a, b] :=
            Subtype.ext (wordTransformation_append A u [a, b])
          change semilatticeLE (D.indexOf (wordElem (u ++ [a, b]))) (D.indexOf (wordElem u))
          rw [heq_w, D.indexOf_mul]
          exact semilatticeLE_mul_left hY _ _
        have hne_u : idxW (u ++ [a, b]) ≠ idxW u := by
          intro hEq
          rw [hEq] at hle_a
          exact hchoose_spec hyz hle_a
        have hlt := hrank_lt hle_u hne_u
        omega
    | succ r ih =>
      intro t vs u hst hu_ne hu_not hrank
      have hyz : idxW u ≠ z := by
        intro hEq
        apply hu_not
        have hmem := D.mem_component_indexOf (wordElem u)
        change wordElem u ∈ D.components (idxW u) at hmem
        rwa [hEq] at hmem
      let w := playWord σA σB (2 * t)
      have heven : Even w.length := ⟨t, by simp [w]; omega⟩
      have hσA : σA w = chooseLetter (idxW u) := by
        simp [σA, w, hst, hu_ne]
      let a := chooseLetter (idxW u)
      let b := σB (w ++ [a])
      have hnext : playWord σA σB (2 * (t + 1)) = w ++ [a, b] := by
        have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
        rw [h2, playWord_two_mul_add_two]
        simp [w, hσA, a, b]
      have hparse := parseRoundsWords_append_pair inSz [] [] w heven a b
      rw [← hnext, hst] at hparse
      dsimp only at hparse
      by_cases hin : inSz (u ++ [a, b])
      · refine ⟨t + 1, u ++ [a, b], ?_⟩
        simpa [hin] using hparse
      · have hparse' : parseRoundsWords inSz [] [] (playWord σA σB (2 * (t + 1))) =
            (vs, u ++ [a, b]) := by
          simpa [hin] using hparse
        have hle_a : semilatticeLE (idxW (u ++ [a, b]))
            (D.indexOf
              ⟨letterTransformation A a, letterTransformation_mem_transitionMonoid A a⟩) := by
          have heq_w : wordElem (u ++ [a, b]) = wordElem u *
              ⟨letterTransformation A a, letterTransformation_mem_transitionMonoid A a⟩ *
              ⟨letterTransformation A b, letterTransformation_mem_transitionMonoid A b⟩ := by
            apply Subtype.ext
            simp [wordElem, wordTransformation_append, wordTransformation_cons, mul_assoc]
          change semilatticeLE (D.indexOf (wordElem (u ++ [a, b]))) _
          rw [heq_w, D.indexOf_mul, D.indexOf_mul]
          exact semilatticeLE_trans (semilatticeLE_mul_left hY _ _) (semilatticeLE_mul_right hY _ _)
        have hle_u : semilatticeLE (idxW (u ++ [a, b])) (idxW u) := by
          have heq_w : wordElem (u ++ [a, b]) = wordElem u * wordElem [a, b] :=
            Subtype.ext (wordTransformation_append A u [a, b])
          change semilatticeLE (D.indexOf (wordElem (u ++ [a, b]))) (D.indexOf (wordElem u))
          rw [heq_w, D.indexOf_mul]
          exact semilatticeLE_mul_left hY _ _
        have hne_u : idxW (u ++ [a, b]) ≠ idxW u := by
          intro hEq
          rw [hEq] at hle_a
          exact hchoose_spec hyz hle_a
        have hlt := hrank_lt hle_u hne_u
        exact ih (t + 1) vs (u ++ [a, b]) hparse' (by simp) hin (by omega)
  -- Step 2: complete one full round starting from `(vs, [])`.
  have hcomplete_round : ∀ (t : ℕ) (vs : List (List α)),
      parseRoundsWords inSz [] [] (playWord σA σB (2 * t)) = (vs, []) →
      ∃ t' : ℕ, ∃ v : List α,
        parseRoundsWords inSz [] [] (playWord σA σB (2 * t')) = (vs ++ [v], []) := by
    intro t vs hst
    let w := playWord σA σB (2 * t)
    have heven : Even w.length := ⟨t, by simp [w]; omega⟩
    let a := σA w
    let b := σB (w ++ [a])
    have hnext : playWord σA σB (2 * (t + 1)) = w ++ [a, b] := by
      have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
      rw [h2, playWord_two_mul_add_two]
    have hparse := parseRoundsWords_append_pair inSz [] [] w heven a b
    rw [← hnext, hst] at hparse
    dsimp only at hparse
    by_cases hin : inSz [a, b]
    · refine ⟨t + 1, [a, b], ?_⟩
      simpa [hin] using hparse
    · have hparse' : parseRoundsWords inSz [] [] (playWord σA σB (2 * (t + 1))) =
          (vs, [a, b]) := by
        simpa [hin] using hparse
      exact hfinish_nonempty (rank (idxW [a, b])) (t + 1) vs [a, b] hparse'
        (List.cons_ne_nil a [b]) hin le_rfl
  -- Step 3: complete `k` rounds for every `k : ℕ`, in particular `k = m`.
  have hrounds : ∀ k : ℕ, ∃ t : ℕ, ∃ vs : List (List α),
      vs.length = k ∧ parseRoundsWords inSz [] [] (playWord σA σB (2 * t)) = (vs, []) := by
    intro k
    induction k with
    | zero => exact ⟨0, [], rfl, by simp [playWord_zero, parseRoundsWords]⟩
    | succ k ih =>
      obtain ⟨t, vs, hlen, hst⟩ := ih
      obtain ⟨t', v, hst'⟩ := hcomplete_round t vs hst
      exact ⟨t', vs ++ [v], by simp [hlen], hst'⟩
  obtain ⟨t, vs, hlen, hst⟩ := hrounds m
  have heven : Even (playWord σA σB (2 * t)).length := ⟨t, by simp; omega⟩
  have hinv := parseRoundsWords_invariants inSz [] [] (playWord σA σB (2 * t)) heven
    (by simp) (by simp)
  rw [hst] at hinv
  dsimp only at hinv
  have hflat : vs.flatten = playWord σA σB (2 * t) := by
    simpa using hinv.1
  have hvs_in : ∀ v ∈ vs, wordElem v ∈ D.components z := hinv.2.1
  have hvs_ne : vs ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
    omega
  obtain ⟨v₀, vs', rfl⟩ := List.exists_cons_of_ne_nil hvs_ne
  let el₀ : D.components z := ⟨wordElem v₀, hvs_in v₀ (List.mem_cons_self ..)⟩
  let els : List (D.components z) :=
    vs'.attach.map fun ⟨v, hv⟩ ↦ ⟨wordElem v, hvs_in v (List.mem_cons_of_mem v₀ hv)⟩
  have hels_len : els.length + 1 = m := by
    simpa [els] using hlen
  have hprod_ker : semigroupProd el₀ els ∈ semigroupKernel (D.components z) :=
    hnil_m el₀ els hels_len
  have hprod_val : (semigroupProd el₀ els).1 =
      wordElem (playWord σA σB (2 * t)) := by
    rw [← hflat]
    have hmap : ∀ (x : D.components z) (xs : List (D.components z)),
        (semigroupProd x xs).1 = semigroupProd x.1 (xs.map Subtype.val) := by
      intro x xs
      induction xs generalizing x with
      | nil => simp [semigroupProd_nil]
      | cons y xs ih =>
        simp only [semigroupProd_cons, List.map_cons]
        rw [ih]
        rfl
    rw [hmap]
    have hflat_eq := wordTransformation_flatten_eq_semigroupProd A v₀ vs'
    change semigroupProd el₀.1 (els.map Subtype.val) = wordElem (v₀ :: vs').flatten
    rw [show wordElem (v₀ :: vs').flatten =
      semigroupProd (wordElem v₀) (vs'.map wordElem) from hflat_eq]
    congr 1
    simp [els, List.map_map, Function.comp_def]
  have hmem_kerS : wordElem (playWord σA σB (2 * t)) ∈ semigroupKernel (transitionMonoid A) := by
    rw [← hprod_val]
    exact hKz_sub ⟨semigroupProd el₀ els, hprod_ker, rfl⟩
  have hconst : IsConstTransformation (wordElem (playWord σA σB (2 * t))).1 :=
    (hasSyncTrace_iff_semigroupKernel_const A).mp hsync _ hmem_kerS
  exact ⟨2 * t, (isConstTransformation_wordTransformation_iff A _).mp hconst⟩

/-- **Theorem 1 (`thm:main`)**: Every synchronizing DS-automaton with finite state set is an
A-automaton (Alice wins the synchronization game). -/
theorem isAAutomaton_of_isDSAutomaton [Finite Q]
    (A : Cslib.FLTS Q α) (hsync : A.HasSyncTrace) (hDS : IsDSAutomaton A) :
    IsAAutomaton A := by
  by_cases hsub : Subsingleton Q
  · exact (isAAutomaton_iff A).mpr (Or.inl fun q₁ q₂ ↦ Subsingleton.elim _ _)
  · have : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hsub
    have : Nonempty α := nonempty_alphabet_of_hasSyncTrace hsync
    exact (isAAutomaton_iff_exists_winningStrategy A).mpr
      (exists_winningStrategy_of_isDSAutomaton A hsync hDS)

end MainTheorem

/-! ### The 3-State Counterexample of Section 3 -/

section Section3Example

/-- The 3-state, 2-letter DFA of Section 3 (`0 · a = 0`, `0 · b = 0`, `1 · a = 0`, `1 · b = 2`,
`2 · a = 2`, `2 · b = 1`, where `a = 0 : Fin 2` and `b = 1 : Fin 2`). -/
def section3Example : Cslib.FLTS (Fin 3) (Fin 2) where
  tr q x :=
    match q.1, x.1 with
    | 0, _ => 0
    | 1, 0 => 0
    | 1, _ => 2
    | _, 0 => 2
    | _, _ => 1

/-- The word `a b a` resets `section3Example` to state `0`. -/
theorem section3Example_isSyncTrace_aba :
    section3Example.IsSyncTrace [0, 1, 0] := by
  intro q₁ q₂
  fin_cases q₁ <;> fin_cases q₂ <;> rfl

/-- The 3-state DFA `section3Example` is synchronizing. -/
theorem section3Example_hasSyncTrace : section3Example.HasSyncTrace :=
  ⟨[0, 1, 0], section3Example_isSyncTrace_aba⟩

/-- Bob's copycat strategy: repeat the letter most recently played by Alice. -/
def bobCopycatStrategy : List (Fin 2) → Fin 2 :=
  fun w ↦ w.getLastD 0

/-- Bob wins the synchronization game on `section3Example` using `bobCopycatStrategy` by keeping
tokens on `{0, 2}` after every even step (and at least two tokens after every odd step). -/
theorem bobWinningStrategy_section3Example :
    BobWinningStrategy section3Example bobCopycatStrategy := by
  rw [bobWinningStrategy_iff]
  intro σA
  -- Invariant at even steps `2 * t`: states `0` and `2` both hold tokens.
  have heven_inv : ∀ t : ℕ,
      (∃ q₀ : Fin 3, section3Example.mtr q₀ (playWord σA bobCopycatStrategy (2 * t)) = 0) ∧
      (∃ q₂ : Fin 3, section3Example.mtr q₂ (playWord σA bobCopycatStrategy (2 * t)) = 2) := by
    intro t
    induction t with
    | zero =>
      exact ⟨⟨0, by simp [playWord_zero]⟩, ⟨2, by simp [playWord_zero]⟩⟩
    | succ t ih =>
      obtain ⟨⟨q₀, hq₀⟩, ⟨q₂, hq₂⟩⟩ := ih
      have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
      rw [h2, playWord_two_mul_add_two]
      set w := playWord σA bobCopycatStrategy (2 * t)
      have hbob : bobCopycatStrategy (w ++ [σA w]) = σA w := by
        simp [bobCopycatStrategy]
      rw [hbob]
      refine ⟨⟨q₀, ?_⟩, ⟨q₂, ?_⟩⟩
      · rw [Cslib.FLTS.mtr_append_eq, hq₀]
        generalize σA w = a
        fin_cases a <;> rfl
      · rw [Cslib.FLTS.mtr_append_eq, hq₂]
        generalize σA w = a
        fin_cases a <;> rfl
  intro n hsync
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h2t : t + t = 2 * t := by omega
    rw [h2t] at hsync
    obtain ⟨⟨q₀, hq₀⟩, ⟨q₂, hq₂⟩⟩ := heven_inv t
    have h02 := hsync q₀ q₂
    rw [hq₀, hq₂] at h02
    exact absurd h02 (by decide)
  · rw [playWord_two_mul_add_one] at hsync
    obtain ⟨⟨q₀, hq₀⟩, ⟨q₂, hq₂⟩⟩ := heven_inv t
    have h02 := hsync q₀ q₂
    rw [Cslib.FLTS.mtr_append_eq, Cslib.FLTS.mtr_append_eq, hq₀, hq₂] at h02
    generalize σA (playWord σA bobCopycatStrategy (2 * t)) = a at h02
    fin_cases a
    · exact absurd h02 (by decide)
    · exact absurd h02 (by decide)

/-- The synchronizing DFA `section3Example` is not an A-automaton. -/
theorem not_isAAutomaton_section3Example : ¬ IsAAutomaton section3Example :=
  not_isAAutomaton_of_bobWinningStrategy bobWinningStrategy_section3Example

/-- By Theorem 1, `section3Example` is not a DS-automaton. -/
theorem not_isDSAutomaton_section3Example : ¬ IsDSAutomaton section3Example :=
  fun hDS ↦ not_isAAutomaton_section3Example
    (isAAutomaton_of_isDSAutomaton section3Example section3Example_hasSyncTrace hDS)

end Section3Example

end Papers.arxiv_2409_06971
