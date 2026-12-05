module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06975.LanguageOps
public import Papers.arxiv_2409_06975.NormalForm

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Sum

/-!
# Closure of `L(RDFAwtl)` Under Disjoint Shuffle

This module formalizes Proposition `PropDisjShuffle` (Section 3) of František Mráz and Friedrich
Otto, *Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`): if `L₁` and `L₂`
are accepted by `RDFAwtl`s over disjoint alphabets, then their shuffle is accepted by an `RDFAwtl`.

## Main results

* `isRDFAwtlLang_langShuffle_of_disjoint`: closure under shuffle of languages over disjoint
  subalphabets `Δ₁, Δ₂ ⊆ α` (Proposition `PropDisjShuffle`).
* `isRDFAwtlLang_disjointShuffle`: closure under `disjointShuffle` on `α₁ ⊕ α₂`
  (Proposition `PropDisjShuffle`).
-/

public section

namespace Papers.arxiv_2409_06975

universe u v

/-! ### Proposition 23 (`PropDisjShuffle`): Closure of `L(RDFAwtl)` under disjoint shuffle -/

namespace RNFAwtl

variable {α : Type u} {Q₁ Q₂ : Type v}

/-- Combine a normal-form `RDFAwtl` `A` (over `Δ₁`) and an `RDFAwtl` `B` (over `Δ₂`, disjoint from
`Δ₁`) into an `RDFAwtl` over `Q₁ ⊕ Q₂` accepting their disjoint shuffle (Proposition
`PropDisjShuffle`, `main.tex:1265-1284`). -/
private noncomputable def disjShuffleMachine {Δ₁ Δ₂ : Set α} (hdisj : Disjoint Δ₁ Δ₂)
    (A : RNFAwtl α Q₁) (B : RNFAwtl α Q₂) (qB₀ : Q₂) : RNFAwtl α (Q₁ ⊕ Q₂) where
  tau
    | .inl q => (A.tau q ∩ Δ₁) ∪ Δ₂
    | .inr q => B.tau q ∩ Δ₂
  start := Sum.inl '' A.start
  step s a := by
    classical
    exact match s with
      | .inl q => if a ∈ Δ₁ then Sum.inl '' A.step q a else ∅
      | .inr q => if a ∈ Δ₂ then Sum.inr '' B.step q a else ∅
  endStep
    | .inl q =>
      match A.endStep q with
      | .accept => .states {.inr qB₀}
      | .states S => .states (Sum.inl '' S)
    | .inr q => EndAction.map .inr (B.endStep q)
  step_eq_empty_of_mem_tau s a ha := by
    classical
    cases s with
    | inl q =>
      simp only
      split_ifs with h1
      · rcases ha with ⟨haA, _⟩ | h2
        · simp [A.step_eq_empty_of_mem_tau q a haA]
        · exact (Set.disjoint_left.mp hdisj h1 h2).elim
      · rfl
    | inr q =>
      simp only
      split_ifs with h2
      · simp [B.step_eq_empty_of_mem_tau q a ha.1]
      · rfl

private theorem disjShuffleMachine_isDeterministic {Δ₁ Δ₂ : Set α} (hdisj : Disjoint Δ₁ Δ₂)
    {A : RNFAwtl α Q₁} {B : RNFAwtl α Q₂} (hA : A.IsDeterministic) (hB : B.IsDeterministic)
    (qB₀ : Q₂) : (disjShuffleMachine hdisj A B qB₀).IsDeterministic := by
  classical
  refine ⟨?_, fun s a x hx y hy => ?_, fun s S hend x hx y hy => ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hA.start_singleton
    exact ⟨.inl q₀, by simp [disjShuffleMachine, hq₀]⟩
  · cases s with
    | inl q =>
      simp only [disjShuffleMachine] at hx hy
      split_ifs at hx hy
      · obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hA.step_subsingleton q a hp₁ hp₂]
      · exact hx.elim
    | inr q =>
      simp only [disjShuffleMachine] at hx hy
      split_ifs at hx hy
      · obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hB.step_subsingleton q a hp₁ hp₂]
      · exact hx.elim
  · cases s with
    | inl q =>
      simp only [disjShuffleMachine] at hend
      cases hend₀ : A.endStep q with
      | accept => rw [hend₀] at hend; cases hend; exact Set.subsingleton_singleton hx hy
      | states S₀ =>
        rw [hend₀] at hend; cases hend
        obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hA.endStep_subsingleton q S₀ hend₀ hp₁ hp₂]
    | inr q =>
      simp only [disjShuffleMachine] at hend
      cases hend₀ : B.endStep q with
      | accept => rw [hend₀] at hend; cases hend
      | states S₀ =>
        rw [hend₀, EndAction.map_states] at hend; cases hend
        obtain ⟨p₁, hp₁, rfl⟩ := hx; obtain ⟨p₂, hp₂, rfl⟩ := hy
        rw [hB.endStep_subsingleton q S₀ hend₀ hp₁ hp₂]

private theorem tau_eq_empty_of_endStep_accept {A : RNFAwtl α Q₁}
    (hacc : A.AcceptsOnlyOnEmpty) {q : Q₁} (hend : A.endStep q = .accept) : A.tau q = ∅ := by
  rw [acceptsOnlyOnEmpty_iff] at hacc
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ha
  have hs : A.Step (.running q [a]) .accept :=
    .accept (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ha) hend
  cases hacc q [a] hs

private theorem split_of_projSubalphabet_eq {Δ : Set α} {w u₁ v₁ : List α} {a : α}
    (h : projSubalphabet Δ w = u₁ ++ a :: v₁) :
    ∃ u v, w = u ++ a :: v ∧ a ∈ Δ ∧ projSubalphabet Δ u = u₁ ∧ projSubalphabet Δ v = v₁ := by
  classical
  induction w generalizing u₁ with
  | nil =>
    rw [projSubalphabet_nil] at h
    exact absurd h (by simp)
  | cons c ws ih =>
    by_cases hc : c ∈ Δ
    · rw [projSubalphabet_cons_of_mem hc] at h
      cases u₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], ws, rfl, hc, projSubalphabet_nil Δ, rfl⟩
      | cons d u₁' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h'⟩ := h
        obtain ⟨u, v, rfl, ha, hu, hv⟩ := ih h'
        exact ⟨c :: u, v, rfl, ha, by rw [projSubalphabet_cons_of_mem hc, hu], hv⟩
    · rw [projSubalphabet_cons_of_notMem hc] at h
      obtain ⟨u, v, rfl, ha, hu, hv⟩ := ih h
      exact ⟨c :: u, v, rfl, ha, by rw [projSubalphabet_cons_of_notMem hc, hu], hv⟩

private theorem disjShuffleMachine_inr_iff {Δ₁ Δ₂ : Set α} (hdisj : Disjoint Δ₁ Δ₂)
    (A : RNFAwtl α Q₁) (B : RNFAwtl α Q₂) (qB₀ : Q₂) (q : Q₂) (w : List α) :
    (disjShuffleMachine hdisj A B qB₀).Steps (.running (.inr q) w) .accept ↔
      (∀ c ∈ w, c ∈ Δ₂) ∧ B.Steps (.running q w) .accept := by
  classical
  constructor
  · intro h
    have hb : ∀ c₁ c₂, (disjShuffleMachine hdisj A B qB₀).Steps c₁ c₂ →
        ∀ q₂ u, c₁ = .running (.inr q₂) u → c₂ = .accept →
          (∀ c ∈ u, c ∈ Δ₂) ∧ B.Steps (.running q₂ u) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₂ u heq h2; subst heq
        cases h1 with
        | @read _ s' _ x y a hw hx ha hs' =>
          simp only [disjShuffleMachine] at hs'
          split_ifs at hs' with ha2
          · obtain ⟨q', hq', rfl⟩ := hs'
            obtain ⟨hxy2, hB⟩ := ih q' (x ++ y) rfl h2
            refine ⟨fun c hc => ?_,
              Relation.ReflTransGen.head
                (.read hw (fun c hc => (hx c hc).1) (fun haB => ha ⟨haB, ha2⟩) hq') hB⟩
            rw [hw] at hc
            simp only [List.mem_append, List.mem_cons] at hc
            rcases hc with hcx | rfl | hcy
            · exact (hx c hcx).2
            · exact ha2
            · exact hxy2 c (List.mem_append_right _ hcy)
          · exact hs'.elim
        | rejectLetter _ _ _ _ =>
          exact absurd (h2 ▸ hr) (disjShuffleMachine hdisj A B qB₀).not_steps_reject_accept
        | accept hw hend =>
          simp only [disjShuffleMachine] at hend
          cases hend₀ : B.endStep q₂ with
          | accept =>
            exact ⟨fun c hc => (hw c hc).2,
              Relation.ReflTransGen.single (.accept (fun c hc => (hw c hc).1) hend₀)⟩
          | states _ => rw [hend₀, EndAction.map_states] at hend; cases hend
        | rejectEnd _ _ =>
          exact absurd (h2 ▸ hr) (disjShuffleMachine hdisj A B qB₀).not_steps_reject_accept
        | @repeatEnd _ s' _ S hw hend hs' =>
          simp only [disjShuffleMachine] at hend
          cases hend₀ : B.endStep q₂ with
          | accept => rw [hend₀] at hend; cases hend
          | states S₀ =>
            rw [hend₀, EndAction.map_states] at hend; cases hend
            obtain ⟨q', hq', rfl⟩ := hs'
            obtain ⟨hu2, hB⟩ := ih q' u rfl h2
            exact ⟨hu2, Relation.ReflTransGen.head
              (.repeatEnd (fun c hc => (hw c hc).1) hend₀ hq') hB⟩
    exact hb _ _ h q w rfl rfl
  · rintro ⟨hw2, hB⟩
    have hf : ∀ c₁ c₂, B.Steps c₁ c₂ →
        ∀ q₂ u, c₁ = .running q₂ u → c₂ = .accept → (∀ c ∈ u, c ∈ Δ₂) →
          (disjShuffleMachine hdisj A B qB₀).Steps (.running (.inr q₂) u) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2 _; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₂ u heq h2 hu2; subst heq
        cases h1 with
        | @read _ q' _ x y a hw hx ha hq' =>
          have ha2 : a ∈ Δ₂ := hu2 a (by rw [hw]; simp)
          have hxy2 : ∀ c ∈ x ++ y, c ∈ Δ₂ := by
            intro c hc; apply hu2; rw [hw]
            rcases List.mem_append.mp hc with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
          have hstepM : (disjShuffleMachine hdisj A B qB₀).Step (.running (.inr q₂) u)
              (.running (.inr q') (x ++ y)) :=
            .read hw (fun c hc => ⟨hx c hc, hu2 c (by rw [hw]; simp [hc])⟩)
              (fun h => ha h.1)
              (by simp only [disjShuffleMachine, ha2, ↓reduceIte]; exact ⟨q', hq', rfl⟩)
          exact Relation.ReflTransGen.head hstepM (ih q' (x ++ y) rfl h2 hxy2)
        | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) B.not_steps_reject_accept
        | accept hw hend =>
          exact Relation.ReflTransGen.single
            (.accept (fun c hc => ⟨hw c hc, hu2 c hc⟩) (by simp [disjShuffleMachine, hend]))
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) B.not_steps_reject_accept
        | repeatEnd hw hend hq' =>
          have hstepM : (disjShuffleMachine hdisj A B qB₀).Step (.running (.inr q₂) u)
              (.running (.inr _) u) :=
            .repeatEnd (S := Sum.inr '' _) (fun c hc => ⟨hw c hc, hu2 c hc⟩)
              (by simp [disjShuffleMachine, hend]) ⟨_, hq', rfl⟩
          exact Relation.ReflTransGen.head hstepM (ih _ u rfl h2 hu2)
    exact hf _ _ hB q w rfl rfl hw2

private theorem disjShuffleMachine_inl_iff {Δ₁ Δ₂ : Set α} (hdisj : Disjoint Δ₁ Δ₂)
    {A : RNFAwtl α Q₁} (haccA : A.AcceptsOnlyOnEmpty) (B : RNFAwtl α Q₂) (qB₀ : Q₂)
    (q : Q₁) (w : List α) :
    (disjShuffleMachine hdisj A B qB₀).Steps (.running (.inl q) w) .accept ↔
      (∀ c ∈ w, c ∈ Δ₁ ∪ Δ₂) ∧
      A.Steps (.running q (projSubalphabet Δ₁ w)) .accept ∧
      B.Steps (.running qB₀ (projSubalphabet Δ₂ w)) .accept := by
  classical
  constructor
  · intro h
    have hb : ∀ c₁ c₂, (disjShuffleMachine hdisj A B qB₀).Steps c₁ c₂ →
        ∀ q₁ u, c₁ = .running (.inl q₁) u → c₂ = .accept →
          (∀ c ∈ u, c ∈ Δ₁ ∪ Δ₂) ∧
          A.Steps (.running q₁ (projSubalphabet Δ₁ u)) .accept ∧
          B.Steps (.running qB₀ (projSubalphabet Δ₂ u)) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₁ u heq h2; subst heq
        cases h1 with
        | @read _ s' _ x y a hw hx ha hs' =>
          simp only [disjShuffleMachine] at hs'
          split_ifs at hs' with ha1
          · obtain ⟨q', hq', rfl⟩ := hs'
            obtain ⟨hxy12, hA', hB'⟩ := ih q' (x ++ y) rfl h2
            have ha2 : a ∉ Δ₂ := Set.disjoint_left.mp hdisj ha1
            have haA : a ∉ A.tau q₁ := fun h => ha (Or.inl ⟨h, ha1⟩)
            have hu12 : ∀ c ∈ u, c ∈ Δ₁ ∪ Δ₂ := by
              intro c hc; rw [hw] at hc
              simp only [List.mem_append, List.mem_cons] at hc
              rcases hc with hcx | rfl | hcy
              · rcases hx c hcx with ⟨_, h1⟩ | h2
                · exact Or.inl h1
                · exact Or.inr h2
              · exact Or.inl ha1
              · exact hxy12 c (List.mem_append_right _ hcy)
            have hproj1_u : projSubalphabet Δ₁ u =
                projSubalphabet Δ₁ x ++ a :: projSubalphabet Δ₁ y := by
              rw [hw, projSubalphabet_append, projSubalphabet_cons_of_mem ha1]
            have hproj1_x : ∀ c ∈ projSubalphabet Δ₁ x, c ∈ A.tau q₁ := by
              intro c hc
              rw [mem_projSubalphabet_iff] at hc
              rcases hx c hc.1 with ⟨hcA, _⟩ | hc2
              · exact hcA
              · exact absurd hc2 (Set.disjoint_left.mp hdisj hc.2)
            have hproj2_u : projSubalphabet Δ₂ u = projSubalphabet Δ₂ (x ++ y) := by
              rw [hw, projSubalphabet_append, projSubalphabet_cons_of_notMem ha2,
                ← projSubalphabet_append]
            have hstepA : A.Step (.running q₁ (projSubalphabet Δ₁ u))
                (.running q' (projSubalphabet Δ₁ (x ++ y))) := by
              rw [projSubalphabet_append]
              exact .read hproj1_u hproj1_x haA hq'
            exact ⟨hu12, Relation.ReflTransGen.head hstepA hA', hproj2_u ▸ hB'⟩
          · exact hs'.elim
        | rejectLetter _ _ _ _ =>
          exact absurd (h2 ▸ hr) (disjShuffleMachine hdisj A B qB₀).not_steps_reject_accept
        | accept _ hend =>
          simp only [disjShuffleMachine] at hend
          cases hend₀ : A.endStep q₁ <;> rw [hend₀] at hend <;> cases hend
        | rejectEnd _ _ =>
          exact absurd (h2 ▸ hr) (disjShuffleMachine hdisj A B qB₀).not_steps_reject_accept
        | @repeatEnd _ s' _ S hw hend hs' =>
          simp only [disjShuffleMachine] at hend
          cases hend₀ : A.endStep q₁ with
          | accept =>
            rw [hend₀] at hend; cases hend
            have hs'eq : s' = .inr qB₀ := hs'
            subst hs'eq
            have htau0 : A.tau q₁ = ∅ := tau_eq_empty_of_endStep_accept haccA hend₀
            have hu2 : ∀ c ∈ u, c ∈ Δ₂ := by
              intro c hc
              rcases hw c hc with ⟨hcA, _⟩ | hc2
              · rw [htau0] at hcA; exact hcA.elim
              · exact hc2
            have hproj1 : projSubalphabet Δ₁ u = [] :=
              projSubalphabet_eq_nil fun c hc => Set.disjoint_right.mp hdisj (hu2 c hc)
            have hproj2 : projSubalphabet Δ₂ u = u :=
              projSubalphabet_eq_self hu2
            have hB := (disjShuffleMachine_inr_iff hdisj A B qB₀ qB₀ u).mp (h2 ▸ hr)
            refine ⟨fun c hc => Or.inr (hu2 c hc), ?_, ?_⟩
            · rw [hproj1]
              exact Relation.ReflTransGen.single (.accept (fun _ h => nomatch h) hend₀)
            · rw [hproj2]
              exact hB.2
          | states S₀ =>
            rw [hend₀] at hend; cases hend
            obtain ⟨q', hq', rfl⟩ := hs'
            obtain ⟨hu12, hA', hB'⟩ := ih q' u rfl h2
            have hproj_tau : ∀ c ∈ projSubalphabet Δ₁ u, c ∈ A.tau q₁ := by
              intro c hc
              rw [mem_projSubalphabet_iff] at hc
              rcases hw c hc.1 with ⟨hcA, _⟩ | hc2
              · exact hcA
              · exact absurd hc2 (Set.disjoint_left.mp hdisj hc.2)
            exact ⟨hu12, Relation.ReflTransGen.head (.repeatEnd hproj_tau hend₀ hq') hA', hB'⟩
    exact hb _ _ h q w rfl rfl
  · rintro ⟨hw12, hA, hB⟩
    have hf : ∀ c₁ c₂, A.Steps c₁ c₂ →
        ∀ q₁ u, c₁ = .running q₁ (projSubalphabet Δ₁ u) → c₂ = .accept →
          (∀ c ∈ u, c ∈ Δ₁ ∪ Δ₂) →
          B.Steps (.running qB₀ (projSubalphabet Δ₂ u)) .accept →
          (disjShuffleMachine hdisj A B qB₀).Steps (.running (.inl q₁) u) .accept := by
      intro c₁ c₂ hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ h1 h2 _ _; rw [h1] at h2; cases h2
      | head h1 hr ih =>
        intro q₁ u heq h2 hu12 hBu; subst heq
        cases h1 with
        | @read _ q' _ x₁ y₁ a hproj hx₁ ha hq' =>
          obtain ⟨x, y, hu, ha1, hpx, hpy⟩ := split_of_projSubalphabet_eq hproj
          have ha2 : a ∉ Δ₂ := Set.disjoint_left.mp hdisj ha1
          have hx_tau : ∀ c ∈ x, c ∈ (A.tau q₁ ∩ Δ₁) ∪ Δ₂ := by
            intro c hc
            rcases hu12 c (by rw [hu]; simp [hc]) with hc1 | hc2
            · exact Or.inl ⟨hx₁ c (by rw [← hpx, mem_projSubalphabet_iff]; exact ⟨hc, hc1⟩), hc1⟩
            · exact Or.inr hc2
          have ha_not : a ∉ (A.tau q₁ ∩ Δ₁) ∪ Δ₂ := by
            rintro (⟨haA, _⟩ | h)
            · exact ha haA
            · exact ha2 h
          have hstepM : (disjShuffleMachine hdisj A B qB₀).Step (.running (.inl q₁) u)
              (.running (.inl q') (x ++ y)) :=
            .read hu hx_tau ha_not
              (by simp only [disjShuffleMachine, ha1, ↓reduceIte]; exact ⟨q', hq', rfl⟩)
          have hxy12 : ∀ c ∈ x ++ y, c ∈ Δ₁ ∪ Δ₂ := by
            intro c hc; apply hu12; rw [hu]
            rcases List.mem_append.mp hc with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
          have hp1_xy : projSubalphabet Δ₁ (x ++ y) = x₁ ++ y₁ := by
            rw [projSubalphabet_append, hpx, hpy]
          have hp2_xy : projSubalphabet Δ₂ (x ++ y) = projSubalphabet Δ₂ u := by
            rw [hu, projSubalphabet_append, projSubalphabet_append,
              projSubalphabet_cons_of_notMem ha2]
          exact Relation.ReflTransGen.head hstepM
            (ih q' (x ++ y) (by rw [hp1_xy]) h2 hxy12 (hp2_xy ▸ hBu))
        | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) A.not_steps_reject_accept
        | accept hproj_tau hend =>
          have htau0 : A.tau q₁ = ∅ := tau_eq_empty_of_endStep_accept haccA hend
          have hu2 : ∀ c ∈ u, c ∈ Δ₂ := by
            intro c hc
            rcases hu12 c hc with hc1 | hc2
            · have hmem : c ∈ projSubalphabet Δ₁ u :=
                (mem_projSubalphabet_iff Δ₁ u c).mpr ⟨hc, hc1⟩
              have htauc : c ∈ A.tau q₁ := hproj_tau c hmem
              rw [htau0] at htauc
              exact htauc.elim
            · exact hc2
          have hproj2 : projSubalphabet Δ₂ u = u := projSubalphabet_eq_self hu2
          have hstepM : (disjShuffleMachine hdisj A B qB₀).Step (.running (.inl q₁) u)
              (.running (.inr qB₀) u) :=
            .repeatEnd (S := {.inr qB₀}) (fun c hc => Or.inr (hu2 c hc))
              (by simp [disjShuffleMachine, hend]) rfl
          exact Relation.ReflTransGen.head hstepM
            ((disjShuffleMachine_inr_iff hdisj A B qB₀ qB₀ u).mpr ⟨hu2, hproj2 ▸ hBu⟩)
        | rejectEnd _ _ => exact absurd (h2 ▸ hr) A.not_steps_reject_accept
        | repeatEnd hproj_tau hend hq' =>
          have hu_tau : ∀ c ∈ u, c ∈ (A.tau q₁ ∩ Δ₁) ∪ Δ₂ := by
            intro c hc
            rcases hu12 c hc with hc1 | hc2
            · exact Or.inl ⟨hproj_tau c ((mem_projSubalphabet_iff Δ₁ u c).mpr ⟨hc, hc1⟩), hc1⟩
            · exact Or.inr hc2
          have hstepM : (disjShuffleMachine hdisj A B qB₀).Step (.running (.inl q₁) u)
              (.running (.inl _) u) :=
            .repeatEnd (S := Sum.inl '' _) hu_tau (by simp [disjShuffleMachine, hend]) ⟨_, hq', rfl⟩
          exact Relation.ReflTransGen.head hstepM (ih _ u rfl h2 hu12 hBu)
    exact hf _ _ hA q w rfl rfl hw12 hB

end RNFAwtl

/-- Proposition `PropDisjShuffle` (`main.tex:1253-1255`), subalphabet form: if `Δ₁, Δ₂ ⊆ α` are
disjoint subalphabets and `L₁ ⊆ Δ₁*`, `L₂ ⊆ Δ₂*` are accepted by `RDFAwtl`s, then their shuffle
`langShuffle L₁ L₂` is accepted by an `RDFAwtl`. -/
theorem isRDFAwtlLang_langShuffle_of_disjoint {α : Type u} {Δ₁ Δ₂ : Set α}
    (hdisj : Disjoint Δ₁ Δ₂) {L₁ L₂ : Language α}
    (hL₁ : ∀ w ∈ L₁, ∀ c ∈ w, c ∈ Δ₁) (hL₂ : ∀ w ∈ L₂, ∀ c ∈ w, c ∈ Δ₂)
    (h1 : IsRDFAwtlLang L₁) (h2 : IsRDFAwtlLang L₂) :
    IsRDFAwtlLang (langShuffle L₁ L₂) := by
  classical
  rw [isRDFAwtlLang_iff] at h1 h2
  obtain ⟨Q₁, _, A₀, hdetA₀, rfl⟩ := h1
  obtain ⟨Q₂, _, B, hdetB, rfl⟩ := h2
  obtain ⟨Q₁', _, A, hlangA, _, haccA, hdetA_of⟩ := A₀.exists_normalForm
  have hdetA : A.IsDeterministic := hdetA_of hdetA₀
  obtain ⟨qA₀, hstartA⟩ := hdetA.start_singleton
  obtain ⟨qB₀, hstartB⟩ := hdetB.start_singleton
  let M := RNFAwtl.disjShuffleMachine hdisj A B qB₀
  have hdetM : M.IsDeterministic :=
    RNFAwtl.disjShuffleMachine_isDeterministic hdisj hdetA hdetB qB₀
  have hlangM : M.language = langShuffle A₀.language B.language := by
    ext w
    rw [RNFAwtl.mem_language_iff, mem_langShuffle_iff]
    change (∃ s ∈ Sum.inl '' A.start, M.Steps (.running s w) .accept) ↔ _
    rw [hstartA]
    simp only [Set.image_singleton, Set.mem_singleton_iff, exists_eq_left]
    rw [RNFAwtl.disjShuffleMachine_inl_iff hdisj haccA B qB₀ qA₀ w]
    have hA_mem : A.Steps (.running qA₀ (projSubalphabet Δ₁ w)) .accept ↔
        projSubalphabet Δ₁ w ∈ A₀.language := by
      rw [← hlangA, RNFAwtl.mem_language_iff, hstartA]
      simp only [Set.mem_singleton_iff, exists_eq_left]
    have hB_mem : B.Steps (.running qB₀ (projSubalphabet Δ₂ w)) .accept ↔
        projSubalphabet Δ₂ w ∈ B.language := by
      rw [RNFAwtl.mem_language_iff, hstartB]
      simp only [Set.mem_singleton_iff, exists_eq_left]
    rw [hA_mem, hB_mem]
    constructor
    · rintro ⟨hw12, hAm, hBm⟩
      exact ⟨projSubalphabet Δ₁ w, hAm, projSubalphabet Δ₂ w, hBm,
        (isShuffle_iff_proj_of_disjoint hdisj
          (fun c hc => ((mem_projSubalphabet_iff Δ₁ w c).mp hc).2)
          (fun c hc => ((mem_projSubalphabet_iff Δ₂ w c).mp hc).2)).mpr ⟨hw12, rfl, rfl⟩⟩
    · rintro ⟨u, hu, v, hv, hshuf⟩
      obtain ⟨hw12, hpu, hpv⟩ :=
        (isShuffle_iff_proj_of_disjoint hdisj (hL₁ u hu) (hL₂ v hv)).mp hshuf
      exact ⟨hw12, hpu ▸ hu, hpv ▸ hv⟩
  rw [← hlangM]
  exact isRDFAwtlLang_of_finite M hdetM

/-- Lift an `RNFAwtl` over `α` to `α ⊕ β` (rejecting all `Sum.inr` letters). -/
private def RNFAwtl.liftLeft {α β Q : Type*} (A : RNFAwtl α Q) : RNFAwtl (α ⊕ β) Q where
  tau q := Sum.inl '' A.tau q
  start := A.start
  step q ch := match ch with | .inl a => A.step q a | .inr _ => ∅
  endStep := A.endStep
  step_eq_empty_of_mem_tau q ch h := by
    cases ch with
    | inl a =>
      obtain ⟨a', ha', heq⟩ := h; cases heq
      exact A.step_eq_empty_of_mem_tau q a ha'
    | inr _ => rfl

/-- Lift an `RNFAwtl` over `β` to `α ⊕ β` (rejecting all `Sum.inl` letters). -/
private def RNFAwtl.liftRight {α β Q : Type*} (B : RNFAwtl β Q) : RNFAwtl (α ⊕ β) Q where
  tau q := Sum.inr '' B.tau q
  start := B.start
  step q ch := match ch with | .inl _ => ∅ | .inr b => B.step q b
  endStep := B.endStep
  step_eq_empty_of_mem_tau q ch h := by
    cases ch with
    | inl _ => rfl
    | inr b =>
      obtain ⟨b', hb', heq⟩ := h; cases heq
      exact B.step_eq_empty_of_mem_tau q b hb'

private theorem RNFAwtl.liftLeft_language {α β Q : Type*} (A : RNFAwtl α Q) :
    (A.liftLeft (β := β)).language = Language.map Sum.inl A.language := by
  have hsteps : ∀ q w, (A.liftLeft (β := β)).Steps (.running q w) .accept ↔
      ∃ u : List α, w = u.map Sum.inl ∧ A.Steps (.running q u) .accept := by
    intro q w
    constructor
    · intro h
      have hb : ∀ c₁ c₂, (A.liftLeft (β := β)).Steps c₁ c₂ →
          ∀ q₁ v, c₁ = .running q₁ v → c₂ = .accept →
            ∃ u : List α, v = u.map Sum.inl ∧ A.Steps (.running q₁ u) .accept := by
        intro c₁ c₂ hs
        induction hs using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
        | head h1 hr ih =>
          intro q₁ v heq h2; subst heq
          cases h1 with
          | @read _ q' _ x y ch hv hx hch hq' =>
            cases ch with
            | inr _ => exact hq'.elim
            | inl a =>
              obtain ⟨u, hxy, hA⟩ := ih q' (x ++ y) rfl h2
              have hx_l : ∃ x₁ : List α, x = x₁.map Sum.inl := by
                clear hv hxy hA hr ih
                induction x with
                | nil => exact ⟨[], rfl⟩
                | cons c xs ihx =>
                  obtain ⟨a', _, rfl⟩ := hx c List.mem_cons_self
                  obtain ⟨xs₁, rfl⟩ := ihx (fun d hd => hx d (List.mem_cons_of_mem _ hd))
                  exact ⟨a' :: xs₁, rfl⟩
              obtain ⟨x₁, rfl⟩ := hx_l
              have hy_l : ∃ y₁ : List α, y = y₁.map Sum.inl := by
                have hall : ∀ c ∈ y, ∃ a' : α, c = Sum.inl a' := by
                  intro c hc
                  have hm : c ∈ u.map Sum.inl := by
                    rw [← hxy]; exact List.mem_append_right _ hc
                  obtain ⟨a', _, rfl⟩ := List.mem_map.mp hm; exact ⟨a', rfl⟩
                clear hv hxy hA hr ih
                induction y with
                | nil => exact ⟨[], rfl⟩
                | cons c ys ihy =>
                  obtain ⟨a', rfl⟩ := hall c List.mem_cons_self
                  obtain ⟨ys₁, rfl⟩ := ihy (fun d hd => hall d (List.mem_cons_of_mem _ hd))
                  exact ⟨a' :: ys₁, rfl⟩
              obtain ⟨y₁, rfl⟩ := hy_l
              have hueq : u = x₁ ++ y₁ := by
                apply List.map_injective_iff.mpr Sum.inl_injective
                rw [List.map_append, ← hxy]
              subst hueq
              refine ⟨x₁ ++ a :: y₁, by rw [hv]; simp,
                Relation.ReflTransGen.head
                  (.read rfl (fun a' ha' => by
                    obtain ⟨a'', ha'', he⟩ := hx (Sum.inl a') (List.mem_map_of_mem ha')
                    cases he; exact ha'')
                    (fun ha => hch ⟨a, ha, rfl⟩) hq') hA⟩
          | rejectLetter _ _ _ _ =>
            exact absurd (h2 ▸ hr) (A.liftLeft (β := β)).not_steps_reject_accept
          | accept hv hend =>
            have hv_l : ∃ u : List α, v = u.map Sum.inl ∧ ∀ a ∈ u, a ∈ A.tau q₁ := by
              clear hend h2
              induction v with
              | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
              | cons c cs ihv =>
                obtain ⟨a', ha', rfl⟩ := hv c List.mem_cons_self
                obtain ⟨us, rfl, hus⟩ := ihv (fun d hd => hv d (List.mem_cons_of_mem _ hd))
                refine ⟨a' :: us, rfl, fun x hx => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hxu
                · exact ha'
                · exact hus x hxu
            obtain ⟨u, rfl, hu⟩ := hv_l
            exact ⟨u, rfl, Relation.ReflTransGen.single (.accept hu hend)⟩
          | rejectEnd _ _ =>
            exact absurd (h2 ▸ hr) (A.liftLeft (β := β)).not_steps_reject_accept
          | repeatEnd hv hend hq' =>
            obtain ⟨u, rfl, hA⟩ := ih _ v rfl h2
            refine ⟨u, rfl, Relation.ReflTransGen.head (.repeatEnd (fun a ha => ?_) hend hq') hA⟩
            obtain ⟨a', ha', he⟩ := hv (Sum.inl a) (List.mem_map_of_mem ha)
            cases he; exact ha'
      exact hb _ _ h q w rfl rfl
    · rintro ⟨u, rfl, hA⟩
      have hf : ∀ c₁ c₂, A.Steps c₁ c₂ →
          ∀ q₁ v, c₁ = .running q₁ v → c₂ = .accept →
            (A.liftLeft (β := β)).Steps (.running q₁ (v.map Sum.inl)) .accept := by
        intro c₁ c₂ hs
        induction hs using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
        | head h1 hr ih =>
          intro q₁ v heq h2; subst heq
          cases h1 with
          | @read _ q' _ x y a hv hx ha hq' =>
            have hstep : (A.liftLeft (β := β)).Step (.running q₁ (v.map Sum.inl))
                (.running q' ((x ++ y).map Sum.inl)) := by
              simpa [List.map_append] using RNFAwtl.Step.read (A := A.liftLeft (β := β))
                (q := q₁) (q' := q') (u := x.map Sum.inl) (a := Sum.inl a) (v := y.map Sum.inl)
                (by rw [hv]; simp)
                (fun c hc => by
                  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hc
                  exact ⟨a', hx a' ha', rfl⟩)
                (fun h => by obtain ⟨a', ha', he⟩ := h; cases he; exact ha ha') hq'
            exact Relation.ReflTransGen.head hstep (ih q' (x ++ y) rfl h2)
          | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) A.not_steps_reject_accept
          | accept hv hend =>
            exact Relation.ReflTransGen.single
              (.accept (fun c hc => by
                obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hc
                exact ⟨a', hv a' ha', rfl⟩) hend)
          | rejectEnd _ _ => exact absurd (h2 ▸ hr) A.not_steps_reject_accept
          | repeatEnd hv hend hq' =>
            have hstep : (A.liftLeft (β := β)).Step (.running q₁ (v.map Sum.inl))
                (.running _ (v.map Sum.inl)) :=
              .repeatEnd (fun c hc => by
                obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hc
                exact ⟨a', hv a' ha', rfl⟩) hend hq'
            exact Relation.ReflTransGen.head hstep (ih _ v rfl h2)
      exact hf _ _ hA q u rfl rfl
  ext w
  rw [RNFAwtl.mem_language_iff]
  change _ ↔ ∃ u ∈ A.language, u.map Sum.inl = w
  simp only [RNFAwtl.liftLeft, RNFAwtl.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, hs⟩
    obtain ⟨u, rfl, hA⟩ := (hsteps q₀ w).mp hs
    exact ⟨u, ⟨q₀, hq₀, hA⟩, rfl⟩
  · rintro ⟨u, ⟨q₀, hq₀, hA⟩, rfl⟩
    exact ⟨q₀, hq₀, (hsteps q₀ (u.map Sum.inl)).mpr ⟨u, rfl, hA⟩⟩

private theorem RNFAwtl.liftRight_language {α β Q : Type*} (B : RNFAwtl β Q) :
    (B.liftRight (α := α)).language = Language.map Sum.inr B.language := by
  have hsteps : ∀ q w, (B.liftRight (α := α)).Steps (.running q w) .accept ↔
      ∃ u : List β, w = u.map Sum.inr ∧ B.Steps (.running q u) .accept := by
    intro q w
    constructor
    · intro h
      have hb : ∀ c₁ c₂, (B.liftRight (α := α)).Steps c₁ c₂ →
          ∀ q₁ v, c₁ = .running q₁ v → c₂ = .accept →
            ∃ u : List β, v = u.map Sum.inr ∧ B.Steps (.running q₁ u) .accept := by
        intro c₁ c₂ hs
        induction hs using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
        | head h1 hr ih =>
          intro q₁ v heq h2; subst heq
          cases h1 with
          | @read _ q' _ x y ch hv hx hch hq' =>
            cases ch with
            | inl _ => exact hq'.elim
            | inr b =>
              obtain ⟨u, hxy, hB⟩ := ih q' (x ++ y) rfl h2
              have hx_r : ∃ x₁ : List β, x = x₁.map Sum.inr := by
                clear hv hxy hB hr ih
                induction x with
                | nil => exact ⟨[], rfl⟩
                | cons c xs ihx =>
                  obtain ⟨b', _, rfl⟩ := hx c List.mem_cons_self
                  obtain ⟨xs₁, rfl⟩ := ihx (fun d hd => hx d (List.mem_cons_of_mem _ hd))
                  exact ⟨b' :: xs₁, rfl⟩
              obtain ⟨x₁, rfl⟩ := hx_r
              have hy_r : ∃ y₁ : List β, y = y₁.map Sum.inr := by
                have hall : ∀ c ∈ y, ∃ b' : β, c = Sum.inr b' := by
                  intro c hc
                  have hm : c ∈ u.map Sum.inr := by
                    rw [← hxy]; exact List.mem_append_right _ hc
                  obtain ⟨b', _, rfl⟩ := List.mem_map.mp hm; exact ⟨b', rfl⟩
                clear hv hxy hB hr ih
                induction y with
                | nil => exact ⟨[], rfl⟩
                | cons c ys ihy =>
                  obtain ⟨b', rfl⟩ := hall c List.mem_cons_self
                  obtain ⟨ys₁, rfl⟩ := ihy (fun d hd => hall d (List.mem_cons_of_mem _ hd))
                  exact ⟨b' :: ys₁, rfl⟩
              obtain ⟨y₁, rfl⟩ := hy_r
              have hueq : u = x₁ ++ y₁ := by
                apply List.map_injective_iff.mpr Sum.inr_injective
                rw [List.map_append, ← hxy]
              subst hueq
              refine ⟨x₁ ++ b :: y₁, by rw [hv]; simp,
                Relation.ReflTransGen.head
                  (.read rfl (fun b' hb' => by
                    obtain ⟨b'', hb'', he⟩ := hx (Sum.inr b') (List.mem_map_of_mem hb')
                    cases he; exact hb'')
                    (fun hb => hch ⟨b, hb, rfl⟩) hq') hB⟩
          | rejectLetter _ _ _ _ =>
            exact absurd (h2 ▸ hr) (B.liftRight (α := α)).not_steps_reject_accept
          | accept hv hend =>
            have hv_r : ∃ u : List β, v = u.map Sum.inr ∧ ∀ b ∈ u, b ∈ B.tau q₁ := by
              clear hend h2
              induction v with
              | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
              | cons c cs ihv =>
                obtain ⟨b', hb', rfl⟩ := hv c List.mem_cons_self
                obtain ⟨us, rfl, hus⟩ := ihv (fun d hd => hv d (List.mem_cons_of_mem _ hd))
                refine ⟨b' :: us, rfl, fun x hx => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hxu
                · exact hb'
                · exact hus x hxu
            obtain ⟨u, rfl, hu⟩ := hv_r
            exact ⟨u, rfl, Relation.ReflTransGen.single (.accept hu hend)⟩
          | rejectEnd _ _ =>
            exact absurd (h2 ▸ hr) (B.liftRight (α := α)).not_steps_reject_accept
          | repeatEnd hv hend hq' =>
            obtain ⟨u, rfl, hB⟩ := ih _ v rfl h2
            refine ⟨u, rfl, Relation.ReflTransGen.head (.repeatEnd (fun b hb => ?_) hend hq') hB⟩
            obtain ⟨b', hb', he⟩ := hv (Sum.inr b) (List.mem_map_of_mem hb)
            cases he; exact hb'
      exact hb _ _ h q w rfl rfl
    · rintro ⟨u, rfl, hB⟩
      have hf : ∀ c₁ c₂, B.Steps c₁ c₂ →
          ∀ q₁ v, c₁ = .running q₁ v → c₂ = .accept →
            (B.liftRight (α := α)).Steps (.running q₁ (v.map Sum.inr)) .accept := by
        intro c₁ c₂ hs
        induction hs using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ _ h1 h2; rw [h1] at h2; cases h2
        | head h1 hr ih =>
          intro q₁ v heq h2; subst heq
          cases h1 with
          | @read _ q' _ x y b hv hx hb hq' =>
            have hstep : (B.liftRight (α := α)).Step (.running q₁ (v.map Sum.inr))
                (.running q' ((x ++ y).map Sum.inr)) := by
              simpa [List.map_append] using RNFAwtl.Step.read (A := B.liftRight (α := α))
                (q := q₁) (q' := q') (u := x.map Sum.inr) (a := Sum.inr b) (v := y.map Sum.inr)
                (by rw [hv]; simp)
                (fun c hc => by
                  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hc
                  exact ⟨b', hx b' hb', rfl⟩)
                (fun h => by obtain ⟨b', hb', he⟩ := h; cases he; exact hb hb') hq'
            exact Relation.ReflTransGen.head hstep (ih q' (x ++ y) rfl h2)
          | rejectLetter _ _ _ _ => exact absurd (h2 ▸ hr) B.not_steps_reject_accept
          | accept hv hend =>
            exact Relation.ReflTransGen.single
              (.accept (fun c hc => by
                obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hc
                exact ⟨b', hv b' hb', rfl⟩) hend)
          | rejectEnd _ _ => exact absurd (h2 ▸ hr) B.not_steps_reject_accept
          | repeatEnd hv hend hq' =>
            have hstep : (B.liftRight (α := α)).Step (.running q₁ (v.map Sum.inr))
                (.running _ (v.map Sum.inr)) :=
              .repeatEnd (fun c hc => by
                obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hc
                exact ⟨b', hv b' hb', rfl⟩) hend hq'
            exact Relation.ReflTransGen.head hstep (ih _ v rfl h2)
      exact hf _ _ hB q u rfl rfl
  ext w
  rw [RNFAwtl.mem_language_iff]
  change _ ↔ ∃ u ∈ B.language, u.map Sum.inr = w
  simp only [RNFAwtl.liftRight, RNFAwtl.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, hs⟩
    obtain ⟨u, rfl, hB⟩ := (hsteps q₀ w).mp hs
    exact ⟨u, ⟨q₀, hq₀, hB⟩, rfl⟩
  · rintro ⟨u, ⟨q₀, hq₀, hB⟩, rfl⟩
    exact ⟨q₀, hq₀, (hsteps q₀ (u.map Sum.inr)).mpr ⟨u, rfl, hB⟩⟩

/-- Proposition `PropDisjShuffle` (`main.tex:1253-1255`), sum-alphabet form: the disjoint shuffle
`disjointShuffle L₁ L₂` over `α₁ ⊕ α₂` of two `RDFAwtl` languages is an `RDFAwtl` language. -/
theorem isRDFAwtlLang_disjointShuffle {α₁ α₂ : Type u} {L₁ : Language α₁} {L₂ : Language α₂}
    (h1 : IsRDFAwtlLang L₁) (h2 : IsRDFAwtlLang L₂) :
    IsRDFAwtlLang (disjointShuffle L₁ L₂) := by
  have h1' : IsRDFAwtlLang (Language.map Sum.inl L₁ : Language (α₁ ⊕ α₂)) := by
    rw [isRDFAwtlLang_iff] at h1
    obtain ⟨Q₁, _, A, hdetA, rfl⟩ := h1
    rw [← A.liftLeft_language (β := α₂)]
    exact isRDFAwtlLang_of_finite (A.liftLeft (β := α₂))
      ⟨hdetA.start_singleton, fun q ch => by
        cases ch with
        | inl a => exact hdetA.step_subsingleton q a
        | inr _ => exact Set.subsingleton_empty,
        hdetA.endStep_subsingleton⟩
  have h2' : IsRDFAwtlLang (Language.map Sum.inr L₂ : Language (α₁ ⊕ α₂)) := by
    rw [isRDFAwtlLang_iff] at h2
    obtain ⟨Q₂, _, B, hdetB, rfl⟩ := h2
    rw [← B.liftRight_language (α := α₁)]
    exact isRDFAwtlLang_of_finite (B.liftRight (α := α₁))
      ⟨hdetB.start_singleton, fun q ch => by
        cases ch with
        | inl _ => exact Set.subsingleton_empty
        | inr b => exact hdetB.step_subsingleton q b,
        hdetB.endStep_subsingleton⟩
  have hdisj : Disjoint (Set.range (Sum.inl : α₁ → α₁ ⊕ α₂)) (Set.range Sum.inr) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    cases h
  rw [disjointShuffle_eq]
  exact isRDFAwtlLang_langShuffle_of_disjoint hdisj
    (fun w hw c hc => by
      change ∃ u ∈ L₁, u.map Sum.inl = w at hw
      obtain ⟨u, _, rfl⟩ := hw
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
      exact ⟨a, rfl⟩)
    (fun w hw c hc => by
      change ∃ v ∈ L₂, v.map Sum.inr = w at hw
      obtain ⟨v, _, rfl⟩ := hw
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
      exact ⟨b, rfl⟩)
    h1' h2'

end Papers.arxiv_2409_06975

end
