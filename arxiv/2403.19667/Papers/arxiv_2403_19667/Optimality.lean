module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "The Camel-Banana
   Problem", arXiv:2403.19667 (v1), https://arxiv.org/abs/2403.19667v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19667.ClosedForm
public import Papers.arxiv_2403_19667.LemmaAB
public import Papers.arxiv_2403_19667.UWCExecution
import Mathlib.Tactic.Linarith

/-!
# Global Optimality of the UWC-Strategy (Theorem III)

Formalizes **Theorem III** and exact maximum penetration distance results from Michiel de Bondt's
*The Camel-Banana Problem* (`arXiv:2403.19667v1`, compiled source `cbt.tex` lines 32–35,
404–410, and 649–688):
- `uwcStrategy_optimal` (**Theorem III**) and `uwcStrategy_optimal_strict`: no valid execution
  starting from `initStage N` can penetrate farther into the desert than `uwcDist N`;
- `uwcStrategy_max_dist` and `uwcStrategy_max_dist_strict`: `uwcDist N` is the exact maximum
  penetration distance achievable with `N` bananas;
- `uwcStrategy_max_dist_73083734`: explicit exact maximum penetration distance with `73083734`
  bananas (`14 + 1003590240076691 / 1125899906842624`).

## Main declarations

- `Papers.arxiv_2403_19667.uwcStrategy_optimal` and
  `Papers.arxiv_2403_19667.uwcStrategy_optimal_strict`: Theorem III (global optimality of the
  UWC-strategy).
- `Papers.arxiv_2403_19667.uwcStrategy_max_dist` and
  `Papers.arxiv_2403_19667.uwcStrategy_max_dist_strict`: exactness of `uwcDist N` as the maximum
  reachable coordinate.
- `Papers.arxiv_2403_19667.uwcStrategy_max_dist_73083734`: exact maximum distance for
  `N = 73083734`.

## Source correspondence

- `cbt.tex` lines 32–35 and 320–323 (exact maximum distances and `N = 73083734` challenge)
- `cbt.tex` lines 404–410 and 649–688 (Theorem III: optimality of the UWC-strategy)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_19667

public section

private theorem eaten_true_of_eat_mem {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hex : ValidExec s₁ as s₂) {c : Fin N} (ha : .eat c ∈ as) : s₂.eaten c = true := by
  induction hex with
  | nil _ => simp at ha
  | @cons s s' s₃ a' rest hv hact hrest ih =>
      subst hact
      rcases List.mem_cons.mp ha with rfl | ha'
      · have hc_mid : (applyAction s (.eat c)).eaten c = true := by simp [applyAction_eat]
        exact (eatPos_eq_of_eaten hrest hc_mid).1
      · exact ih ha'

private theorem exists_prefix_at_eat_banana {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hex : ValidExec s₁ as s₂) {b : Fin N} (hb₁ : s₁.eaten b = false) (hb₂ : s₂.eaten b = true) :
    ∃ (as₁ : List (Action N)) (s_pre s_mid : CamelStage N),
      ValidExec s₁ as₁ s_pre ∧ validStep s_pre (.eat b) ∧ applyAction s_pre (.eat b) = s_mid ∧
      (∀ c, s_mid.eaten c = true → s₂.eaten c = true ∧ s₂.eatPos c = s_mid.eatPos c) := by
  induction hex with
  | nil _ => simp [hb₁] at hb₂
  | @cons s s' s₃ a rest hv ha hrest ih =>
      subst ha; cases a with
      | eat c =>
          by_cases hcb : c = b
          · subst hcb; exact ⟨[], s, applyAction s (.eat c), .nil s, hv, rfl,
              fun _ hd ↦ eatPos_eq_of_eaten hrest hd⟩
          · rcases ih (by simp [applyAction_eat, Ne.symm hcb, hb₁]) hb₂ with
              ⟨a1, sp, sm, h1, h2, h3, h4⟩
            exact ⟨.eat c :: a1, sp, sm, .cons hv rfl h1, h2, h3, h4⟩
      | pickUp c =>
          rcases ih (by simp [applyAction_pickUp, hb₁]) hb₂ with ⟨a1, sp, sm, h1, h2, h3, h4⟩
          exact ⟨.pickUp c :: a1, sp, sm, .cons hv rfl h1, h2, h3, h4⟩
      | putDown =>
          rcases ih (by simp [applyAction_putDown, hb₁]) hb₂ with ⟨a1, sp, sm, h1, h2, h3, h4⟩
          exact ⟨.putDown :: a1, sp, sm, .cons hv rfl h1, h2, h3, h4⟩
      | walk dest =>
          rcases ih (by simp [applyAction_walk, hb₁]) hb₂ with ⟨a1, sp, sm, h1, h2, h3, h4⟩
          exact ⟨.walk dest :: a1, sp, sm, .cons hv rfl h1, h2, h3, h4⟩

/-- No valid execution starting from `initStage N` with `N ≥ 1` bananas can penetrate farther into
the desert than `uwcDist N`. -/
theorem uwcStrategy_optimal {N : ℕ} (hN : 1 ≤ N) {as : List (Action N)} {s : CamelStage N}
    (hex : ValidExec (initStage N) as s) :
    s.camelPos ≤ uwcDist N := by
  let es := Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)
  by_cases hk0 : es.card = 0
  · have hno : ∀ a ∈ as, ∀ c, a ≠ .eat c := by
      intro a ha c hceq; subst hceq
      have hmem : c ∈ es := by simp [es, eaten_true_of_eat_mem hex ha]
      have hpos_card := Finset.card_pos.mpr ⟨c, hmem⟩
      omega
    have hd := validExec_no_eat_dist_le (stageInv_initStage N) hex hno
    simp only [initStage_camelPos, initStage_fuel, sub_zero] at hd
    have hpos : s.camelPos = 0 := abs_nonpos_iff.mp (by
      have := (validExec_stageInv hex).fuel_nonneg; linarith)
    rw [hpos, uwcDist_of_pos hN]
    have := uwcEatPos_nonneg N 1
    linarith
  · have hk : 0 < es.card := Nat.pos_of_ne_zero hk0
    let pos : Fin es.card → ℝ := fun i ↦ s.eatPos (es.equivFin.symm i)
    let e' := sortedEatPos pos
    have hk_es : (eatenSet (initStage N)).card < (eatenSet s).card := by
      rw [eatenSet_initStage, eatenSet_def]; exact hk
    rcases exists_split_last_eat hex hk_es with
      ⟨as₁, s_pre, b_last, s_mid, as₂, rfl, hex₁, hv_eat, ha_eat, hex₂, hno_eat⟩
    have hex_mid : ValidExec (initStage N) (as₁ ++ [.eat b_last]) s_mid :=
      hex₁.append (.cons hv_eat ha_eat (.nil _))
    have hd_tail := validExec_no_eat_dist_le (validExec_stageInv hex_mid) hex₂ hno_eat
    have hfuel_mid : s_mid.fuel = 1 := by rw [← ha_eat, applyAction_eat]
    have hb_eaten : b_last ∈ es := by
      have hb_mid : s_mid.eaten b_last = true := by
        rw [← ha_eat, applyAction_eat]; dsimp only; rw [Function.update_self]
      have hb_s : s.eaten b_last = true := (eatPos_eq_of_eaten hex₂ hb_mid).1
      simp [es, hb_s]
    have hcamel_mid : s_mid.camelPos = s.eatPos b_last := by
      have hb_mid : s_mid.eaten b_last = true := by
        rw [← ha_eat, applyAction_eat]; dsimp only; rw [Function.update_self]
      have hp_mid : s_mid.eatPos b_last = s_pre.camelPos := by
        rw [← ha_eat, applyAction_eat]; dsimp only; rw [Function.update_self]
      have hcam_mid : s_mid.camelPos = s_pre.camelPos := by rw [← ha_eat, applyAction_eat]
      rw [(eatPos_eq_of_eaten hex₂ hb_mid).2, hp_mid, hcam_mid]
    have hb_le_max : s.eatPos b_last ≤ e' ⟨0, hk⟩ := by
      let j := (Tuple.sortDesc pos).symm (es.equivFin ⟨b_last, hb_eaten⟩)
      have hj : e' j = s.eatPos b_last := by dsimp only [e']; rw [sortedEatPos_def]; simp [j, pos]
      rw [← hj]
      exact antitone_sortedEatPos pos (Fin.le_def.mpr (Nat.zero_le j.val))
    have hs_le_e1 : s.camelPos ≤ e' ⟨0, hk⟩ + 1 := by
      have := (validExec_stageInv hex).fuel_nonneg
      have := le_abs_self (s.camelPos - s_mid.camelPos)
      linarith
    let b_max : Fin N := (es.equivFin.symm (Tuple.sortDesc pos ⟨0, hk⟩)).1
    have hb_max_eaten : s.eaten b_max = true := by
      have hm := (es.equivFin.symm (Tuple.sortDesc pos ⟨0, hk⟩)).2
      simp only [es, Finset.mem_filter, Finset.mem_univ, true_and] at hm; exact hm
    have hb_max_pos : s.eatPos b_max = e' ⟨0, hk⟩ := by
      dsimp only [e', b_max, pos]; rw [sortedEatPos_def]; rfl
    rcases exists_prefix_at_eat_banana hex (initStage_eaten N b_max) hb_max_eaten with
      ⟨as_m, s_pre_m, s_m, hex_m₁, hv_m, ha_m, hsub_m⟩
    have hex_m : ValidExec (initStage N) (as_m ++ [.eat b_max]) s_m :=
      hex_m₁.append (.cons hv_m ha_m (.nil _))
    let es_m := Finset.univ.filter (fun b : Fin N ↦ s_m.eaten b = true)
    have hb_max_in_esm : b_max ∈ es_m := by
      simp only [es_m, Finset.mem_filter, Finset.mem_univ, true_and, ← ha_m, applyAction_eat,
        Function.update_self]
    have hkm : 0 < es_m.card := Finset.card_pos.mpr ⟨b_max, hb_max_in_esm⟩
    let pos_m : Fin es_m.card → ℝ := fun i ↦ s_m.eatPos (es_m.equivFin.symm i)
    let e_m := sortedEatPos pos_m
    have hsm_pos : s_m.eatPos b_max = e' ⟨0, hk⟩ := by
      have hm := hb_max_in_esm
      simp only [es_m, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [← (hsub_m b_max hm).2, hb_max_pos]
    have hsm_camel : s_m.camelPos = e' ⟨0, hk⟩ :=
      (by rw [← ha_m, applyAction_eat]; dsimp only; rw [Function.update_self] :
        s_m.camelPos = s_m.eatPos b_max).trans hsm_pos
    have he_m_max : e_m ⟨0, hkm⟩ = e' ⟨0, hk⟩ := by
      refine le_antisymm ?_ ?_
      · let b0 : Fin N := (es_m.equivFin.symm (Tuple.sortDesc pos_m ⟨0, hkm⟩)).1
        have hb0_eat : s_m.eaten b0 = true := by
          have hm := (es_m.equivFin.symm (Tuple.sortDesc pos_m ⟨0, hkm⟩)).2
          simp only [es_m, Finset.mem_filter, Finset.mem_univ, true_and] at hm; exact hm
        rcases hsub_m b0 hb0_eat with ⟨hb0_s, hb0_pos⟩
        have hb0_es : b0 ∈ es := by
          simp only [es, Finset.mem_filter, Finset.mem_univ, true_and]; exact hb0_s
        have heq0 : e_m ⟨0, hkm⟩ = s_m.eatPos b0 := by
          dsimp only [e_m, b0, pos_m]; rw [sortedEatPos_def]; rfl
        rw [heq0, ← hb0_pos]
        let j := (Tuple.sortDesc pos).symm (es.equivFin ⟨b0, hb0_es⟩)
        have hj : e' j = s.eatPos b0 := by dsimp only [e']; rw [sortedEatPos_def]; simp [j, pos]
        rw [← hj]; exact antitone_sortedEatPos pos (Fin.le_def.mpr (Nat.zero_le j.val))
      · let j := (Tuple.sortDesc pos_m).symm (es_m.equivFin ⟨b_max, hb_max_in_esm⟩)
        have hj : e_m j = e' ⟨0, hk⟩ := by
          dsimp only [e_m]; rw [sortedEatPos_def]; simp [j, pos_m, hsm_pos]
        rw [← hj]; exact antitone_sortedEatPos pos_m (Fin.le_def.mpr (Nat.zero_le j.val))
    have hdesc := weightedPartialSum_le_uwcS hex_m hkm (hsm_camel.trans he_m_max.symm)
      (by rw [← ha_m, applyAction_eat]) le_rfl hkm
    change weightedPartialSum hkm e_m 1 ≤ uwcS es_m.card 1 at hdesc
    rw [weightedPartialSum_one, uwcS_one, he_m_max] at hdesc
    have he1_le_dist : e' ⟨0, hk⟩ + 1 ≤ uwcDist es_m.card := by
      rw [uwcDist_of_pos hkm]; linarith
    have hmono := uwcDist_mono (by simpa using Finset.card_le_univ es_m)
    linarith

/-- No strict valid execution starting from `initStage N` with `N ≥ 1` bananas can penetrate
farther into the desert than `uwcDist N`. -/
theorem uwcStrategy_optimal_strict {N : ℕ} (hN : 1 ≤ N) {as : List (Action N)}
    {s : CamelStage N} (hex : StrictValidExec (initStage N) as s) :
    s.camelPos ≤ uwcDist N :=
  uwcStrategy_optimal hN hex.toValidExec

/-- For every `N ≥ 1`, `uwcDist N` is achievable by a valid execution and no valid execution
reaches farther. -/
theorem uwcStrategy_max_dist {N : ℕ} (hN : 1 ≤ N) :
    (∃ (as : List (Action N)) (s : CamelStage N),
      ValidExec (initStage N) as s ∧ s.camelPos = uwcDist N) ∧
    (∀ {as : List (Action N)} {s : CamelStage N},
      ValidExec (initStage N) as s → s.camelPos ≤ uwcDist N) :=
  ⟨uwcStrategy_achievable hN, uwcStrategy_optimal hN⟩

/-- For every `N ≥ 1`, `uwcDist N` is achievable by a strict valid execution and no strict valid
execution reaches farther. -/
theorem uwcStrategy_max_dist_strict {N : ℕ} (hN : 1 ≤ N) :
    (∃ (as : List (Action N)) (s : CamelStage N),
      StrictValidExec (initStage N) as s ∧ s.camelPos = uwcDist N) ∧
    (∀ {as : List (Action N)} {s : CamelStage N},
      StrictValidExec (initStage N) as s → s.camelPos ≤ uwcDist N) :=
  ⟨uwcStrategy_achievable_strict hN, uwcStrategy_optimal_strict hN⟩

/-- Exact maximum penetration distance for `N = 73083734`: strictly achievable and optimal at
`14 + 1003590240076691 / 1125899906842624`. -/
theorem uwcStrategy_max_dist_73083734 :
    (∃ (as : List (Action 73083734)) (s : CamelStage 73083734),
      StrictValidExec (initStage 73083734) as s ∧
        s.camelPos = 14 + 1003590240076691 / 1125899906842624) ∧
    (∀ {as : List (Action 73083734)} {s : CamelStage 73083734},
      ValidExec (initStage 73083734) as s →
        s.camelPos ≤ 14 + 1003590240076691 / 1125899906842624) := by
  have hmax := uwcStrategy_max_dist_strict (by omega : 1 ≤ 73083734)
  rw [uwcDist_73083734] at hmax
  refine ⟨hmax.1, fun hex ↦ ?_⟩
  have hopt := uwcStrategy_optimal (by omega : 1 ≤ 73083734) hex
  rwa [uwcDist_73083734] at hopt

end

end Papers.arxiv_2403_19667
