module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "The Camel-Banana
   Problem", arXiv:2403.19667 (v2), https://arxiv.org/abs/2403.19667v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19667.UWCProperties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constructive Strict Execution of the UWC-Strategy

Formalizes the concrete physical executions (`StrictValidExec` and `ValidExec`) implementing the
Ultra Wise Camel (UWC) strategy and the `N = 7` first-two-steps interchange from Michiel de
Bondt's *The Camel-Banana Problem* (`arXiv:2403.19667v2`, compiled source `cbt.tex` lines 45–110
and 690–692).

## Main declarations

- `Papers.arxiv_2403_19667.uwcStrategy_achievable_strict`: for every `N ≥ 1`, there exists a
  strict valid execution starting from `initStage N` that reaches `uwcDist N`.
- `Papers.arxiv_2403_19667.uwcStrategy_achievable`: permissive `ValidExec` version of
  achievability.
- `Papers.arxiv_2403_19667.uwcStrategy_seven_interchange`: explicit `N = 7` strict execution
  interchanging the first two steps and reaching `25 / 8`.

## Source correspondence

- `cbt.tex` lines 45–110 and Figures 1–3 (UWC-strategy execution and pair invariants `(a)`–`(c)`)
- `cbt.tex` lines 690–692 (`N = 7` step interchange remark)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_19667

public section

private lemma fin_val_ne {K : ℕ} {a b : Fin K} (h : a.val ≠ b.val) : a ≠ b :=
  fun h' ↦ h (congrArg Fin.val h')

private lemma fin_ext_val {K : ℕ} {a b : Fin K} (h : a.val = b.val) : a = b := Fin.ext h

private structure UwcPairing (N m : ℕ) (s : CamelStage N) where
  inv : StageInv s
  fuel_zero : s.fuel = 0
  carrying_none : s.carrying = none
  camel_at : s.camelPos = uwcEatPos N (2 * m)
  pairA : Fin m → Fin N
  pairB : Fin m → Fin N
  injA : Function.Injective pairA
  injB : Function.Injective pairB
  disj : ∀ i j, pairA i ≠ pairB j
  uneatenA : ∀ i, s.eaten (pairA i) = false
  uneatenB : ∀ i, s.eaten (pairB i) = false
  posA : ∀ i, s.bananaPos (pairA i) = uwcEatPos N (2 * m - i.val)
  posB : ∀ i, s.bananaPos (pairB i) = uwcEatPos N (2 * m - i.val)

private theorem strictValidExec_eat_pickUp_walk_putDown_walk {N : ℕ} {s : CamelStage N}
    {a b : Fin N} {q dest : ℝ}
    (hab : a ≠ b) (hfuel0 : s.fuel = 0) (hcar : s.carrying = none)
    (hea : s.eaten a = false) (heb : s.eaten b = false)
    (hpa : s.bananaPos a = s.camelPos) (hpb : s.bananaPos b = s.camelPos)
    (hq : 0 ≤ q) (hdest : 0 ≤ dest) (hfuel : |q - s.camelPos| + |dest - q| ≤ 1) :
    let acts : List (Action N) := [.eat a, .pickUp b, .walk q, .putDown, .walk dest]
    let s' := applyAction (applyAction (applyAction (applyAction
      (applyAction s (.eat a)) (.pickUp b)) (.walk q)) .putDown) (.walk dest)
    StrictValidExec s acts s' ∧ s'.camelPos = dest ∧
    s'.fuel = 1 - |q - s.camelPos| - |dest - q| ∧ s'.carrying = none ∧
    (∀ c, s'.eaten c = (if c = a then true else s.eaten c)) ∧
    (∀ c, s'.bananaPos c = (if c = b then q else s.bananaPos c)) := by
  have hv1 : strictValidStep s (.eat a) := by
    rw [strictValidStep_eat_iff, hfuel0, hcar, hpa]
    exact ⟨rfl, rfl, hea, rfl⟩
  let s1 := applyAction s (.eat a)
  have hv2 : strictValidStep s1 (.pickUp b) := by
    rw [strictValidStep_pickUp_iff]; simp [s1, applyAction_eat, hcar, hab.symm, heb, hpb]
  let s2 := applyAction s1 (.pickUp b)
  have hv3 : strictValidStep s2 (.walk q) := by
    rw [strictValidStep_walk_iff]; simp only [s2, s1, applyAction_pickUp, applyAction_eat]
    have := abs_nonneg (dest - q); exact ⟨hq, by linarith⟩
  let s3 := applyAction s2 (.walk q)
  have hv4 : strictValidStep s3 .putDown := by
    rw [strictValidStep_putDown_iff]; simp [s3, s2, applyAction_walk, applyAction_pickUp]
  let s4 := applyAction s3 .putDown
  have hv5 : strictValidStep s4 (.walk dest) := by
    rw [strictValidStep_walk_iff]; simp only [s4, s3, s2, s1, applyAction_putDown, applyAction_walk,
      applyAction_pickUp, applyAction_eat]; exact ⟨hdest, by linarith⟩
  refine ⟨.cons hv1 rfl (.cons hv2 rfl (.cons hv3 rfl (.cons hv4 rfl (.cons hv5 rfl (.nil _))))),
    by simp [applyAction_walk],
    by simp [applyAction_walk, applyAction_putDown, applyAction_pickUp, applyAction_eat],
    by simp [applyAction_walk, applyAction_putDown],
    fun c ↦ by
      simp only [applyAction_walk, applyAction_putDown, applyAction_pickUp, applyAction_eat]
      by_cases hca : c = a <;> simp [hca],
    fun c ↦ by
      simp only [applyAction_walk, applyAction_putDown, applyAction_pickUp, applyAction_eat]
      by_cases hcb : c = b <;> simp [hcb]⟩

private theorem strictValidExec_pickUp_walk_putDown_walk {N : ℕ} {s : CamelStage N}
    {b : Fin N} {q dest : ℝ}
    (hcar : s.carrying = none) (heb : s.eaten b = false) (hpb : s.bananaPos b = s.camelPos)
    (hq : 0 ≤ q) (hdest : 0 ≤ dest) (hfuel : |q - s.camelPos| + |dest - q| ≤ s.fuel) :
    let acts : List (Action N) := [.pickUp b, .walk q, .putDown, .walk dest]
    let s' := applyAction (applyAction (applyAction
      (applyAction s (.pickUp b)) (.walk q)) .putDown) (.walk dest)
    StrictValidExec s acts s' ∧ s'.camelPos = dest ∧
    s'.fuel = s.fuel - |q - s.camelPos| - |dest - q| ∧ s'.carrying = none ∧
    s'.eaten = s.eaten ∧
    (∀ c, s'.bananaPos c = (if c = b then q else s.bananaPos c)) := by
  have hv1 : strictValidStep s (.pickUp b) := by
    rw [strictValidStep_pickUp_iff]; exact ⟨hcar, heb, hpb⟩
  let s1 := applyAction s (.pickUp b)
  have hv2 : strictValidStep s1 (.walk q) := by
    rw [strictValidStep_walk_iff]; simp only [s1, applyAction_pickUp]
    have := abs_nonneg (dest - q); exact ⟨hq, by linarith⟩
  let s2 := applyAction s1 (.walk q)
  have hv3 : strictValidStep s2 .putDown := by
    rw [strictValidStep_putDown_iff]; simp [s2, s1, applyAction_walk, applyAction_pickUp]
  let s3 := applyAction s2 .putDown
  have hv4 : strictValidStep s3 (.walk dest) := by
    rw [strictValidStep_walk_iff]
    simp only [s3, s2, s1, applyAction_putDown, applyAction_walk, applyAction_pickUp]
    exact ⟨hdest, by linarith⟩
  refine ⟨.cons hv1 rfl (.cons hv2 rfl (.cons hv3 rfl (.cons hv4 rfl (.nil _)))),
    by simp [applyAction_walk],
    by simp [applyAction_walk, applyAction_putDown, applyAction_pickUp],
    by simp [applyAction_walk, applyAction_putDown],
    by simp [applyAction_walk, applyAction_putDown, applyAction_pickUp],
    fun c ↦ by simp only [applyAction_walk, applyAction_putDown, applyAction_pickUp]
               by_cases hcb : c = b <;> simp [hcb]⟩

private theorem uwcExecFromPairs {N : ℕ} :
    ∀ (m : ℕ), 1 ≤ m → 2 * m ≤ N → ∀ (s : CamelStage N), UwcPairing N m s →
      ∃ (as : List (Action N)) (s' : CamelStage N),
        StrictValidExec s as s' ∧ s'.camelPos = uwcDist N := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm1 h2m s cfg
      by_cases hm_eq : m = 1
      · subst hm_eq
        let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
        let a0 := cfg.pairA idx0; let b0 := cfg.pairB idx0; let p2 := uwcEatPos N 2
        have hp2_nn : 0 ≤ p2 := uwcEatPos_nonneg N 2
        rcases strictValidExec_eat_pickUp_walk_putDown_walk (q := p2 + 1) (dest := p2 + 1)
          (cfg.disj idx0 idx0) cfg.fuel_zero cfg.carrying_none (cfg.uneatenA idx0)
          (cfg.uneatenB idx0)
          (by rw [cfg.posA idx0, cfg.camel_at]; simp [idx0])
          (by rw [cfg.posB idx0, cfg.camel_at]; simp [idx0]) (by linarith) (by linarith)
          (by rw [cfg.camel_at]; simp only [p2]
              rw [show p2 + 1 - p2 = 1 by ring, sub_self, abs_one, abs_zero]; norm_num) with
          ⟨hex1, hc1, hf1, hcar1, he1, hp1⟩
        set s1 := applyAction (applyAction (applyAction (applyAction
          (applyAction s (.eat a0)) (.pickUp b0)) (.walk (p2 + 1))) .putDown) (.walk (p2 + 1))
        have hf1_zero : s1.fuel = 0 := by
          rw [hf1, cfg.camel_at]
          simp only [p2]
          rw [show p2 + 1 - p2 = 1 by ring, sub_self, abs_one, abs_zero]
          norm_num
        have hv_eat : strictValidStep s1 (.eat b0) := by
          rw [strictValidStep_eat_iff, hf1_zero, hcar1, hp1 b0, he1 b0, hc1]
          simp [b0, (cfg.disj idx0 idx0).symm, cfg.uneatenB idx0]
        let s2 := applyAction s1 (.eat b0)
        have hv_walk : strictValidStep s2 (.walk (p2 + 2)) := by
          rw [strictValidStep_walk_iff]; simp only [s2, applyAction_eat]
          rw [hc1, show p2 + 2 - (p2 + 1) = 1 by ring, abs_one]; exact ⟨by linarith, le_rfl⟩
        refine ⟨_, applyAction s2 (.walk (p2 + 2)),
          hex1.append (.cons hv_eat rfl (.cons hv_walk rfl (.nil _))), ?_⟩
        simp only [applyAction_walk]
        rw [uwcDist_of_pos (by omega), uwcEatPos_one (by omega)]; dsimp only [p2]; ring
      · have hm2 : 2 ≤ m := by omega
        let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
        let a0 := cfg.pairA i0; let b0 := cfg.pairB i0
        let a1 := cfg.pairA i1; let b1 := cfg.pairB i1
        let p2m := uwcEatPos N (2 * m); let p2m1 := uwcEatPos N (2 * m - 1)
        let q := (p2m + p2m1 + 1) / 2
        have hp2m_nn : 0 ≤ p2m := uwcEatPos_nonneg N (2 * m)
        have hp2m_le : p2m ≤ p2m1 := uwcEatPos_antitone (by omega) (by omega) (by omega)
        have hspan : p2m1 - p2m ≤ 1 / 2 := by
          have hs := uwcEatPos_pair_span (N := N) (m := m) hm2 h2m
          have hle1 : p2m1 ≤ uwcEatPos N (m + 1) :=
            uwcEatPos_antitone (by omega) (by omega) (by omega)
          dsimp only [p2m, p2m1]; linarith
        have hp2m1_le_q : p2m1 ≤ q := by dsimp only [q]; linarith
        have hq_nn : 0 ≤ q := by linarith
        have hdist1 : |q - p2m| + |p2m1 - q| = 1 := by
          rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; dsimp only [q]; ring
        have ha0b0 : a0 ≠ b0 := cfg.disj i0 i0
        have ha0a1 : a0 ≠ a1 := fun h ↦ by
          have := Fin.ext_iff.mp (cfg.injA h); simp [i0, i1] at this
        have ha0b1 : a0 ≠ b1 := cfg.disj i0 i1
        have hb0a1 : b0 ≠ a1 := fun h ↦ (cfg.disj i1 i0) h.symm
        have hb0b1 : b0 ≠ b1 := fun h ↦ by
          have := Fin.ext_iff.mp (cfg.injB h); simp [i0, i1] at this
        have ha1b1 : a1 ≠ b1 := cfg.disj i1 i1
        rcases strictValidExec_eat_pickUp_walk_putDown_walk (q := q) (dest := p2m1) ha0b0
          cfg.fuel_zero cfg.carrying_none (cfg.uneatenA i0) (cfg.uneatenB i0)
          (by rw [cfg.posA i0, cfg.camel_at]; simp [i0])
          (by rw [cfg.posB i0, cfg.camel_at]; simp [i0]) hq_nn (by linarith)
          (by rw [cfg.camel_at]; exact le_of_eq hdist1) with
          ⟨hex_e, hc_e, hf_e, hcar_e, he_e, hp_e⟩
        set s5 := applyAction (applyAction (applyAction (applyAction
          (applyAction s (.eat a0)) (.pickUp b0)) (.walk q)) .putDown) (.walk p2m1)
        have hf5_zero : s5.fuel = 0 := by rw [hf_e, cfg.camel_at]; linarith
        let destNext := if m = 2 then uwcEatPos N 2 else uwcEatPos N (2 * (m - 1))
        let q' := if m = 2 then uwcEatPos N 2 else uwcEatPos N m
        have hq'_eq : q' = if m = 2 then (2 * q + p2m1 + 1) / 3
            else (1 / 4) * p2m1 + (1 / 4) * uwcEatPos N (2 * m - 2) + (1 / 2) * q + 1 / 4 := by
          by_cases hm2_eq : m = 2
          · subst hm2_eq; dsimp only [q', q, p2m, p2m1]; simp only [↓reduceIte]
            rw [uwcEatPos_two (by omega)]; ring
          · dsimp only [q', q, p2m, p2m1]; simp only [hm2_eq, ↓reduceIte]
            rw [uwcEatPos_rec (by omega) h2m]; ring
        have hq_le_q' : q ≤ q' := by
          rw [hq'_eq]; by_cases hm2_eq : m = 2
          · simp only [hm2_eq, ↓reduceIte]; dsimp only [q] at *; linarith
          · simp only [hm2_eq, ↓reduceIte]; dsimp only [q] at *
            have := uwcEatPos_antitone (N := N) (j := 2 * m - 2) (k := 2 * m - 1)
              (by omega) (by omega) (by omega); linarith
        have hdest_le_q' : destNext ≤ q' := by
          dsimp only [destNext, q']; by_cases hm2_eq : m = 2
          · simp [hm2_eq]
          · simp only [hm2_eq, ↓reduceIte]
            exact uwcEatPos_antitone (by omega) (by omega) (by omega)
        have hq'_nn : 0 ≤ q' := le_trans hq_nn hq_le_q'
        have hdest_nn : 0 ≤ destNext := by
          dsimp only [destNext]; split_ifs <;> exact uwcEatPos_nonneg _ _
        have hdist2 : |q - p2m1| + |q' - q| + |q' - q| + |q' - q| + |destNext - q'| = 1 := by
          rw [abs_of_nonneg (by linarith : 0 ≤ q - p2m1), abs_of_nonneg (by linarith : 0 ≤ q' - q),
            abs_of_nonpos (by linarith : destNext - q' ≤ 0)]
          by_cases hm2_eq : m = 2
          · have hdeq : destNext = q' := by dsimp only [destNext, q']; simp [hm2_eq]
            rw [hdeq, sub_self, hq'_eq]; simp only [hm2_eq, ↓reduceIte]; ring
          · have hdeq : destNext = uwcEatPos N (2 * m - 2) := by
              dsimp only [destNext]; simp only [hm2_eq, ↓reduceIte]; congr 1; omega
            rw [hdeq, hq'_eq]; simp only [hm2_eq, ↓reduceIte]; ring
        rcases strictValidExec_eat_pickUp_walk_putDown_walk (q := q) (dest := q) ha1b1
          hf5_zero hcar_e
          (by rw [he_e a1]; simp only [ha0a1.symm, ↓reduceIte]; exact cfg.uneatenA i1)
          (by rw [he_e b1]; simp only [ha0b1.symm, ↓reduceIte]; exact cfg.uneatenB i1)
          (by rw [hp_e a1, hc_e]; simp only [hb0a1.symm, ↓reduceIte]; exact cfg.posA i1)
          (by rw [hp_e b1, hc_e]; simp only [hb0b1.symm, ↓reduceIte]; exact cfg.posB i1)
          hq_nn hq_nn
          (by rw [hc_e, sub_self, abs_zero]
              have := abs_nonneg (q' - q); have := abs_nonneg (destNext - q'); linarith) with
          ⟨hex_o1, hc_o1, hf_o1, hcar_o1, he_o1, hp_o1⟩
        set s10 := applyAction (applyAction (applyAction (applyAction
          (applyAction s5 (.eat a1)) (.pickUp b1)) (.walk q)) .putDown) (.walk q)
        rcases strictValidExec_pickUp_walk_putDown_walk (q := q') (dest := q) hcar_o1
          (by rw [he_o1 b1, he_e b1]; simp only [ha1b1.symm, ha0b1.symm, ↓reduceIte]
              exact cfg.uneatenB i1)
          (by rw [hp_o1 b1, hc_o1]; simp) hq'_nn hq_nn
          (by rw [hc_o1, hf_o1, hc_e, sub_self, abs_zero]
              have := abs_sub_comm q q'; have := abs_nonneg (q' - q)
              have := abs_nonneg (destNext - q'); linarith) with
          ⟨hex_o2, hc_o2, hf_o2, hcar_o2, he_o2, hp_o2⟩
        set s14 := applyAction (applyAction (applyAction
          (applyAction s10 (.pickUp b1)) (.walk q')) .putDown) (.walk q)
        rcases strictValidExec_pickUp_walk_putDown_walk (q := q') (dest := destNext) hcar_o2
          (by rw [he_o2, he_o1 b0, he_e b0]; simp only [hb0a1, ha0b0.symm, ↓reduceIte]
              exact cfg.uneatenB i0)
          (by rw [hp_o2 b0, hp_o1 b0, hp_e b0, hc_o2]; simp [hb0b1]) hq'_nn hdest_nn
          (by rw [hc_o2, hf_o2, hc_o1, hf_o1, hc_e, sub_self, abs_zero]
              have := abs_sub_comm q q'; have := abs_nonneg (q' - q); linarith) with
          ⟨hex_o3, hc_o3, hf_o3, hcar_o3, he_o3, hp_o3⟩
        set s17 := applyAction (applyAction (applyAction
          (applyAction s14 (.pickUp b0)) (.walk q')) .putDown) (.walk destNext)
        have hex_all := hex_e.append (hex_o1.append (hex_o2.append hex_o3))
        let m' := m - 1
        let cfg' : UwcPairing N m' s17 :=
          { inv := validExec_stageInv_from cfg.inv hex_all.toValidExec
            fuel_zero := by
              rw [hf_o3, hf_o2, hf_o1, hc_o2, hc_o1, hc_e, sub_self, abs_zero, abs_sub_comm q q']
              linarith
            carrying_none := hcar_o3
            camel_at := by
              rw [hc_o3]; dsimp only [destNext, m']; by_cases hm2_eq : m = 2
              · subst hm2_eq; simp
              · simp only [hm2_eq, ↓reduceIte]
            pairA := fun i ↦ if hi : i.val + 1 < m' then
              cfg.pairA ⟨i.val + 2, by dsimp only [m'] at *; omega⟩ else b1
            pairB := fun i ↦ if hi : i.val + 1 < m' then
              cfg.pairB ⟨i.val + 2, by dsimp only [m'] at *; omega⟩ else b0
            injA := by
              intro i₁ i₂ h; dsimp only at h; split_ifs at h with h1 h2 h2
              · exact fin_ext_val (by have := Fin.ext_iff.mp (cfg.injA h); simp at this; omega)
              · exact False.elim (cfg.disj _ _ h)
              · exact False.elim (cfg.disj _ _ h.symm)
              · exact fin_ext_val (by omega)
            injB := by
              intro i₁ i₂ h; dsimp only at h; split_ifs at h with h1 h2 h2
              · exact fin_ext_val (by have := Fin.ext_iff.mp (cfg.injB h); simp at this; omega)
              · exfalso; have := Fin.ext_iff.mp (cfg.injB h); simp at this
              · exfalso; have := Fin.ext_iff.mp (cfg.injB h); simp at this
              · exact fin_ext_val (by omega)
            disj := by
              intro i j h; split_ifs at h with h1 h2 h2
              · exact cfg.disj _ _ h
              · exact False.elim (cfg.disj _ _ h)
              · exfalso; have := Fin.ext_iff.mp (cfg.injB h); dsimp only [i1] at this; simp at this
              · exact hb0b1 h.symm
            uneatenA := by
              intro i; split_ifs with h1
              · let idx : Fin m := ⟨i.val + 2, by dsimp only [m'] at *; omega⟩
                have h1' : cfg.pairA idx ≠ a0 := fun h ↦ by
                  have := Fin.ext_iff.mp (cfg.injA h); dsimp only [idx, i0] at this; simp at this
                have h2' : cfg.pairA idx ≠ a1 := fun h ↦ by
                  have := Fin.ext_iff.mp (cfg.injA h); dsimp only [idx, i1] at this; simp at this
                rw [he_o3, he_o2, he_o1, he_e]; simp [idx, h1', h2', cfg.uneatenA _]
              · rw [he_o3, he_o2, he_o1, he_e]
                simp only [ha1b1.symm, ha0b1.symm, ↓reduceIte]; exact cfg.uneatenB i1
            uneatenB := by
              intro i; split_ifs with h1
              · let idx : Fin m := ⟨i.val + 2, by dsimp only [m'] at *; omega⟩
                have h1' : cfg.pairB idx ≠ a0 := (cfg.disj i0 idx).symm
                have h2' : cfg.pairB idx ≠ a1 := (cfg.disj i1 idx).symm
                rw [he_o3, he_o2, he_o1, he_e]; simp [idx, h1', h2', cfg.uneatenB _]
              · rw [he_o3, he_o2, he_o1, he_e]
                simp only [hb0a1, ha0b0.symm, ↓reduceIte]; exact cfg.uneatenB i0
            posA := by
              intro i; split_ifs with h1
              · let idx : Fin m := ⟨i.val + 2, by dsimp only [m'] at *; omega⟩
                have h1' : cfg.pairA idx ≠ b0 := cfg.disj idx i0
                have h2' : cfg.pairA idx ≠ b1 := cfg.disj idx i1
                rw [hp_o3, hp_o2, hp_o1, hp_e]; simp [idx, h1', h2', cfg.posA _]
                congr 1; dsimp only [m'] at h1 ⊢; omega
              · rw [hp_o3, hp_o2]; simp [hb0b1.symm]; dsimp only [q', m']; by_cases hm2_eq : m = 2
                · subst hm2_eq; simp
                · simp only [hm2_eq, ↓reduceIte]; congr 1; omega
            posB := by
              intro i; split_ifs with h1
              · let idx : Fin m := ⟨i.val + 2, by dsimp only [m'] at *; omega⟩
                have h1' : cfg.pairB idx ≠ b0 := fun h ↦ by
                  have := Fin.ext_iff.mp (cfg.injB h); dsimp only [idx, i0] at this; simp at this
                have h2' : cfg.pairB idx ≠ b1 := fun h ↦ by
                  have := Fin.ext_iff.mp (cfg.injB h); dsimp only [idx, i1] at this; simp at this
                rw [hp_o3, hp_o2, hp_o1, hp_e]; simp [idx, h1', h2', cfg.posB _]
                congr 1; dsimp only [m'] at h1 ⊢; omega
              · rw [hp_o3]; simp; dsimp only [q', m']; by_cases hm2_eq : m = 2
                · subst hm2_eq; simp
                · simp only [hm2_eq, ↓reduceIte]; congr 1; omega }
        rcases ih m' (by omega) (by omega) (by omega) s17 cfg' with ⟨as_rem, s_fin, hex_rem, hfin⟩
        exact ⟨_, s_fin, hex_all.append hex_rem, hfin⟩

/-- For every `N ≥ 1`, there exists a strict valid execution (with empty stomach and empty back at
every meal) from `initStage N` ending at `uwcDist N`. -/
theorem uwcStrategy_achievable_strict {N : ℕ} (hN : 1 ≤ N) :
    ∃ (as : List (Action N)) (s : CamelStage N),
      StrictValidExec (initStage N) as s ∧ s.camelPos = uwcDist N := by
  by_cases hN1 : N = 1
  · subst hN1
    have hv1 : strictValidStep (initStage 1) (.eat 0) := by simp
    have hv2 : strictValidStep (applyAction (initStage 1) (.eat 0)) (.walk 1) := by
      simp [applyAction_eat]
    refine ⟨[.eat 0, .walk 1], applyAction (applyAction (initStage 1) (.eat 0)) (.walk 1),
      .cons hv1 rfl (.cons hv2 rfl (.nil _)), by simp [applyAction_walk]⟩
  by_cases hN3 : N = 3
  · subst hN3
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rcases strictValidExec_eat_pickUp_walk_putDown_walk (N := 3) (s := initStage 3)
      (q := 1 / 3) (dest := 0) h01 (initStage_fuel 3) (initStage_carrying 3)
      (initStage_eaten 3 0) (initStage_eaten 3 1) (by simp) (by simp)
      (by norm_num) le_rfl (by norm_num) with
      ⟨hex1, hc1, hf1, hcar1, he1, hp1⟩
    set s1 := applyAction (applyAction (applyAction (applyAction
      (applyAction (initStage 3) (.eat 0)) (.pickUp 1)) (.walk (1 / 3))) .putDown) (.walk 0)
    rcases strictValidExec_pickUp_walk_putDown_walk (q := 1 / 3) (dest := 1 / 3) hcar1
      (by rw [he1 2]; simp [h02.symm, initStage_eaten]) (by rw [hp1 2, hc1]; simp [h12.symm])
      (by norm_num) (by norm_num) (by rw [hc1, hf1, initStage_camelPos]; norm_num) with
      ⟨hex2, hc2, hf2, hcar2, he2, hp2⟩
    set s2 := applyAction (applyAction (applyAction
      (applyAction s1 (.pickUp 2)) (.walk (1 / 3))) .putDown) (.walk (1 / 3))
    have hf2_zero : s2.fuel = 0 := by rw [hf2, hc1, hf1, initStage_camelPos]; norm_num
    rcases strictValidExec_eat_pickUp_walk_putDown_walk (q := 4 / 3) (dest := 4 / 3) h12
      hf2_zero hcar2
      (by rw [he2, he1 1]; simp [h01.symm, initStage_eaten])
      (by rw [he2, he1 2]; simp [h02.symm, initStage_eaten])
      (by rw [hp2 1, hp1 1, hc2]; simp [h12]) (by rw [hp2 2, hc2]; simp)
      (by norm_num) (by norm_num) (by rw [hc2]; norm_num) with ⟨hex3, hc3, hf3, hcar3, he3, hp3⟩
    set s3 := applyAction (applyAction (applyAction (applyAction
      (applyAction s2 (.eat 1)) (.pickUp 2)) (.walk (4 / 3))) .putDown) (.walk (4 / 3))
    have hf3_zero : s3.fuel = 0 := by rw [hf3, hc2]; norm_num
    have hve2 : strictValidStep s3 (.eat 2) := by
      rw [strictValidStep_eat_iff, hf3_zero, hcar3, hp3 2, he3 2, he2, he1 2, hc3]
      simp [h12.symm, h02.symm, initStage_eaten]
    let s4 := applyAction s3 (.eat 2)
    have hvw : strictValidStep s4 (.walk (7 / 3)) := by
      rw [strictValidStep_walk_iff]; simp only [s4, applyAction_eat, hc3]; norm_num
    refine ⟨_, applyAction s4 (.walk (7 / 3)),
      hex1.append (hex2.append (hex3.append (.cons hve2 rfl (.cons hvw rfl (.nil _))))),
      by simp [applyAction_walk]⟩
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    exact uwcExecFromPairs m hm le_rfl (initStage (2 * m))
      { inv := stageInv_initStage _, fuel_zero := initStage_fuel _
        carrying_none := initStage_carrying _
        camel_at := by
          simp only [initStage_camelPos]; symm; by_cases hm1 : m = 1
          · subst hm1; simp
          · exact uwcEatPos_even_init (by omega) (by omega) le_rfl
        pairA := fun i ↦ ⟨2 * i.val, by omega⟩, pairB := fun i ↦ ⟨2 * i.val + 1, by omega⟩
        injA := fun i₁ i₂ h ↦ fin_ext_val (by have := Fin.ext_iff.mp h; dsimp at this; omega)
        injB := fun i₁ i₂ h ↦ fin_ext_val (by have := Fin.ext_iff.mp h; dsimp at this; omega)
        disj := fun i j h ↦ by have := Fin.ext_iff.mp h; dsimp at this; omega
        uneatenA := fun _ ↦ initStage_eaten _ _, uneatenB := fun _ ↦ initStage_eaten _ _
        posA := fun i ↦ by
          simp only [initStage_bananaPos]; symm; by_cases hm1 : m = 1
          · subst hm1; simp
          · exact uwcEatPos_even_init (by omega) (by omega) (by omega)
        posB := fun i ↦ by
          simp only [initStage_bananaPos]; symm; by_cases hm1 : m = 1
          · subst hm1; simp
          · exact uwcEatPos_even_init (by omega) (by omega) (by omega) }
  · have hm2 : 2 ≤ m := by omega
    let a0 : Fin (2 * m + 1) := ⟨0, by omega⟩
    let b0 : Fin (2 * m + 1) := ⟨1, by omega⟩
    let c0 : Fin (2 * m + 1) := ⟨2, by omega⟩
    have hab0 : a0 ≠ b0 := fin_val_ne (by dsimp [a0, b0]; omega)
    have hac0 : a0 ≠ c0 := fin_val_ne (by dsimp [a0, c0]; omega)
    have hbc0 : b0 ≠ c0 := fin_val_ne (by dsimp [b0, c0]; omega)
    rcases strictValidExec_eat_pickUp_walk_putDown_walk (q := 1 / 4) (dest := 0) hab0
      (initStage_fuel _) (initStage_carrying _) (initStage_eaten _ a0) (initStage_eaten _ b0)
      (by simp) (by simp) (by norm_num) le_rfl (by norm_num) with
      ⟨hex1, hc1, hf1, hcar1, he1, hp1⟩
    set s1 := applyAction (applyAction (applyAction (applyAction
      (applyAction (initStage (2 * m + 1)) (.eat a0)) (.pickUp b0)) (.walk (1 / 4)))
      .putDown) (.walk 0)
    rcases strictValidExec_pickUp_walk_putDown_walk (q := 1 / 4) (dest := 0) hcar1
      (by rw [he1 c0]; simp [hac0.symm, initStage_eaten]) (by rw [hp1 c0, hc1]; simp [hbc0.symm])
      (by norm_num) le_rfl (by rw [hc1, hf1, initStage_camelPos]; norm_num) with
      ⟨hex2, hc2, hf2, hcar2, he2, hp2⟩
    set s9 := applyAction (applyAction (applyAction
      (applyAction s1 (.pickUp c0)) (.walk (1 / 4))) .putDown) (.walk 0)
    have hex_init := hex1.append hex2
    let cfg : UwcPairing (2 * m + 1) m s9 :=
      { inv := validExec_stageInv hex_init.toValidExec
        fuel_zero := by rw [hf2, hc1, hf1, initStage_camelPos]; norm_num
        carrying_none := hcar2
        camel_at := by rw [hc2]; symm; exact uwcEatPos_odd_mid hm2 (by omega) le_rfl
        pairA := fun i ↦ if hi : i.val + 1 < m then ⟨2 * i.val + 3, by omega⟩ else b0
        pairB := fun i ↦ if hi : i.val + 1 < m then ⟨2 * i.val + 4, by omega⟩ else c0
        injA := by
          intro i₁ i₂ h; dsimp only at h; split_ifs at h with h1 h2 h2
          · exact fin_ext_val (by have := Fin.ext_iff.mp h; dsimp at this; omega)
          · exfalso; have := Fin.ext_iff.mp h; simp [b0] at this
          · exfalso; have := Fin.ext_iff.mp h; simp [b0] at this
          · exact fin_ext_val (by omega)
        injB := by
          intro i₁ i₂ h; dsimp only at h; split_ifs at h with h1 h2 h2
          · exact fin_ext_val (by have := Fin.ext_iff.mp h; dsimp at this; omega)
          · exfalso; have := Fin.ext_iff.mp h; simp [c0] at this
          · exfalso; have := Fin.ext_iff.mp h; simp [c0] at this
          · exact fin_ext_val (by omega)
        disj := by
          intro i j h; split_ifs at h with h1 h2 h2
          · have := Fin.ext_iff.mp h; dsimp at this; omega
          · have := Fin.ext_iff.mp h; simp [c0] at this
          · have := Fin.ext_iff.mp h; simp [b0] at this
          · exact hbc0 h
        uneatenA := by
          intro i; split_ifs with h1
          · have ha : (⟨2 * i.val + 3, by omega⟩ : Fin (2 * m + 1)) ≠ a0 :=
              fin_val_ne (by dsimp [a0]; omega)
            rw [he2, he1]; simp [ha, initStage_eaten]
          · rw [he2, he1]; simp [hab0.symm, initStage_eaten]
        uneatenB := by
          intro i; split_ifs with h1
          · have ha : (⟨2 * i.val + 4, by omega⟩ : Fin (2 * m + 1)) ≠ a0 :=
              fin_val_ne (by dsimp [a0]; omega)
            rw [he2, he1]; simp [ha, initStage_eaten]
          · rw [he2, he1]; simp [hac0.symm, initStage_eaten]
        posA := by
          intro i; split_ifs with h1
          · have hc : (⟨2 * i.val + 3, by omega⟩ : Fin (2 * m + 1)) ≠ c0 :=
              fin_val_ne (by dsimp [c0]; omega)
            have hb : (⟨2 * i.val + 3, by omega⟩ : Fin (2 * m + 1)) ≠ b0 :=
              fin_val_ne (by dsimp [b0]; omega)
            rw [hp2, hp1]; simp only [hc, hb, ↓reduceIte, initStage_bananaPos]
            symm; exact uwcEatPos_odd_mid hm2 (by omega) (by omega)
          · rw [hp2, hp1]; simp only [↓reduceIte, ite_self]; norm_num
            rw [show 2 * m - i.val = m + 1 by omega, uwcEatPos_odd_pivot hm2]
        posB := by
          intro i; split_ifs with h1
          · have hc : (⟨2 * i.val + 4, by omega⟩ : Fin (2 * m + 1)) ≠ c0 :=
              fin_val_ne (by dsimp [c0]; omega)
            have hb : (⟨2 * i.val + 4, by omega⟩ : Fin (2 * m + 1)) ≠ b0 :=
              fin_val_ne (by dsimp [b0]; omega)
            rw [hp2, hp1]; simp only [hc, hb, ↓reduceIte, initStage_bananaPos]
            symm; exact uwcEatPos_odd_mid hm2 (by omega) (by omega)
          · rw [hp2]; simp only [↓reduceIte]; norm_num
            rw [show 2 * m - i.val = m + 1 by omega, uwcEatPos_odd_pivot hm2] }
    rcases uwcExecFromPairs m (by omega) (by omega) s9 cfg with ⟨as_rem, s_fin, hex_rem, hfin⟩
    exact ⟨_, s_fin, hex_init.append hex_rem, hfin⟩

/-- For every `N ≥ 1`, there exists a valid execution from `initStage N` ending at `uwcDist N`. -/
theorem uwcStrategy_achievable {N : ℕ} (hN : 1 ≤ N) :
    ∃ (as : List (Action N)) (s : CamelStage N),
      ValidExec (initStage N) as s ∧ s.camelPos = uwcDist N := by
  rcases uwcStrategy_achievable_strict hN with ⟨as, s, hex, hpos⟩
  exact ⟨as, s, hex.toValidExec, hpos⟩

/-- For `N = 7`, there exists a strict valid execution reaching `25 / 8` that first consumes one
banana to deposit another banana at `1 / 2` and return to `0`, and then continues strictly from
that intermediate stage to `25 / 8`. -/
theorem uwcStrategy_seven_interchange :
    ∃ (as₁ as₂ : List (Action 7)) (s₁ s : CamelStage 7),
      StrictValidExec (initStage 7) as₁ s₁ ∧
      StrictValidExec s₁ as₂ s ∧
      (Finset.univ.filter (fun b : Fin 7 ↦ s₁.eaten b = true)).card = 1 ∧
      s₁.camelPos = 0 ∧
      (∃ b : Fin 7, s₁.eaten b = false ∧ s₁.bananaPos b = 1 / 2) ∧
      s.camelPos = 25 / 8 := by
  have h01 : (0 : Fin 7) ≠ 1 := by decide
  have h23 : (2 : Fin 7) ≠ 3 := by decide
  have h56 : (5 : Fin 7) ≠ 6 := by decide
  rcases strictValidExec_eat_pickUp_walk_putDown_walk (N := 7) (s := initStage 7)
    (q := 1 / 2) (dest := 0) h01 (initStage_fuel 7) (initStage_carrying 7)
    (initStage_eaten 7 0) (initStage_eaten 7 1) (by simp) (by simp)
    (by norm_num) le_rfl (by norm_num) with ⟨hex1, hc1, hf1, hcar1, he1, hp1⟩
  set s1 := applyAction (applyAction (applyAction (applyAction
    (applyAction (initStage 7) (.eat 0)) (.pickUp 1)) (.walk (1 / 2))) .putDown) (.walk 0)
  have hf1_zero : s1.fuel = 0 := by rw [hf1, initStage_camelPos]; norm_num
  rcases strictValidExec_eat_pickUp_walk_putDown_walk (q := 1 / 4) (dest := 0) h23
    hf1_zero hcar1 (by rw [he1 2]; simp [initStage_eaten])
    (by rw [he1 3]; simp [initStage_eaten]) (by rw [hp1 2, hc1]; simp)
    (by rw [hp1 3, hc1]; simp) (by norm_num) le_rfl (by rw [hc1]; norm_num) with
    ⟨hex2, hc2, hf2, hcar2, he2, hp2⟩
  set s2 := applyAction (applyAction (applyAction (applyAction
    (applyAction s1 (.eat 2)) (.pickUp 3)) (.walk (1 / 4))) .putDown) (.walk 0)
  rcases strictValidExec_pickUp_walk_putDown_walk (q := 1 / 4) (dest := 0) hcar2
    (by rw [he2 4, he1 4]; simp [initStage_eaten])
    (by rw [hp2 4, hp1 4, hc2]; simp) (by norm_num) le_rfl
    (by rw [hc2, hf2, hc1]; norm_num) with ⟨hex3, hc3, hf3, hcar3, he3, hp3⟩
  set s3 := applyAction (applyAction (applyAction
    (applyAction s2 (.pickUp 4)) (.walk (1 / 4))) .putDown) (.walk 0)
  have hf3_zero : s3.fuel = 0 := by rw [hf3, hc2, hf2, hc1]; norm_num
  rcases strictValidExec_eat_pickUp_walk_putDown_walk (q := 9 / 16) (dest := 1 / 2) h56
    hf3_zero hcar3 (by rw [he3, he2 5, he1 5]; simp [initStage_eaten])
    (by rw [he3, he2 6, he1 6]; simp [initStage_eaten])
    (by rw [hp3 5, hp2 5, hp1 5, hc3]; simp) (by rw [hp3 6, hp2 6, hp1 6, hc3]; simp)
    (by norm_num) (by norm_num) (by rw [hc3]; norm_num) with ⟨hex4, hc4, hf4, hcar4, he4, hp4⟩
  set s4 := applyAction (applyAction (applyAction (applyAction
    (applyAction s3 (.eat 5)) (.pickUp 6)) (.walk (9 / 16))) .putDown) (.walk (1 / 2))
  rcases strictValidExec_pickUp_walk_putDown_walk (q := 9 / 16) (dest := 1 / 4) hcar4
    (by rw [he4 1, he3, he2 1, he1 1]; simp [initStage_eaten])
    (by rw [hp4 1, hp3 1, hp2 1, hp1 1, hc4]; simp)
    (by norm_num) (by norm_num) (by rw [hc4, hf4, hc3]; norm_num) with
    ⟨hex5, hc5, hf5, hcar5, he5, hp5⟩
  set s5 := applyAction (applyAction (applyAction
    (applyAction s4 (.pickUp 1)) (.walk (9 / 16))) .putDown) (.walk (1 / 4))
  have hex_pre := hex1.append (hex2.append (hex3.append (hex4.append hex5)))
  have he7_4 : uwcEatPos 7 4 = 1 / 4 := by
    have := uwcEatPos_odd_pivot (m := 3) (by omega); simpa using this
  have he7_3 : uwcEatPos 7 3 = 9 / 16 := by
    have hrec := uwcEatPos_rec (N := 7) (k := 3) (by omega) (by omega)
    have h4 : uwcEatPos 7 4 = 1 / 4 := he7_4
    have h5 : uwcEatPos 7 5 = 0 := uwcEatPos_odd_mid (m := 3) (by omega) (by omega) (by omega)
    have h6 : uwcEatPos 7 6 = 0 := uwcEatPos_odd_mid (m := 3) (by omega) (by omega) (by omega)
    rw [show 2 * 3 - 2 = 4 by rfl, show 2 * 3 - 1 = 5 by rfl, show 2 * 3 = 6 by rfl,
      h4, h5, h6] at hrec
    linarith
  let cfg : UwcPairing 7 2 s5 :=
    { inv := validExec_stageInv hex_pre.toValidExec
      fuel_zero := by rw [hf5, hc4, hf4, hc3]; norm_num
      carrying_none := hcar5
      camel_at := by rw [hc5, show 2 * 2 = 4 by rfl, he7_4]
      pairA := fun i ↦ if i.val = 0 then 3 else 6
      pairB := fun i ↦ if i.val = 0 then 4 else 1
      injA := fun i₁ i₂ h ↦ by
        apply Fin.ext
        rcases i₁ with ⟨_ | k₁, hk₁⟩ <;> rcases i₂ with ⟨_ | k₂, hk₂⟩ <;> simp at h ⊢; omega
      injB := fun i₁ i₂ h ↦ by
        apply Fin.ext
        rcases i₁ with ⟨_ | k₁, hk₁⟩ <;> rcases i₂ with ⟨_ | k₂, hk₂⟩ <;> simp at h ⊢; omega
      disj := fun i j h ↦ by
        rcases i with ⟨_ | k₁, hk₁⟩ <;> rcases j with ⟨_ | k₂, hk₂⟩ <;> simp at h
      uneatenA := fun i ↦ by
        rcases i with ⟨_ | k, hk⟩
        · simp [he5, he4, he3, he2, he1, initStage_eaten]
        · have hk0 : k = 0 := by omega
          subst hk0
          simp [he5, he4, he3, he2, he1, initStage_eaten]
      uneatenB := fun i ↦ by
        rcases i with ⟨_ | k, hk⟩
        · simp [he5, he4, he3, he2, he1, initStage_eaten]
        · have hk0 : k = 0 := by omega
          subst hk0
          simp [he5, he4, he3, he2, he1, initStage_eaten]
      posA := fun i ↦ by
        rcases i with ⟨_ | k, hk⟩
        · simp [hp5, hp4, hp3, hp2, he7_4]
        · have hk0 : k = 0 := by omega
          subst hk0
          simp [hp5, hp4, he7_3]
      posB := fun i ↦ by
        rcases i with ⟨_ | k, hk⟩
        · simp [hp5, hp4, hp3, he7_4]
        · have hk0 : k = 0 := by omega
          subst hk0
          simp [hp5, he7_3] }
  rcases uwcExecFromPairs 2 (by omega) (by omega) s5 cfg with ⟨as_rem, s_fin, hex_rem, hfin⟩
  have hs1_card : (Finset.univ.filter (fun b : Fin 7 ↦ s1.eaten b = true)).card = 1 := by
    have hfilt : Finset.univ.filter (fun b : Fin 7 ↦ s1.eaten b = true) = {0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, he1 c]
      by_cases hc0 : c = 0 <;> simp [hc0, initStage_eaten]
    rw [hfilt, Finset.card_singleton]
  exact ⟨_, _, s1, s_fin, hex1,
    hex2.append (hex3.append (hex4.append (hex5.append hex_rem))),
    hs1_card, hc1, ⟨1, by simp [he1 1, initStage_eaten], by simp [hp1 1]⟩,
    hfin.trans uwcDist_seven⟩

end

end Papers.arxiv_2403_19667
