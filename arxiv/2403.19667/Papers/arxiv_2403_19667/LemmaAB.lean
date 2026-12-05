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

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2403_19667.UWCStrategy
public import Papers.arxiv_2403_19667.WalkBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Partial Sums: Lemma A, Lemma B, and Descending Induction

Formalizes Lemma A, Lemma B (via Michiel de Bondt's February 10, 2024 `[β, ∞)` forward-walk
proof), and the descending induction `s'_n ≤ s_n` from *The Camel-Banana Problem*
(`arXiv:2403.19667v1`, compiled source `cbt.tex` lines 325–411 and 649–688).

## Main declarations

- `Papers.arxiv_2403_19667.uwcS`: weighted partial sum `s_n = e_1 + 2 ∑_{k=2}^n e_k` for the
  UWC-strategy.
- `Papers.arxiv_2403_19667.lemmaA_rec` and `Papers.arxiv_2403_19667.lemmaA_upper`: Lemma A.
- `Papers.arxiv_2403_19667.lemmaB_upper` and `Papers.arxiv_2403_19667.lemmaB_rec`: Lemma B.
- `Papers.arxiv_2403_19667.weightedPartialSum_le_uwcS`: descending induction `s'_n ≤ s_n`.

## Source correspondence

- `cbt.tex` lines 326–364 (partial sums `s_n` and Lemma A)
- `cbt.tex` lines 366–411 (arbitrary strategies, Lemma B statement, and descending induction)
- `cbt.tex` lines 652–687 (February 10, 2024 proof of Lemma B)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_19667

public section

/-- Weighted partial sum `s_n = e_1 + 2 ∑_{k=2}^n e_k` for the UWC eating positions. -/
noncomputable def uwcS (N n : ℕ) : ℝ :=
  uwcEatPos N 1 + 2 * ∑ k ∈ Finset.Icc 2 n, uwcEatPos N k

/-- Definitional equation for `uwcS`. -/
theorem uwcS_def (N n : ℕ) :
    uwcS N n = uwcEatPos N 1 + 2 * ∑ k ∈ Finset.Icc 2 n, uwcEatPos N k := by rfl

@[simp]
theorem uwcS_one (N : ℕ) : uwcS N 1 = uwcEatPos N 1 := by
  have hempty : Finset.Icc 2 1 = ∅ := by ext k; simp
  rw [uwcS_def, hempty, Finset.sum_empty]
  ring

/-- One-step recurrence `uwcS N (n + 1) = uwcS N n + 2 * uwcEatPos N (n + 1)` for `1 ≤ n`. -/
theorem uwcS_succ (N n : ℕ) (hn : 1 ≤ n) :
    uwcS N (n + 1) = uwcS N n + 2 * uwcEatPos N (n + 1) := by
  have hsplit : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [uwcS_def, uwcS_def, hsplit, Finset.sum_insert (by simp)]
  ring

private theorem two_mul_uwcEatPos_rec {N k : ℕ} (hk : 2 ≤ k) (hNk : 2 * k ≤ N) :
    2 * uwcEatPos N k = (1 / 2) * uwcEatPos N (2 * k - 2) + uwcEatPos N (2 * k - 1) +
      (1 / 2) * uwcEatPos N (2 * k) + 1 := by
  by_cases hk2 : k = 2
  · subst hk2; have := uwcEatPos_two (N := N) (by omega); linarith
  · have := uwcEatPos_rec (N := N) (k := k) (by omega) hNk; linarith

/-- Recurrence relation for the UWC weighted partial sums: for `1 ≤ n` and `2 * n ≤ N`,
`s_n = (1 / 4) * s_{2n-1} + (1 / 4) * s_{2n} + (2 * n - 1) / 2`. -/
theorem lemmaA_rec {N n : ℕ} (hn1 : 1 ≤ n) (h2n : 2 * n ≤ N) :
    uwcS N n =
      (1 / 4) * uwcS N (2 * n - 1) + (1 / 4) * uwcS N (2 * n) + ((2 * n - 1 : ℕ) : ℝ) / 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  induction d with
  | zero =>
      rw [uwcS_one, show 2 * (0 + 1) = 2 by omega, uwcS_succ N 1 le_rfl, uwcS_one,
        uwcEatPos_one (by omega)]
      norm_num
      linarith
  | succ d ih =>
      rw [uwcS_succ N (d + 1) (by omega), ih (by omega) (by omega)]
      have hrec := two_mul_uwcEatPos_rec (N := N) (k := d + 2) (by omega) h2n
      rw [show 2 * (d + 2) - 2 = 2 * (d + 1) by omega,
        show 2 * (d + 2) - 1 = 2 * (d + 1) + 1 by omega,
        show 2 * (d + 2) = 2 * (d + 1) + 2 by omega] at hrec
      have hstep1 := uwcS_succ N (2 * (d + 1) - 1) (by omega)
      rw [show 2 * (d + 1) - 1 + 1 = 2 * (d + 1) by omega] at hstep1
      have hs1 : uwcS N (2 * (d + 2) - 1) = uwcS N (2 * (d + 1) - 1) +
          2 * uwcEatPos N (2 * (d + 1)) + 2 * uwcEatPos N (2 * (d + 1) + 1) := by
        rw [show 2 * (d + 2) - 1 = 2 * (d + 1) + 1 by omega,
          uwcS_succ N (2 * (d + 1)) (by omega), hstep1]
      have hs2 : uwcS N (2 * (d + 2)) = uwcS N (2 * (d + 1)) +
          2 * uwcEatPos N (2 * (d + 1) + 1) + 2 * uwcEatPos N (2 * (d + 1) + 2) := by
        rw [show 2 * (d + 2) = 2 * (d + 1) + 1 + 1 by omega,
          uwcS_succ N (2 * (d + 1) + 1) (by omega), uwcS_succ N (2 * (d + 1)) (by omega)]
      have hcast : ((2 * (d + 2) - 1 : ℕ) : ℝ) = ((2 * (d + 1) - 1 : ℕ) : ℝ) + 2 := by
        rw [show 2 * (d + 2) - 1 = 2 * (d + 1) - 1 + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
      rw [hs1, hs2, hrec, hcast]
      linarith

private theorem uwcS_const_of_half_le {N m n : ℕ} (hN4 : 4 ≤ N) (h2m : N ≤ 2 * m) (hmn : m ≤ n) :
    uwcS N n = uwcS N m := by
  induction hmn with
  | refl => rfl
  | @step r hmr ih =>
      have hmle : m ≤ r := hmr
      rw [uwcS_succ N r (by omega), ih]
      have hzero : uwcEatPos N (r + 1) = 0 := by
        by_cases hgt : N < r + 1
        · exact uwcEatPos_of_gt hgt
        · rcases Nat.even_or_odd' N with ⟨p, hNeq | hNeq⟩
          · rw [hNeq] at hN4 h2m hgt ⊢
            exact uwcEatPos_even_init (by omega) (by omega) (by omega)
          · rw [hNeq] at hN4 h2m hgt ⊢
            by_cases htop : r + 1 = 2 * p + 1
            · rw [htop]; exact uwcEatPos_odd_top
            · exact uwcEatPos_odd_mid (by omega) (by omega) (by omega)
      rw [hzero]
      ring

private theorem uwcS_const_of_ge {N m n : ℕ} (hm1 : 1 ≤ m) (hm : N ≤ m) (hmn : m ≤ n) :
    uwcS N n = uwcS N m := by
  induction hmn with
  | refl => rfl
  | @step r hmr ih =>
      have hmle : m ≤ r := hmr
      have hmr1 : 1 ≤ r := by omega
      rw [uwcS_succ N r hmr1, ih, uwcEatPos_of_gt (by omega)]
      ring

/-- Upper plateau value of the UWC weighted partial sums: for `1 ≤ N` and `N ≤ 2 * n`,
`uwcS N n = (N : ℝ) - 1`. -/
theorem lemmaA_upper {N n : ℕ} (hN : 1 ≤ N) (h2n : N ≤ 2 * n) :
    uwcS N n = (N : ℝ) - 1 := by
  have hn1 : 1 ≤ n := by omega
  by_cases hN1 : N = 1
  · subst hN1
    rw [uwcS_const_of_ge le_rfl le_rfl hn1]
    norm_num
  by_cases hN2 : N = 2
  · subst hN2
    have h12 : n = 1 ∨ 2 ≤ n := by omega
    rcases h12 with rfl | hn2
    · simp; norm_num
    · rw [uwcS_const_of_ge (by omega) le_rfl hn2, uwcS_succ 2 1 le_rfl]; simp; norm_num
  by_cases hN3 : N = 3
  · subst hN3
    have h23 : n = 2 ∨ 3 ≤ n := by omega
    rcases h23 with rfl | hn3
    · rw [uwcS_succ 3 1 le_rfl]; simp; norm_num
    · rw [uwcS_const_of_ge (by omega) le_rfl hn3, uwcS_succ 3 2 (by omega), uwcS_succ 3 1 le_rfl]
      simp; norm_num
  have hN4 : 4 ≤ N := by omega
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have hm : 2 ≤ m := by omega
    rw [uwcS_const_of_half_le hN4 (by omega) (show m ≤ n by omega)]
    have hrec := lemmaA_rec (N := 2 * m) (n := m) (by omega) le_rfl
    rw [uwcS_const_of_half_le (N := 2 * m) (m := m) (n := 2 * m - 1) hN4 le_rfl (by omega),
      uwcS_const_of_half_le (N := 2 * m) (m := m) (n := 2 * m) hN4 le_rfl (by omega)] at hrec
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast] at hrec; rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
  · have hm : 2 ≤ m := by omega
    rw [uwcS_const_of_half_le hN4 (by omega) (show m + 1 ≤ n by omega)]
    have hstep := uwcS_succ (2 * m + 1) m (by omega)
    rw [uwcEatPos_odd_pivot hm] at hstep
    have hrec := lemmaA_rec (N := 2 * m + 1) (n := m) (by omega) (by omega)
    rw [uwcS_const_of_half_le (N := 2 * m + 1) (m := m + 1) (n := 2 * m - 1) hN4
        (by omega) (by omega),
      uwcS_const_of_half_le (N := 2 * m + 1) (m := m + 1) (n := 2 * m) hN4
        (by omega) (by omega)] at hrec
    have hcast1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hcast2 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast1] at hrec; rw [hcast2]; linarith

private theorem sum_equivFin_symm {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) :
    (∑ j : Fin S.card, f (S.equivFin.symm j)) = ∑ b ∈ S, f b :=
  Finset.sum_bij (fun j _ ↦ S.equivFin.symm j) (fun j _ ↦ (S.equivFin.symm j).2)
    (fun _ _ _ _ h ↦ S.equivFin.symm.injective (Subtype.ext h))
    (fun b hb ↦ ⟨S.equivFin ⟨b, hb⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)

private theorem walkVar_zero_add_fuel_le {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hs₁ : StageInv s₁) (hex : ValidExec s₁ as s₂) :
    walkVar 0 s₁ as + s₂.fuel ≤
      s₁.fuel + (((eatenSet s₂).card : ℝ) - ((eatenSet s₁).card : ℝ)) := by
  induction hex with
  | nil _ => simp
  | @cons s s' s₃ a rest hv ha _ ih =>
      subst ha
      have ih' := ih (stageInv_applyAction hs₁ hv)
      cases a with
      | eat b =>
          simp only [validStep_eat_iff] at hv
          have hnot : b ∉ eatenSet s := by rw [mem_eatenSet_iff]; simp [hv.1]
          have hcard : (eatenSet (applyAction s (.eat b))).card = (eatenSet s).card + 1 := by
            rw [eatenSet_eat, Finset.card_insert_of_notMem hnot]
          rw [hcard, Nat.cast_add, Nat.cast_one] at ih'
          simp only [walkVar_eat, applyAction_eat] at ih' ⊢
          have := hs₁.fuel_nonneg
          linarith
      | pickUp b =>
          rw [eatenSet_pickUp] at ih'
          simpa [walkVar_pickUp, applyAction_pickUp] using ih'
      | putDown =>
          rw [eatenSet_putDown] at ih'
          simpa [walkVar_putDown, applyAction_putDown] using ih'
      | walk dest =>
          simp only [validStep_walk_iff] at hv; rw [eatenSet_walk] at ih'
          simp only [walkVar_walk, applyAction_walk] at ih' ⊢
          rw [max_eq_left hv.1, max_eq_left hs₁.camelPos_nonneg]
          linarith

private theorem validExec_no_eat_props {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hs₁ : StageInv s₁) (hex : ValidExec s₁ as s₂) (hno : ∀ a ∈ as, ∀ b, a ≠ .eat b) :
    s₂.eaten = s₁.eaten ∧ s₂.eatPos = s₁.eatPos ∧
      |s₂.camelPos - s₁.camelPos| ≤ s₁.fuel - s₂.fuel := by
  induction hex with
  | nil _ => simp
  | @cons s s' s₃ a rest hv ha _ ih =>
      subst ha
      rcases ih (stageInv_applyAction hs₁ hv)
        (fun a' ha' ↦ hno a' (List.mem_cons_of_mem a ha')) with ⟨he, hp, hd⟩
      cases a with
      | eat b => exact False.elim (hno (.eat b) List.mem_cons_self b rfl)
      | pickUp b =>
          exact ⟨he.trans (by simp [applyAction_pickUp]),
            hp.trans (by simp [applyAction_pickUp]), by simpa [applyAction_pickUp] using hd⟩
      | putDown =>
          exact ⟨he.trans (by simp [applyAction_putDown]),
            hp.trans (by simp [applyAction_putDown]), by simpa [applyAction_putDown] using hd⟩
      | walk dest =>
          simp only [validStep_walk_iff] at hv; simp only [applyAction_walk] at he hp hd ⊢
          have htri := abs_add_le (s₃.camelPos - dest) (dest - s.camelPos)
          have heq : s₃.camelPos - dest + (dest - s.camelPos) = s₃.camelPos - s.camelPos := by ring
          rw [heq] at htri
          exact ⟨he, hp, by linarith⟩

private theorem eatenSet_subset_of_validExec {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hex : ValidExec s₁ as s₂) : eatenSet s₁ ⊆ eatenSet s₂ := by
  induction hex with
  | nil _ => exact Finset.Subset.refl _
  | @cons s s' s₃ a rest hv ha _ ih =>
      subst ha
      refine Finset.Subset.trans ?_ ih
      cases a with
      | eat b => rw [eatenSet_eat]; exact Finset.subset_insert _ _
      | pickUp b => rw [eatenSet_pickUp]
      | putDown => rw [eatenSet_putDown]
      | walk dest => rw [eatenSet_walk]

private theorem sum_sortedEatPos_le_walkFwd_zero {N : ℕ} {as : List (Action N)} {s : CamelStage N}
    (hex : ValidExec (initStage N) as s) :
    (∑ i : Fin (Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card,
      sortedEatPos (fun j ↦ s.eatPos
        ((Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).equivFin.symm j)) i) ≤
      walkFwd 0 (initStage N) as := by
  have hs := validExec_stageInv hex
  let es := Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)
  rw [sum_sortedEatPos, sum_equivFin_symm]
  have hle_all : (∑ b ∈ es, s.eatPos b) ≤
      ∑ b : Fin N, (max (s.bananaPos b) 0 - max ((initStage N).bananaPos b) 0) := by
    have hsub : (∑ b ∈ es, s.eatPos b) = ∑ b : Fin N, s.eatPos b := by
      refine Finset.sum_subset (Finset.subset_univ es) (fun b _ hbnot ↦ ?_)
      simp only [es, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hbnot
      exact hs.uneaten_eatPos b hbnot
    rw [hsub]
    refine Finset.sum_le_sum (fun b _ ↦ ?_)
    simp only [initStage_bananaPos, max_self, sub_zero]
    cases he : s.eaten b with
    | false => rw [hs.uneaten_eatPos b he]; exact le_max_right _ _
    | true => rw [hs.eaten_bananaPos b he, max_eq_left (hs.eatPos_nonneg b)]
  exact le_trans hle_all (sum_banana_proj_le_walkFwd 0 (stageInv_initStage N) hex)

/-- For any valid execution from `initStage N` eating `k > 0` bananas, the sorted weighted
partial sums satisfy `s'_n ≤ k - 1` for every `n : ℕ`. -/
theorem lemmaB_upper {N : ℕ} {as : List (Action N)} {s : CamelStage N}
    (hex : ValidExec (initStage N) as s)
    (hk : 0 < (Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card)
    (n : ℕ) :
    weightedPartialSum hk
      (sortedEatPos (fun i ↦ s.eatPos
        ((Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).equivFin.symm i))) n ≤
      ((Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card : ℝ) - 1 := by
  let es := Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)
  let pos : Fin es.card → ℝ := fun i ↦ s.eatPos (es.equivFin.symm i)
  let e' := sortedEatPos pos
  have hs := validExec_stageInv hex
  have hle_max_n : weightedPartialSum hk e' n ≤ weightedPartialSum hk e' (max es.card n) :=
    monotone_weightedPartialSum hk (nonneg_sortedEatPos (fun i ↦ hs.eatPos_nonneg _))
      (le_max_right es.card n)
  rw [weightedPartialSum_of_le hk e' (le_max_left es.card n)] at hle_max_n
  have hk_es : (eatenSet (initStage N)).card < (eatenSet s).card := by
    rw [eatenSet_initStage, eatenSet_def]; exact hk
  rcases exists_split_last_eat hex hk_es with
    ⟨as₁, s_pre, b_last, s_mid, as₂, rfl, hex₁, hv_eat, ha_eat, hex₂, hno_eat⟩
  have hex_mid : ValidExec (initStage N) (as₁ ++ [.eat b_last]) s_mid :=
    hex₁.append (.cons hv_eat ha_eat (.nil _))
  have hs_mid := validExec_stageInv hex_mid
  rcases validExec_no_eat_props hs_mid hex₂ hno_eat with ⟨he_eq, hp_eq, _⟩
  have hfuel_mid : s_mid.fuel = 1 := by rw [← ha_eat, applyAction_eat]
  have hcamel_mid : s_mid.camelPos = s.eatPos b_last := by
    rw [hp_eq, ← ha_eat, applyAction_eat]; dsimp only; rw [Function.update_self]
  have hb_eaten : b_last ∈ es := by
    simp only [es, Finset.mem_filter, Finset.mem_univ, true_and, he_eq, ← ha_eat,
      applyAction_eat, Function.update_self]
  have hb_le_max : s.eatPos b_last ≤ e' ⟨0, hk⟩ := by
    let j := (Tuple.sortDesc pos).symm (es.equivFin ⟨b_last, hb_eaten⟩)
    have hj : e' j = s.eatPos b_last := by dsimp only [e']; rw [sortedEatPos_def]; simp [j, pos]
    rw [← hj]
    exact antitone_sortedEatPos pos (Fin.le_def.mpr (Nat.zero_le j.val))
  have hvar := walkVar_zero_add_fuel_le (stageInv_initStage N) hex_mid
  simp only [initStage_fuel, eatenSet_initStage, Nat.cast_zero, sub_zero, zero_add,
    hfuel_mid] at hvar
  have hnet := two_mul_walkFwd_sub_walkVar 0 hex_mid
  simp only [initStage_camelPos, max_self, sub_zero] at hnet
  rw [max_eq_left hs_mid.camelPos_nonneg] at hnet
  have hfwd_mid := sum_sortedEatPos_le_walkFwd_zero hex_mid
  have hsum_same :
      (∑ i : Fin (Finset.univ.filter (fun b : Fin N ↦ s_mid.eaten b = true)).card,
        sortedEatPos (fun j ↦ s_mid.eatPos
          ((Finset.univ.filter (fun b : Fin N ↦ s_mid.eaten b = true)).equivFin.symm j)) i) =
        ∑ i : Fin es.card, e' i := by
    rw [sum_sortedEatPos, sum_sortedEatPos, sum_equivFin_symm, sum_equivFin_symm]
    have hset_eq : Finset.univ.filter (fun b : Fin N ↦ s_mid.eaten b = true) = es := by
      ext b; simp [es, he_eq]
    rw [hset_eq]
    exact Finset.sum_congr rfl (fun _ _ ↦ hp_eq ▸ rfl)
  change weightedPartialSum hk e' n ≤ (es.card : ℝ) - 1
  have hes_eq : (eatenSet s_mid).card = es.card := by
    have : eatenSet s_mid = es := by ext b; rw [mem_eatenSet_iff]; simp [es, he_eq]
    rw [this]
  rw [hes_eq] at hvar
  linarith

private theorem step_gain_nonneg (β x : ℝ) : 0 ≤ max (x + 1 / 2) β - max x β := by
  have := max_le_max_right β (show x ≤ x + 1 / 2 by linarith); linarith

private theorem step_gain_le_half (β x : ℝ) : max (x + 1 / 2) β - max x β ≤ 1 / 2 := by
  have : max (x + 1 / 2) β ≤ max x β + 1 / 2 :=
    max_le (by have := le_max_left x β; linarith) (by have := le_max_right x β; linarith)
  linarith

private def finIco (K a b : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun i : Fin K ↦ a ≤ i.val ∧ i.val < b)

private theorem card_finIco (K a b : ℕ) (hbK : b ≤ K) :
    (finIco K a b).card = b - a := by
  have hbij : (finIco K a b).card = (Finset.Ico a b).card :=
    Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ by
        simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢
        omega)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by simp only [Finset.mem_Ico] at hm; omega⟩, by
        simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hm ⊢
        omega, rfl⟩)
  rw [hbij, Nat.card_Ico]

private theorem sum_fin_split_three {K n : ℕ} (hk : 0 < K) (hn1 : 1 ≤ n) (g : Fin K → ℝ) :
    (∑ i : Fin K, g i) = g ⟨0, hk⟩ + (∑ i ∈ finIco K 1 n, g i) +
      (∑ i ∈ finIco K n (2 * n), g i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ 2 * n ≤ i.val), g i) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hk⟩)]
  have her0 : Finset.univ.erase (⟨0, hk⟩ : Fin K) =
      Finset.univ.filter (fun i : Fin K ↦ 0 < i.val) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
      true_and, ne_eq, Fin.ext_iff]; omega
  rw [her0]
  have hp1 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun i : Fin K ↦ 0 < i.val)) (fun i : Fin K ↦ i.val < n) g
  have hp2 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun i : Fin K ↦ 0 < i.val ∧ ¬i.val < n)) (fun i : Fin K ↦ i.val < 2 * n) g
  have ha : (Finset.univ.filter (fun i : Fin K ↦ 0 < i.val)).filter (fun i : Fin K ↦ i.val < n) =
      finIco K 1 n := by
    ext i; simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hb : (Finset.univ.filter (fun i : Fin K ↦ 0 < i.val)).filter (fun i : Fin K ↦ ¬i.val < n) =
      Finset.univ.filter (fun i : Fin K ↦ 0 < i.val ∧ ¬i.val < n) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hc : (Finset.univ.filter (fun i : Fin K ↦ 0 < i.val ∧ ¬i.val < n)).filter
      (fun i : Fin K ↦ i.val < 2 * n) = finIco K n (2 * n) := by
    ext i; simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hd : (Finset.univ.filter (fun i : Fin K ↦ 0 < i.val ∧ ¬i.val < n)).filter
      (fun i : Fin K ↦ ¬i.val < 2 * n) =
      Finset.univ.filter (fun i : Fin K ↦ 2 * n ≤ i.val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega
  rw [ha, hb] at hp1; rw [hc, hd] at hp2; linarith

private theorem walkVar_beta_bound {N n : ℕ} {as : List (Action N)} {s : CamelStage N}
    (hex : ValidExec (initStage N) as s)
    (hk : 0 < (Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card)
    (hlast : s.camelPos =
      sortedEatPos (fun i ↦ s.eatPos
        ((Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).equivFin.symm i)) ⟨0, hk⟩)
    (hfuel : s.fuel = 1) (hn1 : 1 ≤ n)
    (h2n : 2 * n ≤ (Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card) :
    let es := Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)
    let e' := sortedEatPos (fun i ↦ s.eatPos (es.equivFin.symm i))
    let β := e' ⟨2 * n - 1, by dsimp only [es]; omega⟩ + 1 / 2
    walkVar β (initStage N) as ≤
      (e' ⟨0, hk⟩ + 1 / 2 - max (e' ⟨0, hk⟩) β) +
        2 * ∑ i ∈ finIco es.card 1 n, (1 / 2 : ℝ) +
        2 * ∑ i ∈ finIco es.card n (2 * n), (e' i + 1 / 2 - β) := by
  intro es e' β; have hk_2n : 2 * n ≤ es.card := h2n
  have hk_es : (eatenSet (initStage N)).card < (eatenSet s).card := by
    rw [eatenSet_initStage, eatenSet_def]; exact hk
  rcases exists_split_last_eat hex hk_es with
    ⟨as_pre, s_preL, bL, s_midL, as_post, rfl, hex_pre, hvL, haL, hex_post, hno_post⟩
  rw [walkVar_append β hex_pre]; simp only [walkVar_eat]
  have hs_preL := validExec_stageInv_from (stageInv_initStage N) hex_pre
  have hs_midL : StageInv s_midL := haL ▸ stageInv_applyAction hs_preL hvL
  have hf_midL : s_midL.fuel = 1 := by rw [← haL, applyAction_eat]
  have hvar_post : walkVar β s_midL as_post = 0 :=
    walkVar_no_eat_eq_zero_of_fuel_eq β hs_midL (hf_midL.trans hfuel.symm) hex_post hno_post
  have hc_post : s_preL.camelPos = s.camelPos := by
    have hmidL_pos : s_midL.camelPos = s_preL.camelPos := by rw [← haL, applyAction_eat]
    have hd := (validExec_no_eat_props hs_midL hex_post hno_post).2.2
    rw [hf_midL, hfuel, sub_self] at hd
    have heq : s.camelPos - s_midL.camelPos = 0 := abs_nonpos_iff.mp hd
    linarith
  have he_post := (validExec_no_eat_props hs_midL hex_post hno_post).1
  have hp_post := (validExec_no_eat_props hs_midL hex_post hno_post).2.1
  have hbL_not : bL ∉ eatenSet s_preL := by
    simp only [validStep_eat_iff] at hvL; rw [mem_eatenSet_iff]; simp [hvL.1]
  have hes_eq : es = insert bL (eatenSet s_preL) := by
    ext c; rw [Finset.mem_insert, mem_eatenSet_iff]
    simp only [es, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he_post, ← haL, applyAction_eat]; dsimp only; by_cases hcb : c = bL <;> simp [hcb]
  have hbL_eatPos : s.eatPos bL = e' ⟨0, hk⟩ := by
    rw [hp_post, ← haL, applyAction_eat]; dsimp only; rw [Function.update_self, hc_post, hlast]
  have hlt_pre : (eatenSet (initStage N)).card < (eatenSet s_preL).card := by
    have hcard_es : es.card = (eatenSet s_preL).card + 1 := by
      rw [hes_eq, Finset.card_insert_of_notMem hbL_not]
    rw [eatenSet_initStage]; omega
  rcases exists_split_first_eat hex_pre hlt_pre with
    ⟨as₀, s_pre₀, b₀, s_mid₀, as₁, rfl, hex₀, hno₀, hv₀, ha₀, hex₁⟩
  rw [walkVar_append β hex₀]; simp only [walkVar_eat]
  have hvar₀ : walkVar β (initStage N) as₀ = 0 :=
    walkVar_no_eat_eq_zero β (stageInv_initStage N) (initStage_fuel N) hex₀ hno₀
  have hs_pre₀ := validExec_stageInv_from (stageInv_initStage N) hex₀
  have hs_mid₀ : StageInv s_mid₀ := ha₀ ▸ stageInv_applyAction hs_pre₀ hv₀
  have hf_mid₀ : s_mid₀.fuel = 1 := by rw [← ha₀, applyAction_eat]
  have hc_mid₀ : s_mid₀.camelPos = s_pre₀.camelPos := by rw [← ha₀, applyAction_eat]
  have hb₀_mid : s_mid₀.eaten b₀ = true := by
    rw [← ha₀, applyAction_eat]; dsimp only; rw [Function.update_self]
  have hp₀_mid : s_mid₀.eatPos b₀ = s_pre₀.camelPos := by
    rw [← ha₀, applyAction_eat]; dsimp only; rw [Function.update_self]
  have hb₀_preL : s_preL.eaten b₀ = true ∧ s_preL.eatPos b₀ = s_pre₀.camelPos := by
    rcases eatPos_eq_of_eaten hex₁ hb₀_mid with ⟨he, hp⟩; exact ⟨he, hp.trans hp₀_mid⟩
  have hb₀_mem_preL : b₀ ∈ eatenSet s_preL := by rw [mem_eatenSet_iff]; exact hb₀_preL.1
  have hwalk₁ := walkVar_bound_of_fuel_one β (eatenSet s_preL \ eatenSet s_mid₀).card
    hs_mid₀ hf_mid₀ hex₁ (eatenSet_subset_of_validExec hex₁) rfl
  have hsdiff_sub : eatenSet s_preL \ eatenSet s_mid₀ ⊆ eatenSet s_preL \ {b₀} := by
    intro c hc
    rw [Finset.mem_sdiff] at hc
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨hc.1, fun hcb ↦ hc.2 ?_⟩
    subst hcb; rw [mem_eatenSet_iff]; exact hb₀_mid
  have hsum_sdiff := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun b : Fin N ↦ max (s_preL.eatPos b + 1 / 2) β - max (s_preL.eatPos b) β)
    hsdiff_sub (fun (b : Fin N) _ _ ↦ step_gain_nonneg β (s_preL.eatPos b))
  have hsum_add_b0 :
      (max (s_pre₀.camelPos + 1 / 2) β - max s_pre₀.camelPos β) +
        2 * ∑ b ∈ eatenSet s_preL \ {b₀},
          (max (s_preL.eatPos b + 1 / 2) β - max (s_preL.eatPos b) β) ≤
        2 * ∑ b ∈ eatenSet s_preL,
          (max (s_preL.eatPos b + 1 / 2) β - max (s_preL.eatPos b) β) := by
    rw [← Finset.add_sum_erase (eatenSet s_preL) _ hb₀_mem_preL, Finset.erase_eq, ← hb₀_preL.2]
    have := step_gain_nonneg β (s_preL.eatPos b₀); linarith
  have hsum_preL_eq :
      (∑ b ∈ eatenSet s_preL, (max (s_preL.eatPos b + 1 / 2) β - max (s_preL.eatPos b) β)) =
        ∑ b ∈ eatenSet s_preL, (max (s.eatPos b + 1 / 2) β - max (s.eatPos b) β) := by
    refine Finset.sum_congr rfl (fun b hb ↦ ?_)
    have hbp : s.eatPos b = s_preL.eatPos b := by
      rw [hp_post, ← haL, applyAction_eat]; dsimp only
      have hne : b ≠ bL := fun h ↦ hbL_not (h ▸ hb); simp [hne]
    rw [hbp]
  have hsum_es_split :
      (∑ b ∈ es, (max (s.eatPos b + 1 / 2) β - max (s.eatPos b) β)) =
        (max (e' ⟨0, hk⟩ + 1 / 2) β - max (e' ⟨0, hk⟩) β) +
          ∑ b ∈ eatenSet s_preL, (max (s.eatPos b + 1 / 2) β - max (s.eatPos b) β) := by
    rw (occs := .pos [1]) [hes_eq]
    rw [Finset.sum_insert hbL_not, hbL_eatPos]
  have hsum_reindex :
      (∑ b ∈ es, (max (s.eatPos b + 1 / 2) β - max (s.eatPos b) β)) =
        ∑ i : Fin es.card, (max (e' i + 1 / 2) β - max (e' i) β) := by
    rw [← sum_equivFin_symm es]; symm; dsimp only [e']; rw [sortedEatPos_def]
    exact Equiv.sum_comp (Tuple.sortDesc (fun j ↦ s.eatPos (es.equivFin.symm j)))
      (fun j ↦ max (s.eatPos (es.equivFin.symm j) + 1 / 2) β -
        max (s.eatPos (es.equivFin.symm j)) β)
  have htop_eq : max (e' ⟨0, hk⟩ + 1 / 2) β = e' ⟨0, hk⟩ + 1 / 2 := by
    have hant := antitone_sortedEatPos (fun i ↦ s.eatPos (es.equivFin.symm i))
      (show (⟨0, hk⟩ : Fin es.card) ≤ ⟨2 * n - 1, by dsimp only [es]; omega⟩ by simp)
    exact max_eq_left (by dsimp only [β, e']; linarith)
  have hmid1_le := Finset.sum_le_sum (s := finIco es.card 1 n)
    (fun (i : Fin es.card) _ ↦ step_gain_le_half β (e' i))
  have hmid2_le :
      (∑ i ∈ finIco es.card n (2 * n), (max (e' i + 1 / 2) β - max (e' i) β)) ≤
        ∑ i ∈ finIco es.card n (2 * n), (e' i + 1 / 2 - β) := by
    refine Finset.sum_le_sum (fun i hi ↦ ?_)
    simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hant : e' ⟨2 * n - 1, by omega⟩ ≤ e' i :=
      antitone_sortedEatPos _ (Fin.le_def.mpr (by simp; omega))
    have h1 : max (e' i + 1 / 2) β = e' i + 1 / 2 := max_eq_left (by dsimp only [β]; linarith)
    have h2 : β ≤ max (e' i) β := le_max_right _ _; linarith
  have htail_eq :
      (∑ i ∈ Finset.univ.filter (fun i : Fin es.card ↦ 2 * n ≤ i.val),
        (max (e' i + 1 / 2) β - max (e' i) β)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hant : e' i ≤ e' ⟨2 * n - 1, by omega⟩ :=
      antitone_sortedEatPos _ (Fin.le_def.mpr (by simp; omega))
    have h1 : e' i + 1 / 2 ≤ β := by dsimp only [β]; linarith
    rw [max_eq_right h1, max_eq_right (by linarith), sub_self]
  rw [hc_mid₀, hc_post, hlast, htop_eq] at hwalk₁
  rw [hsum_reindex, sum_fin_split_three hk hn1 (n := n), htop_eq, htail_eq] at hsum_es_split
  have hsimp₀ : applyAction s_pre₀ (.eat b₀) = s_mid₀ := ha₀
  have hsimpL : applyAction s_preL (.eat bL) = s_midL := haL
  rw [hsimp₀, hsimpL]; dsimp only [es, e', β] at *; linarith

/-- When the camel has just eaten its last banana at the largest eating position
(`s.camelPos = e' ⟨0, hk⟩` and `s.fuel = 1`) and `1 ≤ n` with `2 * n ≤ k`, the sorted weighted
partial sums satisfy `s' n ≤ (1 / 4) * s' (2 * n - 1) + (1 / 4) * s' (2 * n) + (2 * n - 1) / 2`.
-/
theorem lemmaB_rec {N n : ℕ} {as : List (Action N)} {s : CamelStage N}
    (hex : ValidExec (initStage N) as s)
    (hk : 0 < (Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card)
    (hlast : s.camelPos =
      sortedEatPos (fun i ↦ s.eatPos
        ((Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).equivFin.symm i)) ⟨0, hk⟩)
    (hfuel : s.fuel = 1) (hn1 : 1 ≤ n)
    (h2n : 2 * n ≤ (Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card) :
    let e' := sortedEatPos (fun i ↦ s.eatPos
      ((Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).equivFin.symm i))
    let s' := weightedPartialSum hk e'
    s' n ≤ (1 / 4) * s' (2 * n - 1) + (1 / 4) * s' (2 * n) + ((2 * n - 1 : ℕ) : ℝ) / 2 := by
  intro e' s'
  let es := Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)
  have hk_2n : 2 * n ≤ es.card := h2n
  let pos : Fin es.card → ℝ := fun i ↦ s.eatPos (es.equivFin.symm i)
  let β := e' ⟨2 * n - 1, by omega⟩ + 1 / 2
  have hs := validExec_stageInv hex
  have hβ_pos : 0 ≤ β := by
    have := hs.eatPos_nonneg (es.equivFin.symm (Tuple.sortDesc pos ⟨2 * n - 1, by omega⟩))
    have heq : e' ⟨2 * n - 1, by omega⟩ =
        s.eatPos (es.equivFin.symm (Tuple.sortDesc pos ⟨2 * n - 1, by omega⟩)) := by
      dsimp only [e']; rw [sortedEatPos_def]; rfl
    dsimp only [β]; linarith
  have hvar := walkVar_beta_bound hex hk hlast hfuel hn1 h2n; dsimp only at hvar
  have hnet := two_mul_walkFwd_sub_walkVar β hex
  simp only [initStage_camelPos] at hnet; rw [max_eq_right hβ_pos, hlast] at hnet
  have hfwd := sum_banana_proj_le_walkFwd β (stageInv_initStage N) hex
  simp only [initStage_bananaPos, max_eq_right hβ_pos] at hfwd
  let idx : Fin n → Fin N := fun i ↦ es.equivFin.symm (Tuple.sortDesc pos ⟨i.val, by omega⟩)
  have hidx_inj : Function.Injective idx := fun i₁ i₂ h ↦
    Fin.ext (congrArg (Fin.val : Fin es.card → ℕ) ((Tuple.sortDesc pos).injective
      (es.equivFin.symm.injective (Subtype.ext h))))
  have hidx_eat : ∀ i : Fin n, s.bananaPos (idx i) = e' ⟨i.val, by omega⟩ := by
    intro i; have hmem : (idx i) ∈ es := (es.equivFin.symm _).2
    simp only [es, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hs.eaten_bananaPos _ hmem]; dsimp only [e', idx, pos]; rw [sortedEatPos_def]; rfl
  have hsub_n : (∑ i : Fin n, (e' ⟨i.val, by omega⟩ - β)) ≤
      ∑ b : Fin N, (max (s.bananaPos b) β - β) := by
    have h1 : (∑ i : Fin n, (e' ⟨i.val, by omega⟩ - β)) ≤
        ∑ i : Fin n, (max (s.bananaPos (idx i)) β - β) := by
      refine Finset.sum_le_sum (fun i _ ↦ ?_)
      rw [hidx_eat i]; have := le_max_left (e' ⟨i.val, by omega⟩) β; linarith
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.image idx))
      (fun (b : Fin N) _ _ ↦ sub_nonneg.mpr (le_max_right (s.bananaPos b) β))
    rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hidx_inj h)] at h3; linarith
  have hsum_const1 : (∑ i ∈ finIco es.card 1 n, (1 / 2 : ℝ)) = ((n - 1 : ℕ) : ℝ) * (1 / 2) := by
    rw [Finset.sum_const, card_finIco es.card 1 n (by omega), nsmul_eq_mul]
  have hsum_shift2 :
      (∑ i ∈ finIco es.card n (2 * n), (e' i + 1 / 2 - β)) =
        (∑ i ∈ finIco es.card n (2 * n), e' i) + (n : ℝ) * (1 / 2 - β) := by
    have hsplit : (∑ i ∈ finIco es.card n (2 * n), (e' i + 1 / 2 - β)) =
        (∑ i ∈ finIco es.card n (2 * n), e' i) + ∑ i ∈ finIco es.card n (2 * n), (1 / 2 - β) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [hsplit, Finset.sum_const, card_finIco es.card n (2 * n) hk_2n,
      show 2 * n - n = n by omega, nsmul_eq_mul]
  have hsum_n_beta : (∑ i : Fin n, (e' ⟨i.val, by omega⟩ - β)) =
      (∑ i : Fin n, e' ⟨i.val, by omega⟩) - (n : ℝ) * β := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hcast_2n : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hsum_const1, hsum_shift2, hcast_n] at hvar; rw [hsum_n_beta] at hsub_n
  have hβ_def : β = e' ⟨2 * n - 1, by omega⟩ + 1 / 2 := rfl; rw [hβ_def] at hvar hsub_n
  have hcomb : ∑ i : Fin n, e' ⟨i.val, by omega⟩ ≤
      (1 / 2) * (e' ⟨0, hk⟩ - e' ⟨2 * n - 1, by omega⟩) +
        (∑ i ∈ finIco es.card n (2 * n), e' i) + ((2 * n - 1 : ℕ) : ℝ) / 2 := by
    rw [hcast_2n]; linarith
  have hsn : s' n = 2 * (∑ i : Fin n, e' ⟨i.val, by omega⟩) - e' ⟨0, hk⟩ := by
    dsimp only [s']; rw [weightedPartialSum_def]
    have hfilt_eq : Finset.univ.filter (fun i : Fin es.card ↦ 0 < i.val ∧ i.val < n) =
        finIco es.card 1 n := by
      ext i; simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hbij : (∑ i ∈ finIco es.card 1 n, e' i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val), e' ⟨i.val, by omega⟩ :=
      Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2.2⟩)
        (fun _ hi ↦ by
          simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        (fun j hj ↦ ⟨⟨j.val, by omega⟩, by
          simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega,
          Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hfilt_eq, hbij, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))]
    have her : Finset.univ.erase (⟨0, hn1⟩ : Fin n) =
        Finset.univ.filter (fun i : Fin n ↦ 0 < i.val) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
        true_and, ne_eq, Fin.ext_iff]; omega
    rw [her]; linarith
  have hs2n_diff : (1 / 4) * s' (2 * n - 1) + (1 / 4) * s' (2 * n) =
      (1 / 2) * s' n + (∑ i ∈ finIco es.card n (2 * n), e' i) -
        (1 / 2) * e' ⟨2 * n - 1, by omega⟩ := by
    have hstep := weightedPartialSum_succ hk e' (n := 2 * n - 1) (by omega) (by omega)
    rw [show 2 * n - 1 + 1 = 2 * n by omega] at hstep; dsimp only [s'] at hstep ⊢
    rw [hstep, weightedPartialSum_def, weightedPartialSum_def]
    have hfilt_2n1 : Finset.univ.filter (fun i : Fin es.card ↦ 0 < i.val ∧ i.val < 2 * n - 1) =
        finIco es.card 1 (2 * n - 1) := by
      ext i; simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hfilt_n : Finset.univ.filter (fun i : Fin es.card ↦ 0 < i.val ∧ i.val < n) =
        finIco es.card 1 n := by
      ext i; simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hsplit2n : finIco es.card 1 (2 * n) =
        insert ⟨2 * n - 1, by omega⟩ (finIco es.card 1 (2 * n - 1)) := by
      ext i; simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]; omega
    have hnot_mem : (⟨2 * n - 1, by omega⟩ : Fin es.card) ∉ finIco es.card 1 (2 * n - 1) := by
      simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hp := Finset.sum_filter_add_sum_filter_not (finIco es.card 1 (2 * n))
      (fun i : Fin es.card ↦ i.val < n) e'
    have ha : (finIco es.card 1 (2 * n)).filter (fun i : Fin es.card ↦ i.val < n) =
        finIco es.card 1 n := by
      ext i; simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hb : (finIco es.card 1 (2 * n)).filter (fun i : Fin es.card ↦ ¬i.val < n) =
        finIco es.card n (2 * n) := by
      ext i; simp only [finIco, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt_2n1, hfilt_n]
    rw [ha, hb, hsplit2n, Finset.sum_insert hnot_mem] at hp
    linarith
  linarith

/-- When the camel has just eaten its last banana at the largest eating position, the sorted
weighted partial sums are bounded above by `uwcS k n` for every `1 ≤ n ≤ k`. -/
theorem weightedPartialSum_le_uwcS {N n : ℕ} {as : List (Action N)} {s : CamelStage N}
    (hex : ValidExec (initStage N) as s)
    (hk : 0 < (Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card)
    (hlast : s.camelPos =
      sortedEatPos (fun i ↦ s.eatPos
        ((Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).equivFin.symm i)) ⟨0, hk⟩)
    (hfuel : s.fuel = 1) (hn1 : 1 ≤ n)
    (hnk : n ≤ (Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card) :
    weightedPartialSum hk
      (sortedEatPos (fun i ↦ s.eatPos
        ((Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).equivFin.symm i))) n ≤
      uwcS (Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card n := by
  let k := (Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).card
  suffices h : ∀ d, ∀ m, 1 ≤ m → m ≤ k → k - m = d →
      weightedPartialSum hk (sortedEatPos (fun i ↦ s.eatPos
        ((Finset.univ.filter (fun b : Fin N ↦ s.eaten b = true)).equivFin.symm i))) m ≤
        uwcS k m from h (k - n) n hn1 hnk rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro m hm1 hmk hd
      by_cases htop : k ≤ 2 * m
      · exact le_trans (lemmaB_upper hex hk m) (ge_of_eq (lemmaA_upper hk htop))
      · have h2m : 2 * m ≤ k := by omega
        have hrecB := lemmaB_rec hex hk hlast hfuel hm1 h2m
        have hrecA := lemmaA_rec hm1 h2m; dsimp only at hrecB
        by_cases hm1_eq : m = 1
        · subst hm1_eq
          rw [show 2 * 1 - 1 = 1 by omega, show 2 * 1 = 2 by omega] at hrecB hrecA
          have ih2 := ih (k - 2) (by omega) 2 (by omega) (by omega) rfl; linarith
        · have ih1 := ih (k - (2 * m - 1)) (by omega) (2 * m - 1) (by omega) (by omega) rfl
          have ih2 := ih (k - (2 * m)) (by omega) (2 * m) (by omega) (by omega) rfl; linarith

end

end Papers.arxiv_2403_19667
