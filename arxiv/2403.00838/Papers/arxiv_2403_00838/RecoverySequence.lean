module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00838.TransitionProfile

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth Modica--Mortola Recovery Sequence (`exists_smooth_recovery_seq`, Section 3)

This module proves `exists_smooth_recovery_seq`, constructing `C¹(ℝ)` regularized Modica--Mortola
transition-layer recovery sequences `u_n(y) ∈ [δ_n, 1 - δ_n] ⊂ (0, 1)` with exact mean
`∫_0^λ u_n dy = 1`, pointwise convergence `u_n(y) → stepFun t c y` off the jump set, and
rescaled Modica--Mortola energy `limsup ≤ C_{W*} (m - 1)` for the $\Gamma$-`limsup` proofs of
Proposition 2 (`\label{prop2}`) and Proposition 3 (`\label{prop3}`) in Section 3 of Healey,
Paroni, and Rosakis (`arXiv:2403.00838`).

## Main declarations

* `Papers.«arxiv-2403.00838».exists_smooth_recovery_seq`: existence of `C¹(ℝ)` recovery profiles
  `u_n(y) ∈ [δ_n, 1 - δ_n] ⊂ (0, 1)` with `∫_0^λ u_n dy = 1`, `u_n → stepFun t c` a.e. on
  `(0, λ)`, and Modica--Mortola energy `limsup ≤ C_{W*} (m - 1)`.

## Source correspondence

In `paper_jmps_5.tex`:
* Section 3, `\label{prop2}` (lines 446–467) and `\label{prop3}` (lines 726–764):
  `exists_smooth_recovery_seq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2403_00838

/-! ### Telescoping Multi-Layer Smooth Recovery Profile -/

/-- Regularized plateau value `δ / 2` (for `c = 0`) or `1 - δ / 2` (for `c ≠ 0`). -/
def plateauVal (δ c : ℝ) : ℝ :=
  if c = 0 then δ / 2 else 1 - δ / 2

/-- Single oriented transition layer centered at `center`. -/
def jumpLayer (W : ℝ → ℝ) (η δ eps : ℝ) {m : ℕ} (c : Fin m → ℝ)
    (j : Fin (m - 1)) (center y : ℝ) : ℝ :=
  if c ⟨j.1, by omega⟩ = 0 then
    transProfile W η δ eps (y - center)
  else
    transProfile W η δ eps (center - y)

/-- Derivative of `jumpLayer` with respect to `y`. -/
def jumpLayerDeriv (W : ℝ → ℝ) (η δ eps : ℝ) {m : ℕ} (c : Fin m → ℝ)
    (j : Fin (m - 1)) (center y : ℝ) : ℝ :=
  if c ⟨j.1, by omega⟩ = 0 then
    transProfileDeriv W η δ eps (y - center)
  else
    -transProfileDeriv W η δ eps (center - y)

/-- Smooth `C¹(ℝ)` recovery profile formed by telescoping `m - 1` transition layers. -/
def gluedProfile (W : ℝ → ℝ) (η δ eps : ℝ) {m : ℕ} (c : Fin m → ℝ)
    (p : Fin (m - 1) → ℝ) (y : ℝ) : ℝ :=
  (if hm : 0 < m then plateauVal δ (c ⟨0, hm⟩) else 0) + ∑ j : Fin (m - 1),
    (jumpLayer W η δ eps c j (p j) y - plateauVal δ (c ⟨j.1, by omega⟩))

private lemma hasDerivAt_gluedProfile {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps)
    {m : ℕ} (c : Fin m → ℝ) (p : Fin (m - 1) → ℝ) (y : ℝ) :
    HasDerivAt (gluedProfile W η δ eps c p)
      (∑ j : Fin (m - 1), jumpLayerDeriv W η δ eps c j (p j) y) y := by
  unfold gluedProfile
  have hterm : ∀ j : Fin (m - 1),
      HasDerivAt (fun x ↦ jumpLayer W η δ eps c j (p j) x - plateauVal δ (c ⟨j.1, by omega⟩))
        (jumpLayerDeriv W η δ eps c j (p j) y) y := by
    intro j
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 y := hasDerivAt_id y
    have hconst_p : HasDerivAt (fun _ : ℝ ↦ p j) 0 y := hasDerivAt_const y (p j)
    have hshift1 := (hasDerivAt_transProfile hW hη hδ0 hδ1 heps (y - p j)).comp y
      (hid.sub_const (p j))
    rw [mul_one] at hshift1
    have hshift2 := (hasDerivAt_transProfile hW hη hδ0 hδ1 heps (p j - y)).comp y
      (hconst_p.sub hid)
    rw [zero_sub, mul_neg_one] at hshift2
    unfold jumpLayer jumpLayerDeriv
    split_ifs
    · exact hshift1.sub_const _
    · exact hshift2.sub_const _
  have hsum : HasDerivAt
      (fun x ↦ ∑ j ∈ (Finset.univ : Finset (Fin (m - 1))),
        (jumpLayer W η δ eps c j (p j) x - plateauVal δ (c ⟨j.1, by omega⟩)))
      (∑ j ∈ (Finset.univ : Finset (Fin (m - 1))), jumpLayerDeriv W η δ eps c j (p j) y) y := by
    induction (Finset.univ : Finset (Fin (m - 1))) using Finset.induction_on with
    | empty =>
      simpa using hasDerivAt_const y (0 : ℝ)
    | insert a s ha ih =>
      have heq1 :
          (fun x ↦ ∑ j ∈ insert a s,
            (jumpLayer W η δ eps c j (p j) x - plateauVal δ (c ⟨j.1, by omega⟩))) =
          fun x ↦
            (jumpLayer W η δ eps c a (p a) x - plateauVal δ (c ⟨a.1, by omega⟩)) +
            ∑ j ∈ s, (jumpLayer W η δ eps c j (p j) x - plateauVal δ (c ⟨j.1, by omega⟩)) :=
        funext fun x ↦ Finset.sum_insert ha
      rw [heq1, Finset.sum_insert ha]
      exact (hterm a).add ih
  exact ((hasDerivAt_const y (if hm : 0 < m then plateauVal δ (c ⟨0, hm⟩) else 0)).add
    hsum).congr_deriv (zero_add _)

/-- Continuous differentiability `ContDiff ℝ 1` of `gluedProfile`. -/
lemma contDiff_gluedProfile {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps)
    {m : ℕ} (c : Fin m → ℝ) (p : Fin (m - 1) → ℝ) :
    ContDiff ℝ 1 (gluedProfile W η δ eps c p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_gluedProfile hW hη hδ0 hδ1 heps c p y).differentiableAt, ?_⟩
  have hderiv : deriv (gluedProfile W η δ eps c p) =
      fun y ↦ ∑ j : Fin (m - 1), jumpLayerDeriv W η δ eps c j (p j) y :=
    funext fun y ↦ (hasDerivAt_gluedProfile hW hη hδ0 hδ1 heps c p y).deriv
  rw [hderiv]
  have hterm : ∀ j : Fin (m - 1), Continuous (jumpLayerDeriv W η δ eps c j (p j)) := by
    intro j
    unfold jumpLayerDeriv
    have hsub1 : Continuous (fun y : ℝ ↦ y - p j) := continuous_id.sub (continuous_const (y := p j))
    have hsub2 : Continuous (fun y : ℝ ↦ p j - y) := (continuous_const (y := p j)).sub continuous_id
    have hcont1 := (continuous_transProfileDeriv hW hη hδ0 hδ1 heps).comp hsub1
    have hcont2 := (continuous_transProfileDeriv hW hη hδ0 hδ1 heps).comp hsub2
    split_ifs
    · exact hcont1
    · exact hcont2.neg
  induction (Finset.univ : Finset (Fin (m - 1))) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have heq : (fun y ↦ ∑ j ∈ insert a s, jumpLayerDeriv W η δ eps c j (p j) y) =
        fun y ↦ jumpLayerDeriv W η δ eps c a (p a) y +
          ∑ j ∈ s, jumpLayerDeriv W η δ eps c j (p j) y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [heq]
    exact (hterm a).add ih

/-- Constant plateau values of `jumpLayer` outside `[center - R, center + R]`. -/
lemma jumpLayer_left_right {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps)
    {m : ℕ} {c : Fin m → ℝ} (hc01 : ∀ i : Fin m, c i = 0 ∨ c i = 1)
    (hcalt : ∀ i : Fin (m - 1), c ⟨i.1, by omega⟩ ≠ c ⟨i.1 + 1, by omega⟩)
    (j : Fin (m - 1)) (center y : ℝ) :
    (y ≤ center - transHalfWidth W η δ eps →
      jumpLayer W η δ eps c j center y = plateauVal δ (c ⟨j.1, by omega⟩) ∧
      jumpLayerDeriv W η δ eps c j center y = 0) ∧
    (center + transHalfWidth W η δ eps ≤ y →
      jumpLayer W η δ eps c j center y = plateauVal δ (c ⟨j.1 + 1, by omega⟩) ∧
      jumpLayerDeriv W η δ eps c j center y = 0) := by
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · obtain ⟨huL, hdL⟩ := transProfile_eq_left_of_le
      (by linarith : y - center ≤ -transHalfWidth W η δ eps)
    obtain ⟨huR, hdR⟩ := transProfile_eq_right_of_ge hW hη hδ0 hδ1 heps
      (by linarith : transHalfWidth W η δ eps ≤ center - y)
    dsimp [jumpLayer, jumpLayerDeriv, plateauVal]
    split_ifs with h0
    · exact ⟨huL, hdL⟩
    · exact ⟨huR, by rw [hdR, neg_zero]⟩
  · obtain ⟨huR, hdR⟩ := transProfile_eq_right_of_ge hW hη hδ0 hδ1 heps
      (by linarith : transHalfWidth W η δ eps ≤ y - center)
    obtain ⟨huL, hdL⟩ := transProfile_eq_left_of_le
      (by linarith : center - y ≤ -transHalfWidth W η δ eps)
    have hne := hcalt j
    rcases hc01 ⟨j.1, by omega⟩ with hL0 | hL1 <;>
      rcases hc01 ⟨j.1 + 1, by omega⟩ with hR0 | hR1
    · exact absurd (hL0.trans hR0.symm) hne
    · dsimp [jumpLayer, jumpLayerDeriv, plateauVal]
      rw [hL0, hR1]; simp [huR, hdR]
    · dsimp [jumpLayer, jumpLayerDeriv, plateauVal]
      rw [hL1, hR0]; simp [huL, hdL]
    · exact absurd (hL1.trans hR1.symm) hne

/-- Cell and transition-layer localization of `gluedProfile`. -/
lemma gluedProfile_cell_and_layer {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps)
    {m : ℕ} {c : Fin m → ℝ} (hc01 : ∀ i : Fin m, c i = 0 ∨ c i = 1)
    (hcalt : ∀ i : Fin (m - 1), c ⟨i.1, by omega⟩ ≠ c ⟨i.1 + 1, by omega⟩)
    {p : Fin (m - 1) → ℝ}
    (hp_sep : ∀ j : Fin (m - 2),
      p ⟨j.1, by omega⟩ + 2 * transHalfWidth W η δ eps < p ⟨j.1 + 1, by omega⟩) :
    (∀ (k : Fin (m - 1)) {y : ℝ},
      y ∈ Icc (p k - transHalfWidth W η δ eps) (p k + transHalfWidth W η δ eps) →
      gluedProfile W η δ eps c p y = jumpLayer W η δ eps c k (p k) y ∧
      deriv (gluedProfile W η δ eps c p) y = jumpLayerDeriv W η δ eps c k (p k) y) ∧
    (∀ (i : Fin m) {y : ℝ},
      (∀ (hi : 0 < i.1), p ⟨i.1 - 1, by omega⟩ + transHalfWidth W η δ eps ≤ y) →
      (∀ (hi : i.1 < m - 1), y ≤ p ⟨i.1, hi⟩ - transHalfWidth W η δ eps) →
      gluedProfile W η δ eps c p y = plateauVal δ (c i) ∧
      deriv (gluedProfile W η δ eps c p) y = 0) := by
  set R := transHalfWidth W η δ eps
  have hR_pos : 0 < R := transHalfWidth_pos hW hη hδ0 heps
  have hp_mono : Monotone p := by
    suffices h : ∀ (n : ℕ) (a b : Fin (m - 1)), b.1 = n → a.1 ≤ b.1 → p a ≤ p b from
      fun a b hab ↦ h b.1 a b rfl hab
    intro n
    induction n with
    | zero =>
      intro a b hb hab
      have ha_eq : a = b := Fin.ext (by omega)
      subst ha_eq; exact le_rfl
    | succ n' ih =>
      intro a b hb hab
      rcases eq_or_lt_of_le hab with heq | hlt
      · have ha_eq : a = b := Fin.ext heq
        subst ha_eq; exact le_rfl
      · let b' : Fin (m - 1) := ⟨n', by omega⟩
        have hstep := hp_sep ⟨n', by omega⟩
        have hb'_eq : (⟨n', by omega⟩ : Fin (m - 1)) = b' := rfl
        have hbsucc_eq : (⟨n' + 1, by omega⟩ : Fin (m - 1)) = b := Fin.ext hb.symm
        rw [hb'_eq, hbsucc_eq] at hstep
        have hle' : a.1 ≤ b'.1 := by dsimp [b']; omega
        linarith [ih a b' rfl hle']
  have hterm_left : ∀ (j : Fin (m - 1)) {y : ℝ}, y ≤ p j - R →
      jumpLayer W η δ eps c j (p j) y - plateauVal δ (c ⟨j.1, by omega⟩) = 0 ∧
      jumpLayerDeriv W η δ eps c j (p j) y = 0 := by
    intro j y hy
    obtain ⟨hu, hd⟩ := (jumpLayer_left_right hW hη hδ0 hδ1 heps hc01 hcalt j (p j) y).1 hy
    exact ⟨sub_eq_zero.mpr hu, hd⟩
  have hterm_right : ∀ (j : Fin (m - 1)) {y : ℝ}, p j + R ≤ y →
      jumpLayer W η δ eps c j (p j) y - plateauVal δ (c ⟨j.1, by omega⟩) =
        plateauVal δ (c ⟨j.1 + 1, by omega⟩) - plateauVal δ (c ⟨j.1, by omega⟩) ∧
      jumpLayerDeriv W η δ eps c j (p j) y = 0 := by
    intro j y hy
    obtain ⟨hu, hd⟩ := (jumpLayer_left_right hW hη hδ0 hδ1 heps hc01 hcalt j (p j) y).2 hy
    exact ⟨by rw [hu], hd⟩
  have htelescope : ∀ (hm : 0 < m) (n : ℕ) (hn : n ≤ m - 1),
      (if hm' : 0 < m then plateauVal δ (c ⟨0, hm'⟩) else 0) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) ↦ j.1 < n),
          (plateauVal δ (c ⟨j.1 + 1, by omega⟩) - plateauVal δ (c ⟨j.1, by omega⟩)) =
      plateauVal δ (c ⟨n, by omega⟩) := by
    intro hm n hn
    induction n with
    | zero =>
      have hemp : Finset.univ.filter (fun j : Fin (m - 1) ↦ j.1 < 0) = ∅ := by ext j; simp
      rw [hemp, Finset.sum_empty, add_zero, dite_eq_left_of_eq_true (eq_true hm)]
    | succ n' ih =>
      have hsplit : Finset.univ.filter (fun j : Fin (m - 1) ↦ j.1 < n' + 1) =
          insert ⟨n', by omega⟩ (Finset.univ.filter (fun j : Fin (m - 1) ↦ j.1 < n')) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih (by omega)
      linarith
  refine ⟨fun k y hy ↦ ?_, fun i y hL hR ↦ ?_⟩
  · have hm1_pos : 0 < m - 1 := Nat.zero_lt_of_lt k.2
    have hm : 0 < m := by omega
    have hderiv_eq : deriv (gluedProfile W η δ eps c p) y =
        ∑ j : Fin (m - 1), jumpLayerDeriv W η δ eps c j (p j) y :=
      (hasDerivAt_gluedProfile hW hη hδ0 hδ1 heps c p y).deriv
    have hsum_val : ∀ j : Fin (m - 1),
        jumpLayer W η δ eps c j (p j) y - plateauVal δ (c ⟨j.1, by omega⟩) =
        if j = k then
          jumpLayer W η δ eps c k (p k) y - plateauVal δ (c ⟨k.1, by omega⟩)
        else if j.1 < k.1 then
          plateauVal δ (c ⟨j.1 + 1, by omega⟩) - plateauVal δ (c ⟨j.1, by omega⟩)
        else
          0 := by
      intro j
      rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
      · have hne : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hlt
        simp only [hne, ↓reduceIte, hlt]
        have hstep := hp_sep ⟨j.1, by omega⟩
        have hj_eq : (⟨j.1, by omega⟩ : Fin (m - 1)) = j := by ext; rfl
        rw [hj_eq] at hstep
        have hle_pk : p ⟨j.1 + 1, by omega⟩ ≤ p k := hp_mono (Fin.mk_le_mk.mpr (by omega))
        exact (hterm_right j (by linarith [hy.1])).1
      · have heq' : j = k := Fin.ext heq
        subst heq'; simp only [↓reduceIte]
      · have hne : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hgt
        have hnot : ¬j.1 < k.1 := not_lt.mpr hgt.le
        simp only [hne, hnot, ↓reduceIte]
        have hstep := hp_sep ⟨k.1, by omega⟩
        have hk_eq : (⟨k.1, by omega⟩ : Fin (m - 1)) = k := by ext; rfl
        rw [hk_eq] at hstep
        have hle_pj : p ⟨k.1 + 1, by omega⟩ ≤ p j := hp_mono (Fin.mk_le_mk.mpr (by omega))
        exact (hterm_left j (by linarith [hy.2])).1
    have hsum_der : ∀ j : Fin (m - 1),
        jumpLayerDeriv W η δ eps c j (p j) y =
        if j = k then jumpLayerDeriv W η δ eps c k (p k) y else 0 := by
      intro j
      rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
      · have hne : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hlt
        simp only [hne, ↓reduceIte]
        have hstep := hp_sep ⟨j.1, by omega⟩
        have hj_eq : (⟨j.1, by omega⟩ : Fin (m - 1)) = j := by ext; rfl
        rw [hj_eq] at hstep
        have hle_pk : p ⟨j.1 + 1, by omega⟩ ≤ p k := hp_mono (Fin.mk_le_mk.mpr (by omega))
        exact (hterm_right j (by linarith [hy.1])).2
      · have heq' : j = k := Fin.ext heq
        subst heq'; simp only [↓reduceIte]
      · have hne : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hgt
        simp only [hne, ↓reduceIte]
        have hstep := hp_sep ⟨k.1, by omega⟩
        have hk_eq : (⟨k.1, by omega⟩ : Fin (m - 1)) = k := by ext; rfl
        rw [hk_eq] at hstep
        have hle_pj : p ⟨k.1 + 1, by omega⟩ ≤ p j := hp_mono (Fin.mk_le_mk.mpr (by omega))
        exact (hterm_left j (by linarith [hy.2])).2
    refine ⟨?_, ?_⟩
    · unfold gluedProfile
      rw [Finset.sum_congr rfl fun j _ ↦ hsum_val j,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [↓reduceIte]
      have herase_eq :
          (∑ j ∈ Finset.univ.erase k,
            if j = k then jumpLayer W η δ eps c k (p k) y - plateauVal δ (c ⟨k.1, by omega⟩)
            else if j.1 < k.1 then
              plateauVal δ (c ⟨j.1 + 1, by omega⟩) - plateauVal δ (c ⟨j.1, by omega⟩)
            else 0) =
          ∑ j ∈ Finset.univ.filter (fun x : Fin (m - 1) ↦ x.1 < k.1),
            (plateauVal δ (c ⟨j.1 + 1, by omega⟩) - plateauVal δ (c ⟨j.1, by omega⟩)) := by
        have hstep1 :
            (∑ j ∈ Finset.univ.erase k,
              if j = k then jumpLayer W η δ eps c k (p k) y - plateauVal δ (c ⟨k.1, by omega⟩)
              else if j.1 < k.1 then
                plateauVal δ (c ⟨j.1 + 1, by omega⟩) - plateauVal δ (c ⟨j.1, by omega⟩)
              else 0) =
            ∑ j ∈ Finset.univ.erase k,
              if j.1 < k.1 then
                plateauVal δ (c ⟨j.1 + 1, by omega⟩) - plateauVal δ (c ⟨j.1, by omega⟩)
              else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ k := (Finset.mem_erase.mp hj).1
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
        rw [hstep1, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
          ne_eq, Fin.ext_iff]
        constructor
        · rintro ⟨_, hlt⟩; exact hlt
        · intro hlt; exact ⟨by omega, hlt⟩
      rw [herase_eq]
      have htel := htelescope hm k.1 (Nat.le_of_lt k.2)
      linarith
    · rw [hderiv_eq, Finset.sum_congr rfl fun j _ ↦ hsum_der j,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [↓reduceIte]
      have hzero :
          (∑ j ∈ Finset.univ.erase k,
            if j = k then jumpLayerDeriv W η δ eps c k (p k) y else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ k := (Finset.mem_erase.mp hj).1
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
      rw [hzero, add_zero]
  · have hm : 0 < m := i.pos
    have hderiv_eq : deriv (gluedProfile W η δ eps c p) y =
        ∑ j : Fin (m - 1), jumpLayerDeriv W η δ eps c j (p j) y :=
      (hasDerivAt_gluedProfile hW hη hδ0 hδ1 heps c p y).deriv
    have hsum_val : ∀ j : Fin (m - 1),
        jumpLayer W η δ eps c j (p j) y - plateauVal δ (c ⟨j.1, by omega⟩) =
        if j.1 < i.1 then
          plateauVal δ (c ⟨j.1 + 1, by omega⟩) - plateauVal δ (c ⟨j.1, by omega⟩)
        else
          0 := by
      intro j
      by_cases hlt : j.1 < i.1
      · simp only [hlt, ↓reduceIte]
        have hi_pos : 0 < i.1 := by omega
        have hle_p : p j ≤ p ⟨i.1 - 1, by omega⟩ := hp_mono (Fin.mk_le_mk.mpr (by omega))
        exact (hterm_right j (by linarith [hL hi_pos])).1
      · simp only [hlt, ↓reduceIte]
        have hi_lt : i.1 < m - 1 := by omega
        have hle_p : p ⟨i.1, hi_lt⟩ ≤ p j := hp_mono (Fin.mk_le_mk.mpr (by omega))
        exact (hterm_left j (by linarith [hR hi_lt])).1
    have hsum_der : ∀ j : Fin (m - 1), jumpLayerDeriv W η δ eps c j (p j) y = 0 := by
      intro j
      by_cases hlt : j.1 < i.1
      · have hi_pos : 0 < i.1 := by omega
        have hle_p : p j ≤ p ⟨i.1 - 1, by omega⟩ := hp_mono (Fin.mk_le_mk.mpr (by omega))
        exact (hterm_right j (by linarith [hL hi_pos])).2
      · have hi_lt : i.1 < m - 1 := by omega
        have hle_p : p ⟨i.1, hi_lt⟩ ≤ p j := hp_mono (Fin.mk_le_mk.mpr (by omega))
        exact (hterm_left j (by linarith [hR hi_lt])).2
    refine ⟨?_, ?_⟩
    · unfold gluedProfile
      rw [Finset.sum_congr rfl fun j _ ↦ hsum_val j, ← Finset.sum_filter]
      exact htelescope hm i.1 (by omega)
    · rw [hderiv_eq]
      simp only [hsum_der, Finset.sum_const_zero]

/-- Dichotomy placing any `y : ℝ` either in a transition layer `[p_k - R, p_k + R]` or in an
interior plateau cell. -/
lemma exists_layer_or_cell {m : ℕ} (hm : 0 < m) (p : Fin (m - 1) → ℝ) (R y : ℝ) :
    (∃ k : Fin (m - 1), y ∈ Icc (p k - R) (p k + R)) ∨
    (∃ i : Fin m,
      (∀ (hi0 : 0 < i.1), p ⟨i.1 - 1, by omega⟩ + R ≤ y) ∧
      (∀ (him : i.1 < m - 1), y ≤ p ⟨i.1, him⟩ - R)) := by
  by_cases habove : ∃ k : Fin (m - 1), p k - R ≤ y
  · have hfin_set : (Finset.univ.filter (fun k : Fin (m - 1) ↦ p k - R ≤ y)).Nonempty := by
      obtain ⟨k, hk⟩ := habove
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ := Finset.max' _ hfin_set
    have hk₀_le : p k₀ - R ≤ y := (Finset.mem_filter.mp (Finset.max'_mem _ hfin_set)).2
    by_cases hin : y ≤ p k₀ + R
    · exact Or.inl ⟨k₀, hk₀_le, hin⟩
    · push Not at hin
      refine Or.inr ⟨(⟨k₀.1 + 1, by omega⟩ : Fin m), fun _ ↦ ?_, fun hk1 ↦ ?_⟩
      · have hidx : (⟨k₀.1 + 1 - 1, by omega⟩ : Fin (m - 1)) = k₀ := by ext; simp
        rw [hidx]; exact hin.le
      · by_contra hgt; push Not at hgt
        let k₁ : Fin (m - 1) := ⟨k₀.1 + 1, hk1⟩
        have hmem₁ : k₁ ∈ Finset.univ.filter (fun k : Fin (m - 1) ↦ p k - R ≤ y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hgt.le⟩
        have hle_max : k₁.1 ≤ k₀.1 := Finset.le_max' _ k₁ hmem₁
        dsimp [k₁] at hle_max
        omega
  · push Not at habove
    refine Or.inr ⟨(⟨0, hm⟩ : Fin m), fun hi0 ↦ absurd hi0 (by simp), fun him ↦ ?_⟩
    have hm1_pos : 0 < m - 1 := by omega
    exact (habove ⟨0, hm1_pos⟩).le

/-- Pointwise bounds `δ / 2 ≤ gluedProfile ≤ 1 - δ / 2`. -/
lemma gluedProfile_mem_Icc {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps)
    {m : ℕ} (hm : 0 < m) {c : Fin m → ℝ} (hc01 : ∀ i : Fin m, c i = 0 ∨ c i = 1)
    (hcalt : ∀ i : Fin (m - 1), c ⟨i.1, by omega⟩ ≠ c ⟨i.1 + 1, by omega⟩)
    {p : Fin (m - 1) → ℝ}
    (hp_sep : ∀ j : Fin (m - 2),
      p ⟨j.1, by omega⟩ + 2 * transHalfWidth W η δ eps < p ⟨j.1 + 1, by omega⟩) (y : ℝ) :
    δ / 2 ≤ gluedProfile W η δ eps c p y ∧ gluedProfile W η δ eps c p y ≤ 1 - δ / 2 := by
  have hgp := gluedProfile_cell_and_layer hW hη hδ0 hδ1 heps hc01 hcalt hp_sep
  rcases exists_layer_or_cell hm p (transHalfWidth W η δ eps) y with ⟨k, hk⟩ | ⟨i, hL, hR⟩
  · rw [(hgp.1 k hk).1]
    dsimp [jumpLayer]; split_ifs
    · exact transProfile_bounds hW hη hδ0 hδ1 heps _
    · exact transProfile_bounds hW hη hδ0 hδ1 heps _
  · rw [(hgp.2 i hL hR).1]
    dsimp [plateauVal]; split_ifs
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩

/-! ### Smooth Modica--Mortola Recovery Sequence (`exists_smooth_recovery_seq`) -/

/-- Existence of a `C¹(ℝ)` Modica--Mortola recovery sequence `u_n(y) ∈ [δ_n, 1 - δ_n] ⊂ (0, 1)`
with exact integral `∫_0^λ u_n(y) dy = 1`, pointwise convergence a.e. to `stepFun t c`, and
rescaled Modica--Mortola energy `limsup ≤ C_{W*} (m - 1)`. -/
theorem exists_smooth_recovery_seq {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    {lam : ℝ} (hlam : 1 ≤ lam) {m : ℕ} (hm : 0 < m)
    {t : Fin (m + 1) → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0) (htm : t (Fin.last m) = lam)
    {c : Fin m → ℝ} (hc01 : ∀ i : Fin m, c i = 0 ∨ c i = 1)
    (hcalt : ∀ i : Fin (m - 1), c ⟨i.1, by omega⟩ ≠ c ⟨i.1 + 1, by omega⟩)
    (hmean : ∑ i : Fin m, c i * (t i.succ - t i.castSucc) = 1)
    {eps : ℕ → ℝ} (heps_pos : ∀ n, 0 < eps n) (heps_lim : Tendsto eps atTop (𝓝 0)) :
    ∃ (uSeq : ℕ → ℝ → ℝ) (deltaSeq : ℕ → ℝ),
      (∀ n, ContDiff ℝ 1 (uSeq n)) ∧
      (∀ n, 0 < deltaSeq n ∧ deltaSeq n < 1 / 4) ∧
      (∀ n y, deltaSeq n ≤ uSeq n y ∧ uSeq n y ≤ 1) ∧
      (∀ n, (∫ y in (0 : ℝ)..lam, uSeq n y) = 1) ∧
      (∀ y ∈ Ioo 0 lam \ Set.range t,
        Tendsto (fun n ↦ uSeq n y) atTop (𝓝 (stepFun t c y))) ∧
      limsup (fun n ↦ ENNReal.ofReal (∫ y in (0 : ℝ)..lam,
        ((eps n / 2) * (deriv (uSeq n) y) ^ 2 +
          (1 / eps n) * inverseStoredEnergy W (uSeq n y)))) atTop ≤
        ((surfaceEnergyConst W * ((m - 1 : ℕ) : ℝ) : ℝ) : EReal) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  by_cases hm1 : m = 1
  · subst hm1
    have hc0_eq : c 0 = 1 := by
      rcases hc01 0 with h0 | h1
      · simp [h0] at hmean
      · exact h1
    have hlam_eq : lam = 1 := by
      have hlast : (0 : Fin 1).succ = Fin.last 1 := rfl
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        hc0_eq, one_mul, hlast, htm, Fin.castSucc_zero, ht0, sub_zero] at hmean
      exact hmean
    refine ⟨fun _ _ ↦ 1, fun _ ↦ 1 / 8, fun _ ↦ contDiff_const,
      fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
    · intro _; simp [hlam_eq]
    · intro y hy
      have hy_cell : y ∈ Ioo (t (0 : Fin 1).castSucc) (t (0 : Fin 1).succ) := by
        have hlast : (0 : Fin 1).succ = Fin.last 1 := rfl
        rw [Fin.castSucc_zero, ht0, hlast, htm]
        exact hy.1
      rw [stepFun_eq_of_mem_Ioo ht c 0 hy_cell, hc0_eq]
      exact tendsto_const_nhds
    · have hzero : (fun n ↦ ENNReal.ofReal (∫ y in (0 : ℝ)..lam,
          ((eps n / 2) * (deriv (fun _ : ℝ ↦ (1 : ℝ)) y) ^ 2 +
            (1 / eps n) * inverseStoredEnergy W 1))) = fun _ ↦ 0 := by
        ext n; rw [inverseStoredEnergy_one hW]; simp [deriv_const']
      rw [hzero, limsup_const]; simp
  · have hm2 : 2 ≤ m := by omega
    have hm1_pos : 0 < m - 1 := by omega
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero (m - 1) := ⟨hm1_pos.ne'⟩
    let etaSeq : ℕ → ℝ := fun n ↦ min ((eps n) ^ ((1 : ℝ) / 4)) (1 / 2)
    have heta_pos : ∀ n, 0 < etaSeq n := fun n ↦
      lt_min (Real.rpow_pos_of_pos (heps_pos n) _) (by norm_num)
    have heta_le : ∀ n, etaSeq n ≤ 1 / 2 := fun _ ↦ min_le_right _ _
    have heta_lim : Tendsto etaSeq atTop (𝓝 0) := by
      have hrpow : Tendsto (fun n ↦ (eps n) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) ^ ((1 : ℝ) / 4) = 0 := Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)
        rw [← h0]
        exact (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 4)
          (Or.inr (by norm_num))).tendsto.comp heps_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow
        (fun n ↦ (heta_pos n).le) (fun _ ↦ min_le_left _ _)
    have hex_delta : ∀ n, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧ δ ≤ etaSeq n ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ δ ∨ 1 - δ ≤ τ → inverseStoredEnergy W τ ≤ (eps n) ^ 2 := by
      intro n
      have heps2 : 0 < (eps n) ^ 2 := sq_pos_of_pos (heps_pos n)
      have hc0 := Metric.tendsto_nhdsWithin_nhds.mp
        (continuousOn_inverseStoredEnergy hW 0 (le_refl 0)) ((eps n) ^ 2) heps2
      have hc1 := Metric.tendsto_nhdsWithin_nhds.mp
        (continuousOn_inverseStoredEnergy hW 1 zero_le_one) ((eps n) ^ 2) heps2
      rw [inverseStoredEnergy_zero] at hc0
      rw [inverseStoredEnergy_one hW] at hc1
      obtain ⟨d₀, hd₀, hlim₀⟩ := hc0
      obtain ⟨d₁, hd₁, hlim₁⟩ := hc1
      let δ := min (min (d₀ / 2) (d₁ / 2)) (min (1 / 16) (etaSeq n))
      refine ⟨δ, ?_, ?_, ?_, fun τ hτ hside ↦ ?_⟩
      · exact lt_min (lt_min (half_pos hd₀) (half_pos hd₁)) (lt_min (by norm_num) (heta_pos n))
      · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · rcases hside with hL | hR
        · have hdist : dist τ 0 < d₀ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
            have hle_d0 : δ ≤ d₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
            linarith
          have hW_lt := hlim₀ hτ.1 hdist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (inverseStoredEnergy_nonneg hW τ)] at hW_lt
          exact hW_lt.le
        · have hdist : dist τ 1 < d₁ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub]
            have hle_d1 : δ ≤ d₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
            linarith
          have hW_lt := hlim₁ hτ.1 hdist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (inverseStoredEnergy_nonneg hW τ)] at hW_lt
          exact hW_lt.le
    choose delta0Seq hdelta0_pos hdelta0_lt hdelta0_eta hdelta0_W using hex_delta
    let r : ℝ := (1 / 4) * Finset.inf' Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun i : Fin m ↦ t i.succ - t i.castSucc)
    have hr_pos : 0 < r := by
      dsimp [r]
      refine mul_pos (by norm_num) ((Finset.lt_inf'_iff _).mpr fun i _ ↦ ?_)
      exact sub_pos.mpr (ht i.castSucc_lt_succ)
    have hr_cell : ∀ i : Fin m, 4 * r ≤ t i.succ - t i.castSucc := by
      intro i
      have hinf := Finset.inf'_le (fun j : Fin m ↦ t j.succ - t j.castSucc) (Finset.mem_univ i)
      dsimp [r]; linarith
    have hR_lim : Tendsto
        (fun n ↦ transHalfWidth W (etaSeq n) (delta0Seq n) (eps n)) atTop (𝓝 0) := by
      have hub : Tendsto (fun n ↦ eps n * (etaSeq n)⁻¹ * (1 / 2 + delta0Seq n)) atTop (𝓝 0) := by
        have h_prod : Tendsto (fun n ↦ eps n * (etaSeq n)⁻¹) atTop (𝓝 0) := by
          have h_le : ∀ n, eps n * (etaSeq n)⁻¹ ≤ max ((eps n) ^ ((3 : ℝ) / 4)) (2 * eps n) := by
            intro n
            dsimp [etaSeq]
            rcases le_total ((eps n) ^ ((1 : ℝ) / 4)) (1 / 2) with hmin | hmin
            · rw [min_eq_left hmin]
              refine le_trans (le_of_eq ?_) (le_max_left _ _)
              calc
                eps n * ((eps n) ^ ((1 : ℝ) / 4))⁻¹
                    = ((eps n) ^ ((3 : ℝ) / 4) * (eps n) ^ ((1 : ℝ) / 4)) *
                        ((eps n) ^ ((1 : ℝ) / 4))⁻¹ := by
                      congr 1; rw [← Real.rpow_add (heps_pos n)]; norm_num
                _ = (eps n) ^ ((3 : ℝ) / 4) :=
                      mul_inv_cancel_right₀ (a := (eps n) ^ ((3 : ℝ) / 4))
                        (Real.rpow_pos_of_pos (heps_pos n) _).ne'
            · rw [min_eq_right hmin]
              refine le_trans (le_of_eq ?_) (le_max_right _ _)
              ring
          have h34 : Tendsto (fun n ↦ (eps n) ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
            have h0 : (0 : ℝ) ^ ((3 : ℝ) / 4) = 0 :=
              Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)
            rw [← h0]
            exact (Real.continuousAt_rpow_const 0 ((3 : ℝ) / 4)
              (Or.inr (by norm_num))).tendsto.comp heps_lim
          have h2e : Tendsto (fun n ↦ 2 * eps n) atTop (𝓝 0) := by
            simpa using heps_lim.const_mul 2
          have hmax : Tendsto (fun n ↦ max ((eps n) ^ ((3 : ℝ) / 4)) (2 * eps n)) atTop (𝓝 0) := by
            simpa using h34.max h2e
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
            (fun n ↦ mul_nonneg (heps_pos n).le (inv_nonneg.mpr (heta_pos n).le)) h_le
        have h_bdd : Tendsto (fun n ↦ eps n * (etaSeq n)⁻¹ * 1) atTop (𝓝 0) := by
          simpa using h_prod.mul_const 1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_bdd
          (fun n ↦ by
            have := heps_pos n; have := heta_pos n; have := hdelta0_pos n; positivity)
          (fun n ↦ mul_le_mul_of_nonneg_left (by linarith [hdelta0_lt n])
            (mul_nonneg (heps_pos n).le (inv_nonneg.mpr (heta_pos n).le)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
        (fun n ↦ (transHalfWidth_pos hW (heta_pos n) (hdelta0_pos n) (heps_pos n)).le)
        (fun n ↦ transHalfWidth_le hW (heta_pos n) (hdelta0_pos n)
          (lt_trans (hdelta0_lt n) (by norm_num)) (heps_pos n))
    have hdelta0_lim : Tendsto delta0Seq atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds heta_lim
        (fun n ↦ (hdelta0_pos n).le) hdelta0_eta
    let pShift : ℝ → Fin (m - 1) → ℝ := fun s j ↦
      if j.1 = 0 then t 1 + s else t ⟨j.1 + 1, by omega⟩
    let uRaw : ℕ → ℝ → ℝ → ℝ := fun n s ↦
      gluedProfile W (etaSeq n) (delta0Seq n) (eps n) c (pShift s)
    have hp_sep : ∀ n s, s ∈ Icc (-r) r →
        transHalfWidth W (etaSeq n) (delta0Seq n) (eps n) < r / 2 →
        ∀ j : Fin (m - 2),
          pShift s ⟨j.1, by omega⟩ + 2 * transHalfWidth W (etaSeq n) (delta0Seq n) (eps n) <
            pShift s ⟨j.1 + 1, by omega⟩ := by
      intro n s hs hR j
      dsimp [pShift]
      split_ifs with h0
      · have hj_eq : (⟨j.1 + 1 + 1, by omega⟩ : Fin (m + 1)) = (⟨1, by omega⟩ : Fin m).succ :=
          Fin.ext (by simp [Fin.succ, h0])
        rw [hj_eq]
        have hc := hr_cell ⟨1, by omega⟩
        have h1_eq : (⟨1, by omega⟩ : Fin m).castSucc = 1 :=
          Fin.ext (by simp [Fin.castSucc, Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
        rw [h1_eq] at hc
        linarith [hs.2]
      · have hc := hr_cell ⟨j.1 + 1, by omega⟩
        have hcast_eq : (⟨j.1 + 1, by omega⟩ : Fin m).castSucc = ⟨j.1 + 1, by omega⟩ := rfl
        have hsucc_eq : (⟨j.1 + 1, by omega⟩ : Fin m).succ = ⟨j.1 + 1 + 1, by omega⟩ := rfl
        rw [hcast_eq, hsucc_eq] at hc; linarith
    have hint_step_Ioo : (∫ y in Ioo 0 lam, stepFun t c y) = 1 := by
      obtain ⟨_, heq_full⟩ := intervalIntegral_stepFun ht c m le_rfl
      have hfilt_all : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by
        ext i; simp
      rw [hfilt_all, hmean, ht0] at heq_full
      have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hlast_eq, htm, intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at heq_full
      exact heq_full
    have hdiff_abs_bound : ∀ n,
        transHalfWidth W (etaSeq n) (delta0Seq n) (eps n) < r / 2 →
        |(∫ y in (0 : ℝ)..lam, uRaw n 0 y) - 1| ≤
          lam * (delta0Seq n / 2) +
            ((m - 1 : ℕ) : ℝ) * (2 * transHalfWidth W (etaSeq n) (delta0Seq n) (eps n)) := by
      intro n hR
      set R := transHalfWidth W (etaSeq n) (delta0Seq n) (eps n)
      have hR_pos : 0 < R := transHalfWidth_pos hW (heta_pos n) (hdelta0_pos n) (heps_pos n)
      have hdelta_lt4 : delta0Seq n < 1 / 4 := lt_trans (hdelta0_lt n) (by norm_num)
      have hgp := gluedProfile_cell_and_layer hW (heta_pos n) (hdelta0_pos n) hdelta_lt4
        (heps_pos n) hc01 hcalt (hp_sep n 0 ⟨by linarith, hr_pos.le⟩ hR)
      have hp0_eq : ∀ j : Fin (m - 1), pShift 0 j = t ⟨j.1 + 1, by omega⟩ := by
        intro j; dsimp [pShift]; split_ifs with h0
        · rw [add_zero]; congr 1
          exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hm), h0])
        · rfl
      have hcont_u : Continuous (uRaw n 0) :=
        (contDiff_gluedProfile hW (heta_pos n) (hdelta0_pos n) hdelta_lt4
          (heps_pos n) c _).continuous
      have hu_int : IntegrableOn (uRaw n 0) (Ioo 0 lam) :=
        hcont_u.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hs_int : IntegrableOn (stepFun t c) (Ioo 0 lam) := by
        obtain ⟨hint_i, _⟩ := intervalIntegral_stepFun ht c m le_rfl
        have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
        rw [ht0, hlast_eq, htm, intervalIntegrable_iff_integrableOn_Ioc_of_le hlam0.le] at hint_i
        exact hint_i.mono_set Ioo_subset_Ioc_self
      let J : Set ℝ := ⋃ j ∈ (Finset.univ : Finset (Fin (m - 1))),
        Icc (t ⟨j.1 + 1, by omega⟩ - R) (t ⟨j.1 + 1, by omega⟩ + R)
      have hJ_meas : MeasurableSet J :=
        Finset.measurableSet_biUnion Finset.univ fun _ _ ↦ measurableSet_Icc
      have hvol_J : volume J ≤ ENNReal.ofReal (((m - 1 : ℕ) : ℝ) * (2 * R)) := by
        calc
          volume J ≤ ∑ j : Fin (m - 1),
              volume (Icc (t ⟨j.1 + 1, by omega⟩ - R) (t ⟨j.1 + 1, by omega⟩ + R)) :=
            measure_biUnion_finset_le _ _
          _ = ∑ _ : Fin (m - 1), ENNReal.ofReal (2 * R) := by
            congr 1; ext j; rw [Real.volume_Icc]; ring_nf
          _ = ((m - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * R) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = ENNReal.ofReal (((m - 1 : ℕ) : ℝ) * (2 * R)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hub_diff : ∀ y ∈ Ioo 0 lam, |uRaw n 0 y - stepFun t c y| ≤
          J.indicator (fun _ ↦ (1 : ℝ)) y + delta0Seq n / 2 := by
        intro y hy
        by_cases hyJ : y ∈ J
        · rw [Set.indicator_of_mem hyJ]
          have hu_bnd := gluedProfile_mem_Icc hW (heta_pos n) (hdelta0_pos n) hdelta_lt4
            (heps_pos n) hm hc01 hcalt (hp_sep n 0 ⟨by linarith, hr_pos.le⟩ hR) y
          have hs_bnd : 0 ≤ stepFun t c y ∧ stepFun t c y ≤ 1 := by
            rw [stepFun_def]
            split_ifs with hex
            · rcases hc01 hex.choose with hc0 | hc1
              · rw [hc0]; norm_num
              · rw [hc1]; norm_num
            · simp
          rw [abs_le]
          constructor <;> linarith [hdelta0_pos n, hdelta0_lt n, hu_bnd.1, hu_bnd.2]
        · rw [Set.indicator_of_notMem hyJ, zero_add]
          have hy_not_range : y ∉ Set.range t := by
            rintro ⟨j, rfl⟩
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
            · linarith [hy.1, ht0]
            · by_cases hk : k.1 = m - 1
              · have hlast : k.succ = Fin.last m := by ext; simp [Fin.last]; omega
                rw [hlast, htm] at hy; exact lt_irrefl _ hy.2
              · refine hyJ (Set.mem_biUnion (Finset.mem_univ ⟨k.1, by omega⟩) ⟨?_, ?_⟩)
                · simp [Fin.succ]; linarith [hR_pos]
                · simp [Fin.succ]; linarith [hR_pos]
          obtain ⟨i, hi⟩ := exists_cell_of_not_range ht (ht0 ▸ hy.1) (htm ▸ hy.2)
            (fun j hj ↦ hy_not_range ⟨j, hj.symm⟩)
          have hL : ∀ (hi0 : 0 < i.1), pShift 0 ⟨i.1 - 1, by omega⟩ + R ≤ y := by
            intro hi0
            rw [hp0_eq]
            have hidx_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = i.castSucc := by
              ext; simp [Fin.castSucc]; omega
            rw [hidx_eq]
            by_contra hlt; push Not at hlt
            refine hyJ (Set.mem_biUnion (x := (⟨i.1 - 1, by omega⟩ : Fin (m - 1)))
              (Finset.mem_univ _) ⟨?_, ?_⟩)
            · rw [hidx_eq]; linarith [hi.1]
            · rw [hidx_eq]; exact hlt.le
          have hR_bound : ∀ (him : i.1 < m - 1), y ≤ pShift 0 ⟨i.1, him⟩ - R := by
            intro him
            rw [hp0_eq]
            have hidx_eq : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) = i.succ := by
              ext; simp [Fin.succ]
            rw [hidx_eq]
            by_contra hgt; push Not at hgt
            refine hyJ (Set.mem_biUnion (x := (⟨i.1, him⟩ : Fin (m - 1)))
              (Finset.mem_univ _) ⟨?_, ?_⟩)
            · rw [hidx_eq]; exact hgt.le
            · rw [hidx_eq]; linarith [hi.2]
          dsimp [uRaw]
          rw [(hgp.2 i hL hR_bound).1, stepFun_eq_of_mem_Ioo ht c i hi]
          rcases hc01 i with h0 | h1
          · simp [plateauVal, h0, abs_of_pos (half_pos (hdelta0_pos n))]
          · simp [plateauVal, h1, abs_of_pos (half_pos (hdelta0_pos n))]
      rw [intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← hint_step_Ioo,
        ← integral_sub hu_int hs_int]
      have hJ_int_Ioo : IntegrableOn (J.indicator (fun _ ↦ (1 : ℝ))) (Ioo 0 lam) :=
        ((integrableOn_const (C := (1 : ℝ))
          (hs := (lt_of_le_of_lt hvol_J ENNReal.ofReal_lt_top).ne)).integrable_indicator
            hJ_meas).integrableOn
      calc
        |∫ y in Ioo 0 lam, (uRaw n 0 y - stepFun t c y)|
            ≤ ∫ y in Ioo 0 lam, |uRaw n 0 y - stepFun t c y| := abs_integral_le_integral_abs
        _ ≤ ∫ y in Ioo 0 lam, (J.indicator (fun _ ↦ (1 : ℝ)) y + delta0Seq n / 2) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (hJ_int_Ioo.add (integrableOn_const (hs := by simp))) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
              exact hub_diff y hy
        _ = (∫ y in Ioo 0 lam, J.indicator (fun _ ↦ (1 : ℝ)) y) +
              ∫ _ in Ioo 0 lam, (delta0Seq n / 2) :=
              integral_add hJ_int_Ioo (integrableOn_const (hs := by simp))
        _ ≤ ((m - 1 : ℕ) : ℝ) * (2 * R) + lam * (delta0Seq n / 2) := by
              rw [integral_indicator hJ_meas, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real, Measure.restrict_apply hJ_meas, setIntegral_const, smul_eq_mul,
                Measure.real, Real.volume_Ioo, sub_zero,
                ENNReal.toReal_ofReal hlam0.le]
              have hvol_le : (volume (J ∩ Ioo 0 lam)).toReal ≤
                  ((m - 1 : ℕ) : ℝ) * (2 * R) := by
                have h1 : volume (J ∩ Ioo 0 lam) ≤ volume J := measure_mono Set.inter_subset_left
                have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans hvol_J)
                rwa [ENNReal.toReal_ofReal (by positivity)] at h2
              linarith
        _ = lam * (delta0Seq n / 2) + ((m - 1 : ℕ) : ℝ) * (2 * R) := by ring
    have hmean0_lim : Tendsto (fun n ↦ ∫ y in (0 : ℝ)..lam, uRaw n 0 y) atTop (𝓝 1) := by
      have herr_lim : Tendsto (fun n ↦ lam * (delta0Seq n / 2) +
          ((m - 1 : ℕ) : ℝ) * (2 * transHalfWidth W (etaSeq n) (delta0Seq n) (eps n)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ lam * (delta0Seq n / 2)) atTop (𝓝 0) := by
          simpa using (hdelta0_lim.div_const 2).const_mul lam
        have h2 : Tendsto (fun n ↦ ((m - 1 : ℕ) : ℝ) *
            (2 * transHalfWidth W (etaSeq n) (delta0Seq n) (eps n))) atTop (𝓝 0) := by
          simpa using (hR_lim.const_mul 2).const_mul ((m - 1 : ℕ) : ℝ)
        simpa using h1.add h2
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [Metric.tendsto_nhds.mp hR_lim (r / 2) (half_pos hr_pos)] with n hR_dist
      have hR : transHalfWidth W (etaSeq n) (delta0Seq n) (eps n) < r / 2 := by
        rw [Real.dist_eq, sub_zero,
          abs_of_pos (transHalfWidth_pos hW (heta_pos n) (hdelta0_pos n) (heps_pos n))] at hR_dist
        exact hR_dist
      rw [Real.norm_eq_abs]
      exact hdiff_abs_bound n hR
    let a0 : ℕ → ℝ := fun n ↦ plateauVal (delta0Seq n) (c 0)
    let a1 : ℕ → ℝ := fun n ↦ plateauVal (delta0Seq n) (c 1)
    have ha_diff : ∀ n, |a0 n - a1 n| = 1 - delta0Seq n := by
      intro n
      have hne := hcalt 0
      have h0_eq : (⟨(0 : Fin (m - 1)).1, by omega⟩ : Fin m) = 0 := Fin.ext (by simp)
      have h1_eq : (⟨(0 : Fin (m - 1)).1 + 1, by omega⟩ : Fin m) = 1 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)])
      rw [h0_eq, h1_eq] at hne
      rcases hc01 0 with h0 | h1 <;> rcases hc01 1 with h0' | h1'
      · exact absurd (h0.trans h0'.symm) hne
      · dsimp [a0, a1, plateauVal]; rw [h0, h1']; simp only [↓reduceIte, one_ne_zero]
        rw [abs_of_nonpos (by linarith [hdelta0_lt n])]; ring
      · dsimp [a0, a1, plateauVal]; rw [h1, h0']; simp only [one_ne_zero, ↓reduceIte]
        rw [abs_of_nonneg (by linarith [hdelta0_lt n])]; ring
      · exact absurd (h1.trans h1'.symm) hne
    have ha_ne : ∀ n, a0 n - a1 n ≠ 0 := by
      intro n h0
      have := ha_diff n
      rw [h0, abs_zero] at this
      linarith [hdelta0_lt n]
    let sSeq : ℕ → ℝ := fun n ↦
      if transHalfWidth W (etaSeq n) (delta0Seq n) (eps n) < r / 2 ∧
          |(∫ y in (0 : ℝ)..lam, uRaw n 0 y) - 1| ≤ (7 / 8) * r then
        (1 - ∫ y in (0 : ℝ)..lam, uRaw n 0 y) / (a0 n - a1 n)
      else
        0
    have hsSeq_mem : ∀ n, sSeq n ∈ Icc (-r) r := by
      intro n
      dsimp [sSeq]
      split_ifs with hcond
      · rw [Set.mem_Icc, ← abs_le, abs_div, ha_diff n, abs_sub_comm]
        have hge78 : (7 : ℝ) / 8 ≤ 1 - delta0Seq n := by linarith [hdelta0_lt n]
        calc
          |(∫ y in (0 : ℝ)..lam, uRaw n 0 y) - 1| / (1 - delta0Seq n)
              ≤ ((7 / 8) * r) / (7 / 8) :=
                div_le_div₀ (by positivity) hcond.2 (by norm_num) hge78
          _ = r := by ring
      · exact ⟨by linarith, hr_pos.le⟩
    let uSeq : ℕ → ℝ → ℝ := fun n ↦
      if transHalfWidth W (etaSeq n) (delta0Seq n) (eps n) < r / 2 ∧
          |(∫ y in (0 : ℝ)..lam, uRaw n 0 y) - 1| ≤ (7 / 8) * r then
        uRaw n (sSeq n)
      else
        fun _ ↦ 1 / lam
    have hlam_gt1 : 1 < lam := by
      have hne := hcalt 0
      have h0_eq : (⟨(0 : Fin (m - 1)).1, by omega⟩ : Fin m) = 0 := Fin.ext (by simp)
      have h1_eq : (⟨(0 : Fin (m - 1)).1 + 1, by omega⟩ : Fin m) = 1 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)])
      rw [h0_eq, h1_eq] at hne
      have hsum_len : ∑ i : Fin m, (t i.succ - t i.castSucc) = lam := by
        have h1 := intervalIntegral_stepFun ht (fun _ ↦ 1) m le_rfl
        have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by
          ext i; simp
        have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
        have h2 := h1.2
        rw [hfilt, ht0, hlast_eq, htm] at h2
        simp only [one_mul] at h2
        have hconst : (∫ y in (0 : ℝ)..lam, stepFun t (fun _ ↦ (1 : ℝ)) y) = lam := by
          rw [intervalIntegral.integral_of_le hlam0.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          have hae_one : stepFun t (fun _ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Ioo 0 lam)]
              fun _ ↦ (1 : ℝ) := by
            have hcover : Ioo 0 lam ⊆
                (⋃ i : Fin m, Ioo (t i.castSucc) (t i.succ)) ∪ Set.range t := by
              intro y hy
              by_cases hmem : y ∈ Set.range t
              · exact Or.inr hmem
              · obtain ⟨i, hi⟩ := exists_cell_of_not_range ht (ht0 ▸ hy.1) (htm ▸ hy.2)
                  (fun j hj ↦ hmem ⟨j, hj.symm⟩)
                exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
            change ∀ᵐ y ∂volume.restrict (Ioo 0 lam), stepFun t (fun _ ↦ (1 : ℝ)) y = 1
            rw [ae_iff]
            have hnull_range : volume (Set.range t) = 0 :=
              (Set.countable_range t).measure_zero volume
            have hnull_u : volume.restrict
                ((⋃ i : Fin m, Ioo (t i.castSucc) (t i.succ)) ∪ Set.range t)
                {y | ¬stepFun t (fun _ ↦ (1 : ℝ)) y = 1} = 0 := by
              refine le_antisymm ((Measure.restrict_union_le _ _ _).trans ?_) bot_le
              rw [FunLike.coe_add, Pi.add_apply]
              have h1' : volume.restrict (⋃ i : Fin m, Ioo (t i.castSucc) (t i.succ))
                  {y | ¬stepFun t (fun _ ↦ (1 : ℝ)) y = 1} = 0 := by
                rw [Measure.restrict_apply' (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)]
                have hinter : {y | ¬stepFun t (fun _ ↦ (1 : ℝ)) y = 1} ∩
                    ⋃ i : Fin m, Ioo (t i.castSucc) (t i.succ) =
                    ⋃ i ∈ (Finset.univ : Finset (Fin m)),
                      ({y | ¬stepFun t (fun _ ↦ (1 : ℝ)) y = 1} ∩
                        Ioo (t i.castSucc) (t i.succ)) := by
                  ext y; simp
                rw [hinter]
                refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) bot_le
                refine Finset.sum_nonpos fun i _ ↦ ?_
                refine le_of_eq ?_
                rw [← Measure.restrict_apply' measurableSet_Ioo, ← ae_iff]
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
                exact stepFun_eq_of_mem_Ioo ht (fun _ ↦ 1) i hy
              have h2' : volume.restrict (Set.range t)
                  {y | ¬stepFun t (fun _ ↦ (1 : ℝ)) y = 1} = 0 :=
                Measure.restrict_zero_set hnull_range ▸ rfl
              rw [h1', h2', add_zero]
            exact le_antisymm ((Measure.restrict_mono hcover le_rfl _).trans hnull_u.le) bot_le
          rw [integral_congr_ae hae_one, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hlam0.le]
        linarith
      have hstrict : ∑ i : Fin m, c i * (t i.succ - t i.castSucc) <
          ∑ i : Fin m, (t i.succ - t i.castSucc) := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ?_
        · rcases hc01 i with h0 | h1
          · rw [h0, zero_mul]; exact sub_nonneg.mpr (ht.monotone i.castSucc_le_succ)
          · rw [h1, one_mul]
        · rcases hc01 0 with h0 | h1
          · refine ⟨0, Finset.mem_univ 0, ?_⟩
            rw [h0, zero_mul]
            exact sub_pos.mpr (ht (0 : Fin m).castSucc_lt_succ)
          · have hc1_0 : c 1 = 0 := by
              rcases hc01 1 with h10 | h11
              · exact h10
              · exact absurd (h1.trans h11.symm) hne
            refine ⟨1, Finset.mem_univ 1, ?_⟩
            rw [hc1_0, zero_mul]
            exact sub_pos.mpr (ht (1 : Fin m).castSucc_lt_succ)
      linarith
    let deltaSeq : ℕ → ℝ := fun n ↦
      min (delta0Seq n / 2) (min (1 / (2 * lam)) ((1 - 1 / lam) / 2))
    have hdelta_pos : ∀ n, 0 < deltaSeq n := by
      intro n
      have h1 : 0 < 1 / (2 * lam) := by positivity
      have h2 : 0 < (1 - 1 / lam) / 2 := by
        have : 1 / lam < 1 := (div_lt_one hlam0).mpr hlam_gt1
        linarith
      exact lt_min (half_pos (hdelta0_pos n)) (lt_min h1 h2)
    have hdelta_lt4 : ∀ n, deltaSeq n < 1 / 4 := fun n ↦
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hdelta0_lt n])
    have hev_good : ∀ᶠ n in atTop,
        transHalfWidth W (etaSeq n) (delta0Seq n) (eps n) < r / 2 ∧
        |(∫ y in (0 : ℝ)..lam, uRaw n 0 y) - 1| ≤ (7 / 8) * r := by
      filter_upwards [Metric.tendsto_nhds.mp hR_lim (r / 2) (half_pos hr_pos),
        Metric.tendsto_nhds.mp hmean0_lim ((7 / 8) * r) (by positivity)] with n hR_d hm_d
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, sub_zero,
          abs_of_pos (transHalfWidth_pos hW (heta_pos n) (hdelta0_pos n) (heps_pos n))] at hR_d
        exact hR_d
      · rw [Real.dist_eq] at hm_d
        exact hm_d.le
    have hsSeq_lim : Tendsto sSeq atTop (𝓝 0) := by
      have hnum : Tendsto (fun n ↦ (1 - ∫ y in (0 : ℝ)..lam, uRaw n 0 y) / (a0 n - a1 n))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [Metric.tendsto_nhds.mp hmean0_lim ((7 / 8) * ε) (by positivity)] with n hn
        rw [Real.dist_eq, sub_zero, abs_div, ha_diff n]
        have hge78 : (7 : ℝ) / 8 ≤ 1 - delta0Seq n := by linarith [hdelta0_lt n]
        have hnum_lt : |1 - ∫ y in (0 : ℝ)..lam, uRaw n 0 y| < (7 / 8) * ε := by
          rw [abs_sub_comm]; simpa [Real.dist_eq] using hn
        calc
          |1 - ∫ y in (0 : ℝ)..lam, uRaw n 0 y| / (1 - delta0Seq n)
              ≤ |1 - ∫ y in (0 : ℝ)..lam, uRaw n 0 y| / (7 / 8) :=
                div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hge78
          _ < ((7 / 8) * ε) / (7 / 8) :=
                div_lt_div_of_pos_right hnum_lt (by norm_num)
          _ = ε := by ring
      refine hnum.congr' ?_
      filter_upwards [hev_good] with n hgood
      dsimp [sSeq]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hgood h]
    refine ⟨uSeq, deltaSeq, ?_, fun n ↦ ⟨hdelta_pos n, hdelta_lt4 n⟩, ?_, ?_, ?_, ?_⟩
    · intro n
      dsimp [uSeq]
      split_ifs
      · have hd4 : delta0Seq n < 1 / 4 := lt_trans (hdelta0_lt n) (by norm_num)
        exact contDiff_gluedProfile hW (heta_pos n) (hdelta0_pos n) hd4 (heps_pos n) c _
      · exact contDiff_const
    · intro n y
      dsimp [uSeq]
      split_ifs with hcond
      · have hd4 : delta0Seq n < 1 / 4 := lt_trans (hdelta0_lt n) (by norm_num)
        have hbnd := gluedProfile_mem_Icc hW (heta_pos n) (hdelta0_pos n) hd4
          (heps_pos n) hm hc01 hcalt (hp_sep n (sSeq n) (hsSeq_mem n) hcond.1) y
        have hd_le : deltaSeq n ≤ delta0Seq n / 2 := min_le_left _ _
        exact ⟨hd_le.trans hbnd.1, hbnd.2.trans (by linarith [hdelta0_pos n])⟩
      · have hd_le1 : deltaSeq n ≤ 1 / (2 * lam) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hd_le2 : deltaSeq n ≤ (1 - 1 / lam) / 2 :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hpos1 : 0 < 1 / lam := one_div_pos.mpr hlam0
        have hlt1 : 1 / lam < 1 := (div_lt_one hlam0).mpr hlam_gt1
        refine ⟨?_, ?_⟩
        · have : 1 / (2 * lam) ≤ 1 / lam := by
            rw [div_le_div_iff₀ (by positivity) hlam0]; linarith
          linarith
        · linarith
    · intro n
      dsimp [uSeq]
      split_ifs with hcond
      · have hd4 : delta0Seq n < 1 / 4 := lt_trans (hdelta0_lt n) (by norm_num)
        have hcont0 : Continuous (uRaw n 0) :=
          (contDiff_gluedProfile hW (heta_pos n) (hdelta0_pos n) hd4 (heps_pos n) c _).continuous
        have hcontS : Continuous (uRaw n (sSeq n)) :=
          (contDiff_gluedProfile hW (heta_pos n) (hdelta0_pos n) hd4 (heps_pos n) c _).continuous
        set R := transHalfWidth W (etaSeq n) (delta0Seq n) (eps n)
        let G : ℝ → ℝ := fun z ↦
          jumpLayer W (etaSeq n) (delta0Seq n) (eps n) c 0 0 z - a0 n
        have hG_cont : Continuous G := by
          by_cases hc0 : c ⟨(0 : Fin (m - 1)).1, by omega⟩ = 0
          · simp only [G, jumpLayer, hc0, ↓reduceIte]
            exact ((contDiff_transProfile hW (heta_pos n) (hdelta0_pos n) hd4
              (heps_pos n)).continuous.comp' (continuous_id.sub continuous_const)).sub
              continuous_const
          · simp only [G, jumpLayer, hc0, ↓reduceIte]
            exact ((contDiff_transProfile hW (heta_pos n) (hdelta0_pos n) hd4
              (heps_pos n)).continuous.comp' (continuous_const.sub continuous_id)).sub
              continuous_const
        have hG_left : ∀ z ≤ -R, G z = 0 := by
          intro z hz
          have h1 := (jumpLayer_left_right hW (heta_pos n) (hdelta0_pos n) hd4
            (heps_pos n) hc01 hcalt 0 0 z).1 (by linarith)
          have h0_eq : (⟨(0 : Fin (m - 1)).1, by omega⟩ : Fin m) = 0 := Fin.ext (by simp)
          rw [h0_eq] at h1
          dsimp [G, a0]; rw [h1.1, sub_self]
        have hG_right : ∀ z, R ≤ z → G z = a1 n - a0 n := by
          intro z hz
          have h1 := (jumpLayer_left_right hW (heta_pos n) (hdelta0_pos n) hd4
            (heps_pos n) hc01 hcalt 0 0 z).2 (by linarith)
          dsimp [G, a0, a1]
          have h1_eq : (⟨(0 : Fin (m - 1)).1 + 1, by omega⟩ : Fin m) = 1 :=
            Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)])
          rw [h1_eq] at h1
          rw [h1.1]
        have hdiff_pt : ∀ y, uRaw n (sSeq n) y - uRaw n 0 y =
            G (y - (t 1 + sSeq n)) - G (y - t 1) := by
          intro y
          dsimp [uRaw, gluedProfile, G, a0]
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          have hzero_other : ∀ j ∈ Finset.univ, j ≠ (0 : Fin (m - 1)) →
              (jumpLayer W (etaSeq n) (delta0Seq n) (eps n) c j (pShift (sSeq n) j) y -
                plateauVal (delta0Seq n) (c ⟨j.1, by omega⟩)) -
              (jumpLayer W (etaSeq n) (delta0Seq n) (eps n) c j (pShift 0 j) y -
                plateauVal (delta0Seq n) (c ⟨j.1, by omega⟩)) = 0 := by
            intro j _ hj
            have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
            simp only [pShift, hj0, ↓reduceIte, sub_self]
          rw [Finset.sum_eq_single 0 hzero_other (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [pShift, Fin.val_zero, ↓reduceIte, sub_zero, jumpLayer]
          split_ifs <;> ring_nf
        have hs_mem := hsSeq_mem n
        have ht1_ge : 4 * r ≤ t 1 := by
          have hc := hr_cell 0
          have h1_eq : (0 : Fin m).succ = 1 :=
            Fin.ext (by simp [Fin.succ, Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
          rw [Fin.castSucc_zero, ht0, sub_zero, h1_eq] at hc
          exact hc
        have hlam_t1_ge : 4 * r ≤ lam - t 1 := by
          have hc := hr_cell 1
          have h1_eq : (1 : Fin m).castSucc = 1 :=
            Fin.ext (by simp [Fin.castSucc, Nat.mod_eq_of_lt (by omega : 1 < m),
              Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
          have h2_le : t (1 : Fin m).succ ≤ lam := htm ▸ ht.monotone (Fin.le_last _)
          rw [h1_eq] at hc
          linarith
        have hshift_int : ∀ s ∈ Icc (-r) r,
            (∫ y in (0 : ℝ)..lam, G (y - (t 1 + s))) =
              (∫ z in (-R)..R, G z) + (lam - t 1 - s - R) * (a1 n - a0 n) := by
          intro s hs
          rw [intervalIntegral.integral_comp_sub_right G (t 1 + s), zero_sub]
          have h_left_le : -(t 1 + s) ≤ -R := by linarith [hs.1, hcond.1]
          have h_right_ge : R ≤ lam - (t 1 + s) := by linarith [hs.2, hcond.1]
          have hs1 := intervalIntegral.integral_add_adjacent_intervals
            (hG_cont.intervalIntegrable (μ := volume) (-(t 1 + s)) (-R))
            (hG_cont.intervalIntegrable (μ := volume) (-R) (lam - (t 1 + s)))
          have hs2 := intervalIntegral.integral_add_adjacent_intervals
            (hG_cont.intervalIntegrable (μ := volume) (-R) R)
            (hG_cont.intervalIntegrable (μ := volume) R (lam - (t 1 + s)))
          have hintL : (∫ z in (-(t 1 + s))..(-R), G z) = 0 := by
            rw [intervalIntegral.integral_congr (fun z hz ↦ ?_), intervalIntegral.integral_zero]
            rw [uIcc_of_le h_left_le] at hz
            exact hG_left z hz.2
          have hintR : (∫ z in R..(lam - (t 1 + s)), G z) =
              (lam - t 1 - s - R) * (a1 n - a0 n) := by
            rw [intervalIntegral.integral_congr (fun z hz ↦
              hG_right z ((uIcc_of_le h_right_ge ▸ hz).1)),
              intervalIntegral.integral_const, smul_eq_mul]
            ring
          linarith
        have hint_shift_s : IntervalIntegrable (fun x ↦ G (x - (t 1 + sSeq n))) volume 0 lam :=
          (hG_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 lam
        have hint_shift_0 : IntervalIntegrable (fun x ↦ G (x - t 1)) volume 0 lam :=
          (hG_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 lam
        have hsub_int : (∫ y in (0 : ℝ)..lam, uRaw n (sSeq n) y) -
            (∫ y in (0 : ℝ)..lam, uRaw n 0 y) = sSeq n * (a0 n - a1 n) := by
          rw [← intervalIntegral.integral_sub (hcontS.intervalIntegrable 0 lam)
            (hcont0.intervalIntegrable 0 lam)]
          simp_rw [hdiff_pt]
          rw [intervalIntegral.integral_sub hint_shift_s hint_shift_0,
            hshift_int (sSeq n) hs_mem]
          have h0_eq : (∫ y in (0 : ℝ)..lam, G (y - t 1)) =
              ∫ y in (0 : ℝ)..lam, G (y - (t 1 + 0)) := by simp
          rw [h0_eq, hshift_int 0 ⟨by linarith, hr_pos.le⟩]
          ring
        have hs_def : sSeq n = (1 - ∫ y in (0 : ℝ)..lam, uRaw n 0 y) / (a0 n - a1 n) := by
          dsimp [sSeq]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        conv at hsub_int => rhs; rw [hs_def, div_mul_cancel₀ _ (ha_ne n)]
        linarith
      · simp [hlam0.ne']
    · intro y hy
      obtain ⟨i, hi⟩ := exists_cell_of_not_range ht (ht0 ▸ hy.1.1) (htm ▸ hy.1.2)
        (fun j hj ↦ hy.2 ⟨j, hj.symm⟩)
      rw [stepFun_eq_of_mem_Ioo ht c i hi]
      let δy : ℝ := min (y - t i.castSucc) (t i.succ - y)
      have hδy_pos : 0 < δy := lt_min (sub_pos.mpr hi.1) (sub_pos.mpr hi.2)
      have hev_eq : ∀ᶠ n in atTop, uSeq n y = plateauVal (delta0Seq n) (c i) := by
        filter_upwards [hev_good,
          Metric.tendsto_nhds.mp hR_lim (δy / 4) (by positivity),
          Metric.tendsto_nhds.mp hsSeq_lim (δy / 4) (by positivity)] with n hgood hR_d hs_d
        have hR_lt : transHalfWidth W (etaSeq n) (delta0Seq n) (eps n) < δy / 4 := by
          rw [Real.dist_eq, sub_zero,
            abs_of_pos (transHalfWidth_pos hW (heta_pos n) (hdelta0_pos n) (heps_pos n))] at hR_d
          exact hR_d
        have hs_abs : |sSeq n| < δy / 4 := by simpa [Real.dist_eq] using hs_d
        have hs_bounds := abs_lt.mp hs_abs
        dsimp [uSeq]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hgood h]
        have hd4 : delta0Seq n < 1 / 4 := lt_trans (hdelta0_lt n) (by norm_num)
        have hgp := gluedProfile_cell_and_layer hW (heta_pos n) (hdelta0_pos n) hd4
          (heps_pos n) hc01 hcalt (hp_sep n (sSeq n) (hsSeq_mem n) hgood.1)
        set R := transHalfWidth W (etaSeq n) (delta0Seq n) (eps n)
        have hL : ∀ (hi0 : 0 < i.1), pShift (sSeq n) ⟨i.1 - 1, by omega⟩ + R ≤ y := by
          intro hi0
          have hδy_le : δy ≤ y - t i.castSucc := min_le_left _ _
          dsimp [pShift]
          split_ifs with h0
          · have hi_eq : (1 : Fin (m + 1)) = i.castSucc :=
              Fin.ext (by simp [Fin.castSucc, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]; omega)
            rw [hi_eq]; linarith
          · have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = i.castSucc := by
              ext; simp [Fin.castSucc]; omega
            rw [hi_eq]; linarith
        have hR_b : ∀ (him : i.1 < m - 1), y ≤ pShift (sSeq n) ⟨i.1, him⟩ - R := by
          intro him
          have hδy_le : δy ≤ t i.succ - y := min_le_right _ _
          dsimp [pShift]
          split_ifs with h0
          · have hi_eq : (1 : Fin (m + 1)) = i.succ :=
              Fin.ext (by simp [Fin.succ, Nat.mod_eq_of_lt (by omega : 1 < m + 1), h0])
            rw [hi_eq]; linarith
          · have hi_eq : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) = i.succ := by ext; simp [Fin.succ]
            rw [hi_eq]; linarith
        exact (hgp.2 i hL hR_b).1
      have hplat_lim : Tendsto (fun n ↦ plateauVal (delta0Seq n) (c i)) atTop (𝓝 (c i)) := by
        rcases hc01 i with h0 | h1
        · dsimp [plateauVal]; simp only [h0, ↓reduceIte]
          simpa using hdelta0_lim.div_const 2
        · dsimp [plateauVal]; simp only [h1, one_ne_zero, ↓reduceIte]
          simpa using tendsto_const_nhds.sub (hdelta0_lim.div_const 2)
      exact hplat_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)
    · let B : ℕ → ℝ := fun n ↦
        ((m - 1 : ℕ) : ℝ) * ((∫ τ in (0 : ℝ)..1, regIntegrand W (etaSeq n) τ) +
          (delta0Seq n / 2) * (regIntegrand W (etaSeq n) (delta0Seq n) +
            regIntegrand W (etaSeq n) (1 - delta0Seq n)) +
          2 * transHalfWidth W (etaSeq n) (delta0Seq n) (eps n) * eps n) + lam * eps n
      have hB_lim : Tendsto B atTop (𝓝 (surfaceEnergyConst W * ((m - 1 : ℕ) : ℝ))) := by
        have hdom_int : Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..1, regIntegrand W (etaSeq n) τ)
            atTop (𝓝 (surfaceEnergyConst W)) := by
          rw [surfaceEnergyConst_def]
          refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
            (bound := fun _ ↦ regIntegrand W (1 / 2) 1 +
              Real.sqrt (2 * (sSup (inverseStoredEnergy W '' Icc 0 1)) + 1))
            ?_ ?_ intervalIntegrable_const ?_
          · exact Eventually.of_forall fun n ↦
              (continuous_regIntegrand hW (etaSeq n)).aestronglyMeasurable
          · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun τ hτ ↦ ?_
            rw [uIoc_of_le zero_le_one] at hτ
            rw [Real.norm_eq_abs, abs_of_pos (regIntegrand_pos hW (heta_pos n) τ)]
            have hle_sup : inverseStoredEnergy W (max τ 0) ≤
                sSup (inverseStoredEnergy W '' Icc 0 1) := by
              rw [max_eq_left hτ.1.le]
              refine le_csSup ((isCompact_Icc.image_of_continuousOn
                ((continuousOn_inverseStoredEnergy hW).mono Icc_subset_Ici_self)).bddAbove)
                ⟨τ, ⟨hτ.1.le, hτ.2⟩, rfl⟩
            have hreg_le : regIntegrand W (etaSeq n) τ ≤
                Real.sqrt (2 * sSup (inverseStoredEnergy W '' Icc 0 1) + 1) := by
              rw [regIntegrand_def]
              refine Real.sqrt_le_sqrt ?_
              have hη1 : (etaSeq n) ^ 2 ≤ 1 := by
                have := heta_pos n; have := heta_le n; nlinarith
              linarith
            linarith [regIntegrand_pos hW (by norm_num : (0 : ℝ) < 1 / 2) 1]
          · refine Eventually.of_forall fun τ hτ ↦ ?_
            rw [uIoc_of_le zero_le_one] at hτ
            simp_rw [regIntegrand_def, max_eq_left hτ.1.le]
            have hsq_lim : Tendsto (fun n ↦ 2 * inverseStoredEnergy W τ + (etaSeq n) ^ 2)
                atTop (𝓝 (2 * inverseStoredEnergy W τ)) := by
              have h0 : Tendsto (fun n ↦ (etaSeq n) ^ 2) atTop (𝓝 0) := by
                simpa using heta_lim.pow 2
              simpa using tendsto_const_nhds.add h0
            exact (Real.continuous_sqrt.tendsto _).comp hsq_lim
        have h_err1 : Tendsto (fun n ↦ (delta0Seq n / 2) *
            (regIntegrand W (etaSeq n) (delta0Seq n) +
              regIntegrand W (etaSeq n) (1 - delta0Seq n))) atTop (𝓝 0) := by
          have hbnd : ∀ n, |(delta0Seq n / 2) *
              (regIntegrand W (etaSeq n) (delta0Seq n) +
                regIntegrand W (etaSeq n) (1 - delta0Seq n))| ≤
              (delta0Seq n / 2) * (2 * Real.sqrt (2 * (eps n) ^ 2 + 1)) := by
            intro n
            have h0_pos : 0 < delta0Seq n / 2 := half_pos (hdelta0_pos n)
            have hr1 : regIntegrand W (etaSeq n) (delta0Seq n) ≤
                Real.sqrt (2 * (eps n) ^ 2 + 1) := by
              rw [regIntegrand_def, max_eq_left (hdelta0_pos n).le]
              refine Real.sqrt_le_sqrt ?_
              have hW1 := hdelta0_W n (delta0Seq n) ⟨(hdelta0_pos n).le, by linarith [hdelta0_lt n]⟩
                (Or.inl le_rfl)
              have hη1 : (etaSeq n) ^ 2 ≤ 1 := by
                have := heta_pos n; have := heta_le n; nlinarith
              linarith
            have hr2 : regIntegrand W (etaSeq n) (1 - delta0Seq n) ≤
                Real.sqrt (2 * (eps n) ^ 2 + 1) := by
              rw [regIntegrand_def, max_eq_left (by linarith [hdelta0_lt n])]
              refine Real.sqrt_le_sqrt ?_
              have hW2 := hdelta0_W n (1 - delta0Seq n)
                ⟨by linarith [hdelta0_lt n], by linarith [hdelta0_pos n]⟩ (Or.inr le_rfl)
              have hη1 : (etaSeq n) ^ 2 ≤ 1 := by
                have := heta_pos n; have := heta_le n; nlinarith
              linarith
            rw [abs_of_nonneg (mul_nonneg h0_pos.le
              (add_nonneg (regIntegrand_pos hW (heta_pos n) _).le
                (regIntegrand_pos hW (heta_pos n) _).le))]
            nlinarith
          have hub_lim : Tendsto (fun n ↦ (delta0Seq n / 2) *
              (2 * Real.sqrt (2 * (eps n) ^ 2 + 1))) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n ↦ delta0Seq n / 2) atTop (𝓝 0) := by
              simpa using hdelta0_lim.div_const 2
            have h2 : Tendsto (fun n ↦ 2 * Real.sqrt (2 * (eps n) ^ 2 + 1)) atTop (𝓝 2) := by
              have h3 : Tendsto (fun n ↦ 2 * (eps n) ^ 2 + 1) atTop (𝓝 1) := by
                simpa using (heps_lim.pow 2 |>.const_mul 2).add tendsto_const_nhds
              simpa using ((Real.continuous_sqrt.tendsto 1).comp h3).const_mul 2
            simpa using h1.mul h2
          rw [tendsto_zero_iff_norm_tendsto_zero]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_lim
            (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs, abs_div] using hbnd n)
        have h_err2 : Tendsto (fun n ↦
            2 * transHalfWidth W (etaSeq n) (delta0Seq n) (eps n) * eps n) atTop (𝓝 0) := by
          simpa using (hR_lim.const_mul 2).mul heps_lim
        have h_err3 : Tendsto (fun n ↦ lam * eps n) atTop (𝓝 0) := by
          simpa using heps_lim.const_mul lam
        have htot : Tendsto B atTop (𝓝 (((m - 1 : ℕ) : ℝ) * (surfaceEnergyConst W + 0 + 0) + 0)) :=
          (((hdom_int.add h_err1).add h_err2).const_mul ((m - 1 : ℕ) : ℝ)).add h_err3
        convert htot using 2
        ring
      have hev_le : ∀ᶠ n in atTop,
          ENNReal.ofReal (∫ y in (0 : ℝ)..lam,
            ((eps n / 2) * (deriv (uSeq n) y) ^ 2 +
              (1 / eps n) * inverseStoredEnergy W (uSeq n y))) ≤
          ENNReal.ofReal (B n) := by
        filter_upwards [hev_good] with n hgood
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [uSeq]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hgood h]
        have hd4 : delta0Seq n < 1 / 4 := lt_trans (hdelta0_lt n) (by norm_num)
        set R := transHalfWidth W (etaSeq n) (delta0Seq n) (eps n)
        have hgp := gluedProfile_cell_and_layer hW (heta_pos n) (hdelta0_pos n) hd4
          (heps_pos n) hc01 hcalt (hp_sep n (sSeq n) (hsSeq_mem n) hgood.1)
        let E : ℝ → ℝ := fun y ↦ (eps n / 2) * (deriv (uRaw n (sSeq n)) y) ^ 2 +
          (1 / eps n) * inverseStoredEnergy W (uRaw n (sSeq n) y)
        have hE_cont : Continuous E := by
          have hderiv_cont : Continuous (deriv (uRaw n (sSeq n))) :=
            (contDiff_one_iff_deriv.mp
              (contDiff_gluedProfile hW (heta_pos n) (hdelta0_pos n) hd4 (heps_pos n) c _)).2
          refine ((continuous_const.mul (hderiv_cont.pow 2)).add (continuous_const.mul ?_))
          exact (continuousOn_inverseStoredEnergy hW).comp_continuous
            (contDiff_gluedProfile hW (heta_pos n) (hdelta0_pos n) hd4 (heps_pos n) c _).continuous
            (fun y ↦ le_trans (half_pos (hdelta0_pos n)).le
              (gluedProfile_mem_Icc hW (heta_pos n) (hdelta0_pos n) hd4 (heps_pos n)
                hm hc01 hcalt (hp_sep n (sSeq n) (hsSeq_mem n) hgood.1) y).1)
        let L : Set ℝ := ⋃ k ∈ (Finset.univ : Finset (Fin (m - 1))),
          Icc (pShift (sSeq n) k - R) (pShift (sSeq n) k + R)
        have hL_sub : L ⊆ Ioo 0 lam := by
          refine Set.iUnion₂_subset fun k _ y hy ↦ ?_
          have hs_mem := hsSeq_mem n
          have hk_ge : 2 * r ≤ pShift (sSeq n) k - r := by
            dsimp [pShift]; split_ifs with h0
            · have hc := hr_cell 0
              have h1_eq : (0 : Fin m).succ = 1 :=
                Fin.ext (by simp [Fin.succ, Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
              rw [Fin.castSucc_zero, ht0, sub_zero, h1_eq] at hc; linarith [hs_mem.1]
            · have hc := hr_cell ⟨k.1, by omega⟩
              have hc0 := hr_cell 0
              have h1_eq : (0 : Fin m).succ = 1 :=
                Fin.ext (by simp [Fin.succ, Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
              rw [Fin.castSucc_zero, ht0, sub_zero, h1_eq] at hc0
              have ht1_le : t 1 ≤ t (⟨k.1, by omega⟩ : Fin m).castSucc :=
                ht.monotone (Fin.le_iff_val_le_val.mpr
                  (by simp [Fin.castSucc, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]; omega))
              have hsucc_eq : (⟨k.1, by omega⟩ : Fin m).succ = ⟨k.1 + 1, by omega⟩ := rfl
              rw [hsucc_eq] at hc; linarith
          have hk_le : pShift (sSeq n) k + r ≤ lam := by
            dsimp [pShift]; split_ifs with h0
            · have hc := hr_cell 1
              have h1_eq : (1 : Fin m).castSucc = 1 :=
                Fin.ext (by simp [Fin.castSucc, Nat.mod_eq_of_lt (by omega : 1 < m),
                  Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
              have h2_le : t (1 : Fin m).succ ≤ lam := htm ▸ ht.monotone (Fin.le_last _)
              rw [h1_eq] at hc; linarith [hs_mem.2]
            · have hc := hr_cell ⟨k.1 + 1, by omega⟩
              have hcast_eq : (⟨k.1 + 1, by omega⟩ : Fin m).castSucc = ⟨k.1 + 1, by omega⟩ := rfl
              have hlast_le : t (⟨k.1 + 1, by omega⟩ : Fin m).succ ≤ lam :=
                htm ▸ ht.monotone (Fin.le_last _)
              rw [hcast_eq] at hc; linarith
          exact ⟨by linarith [hy.1, hgood.1], by linarith [hy.2, hgood.1]⟩
        have hE_nonneg : ∀ y, 0 ≤ E y := fun y ↦ by
          dsimp [E]
          exact add_nonneg (mul_nonneg (half_pos (heps_pos n)).le (sq_nonneg _))
            (mul_nonneg (one_div_nonneg.mpr (heps_pos n).le) (inverseStoredEnergy_nonneg hW _))
        have hpt_bound : ∀ y ∈ Ioo 0 lam, E y ≤
            eps n + ∑ k : Fin (m - 1),
              (Icc (pShift (sSeq n) k - R) (pShift (sSeq n) k + R)).indicator E y := by
          intro y hy
          by_cases hyL : y ∈ L
          · obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp hyL
            have h1 : E y = (Icc (pShift (sSeq n) k - R) (pShift (sSeq n) k + R)).indicator E y :=
              (Set.indicator_of_mem hk E).symm
            have h2 : (Icc (pShift (sSeq n) k - R) (pShift (sSeq n) k + R)).indicator E y ≤
                ∑ j : Fin (m - 1),
                  (Icc (pShift (sSeq n) j - R) (pShift (sSeq n) j + R)).indicator E y :=
              Finset.single_le_sum
                (f := fun j : Fin (m - 1) ↦
                  (Icc (pShift (sSeq n) j - R) (pShift (sSeq n) j + R)).indicator E y)
                (fun j _ ↦ Set.indicator_nonneg (fun z _ ↦ hE_nonneg z) y)
                (Finset.mem_univ k)
            linarith [heps_pos n]
          · have hnot_k : ∀ k : Fin (m - 1),
                y ∉ Icc (pShift (sSeq n) k - R) (pShift (sSeq n) k + R) :=
              fun k hk ↦ hyL (Set.mem_biUnion (Finset.mem_univ k) hk)
            rcases exists_layer_or_cell hm (pShift (sSeq n)) R y with ⟨k, hk⟩ | ⟨i, hL, hR_b⟩
            · exact absurd hk (hnot_k k)
            · obtain ⟨hu_eq, hd_eq⟩ := hgp.2 i hL hR_b
              have hW_le : inverseStoredEnergy W (uRaw n (sSeq n) y) ≤ (eps n) ^ 2 := by
                dsimp [uRaw] at hu_eq ⊢
                rw [hu_eq]
                dsimp [plateauVal]; split_ifs
                · exact hdelta0_W n (delta0Seq n / 2) ⟨by linarith [hdelta0_pos n],
                    by linarith [hdelta0_lt n]⟩ (Or.inl (by linarith [hdelta0_pos n]))
                · exact hdelta0_W n (1 - delta0Seq n / 2) ⟨by linarith [hdelta0_lt n],
                    by linarith [hdelta0_pos n]⟩ (Or.inr (by linarith [hdelta0_pos n]))
              have hE_le_eps : E y ≤ eps n := by
                dsimp [E]; rw [hd_eq]
                calc
                  (eps n / 2) * 0 ^ 2 + (1 / eps n) * inverseStoredEnergy W (uRaw n (sSeq n) y)
                      ≤ (1 / eps n) * (eps n) ^ 2 := by
                        nlinarith [one_div_nonneg.mpr (heps_pos n).le]
                  _ = eps n := by field_simp [(heps_pos n).ne']
              have hsum_nonneg : 0 ≤ ∑ k : Fin (m - 1),
                  (Icc (pShift (sSeq n) k - R) (pShift (sSeq n) k + R)).indicator E y :=
                Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun z _ ↦ hE_nonneg z) y
              linarith
        have hR_pos_n : 0 < R := transHalfWidth_pos hW (heta_pos n) (hdelta0_pos n) (heps_pos n)
        have hlayer_int : ∀ k : Fin (m - 1),
            (∫ y in Ioo 0 lam,
              (Icc (pShift (sSeq n) k - R) (pShift (sSeq n) k + R)).indicator E y) ≤
            (∫ τ in (0 : ℝ)..1, regIntegrand W (etaSeq n) τ) +
              (delta0Seq n / 2) * (regIntegrand W (etaSeq n) (delta0Seq n) +
                regIntegrand W (etaSeq n) (1 - delta0Seq n)) + 2 * R * eps n := by
          intro k
          set pk := pShift (sSeq n) k
          have hsub_k : Icc (pk - R) (pk + R) ⊆ Ioo 0 lam :=
            Subset.trans
              (Set.subset_biUnion_of_mem
                (u := fun j : Fin (m - 1) ↦ Icc (pShift (sSeq n) j - R) (pShift (sSeq n) j + R))
                (Finset.mem_univ k))
              hL_sub
          rw [integral_indicator measurableSet_Icc,
            Measure.restrict_restrict measurableSet_Icc,
            Set.inter_eq_left.mpr hsub_k,
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith [hR_pos_n])]
          have hcongr : ∫ y in (pk - R)..(pk + R), E y =
              ∫ y in (-R)..R,
                ((eps n / 2) * (transProfileDeriv W (etaSeq n) (delta0Seq n) (eps n) y) ^ 2 +
                (1 / eps n) *
                  inverseStoredEnergy W (transProfile W (etaSeq n) (delta0Seq n) (eps n) y)) := by
            have hpt_k : ∀ y ∈ uIcc (pk - R) (pk + R), E y =
                (eps n / 2) * (jumpLayerDeriv W (etaSeq n) (delta0Seq n) (eps n) c k pk y) ^ 2 +
                (1 / eps n) * inverseStoredEnergy W
                  (jumpLayer W (etaSeq n) (delta0Seq n) (eps n) c k pk y) := by
              intro y hy
              rw [uIcc_of_le (by linarith [hR_pos_n])] at hy
              obtain ⟨hu_k, hd_k⟩ := hgp.1 k hy
              dsimp [E, uRaw]; rw [hu_k, hd_k]
            rw [intervalIntegral.integral_congr hpt_k]
            dsimp [jumpLayer, jumpLayerDeriv]
            split_ifs
            · rw [intervalIntegral.integral_comp_sub_right
                (fun z ↦
                  (eps n / 2) * (transProfileDeriv W (etaSeq n) (delta0Seq n) (eps n) z) ^ 2 +
                  (1 / eps n) *
                    inverseStoredEnergy W (transProfile W (etaSeq n) (delta0Seq n) (eps n) z)) pk]
              ring_nf
            · simp only [neg_sq]
              rw [intervalIntegral.integral_comp_sub_left
                (fun z ↦
                  (eps n / 2) * (transProfileDeriv W (etaSeq n) (delta0Seq n) (eps n) z) ^ 2 +
                  (1 / eps n) *
                    inverseStoredEnergy W (transProfile W (etaSeq n) (delta0Seq n) (eps n) z)) pk]
              ring_nf
          rw [hcongr]
          exact transProfile_energy_le hW (heta_pos n) (hdelta0_pos n) hd4
            (heps_pos n) (hdelta0_W n)
        rw [intervalIntegral.integral_of_le hlam0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hint_sum : IntegrableOn (fun y ↦ eps n + ∑ k : Fin (m - 1),
            (Icc (pShift (sSeq n) k - R) (pShift (sSeq n) k + R)).indicator E y) (Ioo 0 lam) := by
          refine (integrableOn_const (hs := by simp [Real.volume_Ioo])).add ?_
          refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
          exact (hE_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator
            measurableSet_Icc
        calc
          ∫ y in Ioo 0 lam, E y
              ≤ ∫ y in Ioo 0 lam, (eps n + ∑ k : Fin (m - 1),
                  (Icc (pShift (sSeq n) k - R) (pShift (sSeq n) k + R)).indicator E y) :=
                integral_mono_of_nonneg (ae_of_all _ hE_nonneg) hint_sum
                  (ae_restrict_of_forall_mem measurableSet_Ioo hpt_bound)
          _ = (∫ _ in Ioo 0 lam, eps n) + ∑ k : Fin (m - 1),
                (∫ y in Ioo 0 lam,
                  (Icc (pShift (sSeq n) k - R) (pShift (sSeq n) k + R)).indicator E y) := by
                rw [integral_add (integrableOn_const (hs := by simp [Real.volume_Ioo]))
                  (integrable_finsetSum Finset.univ fun k _ ↦
                    (hE_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator
                      measurableSet_Icc),
                  integral_finsetSum Finset.univ fun k _ ↦
                    (hE_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator
                      measurableSet_Icc]
          _ ≤ lam * eps n + ∑ _ : Fin (m - 1),
                ((∫ τ in (0 : ℝ)..1, regIntegrand W (etaSeq n) τ) +
                  (delta0Seq n / 2) * (regIntegrand W (etaSeq n) (delta0Seq n) +
                    regIntegrand W (etaSeq n) (1 - delta0Seq n)) + 2 * R * eps n) := by
                refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ hlayer_int k)
                rw [setIntegral_const, smul_eq_mul, Measure.real,
                  Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hlam0.le]
          _ = B n := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, B]
                ring
      have h1 : Tendsto (fun n ↦ ENNReal.ofReal (B n)) atTop
          (𝓝 (ENNReal.ofReal (surfaceEnergyConst W * ((m - 1 : ℕ) : ℝ)))) :=
        ENNReal.tendsto_ofReal hB_lim
      have h_ennreal_le : limsup (fun n ↦ ENNReal.ofReal (∫ y in (0 : ℝ)..lam,
          ((eps n / 2) * (deriv (uSeq n) y) ^ 2 +
            (1 / eps n) * inverseStoredEnergy W (uSeq n y)))) atTop ≤
          ENNReal.ofReal (surfaceEnergyConst W * ((m - 1 : ℕ) : ℝ)) :=
        (limsup_le_limsup hev_le).trans_eq h1.limsup_eq
      have h_ereal_le := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h_ennreal_le
      rwa [EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg (surfaceEnergyConst_pos hW).le (Nat.cast_nonneg _))] at h_ereal_le

end Papers.arxiv_2403_00838
