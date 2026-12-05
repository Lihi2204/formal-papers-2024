module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2412_11319.HigherOrderBounds
public import TauCeti.Computability.AutomaticSequence

import PaperLib.Computability.AutomaticSequence.Basic
import PaperLib.Computability.AutomaticSequence.Decimation

/-!
# Higher-Order Meta-Fibonacci Sequences: Automaticity and Witness

This module completes the formalization of Section 7 of Miska, Sobolewski, and Ulas
(`arXiv:2412.11319v2`, Theorem 7.5 `\label{higher_order}`): `k`-automaticity of the order-`r`
consecutive ratio sequences under bounded reset gaps and the post-reset ramp condition, failure of
`k`-automaticity for the post-reset jump sequence `postResetJumpSeq`, and the repaired `r = 3`
non-trivial witness `higherOrderWitnessSeq`.

## Main declarations

* `isAutomatic_higherOrderRatRatio`, `isAutomatic_higherOrderRatRatio_of_ramp`: `k`-automaticity of
  `higherOrderRatRatio r u` under bounded barrier/ramp reset gaps.
* `isAutomatic_projRatioSeq_higherOrderMetaFib`,
  `isAutomatic_projRatioSeq_higherOrderMetaFib_of_ramp`: `k`-automaticity of
  `projRatioSeq (higherOrderMetaFib r a u)` for any `a : Fin r → ℤ`.
* `not_isAutomatic_higherOrderRatRatio_postResetJumpSeq`: failure of `k`-automaticity for
  `postResetJumpSeq` (`r = 3`, `c = 5`) at every `k ≥ 1`.
* `higherOrderWitnessSeq`, `higherOrder_repaired_witness_r3`: joint non-vacuity witness at `r = 3`,
  `c = 4` satisfying non-overlap, the post-reset ramp bound, `#𝒱 ≤ 5`, and `k`-automaticity.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 7
  `\label{sec:comments}`, Theorem 7.5 (`\label{higher_order}`, lines 659–674).

## Formalization notes

In `arXiv:2412.11319v2` Theorem 7.5 (`\label{higher_order}`, lines 659–674), the post-reset ramp
condition $u^{(r)}_{m + r + t} \le t$ ($1 \le t \le r - 2$) is also necessary for `v2`
$k$-automaticity (line 673), as shown by `not_isAutomatic_higherOrderRatRatio_postResetJumpSeq`
(see `Papers/arxiv_2412_11319/README.md`, `## Formalization Notes`).
-/

public section

open scoped OnePoint

namespace Papers.arxiv_2412_11319

open TauCeti

/-! ### Automaticity transfer and post-reset jump counterexample -/

private lemma isAutomatic_fin_tuple {k m : ℕ} [NeZero k] {Δ : Type*} {f : Fin m → ℕ → Δ}
    (hf : ∀ i : Fin m, IsAutomatic k (f i)) :
    IsAutomatic k (fun n (i : Fin m) ↦ f i n) := by
  induction m with
  | zero =>
    rw [show (fun n (i : Fin 0) ↦ f i n) = fun _ ↦ Fin.elim0 from
      funext fun _ ↦ funext fun i ↦ Fin.elim0 i]
    exact isAutomatic_const Fin.elim0
  | succ m ih =>
    have hmap := (ih (fun i ↦ hf i.castSucc) |>.prodMk (hf (Fin.last m))).map
      (fun p : (Fin m → Δ) × Δ ↦ Fin.snoc (α := fun _ ↦ Δ) p.1 p.2)
    have heq : (fun n ↦ Fin.snoc (α := fun _ ↦ Δ) (fun i : Fin m ↦ f i.castSucc n)
        (f (Fin.last m) n)) = (fun n (i : Fin (m + 1)) ↦ f i n) :=
      funext fun _ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
    rwa [heq] at hmap

private def isLocalBarrierReset (r : ℕ) {L : ℕ} (w : Fin L → Fin r) (i : ℕ) : Prop :=
  ∃ (h0 : 0 < r) (_ : i + (2 * r - 2) < L) (hi : i + r < L),
    (∀ j : Fin r, w ⟨i + j.1, by omega⟩ = j) ∧
      w ⟨i + r, hi⟩ = ⟨0, h0⟩ ∧
      ∀ t : ℕ, (_ : 1 ≤ t) → (_ : t ≤ r - 2) → (w ⟨i + r + t, by omega⟩ : ℕ) ≤ t

private lemma clampWordSeq_add_r_eq {r : ℕ} (hr : 2 ≤ r) {u : ℕ → Fin r} {m K : ℕ}
    (hramp : ∀ t ∈ Set.Icc 1 (r - 2), (u (m + r + t) : ℕ) ≤ t)
    (w : Fin K → Fin r) (hw : ∀ i : Fin K, w i = u (m + r + 1 + i.1)) :
    ∀ t : ℕ, 1 ≤ t → t ≤ K → u (m + r + t) = clampWordSeq r (by omega) K w (r + t) := by
  intro t ht1 htK
  have hcond : r + 1 ≤ r + t ∧ r + t - (r + 1) < K := by omega
  have hval_le : (u (m + r + t)).1 ≤ t := by
    by_cases htr : t ≤ r - 2
    · exact hramp t ⟨ht1, htr⟩
    · have := (u (m + r + t)).2; omega
  have hw_eq : w ⟨r + t - (r + 1), hcond.2⟩ = u (m + r + t) := by
    rw [hw]; dsimp only; congr 1; omega
  simp only [clampWordSeq_def, dite_eq_left hcond]
  rw [hw_eq, show r + t - r = t by omega, ite_eq_left hval_le]

private lemma exists_localBarrierReset_window {r c : ℕ} (hr : 2 ≤ r) (_hc : 0 < c)
    {u : ℕ → Fin r} (hgaps : HasBoundedGaps (higherOrderBarrierResetSet r u) c) :
    ∃ m₀ ∈ higherOrderBarrierResetSet r u, r ≤ m₀ ∧ ∀ n : ℕ,
      ∃ j : Fin c,
        isLocalBarrierReset r
          (fun i : Fin (c + max (2 * r - 2) c + 1) ↦ u (n + m₀ + 1 + i.1)) j.1 := by
  obtain ⟨hinf, hbound⟩ := (hasBoundedGaps_iff _ _).mp hgaps
  obtain ⟨m₀, hm₀_mem, hm₀_gt⟩ := hinf.exists_gt (r - 1)
  have hm₀_r : r ≤ m₀ := by omega
  refine ⟨m₀, hm₀_mem, hm₀_r, fun n ↦ ?_⟩
  obtain ⟨idx, hle, hlt⟩ :=
    exists_nth_interval hinf (zero_mem_higherOrderBarrierResetSet r u) (n + m₀ + c)
  set m := Nat.nth (· ∈ higherOrderBarrierResetSet r u) idx
  have hm_mem := Nat.nth_mem_of_infinite hinf idx; have hm_bound := hbound idx
  have hm_r : r ≤ m := hm₀_r.trans (Nat.le_nth_of_lt_nth_succ (by omega) hm₀_mem)
  rcases (mem_higherOrderBarrierResetSet_iff r u m).mp hm_mem with ⟨hu_i, ⟨h0, hur⟩, hramp⟩ | hm0
  · refine ⟨⟨m - (n + m₀ + 1), by omega⟩, h0, by omega, by omega, ?_, ?_, ?_⟩
    · exact fun j ↦ by
        simpa [show n + m₀ + 1 + (m - (n + m₀ + 1) + j.1) = m + j.1 by omega] using hu_i j
    · simpa [show n + m₀ + 1 + (m - (n + m₀ + 1) + r) = m + r by omega] using hur
    · exact fun t ht1 htr ↦ by
        simpa [show n + m₀ + 1 + (m - (n + m₀ + 1) + r + t) = m + r + t by omega] using
          hramp t ⟨ht1, htr⟩
  · omega

private noncomputable def evalHigherOrderRatWindow {r c : ℕ} (hr : 2 ≤ r)
    (w : Fin (c + max (2 * r - 2) c + 1) → Fin r) : HigherOrderRatField r := by
  classical
  exact if hex : ∃ j : Fin c, isLocalBarrierReset r w j.1 then
    let p := hex.choose; let s := c - 1 - p.1
    if hsr : s < r - 1 then 1
    else let d := s - (r - 1); higherOrderRatRatio r
      (clampWordSeq r (by omega) d (fun i : Fin d ↦ w ⟨p.1 + r + 1 + i.1, by
        have := p.2; have := i.2; dsimp [s, d] at *; omega⟩)) (r - 1 + d)
  else 1

/-- If `higherOrderBarrierResetSet r u` has bounded gaps `≤ c` (`0 < c`) and `u` is
`k`-automatic (`[NeZero k]`), then `higherOrderRatRatio r u` is `k`-automatic. -/
theorem isAutomatic_higherOrderRatRatio {r c k : ℕ} [NeZero k] (hr : 2 ≤ r) (hc : 0 < c)
    {u : ℕ → Fin r} (hgaps : HasBoundedGaps (higherOrderBarrierResetSet r u) c)
    (hu : IsAutomatic k u) : IsAutomatic k (higherOrderRatRatio r u) := by
  classical
  obtain ⟨m₀, _, hm₀_r, hloc⟩ := exists_localBarrierReset_window hr hc hgaps
  let L := c + max (2 * r - 2) c + 1
  let W : ℕ → Fin L → Fin r := fun n i ↦ u (n + m₀ + 1 + i.1)
  have hW : IsAutomatic k W := isAutomatic_fin_tuple fun i ↦ by
    simpa [W, Nat.add_assoc] using hu.comp_add_right (m₀ + 1 + i.1)
  suffices heq : ∀ n : ℕ,
      higherOrderRatRatio r u (n + (m₀ + c)) = evalHigherOrderRatWindow hr (W n) by
    rw [← isAutomatic_comp_add_right_iff (m₀ + c)]
    simpa [funext heq] using hW.map (evalHigherOrderRatWindow hr)
  intro n; have hex := hloc n
  rw [evalHigherOrderRatWindow, dite_eq_left hex]; dsimp only
  let p := hex.choose; obtain ⟨h0, _, _, hp_init, hp_r, hp_ramp⟩ := hex.choose_spec
  let m' := n + m₀ + 1 + p.1; have hm'_r : r ≤ m' := by omega
  have hu_init : ∀ i : Fin r, u (m' + i.1) = i := fun i ↦ by
    simpa [W, m', p, add_assoc] using hp_init i
  have hu_r : u (m' + r) = ⟨0, h0⟩ := by simpa [W, m', p, add_assoc] using hp_r
  have hu_ramp : ∀ t ∈ Set.Icc 1 (r - 2), (u (m' + r + t) : ℕ) ≤ t := fun t ht ↦ by
    simpa [W, m', p, add_assoc] using hp_ramp t ht.1 ht.2
  have hm'_mem : m' ∈ higherOrderResetSet r u :=
    (mem_higherOrderResetSet_iff r u m').mpr (Or.inl ⟨hu_init, h0, hu_r⟩)
  obtain ⟨hwin_one, hwin_sum⟩ := higherOrderRatRatio_reset_window hr u (Or.inr ⟨hm'_r, hm'_mem⟩)
  let s := c - 1 - p.1
  have hn'_eq : n + (m₀ + c) = m' + s := by have := p.2; dsimp [m', s]; omega
  rw [hn'_eq]; by_cases hsr : s < r - 1
  · rw [dite_eq_left hsr]; exact hwin_one s hsr
  · rw [dite_eq_right hsr]; let d := s - (r - 1)
    let w_sub : Fin d → Fin r := fun i ↦
      W n ⟨p.1 + r + 1 + i.1, by have := p.2; have := i.2; dsimp [s, d] at *; omega⟩
    have hzero_win := higherOrderRatRatio_reset_window hr (clampWordSeq r (by omega) d w_sub)
      (Or.inl rfl)
    have heq := higherOrderRatRatio_add_eq_of_eq_on hr
      (u₁ := u) (u₂ := clampWordSeq r (by omega) d w_sub) (m₁ := m') (m₂ := 0) (K := d)
      (fun i hi ↦ by
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hi' | rfl
        · rw [hwin_one i hi', hzero_win.1 i hi']
        · rw [hwin_sum, hzero_win.2])
      (fun t ht1 htr _ ↦ hu_ramp t ⟨ht1, htr⟩)
      (fun t ht1 htd ↦ by
        simpa [zero_add] using clampWordSeq_add_r_eq hr hu_ramp w_sub
          (fun i ↦ by dsimp [w_sub, W, m']; congr 1; omega) t ht1 htd)
      (r - 1 + d) (by omega)
    rw [zero_add] at heq; rw [show s = r - 1 + d by omega, heq]

/-- Automaticity transfer for `higherOrderRatRatio` phrased on `higherOrderResetSet r u` when all
resets satisfy the post-reset ramp condition `u_{m + r + t} ≤ t` (`1 ≤ t ≤ r - 2`). -/
theorem isAutomatic_higherOrderRatRatio_of_ramp {r c k : ℕ} [NeZero k] (hr : 2 ≤ r) (hc : 0 < c)
    {u : ℕ → Fin r} (hgaps : HasBoundedGaps (higherOrderResetSet r u) c)
    (hramp : ∀ m ∈ higherOrderResetSet r u, ∀ t ∈ Set.Icc 1 (r - 2), (u (m + r + t) : ℕ) ≤ t)
    (hu : IsAutomatic k u) : IsAutomatic k (higherOrderRatRatio r u) := by
  rw [← higherOrderBarrierResetSet_eq_of_ramp r u hramp] at hgaps
  exact isAutomatic_higherOrderRatRatio hr hc hgaps hu

private lemma higherOrderMetaFib_eq_zero_of_barrierReset_eq_zero {R : Type*} [CommRing R]
    {r : ℕ} (hr : 2 ≤ r) (a : Fin r → R) {u : ℕ → Fin r} {m : ℕ}
    (hm : r ≤ m) (hmem : m ∈ higherOrderBarrierResetSet r u)
    (hzero : higherOrderMetaFib r a u m = 0) :
    ∀ n : ℕ, m ≤ n → higherOrderMetaFib r a u n = 0 := by
  rcases (mem_higherOrderBarrierResetSet_iff r u m).mp hmem with ⟨hu_i, ⟨h0, hur⟩, hramp⟩ | rfl
  · suffices ∀ s : ℕ, higherOrderMetaFib r a u (m + s) = 0 by
      intro n hn; rw [← Nat.add_sub_of_le hn]; exact this (n - m)
    intro s; induction s using Nat.strongRecOn with
    | ind s ih =>
      rcases lt_trichotomy s r with hlt | rfl | hgt
      · obtain ⟨_, hconst⟩ := higherOrderMetaFib_reset_eq a u hm hu_i; rw [hconst ⟨s, hlt⟩, hzero]
      · rw [higherOrderMetaFib_reset_add_r h0 a u hm hu_i hur, hzero, mul_zero]
      · have hε : (u (m + s)).1 ≤ s - r := by
          by_cases htr : s - r ≤ r - 2
          · simpa [show m + r + (s - r) = m + s by omega] using hramp (s - r) ⟨by omega, htr⟩
          · have := (u (m + s)).2; omega
        rw [higherOrderMetaFib_of_gt a u (by omega)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj := j.2
        rw [show m + s - (j.1 + 1) - (u (m + s)).1 = m + (s - (j.1 + 1) - (u (m + s)).1) by omega,
          ih _ (by omega), mul_zero]
  · omega

private lemma higherOrderMetaFib_add_eq_mul_of_eq_on {R : Type*} [CommRing R] {r : ℕ}
    (hr : 2 ≤ r) (a : Fin r → R) {u₁ u₂ : ℕ → Fin r} {m K : ℕ}
    (hm : r ≤ m) (hu₁_reset : ∀ i : Fin r, u₁ (m + i.1) = i)
    (hu₁_r : u₁ (m + r) = ⟨0, by omega⟩)
    (hramp₁ : ∀ t : ℕ, 1 ≤ t → t ≤ r - 2 → t ≤ K → (u₁ (m + r + t) : ℕ) ≤ t)
    (hshift : ∀ t : ℕ, 1 ≤ t → t ≤ K → u₁ (m + r + t) = u₂ (r + t)) :
    ∀ s ≤ r + K,
      higherOrderMetaFib r a u₁ (m + s) =
        higherOrderMetaFib r a u₁ m * higherOrderMetaFib r a u₂ s := by
  intro s hs; induction s using Nat.strongRecOn with
  | ind s ih =>
    rcases lt_trichotomy s r with hlt | rfl | hgt
    · obtain ⟨_, hconst⟩ := higherOrderMetaFib_reset_eq a u₁ hm hu₁_reset
      rw [hconst ⟨s, hlt⟩, higherOrderMetaFib_of_lt a u₂ hlt, mul_one]
    · rw [higherOrderMetaFib_reset_add_r (by omega) a u₁ hm hu₁_reset hu₁_r,
        higherOrderMetaFib_self, mul_comm]
    · have ht1 : 1 ≤ s - r := by omega
      have htK : s - r ≤ K := by omega
      have hu_eq : u₁ (m + s) = u₂ s := by
        simpa [show m + r + (s - r) = m + s by omega, show r + (s - r) = s by omega] using
          hshift (s - r) ht1 htK
      have hε : (u₁ (m + s)).1 ≤ s - r := by
        by_cases htr : s - r ≤ r - 2
        · simpa [show m + r + (s - r) = m + s by omega] using hramp₁ (s - r) ht1 htr htK
        · have := (u₁ (m + s)).2; omega
      rw [higherOrderMetaFib_of_gt a u₁ (by omega), higherOrderMetaFib_of_gt a u₂ hgt,
        Finset.mul_sum, ← hu_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := j.2
      rw [show m + s - (j.1 + 1) - (u₁ (m + s)).1 = m + (s - (j.1 + 1) - (u₁ (m + s)).1) by omega,
        ih _ (by omega) (by omega)]; ring

private lemma projRatioSeq_add_mul_left {f g : ℕ → ℤ} {c : ℤ} (hc : c ≠ 0) {m j : ℕ}
    (hf0 : f (m + j) = c * g j) (hf1 : f (m + (j + 1)) = c * g (j + 1)) :
    projRatioSeq f (m + j) = projRatioSeq g j := by
  rw [projRatioSeq_def, projRatioSeq_def, show m + j + 1 = m + (j + 1) by omega, hf0, hf1]
  by_cases hg0 : g j = 0
  · simp [hg0, hc]
  · have hcg0 : c * g j ≠ 0 := mul_ne_zero hc hg0
    simp only [hcg0, hg0, ↓reduceIte]; congr 1; push_cast
    exact mul_div_mul_left _ _ (Int.cast_ne_zero.mpr hc)

private noncomputable def evalHigherOrderProjWindow {r c : ℕ} (hr : 2 ≤ r) (a : Fin r → ℤ)
    (w : Fin (c + max (2 * r - 2) c + 1) → Fin r) : OnePoint ℝ := by
  classical
  exact if hex : ∃ j : Fin c, isLocalBarrierReset r w j.1 then
    let p := hex.choose; let j' := c - 1 - p.1; let K := j' + 1 - r
    let w_sub : Fin K → Fin r := fun i ↦
      w ⟨p.1 + r + 1 + i.1, by have := p.2; have := i.2; dsimp [j', K] at *; omega⟩
    projRatioSeq (higherOrderMetaFib r a (clampWordSeq r (by omega) K w_sub)) j'
  else ((0 : ℝ) : OnePoint ℝ)

/-- If `higherOrderBarrierResetSet r u` has bounded gaps `≤ c` (`0 < c`) and `u` is
`k`-automatic (`[NeZero k]`), then for every `a : Fin r → ℤ`, the projective consecutive ratio
sequence `projRatioSeq (higherOrderMetaFib r a u)` is `k`-automatic. -/
theorem isAutomatic_projRatioSeq_higherOrderMetaFib {r c k : ℕ} [NeZero k] (hr : 2 ≤ r)
    (hc : 0 < c) (a : Fin r → ℤ) {u : ℕ → Fin r}
    (hgaps : HasBoundedGaps (higherOrderBarrierResetSet r u) c) (hu : IsAutomatic k u) :
    IsAutomatic k (projRatioSeq (higherOrderMetaFib r a u)) := by
  classical
  by_cases hvan : ∃ m ∈ higherOrderBarrierResetSet r u, r ≤ m ∧ higherOrderMetaFib r a u m = 0
  · obtain ⟨m, hm_mem, hm_r, hm_zero⟩ := hvan
    have hzero := higherOrderMetaFib_eq_zero_of_barrierReset_eq_zero hr a hm_r hm_mem hm_zero
    exact isAutomatic_of_eventually_const (N := m) (c := ((0 : ℝ) : OnePoint ℝ)) fun n hn ↦ by
      rw [projRatioSeq_def, hzero n hn, hzero (n + 1) (by omega)]; simp
  · have hne : ∀ m ∈ higherOrderBarrierResetSet r u, r ≤ m → higherOrderMetaFib r a u m ≠ 0 :=
      fun m hm hmr h0 ↦ hvan ⟨m, hm, hmr, h0⟩
    obtain ⟨m₀, _, hm₀_r, hloc⟩ := exists_localBarrierReset_window hr hc hgaps
    let L := c + max (2 * r - 2) c + 1
    let W : ℕ → Fin L → Fin r := fun n i ↦ u (n + m₀ + 1 + i.1)
    have hW : IsAutomatic k W := isAutomatic_fin_tuple fun i ↦ by
      simpa [W, Nat.add_assoc] using hu.comp_add_right (m₀ + 1 + i.1)
    suffices heq : ∀ n : ℕ,
        projRatioSeq (higherOrderMetaFib r a u) (n + (m₀ + c)) =
          evalHigherOrderProjWindow hr a (W n) by
      rw [← isAutomatic_comp_add_right_iff (m₀ + c)]
      simpa [funext heq] using hW.map (evalHigherOrderProjWindow hr a)
    intro n; have hex := hloc n
    rw [evalHigherOrderProjWindow, dite_eq_left hex]; dsimp only
    let p := hex.choose; obtain ⟨h0, _, _, hp_init, hp_r, hp_ramp⟩ := hex.choose_spec
    let m' := n + m₀ + 1 + p.1; have hm'_r : r ≤ m' := by omega
    have hu_init : ∀ i : Fin r, u (m' + i.1) = i := fun i ↦ by
      simpa [W, m', p, add_assoc] using hp_init i
    have hu_r : u (m' + r) = ⟨0, h0⟩ := by simpa [W, m', p, add_assoc] using hp_r
    have hu_ramp : ∀ t ∈ Set.Icc 1 (r - 2), (u (m' + r + t) : ℕ) ≤ t := fun t ht ↦ by
      simpa [W, m', p, add_assoc] using hp_ramp t ht.1 ht.2
    have hm'_mem : m' ∈ higherOrderBarrierResetSet r u :=
      (mem_higherOrderBarrierResetSet_iff r u m').mpr (Or.inl ⟨hu_init, ⟨h0, hu_r⟩, hu_ramp⟩)
    have hm'_ne : higherOrderMetaFib r a u m' ≠ 0 := hne m' hm'_mem hm'_r
    let j' := c - 1 - p.1; let K := j' + 1 - r
    let w_sub : Fin K → Fin r := fun i ↦
      W n ⟨p.1 + r + 1 + i.1, by have := p.2; have := i.2; dsimp [j', K] at *; omega⟩
    have hmul := higherOrderMetaFib_add_eq_mul_of_eq_on hr a
      (u₁ := u) (u₂ := clampWordSeq r (by omega) K w_sub) (m := m') (K := K)
      hm'_r hu_init hu_r (fun t ht1 htr _ ↦ hu_ramp t ⟨ht1, htr⟩)
      (fun t ht1 htK ↦ clampWordSeq_add_r_eq hr hu_ramp w_sub
        (fun i ↦ by dsimp [w_sub, W, m']; congr 1; omega) t ht1 htK)
    have hn'_eq : n + (m₀ + c) = m' + j' := by have := p.2; dsimp [m', j']; omega
    rw [hn'_eq]
    exact projRatioSeq_add_mul_left hm'_ne (hmul j' (by omega)) (hmul (j' + 1) (by omega))

/-- Projective automaticity transfer for `higherOrderMetaFib r a u` phrased on
`higherOrderResetSet r u` under the post-reset ramp condition `u_{m + r + t} ≤ t`
(`1 ≤ t ≤ r - 2`). -/
theorem isAutomatic_projRatioSeq_higherOrderMetaFib_of_ramp {r c k : ℕ} [NeZero k] (hr : 2 ≤ r)
    (hc : 0 < c) (a : Fin r → ℤ) {u : ℕ → Fin r}
    (hgaps : HasBoundedGaps (higherOrderResetSet r u) c)
    (hramp : ∀ m ∈ higherOrderResetSet r u, ∀ t ∈ Set.Icc 1 (r - 2), (u (m + r + t) : ℕ) ≤ t)
    (hu : IsAutomatic k u) : IsAutomatic k (projRatioSeq (higherOrderMetaFib r a u)) := by
  rw [← higherOrderBarrierResetSet_eq_of_ramp r u hramp] at hgaps
  exact isAutomatic_projRatioSeq_higherOrderMetaFib hr hc a hgaps hu

/-- Sharpness counterexample for higher-order `k`-automaticity transfer: `postResetJumpSeq`
is `k`-automatic for every `k ≥ 1`, yet neither its universal rational-function ratio sequence
`higherOrderRatRatio 3 postResetJumpSeq` nor the projective integer ratio sequence
`projRatioSeq (higherOrderMetaFib 3 (fun _ ↦ 1) postResetJumpSeq)` is `k`-automatic for any
`k ≥ 1`. -/
theorem not_isAutomatic_higherOrderRatRatio_postResetJumpSeq :
    (∀ k : ℕ, [NeZero k] → IsAutomatic k postResetJumpSeq) ∧
      (∀ k : ℕ, [NeZero k] → ¬ IsAutomatic k (higherOrderRatRatio 3 postResetJumpSeq)) ∧
      (∀ k : ℕ, [NeZero k] →
        ¬ IsAutomatic k
          (projRatioSeq (higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq))) := by
  refine ⟨fun k _ ↦ ?_, fun k _ ha ↦ ?_, fun k _ ha ↦ ?_⟩
  · refine isAutomatic_of_eventually_periodic (N := 5) (p := 5) (by omega) fun n hn ↦ ?_
    simp [postResetJumpSeq_def, show ¬ n < 5 by omega, show ¬ n + 5 < 5 by omega, Nat.add_mod_right]
  · have hfin_rat : (higherOrderRatFuncRatioSet 3 postResetJumpSeq).Finite := by
      simpa [higherOrderRatFuncRatioSet_def] using ha.finite_range
    exact counterexample_higherOrder_postReset_jump.2.2.2
      (ncard_seqRatioSet_higherOrderMetaFib_le (by omega) (fun _ ↦ (1 : ℤ))
        postResetJumpSeq hfin_rat).1
  · let f := higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq
    have himg : ((↑) : ℝ → OnePoint ℝ) '' realSeqRatioSet f ⊆ Set.range (projRatioSeq f) := by
      rintro _ ⟨x, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, projRatioSeq_of_ne_zero hn⟩
    have hfin_real : (realSeqRatioSet f).Finite :=
      (Set.finite_image_iff OnePoint.coe_injective.injOn).mp (ha.finite_range.subset himg)
    exact counterexample_higherOrder_postReset_jump.2.2.2
      ((finite_realSeqRatioSet_iff f).mp hfin_real)

/-- Periodic-after-3 witness `(0, 0, 0) ++ (0, 1, 2, 0)^ω` in `Fin 3`, satisfying all joint
barrier-reset, non-overlap, ramp, and automaticity hypotheses at `r = 3` and `c = 4`
(`1 + (3 ^ (4 + 1 - 3) - 1) / (3 - 1) = 5`). -/
def higherOrderWitnessSeq (n : ℕ) : Fin 3 :=
  if n < 3 then 0 else if (n - 3) % 4 = 1 then 1 else if (n - 3) % 4 = 2 then 2 else 0

/-- Definitional unfolding of `higherOrderWitnessSeq`. -/
theorem higherOrderWitnessSeq_def (n : ℕ) : higherOrderWitnessSeq n =
    if n < 3 then 0 else if (n - 3) % 4 = 1 then 1 else if (n - 3) % 4 = 2 then 2 else 0 := by
  unfold higherOrderWitnessSeq; rfl

private lemma higherOrderWitnessSeq_four_mul_add (k i : ℕ) :
    higherOrderWitnessSeq (4 * k + 3 + i) =
      if i % 4 = 1 then 1 else if i % 4 = 2 then 2 else 0 := by
  rw [higherOrderWitnessSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    show 4 * k + 3 + i - 3 = 4 * k + i by omega, Nat.mul_add_mod_self_left]

/-- Joint-hypothesis non-vacuity witness at `r = 3` and `c = 4`
(`1 + (3 ^ (4 + 1 - 3) - 1) / (3 - 1) = 5`): `higherOrderWitnessSeq` satisfies nonnegativity of
recurrence indices, bounded gaps `≤ 4` on both `higherOrderResetSet 3` and
`higherOrderBarrierResetSet 3`, non-overlap on `{1, 2}`, both post-reset ramp bounds, and
`k`-automaticity for every `k ≥ 1`, yielding the finite ratio-set bound `≤ 5` and
`k`-automaticity of `higherOrderRatRatio` and `projRatioSeq` for all `a : Fin 3 → ℤ`. -/
theorem higherOrder_repaired_witness_r3 :
    (∀ n ≥ 4, ∀ j : Fin 3, j.1 + 1 + (higherOrderWitnessSeq n).1 ≤ n) ∧
      HasBoundedGaps (higherOrderResetSet 3 higherOrderWitnessSeq) 4 ∧
      HasBoundedGaps (higherOrderBarrierResetSet 3 higherOrderWitnessSeq) 4 ∧
      (∀ m ∈ Set.Icc 1 (3 - 1), m ∉ higherOrderResetSet 3 higherOrderWitnessSeq) ∧
      (∀ m ∈ Set.Icc 1 (3 - 1), m ∉ higherOrderBarrierResetSet 3 higherOrderWitnessSeq) ∧
      (∀ m ∈ higherOrderResetSet 3 higherOrderWitnessSeq,
        ∀ t ∈ Set.Icc 1 (3 - 2), (higherOrderWitnessSeq (m + 3 + t) : ℕ) ≤ t) ∧
      (∀ t ∈ Set.Icc 1 (3 - 2), (higherOrderWitnessSeq (3 + t) : ℕ) ≤ t) ∧
      (∀ k : ℕ, [NeZero k] → IsAutomatic k higherOrderWitnessSeq) ∧
      ((higherOrderRatFuncRatioSet 3 higherOrderWitnessSeq).Finite ∧
        (higherOrderRatFuncRatioSet 3 higherOrderWitnessSeq).ncard ≤ 5) ∧
      (∀ a : Fin 3 → ℤ,
        (seqRatioSet (higherOrderMetaFib 3 a higherOrderWitnessSeq)).Finite ∧
        (seqRatioSet (higherOrderMetaFib 3 a higherOrderWitnessSeq)).ncard ≤ 5) ∧
      (∀ k : ℕ, [NeZero k] → IsAutomatic k (higherOrderRatRatio 3 higherOrderWitnessSeq)) ∧
      (∀ (k : ℕ) [NeZero k] (a : Fin 3 → ℤ),
        IsAutomatic k (projRatioSeq (higherOrderMetaFib 3 a higherOrderWitnessSeq))) := by
  have hbar : ∀ k : ℕ, 4 * k + 3 ∈ higherOrderBarrierResetSet 3 higherOrderWitnessSeq := fun k ↦
    (mem_higherOrderBarrierResetSet_iff _ _ _).mpr <| Or.inl ⟨(fun
      | ⟨0, _⟩ => by simpa using higherOrderWitnessSeq_four_mul_add k 0
      | ⟨1, _⟩ => by simpa using higherOrderWitnessSeq_four_mul_add k 1
      | ⟨2, _⟩ => by simpa using higherOrderWitnessSeq_four_mul_add k 2),
      ⟨by omega, by simpa using higherOrderWitnessSeq_four_mul_add k 3⟩, fun t ht ↦ by
        obtain rfl : t = 1 := by simp only [Set.mem_Icc] at ht; omega
        rw [add_assoc (4 * k + 3) 3 1, higherOrderWitnessSeq_four_mul_add k 4]; simp⟩
  have hgaps_bar : HasBoundedGaps (higherOrderBarrierResetSet 3 higherOrderWitnessSeq) 4 :=
    hasBoundedGaps_of_forall_exists fun x ↦ ⟨4 * ((x + 1) / 4) + 3, hbar _, by omega, by omega⟩
  have hgaps_res : HasBoundedGaps (higherOrderResetSet 3 higherOrderWitnessSeq) 4 :=
    hasBoundedGaps_of_forall_exists fun x ↦
      ⟨4 * ((x + 1) / 4) + 3, higherOrderBarrierResetSet_subset _ _ (hbar _), by omega, by omega⟩
  have hno_res : ∀ m ∈ Set.Icc 1 (3 - 1), m ∉ higherOrderResetSet 3 higherOrderWitnessSeq := by
    intro m hm hmem
    rcases (mem_higherOrderResetSet_iff _ _ _).mp hmem with ⟨hu_i, _⟩ | rfl
    · rcases (by simp only [Set.mem_Icc] at hm; omega : m = 1 ∨ m = 2) with rfl | rfl <;>
        exact absurd (hu_i ⟨1, by omega⟩) (by simp [higherOrderWitnessSeq_def])
    · simp only [Set.mem_Icc] at hm; omega
  have hno_bar : ∀ m ∈ Set.Icc 1 (3 - 1),
      m ∉ higherOrderBarrierResetSet 3 higherOrderWitnessSeq :=
    fun m hm h ↦ hno_res m hm (higherOrderBarrierResetSet_subset _ _ h)
  have hramp : ∀ m ∈ higherOrderResetSet 3 higherOrderWitnessSeq,
      ∀ t ∈ Set.Icc 1 (3 - 2), (higherOrderWitnessSeq (m + 3 + t) : ℕ) ≤ t := by
    intro m hm t ht
    obtain rfl : t = 1 := by simp only [Set.mem_Icc] at ht; omega
    rw [mem_higherOrderResetSet_iff] at hm
    rcases hm with ⟨hu_i, _⟩ | rfl
    · have h1 := congr_arg Fin.val (hu_i ⟨1, by omega⟩)
      rw [higherOrderWitnessSeq_def] at h1
      split_ifs at h1 with hlt h1eq <;> simp at h1
      have h4 : (m + 1) % 4 = 0 := by dsimp only at hlt h1eq; omega
      rw [higherOrderWitnessSeq_def]; simp [show ¬ m + 3 + 1 < 3 by omega, h4]
    · simp [higherOrderWitnessSeq_def]
  have hramp0 : ∀ t ∈ Set.Icc 1 (3 - 2), (higherOrderWitnessSeq (3 + t) : ℕ) ≤ t := by
    simpa using hramp 0 (zero_mem_higherOrderResetSet 3 higherOrderWitnessSeq)
  have hauto : ∀ k : ℕ, [NeZero k] → IsAutomatic k higherOrderWitnessSeq := fun k _ ↦ by
    refine isAutomatic_of_eventually_periodic (N := 3) (p := 4) (by omega) fun n hn ↦ ?_
    simp [higherOrderWitnessSeq_def, show ¬ n < 3 by omega, show ¬ n + 4 < 3 by omega,
      show n + 4 - 3 = n - 3 + 4 by omega, Nat.add_mod_right]
  have hidx : ∀ n ≥ 4, ∀ j : Fin 3, j.1 + 1 + (higherOrderWitnessSeq n).1 ≤ n := fun n hn j ↦ by
    have := j.2
    rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
    · rw [higherOrderWitnessSeq_def]; simp; omega
    · rw [higherOrderWitnessSeq_def]; simp; omega
    · have := (higherOrderWitnessSeq n).2; omega
  have hrat := finite_and_ncard_higherOrderRatFuncRatioSet_le (by omega) hgaps_bar hno_bar hramp0
  exact ⟨hidx, hgaps_res, hgaps_bar, hno_res, hno_bar, hramp, hramp0, hauto,
    ⟨hrat.1, hrat.2.trans_eq (by decide)⟩, fun a ↦
      let ⟨hsfin, hsle⟩ :=
        finite_and_ncard_seqRatioSet_higherOrderMetaFib_le (by omega) a hgaps_bar hno_bar hramp0
      ⟨hsfin, hsle.trans_eq (by decide)⟩,
    fun k _ ↦ isAutomatic_higherOrderRatRatio (by omega) (by omega) hgaps_bar (hauto k),
    fun k _ a ↦ isAutomatic_projRatioSeq_higherOrderMetaFib (by omega) (by omega) a hgaps_bar
      (hauto k)⟩

end Papers.arxiv_2412_11319
