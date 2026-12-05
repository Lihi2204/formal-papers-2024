module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16243.Degenerations

import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Lemmas 6.1 and 6.3 (`$q$`-Whittaker and Hall--Littlewood)

This module formalizes concrete counterexamples on the staircase partition `λ = ρ = (2, 1)`
demonstrating why the literal support conditions of Lemmas 6.1 and 6.3 in
Frieden and Schreier-Aigner (`arXiv:2403.16243`, Section 6.1) require the sharpened nonnegativity
condition `∀ i, 0 ≤ balDiff` (and omission of the spurious `0` in Lemma 6.1).

All definitions and theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators Topology
open YoungDiagram Filter Set

/-- Local decidable equality on `YoungDiagram` derived from `decidableEqYD`. -/
local instance instDecidableEqYDDegEx : DecidableEq YoungDiagram := decidableEqYD

/-- The staircase partition `(2, 1)` with cells `(0, 0), (0, 1), (1, 0)`. -/
def staircase21 : YoungDiagram where
  cells := {(0, 0), (0, 1), (1, 0)}
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨h1, h2⟩ hc
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hc ⊢
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem rowLen_staircase21 (r : ℕ) :
    staircase21.rowLen r = if r = 0 then 2 else if r = 1 then 1 else 0 := by
  have hmem : ∀ c, c ∈ staircase21 ↔ c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 0) := fun c => by
    change c ∈ staircase21.cells ↔ _; simp [staircase21]
  rcases r with _ | _ | r
  · simp only [↓reduceIte]
    exact le_antisymm (Nat.le_of_not_lt fun h => by
        have := (hmem (0, 2)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); simp at this)
      (YoungDiagram.le_rowLen_of_forall_mem fun j hj => by
        rw [hmem]; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp)
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact le_antisymm (Nat.le_of_not_lt fun h => by
        have := (hmem (1, 1)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); simp at this)
      (YoungDiagram.le_rowLen_of_forall_mem fun j hj => by
        rw [hmem, show j = 0 by omega]; simp)
  · simp only [show r + 2 ≠ 0 by omega, show r + 2 ≠ 1 by omega, ↓reduceIte]
    exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun h => by
      rcases (hmem (r + 2, 0)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h) with e | e | e <;>
        exact absurd (congrArg Prod.fst e) (by omega))

/-- Self-compatibility of the staircase diagram `(2, 1)`. -/
theorem isCompatiblePair_staircase21 : IsCompatiblePair staircase21 staircase21 := by
  rw [isCompatiblePair_iff_rowLen]; intro r; rw [rowLen_staircase21, rowLen_staircase21]
  rcases r with _ | _ | r <;> simp

private theorem removableCorners_staircase21 :
    removableCorners staircase21 staircase21 = {(0, 1), (1, 0)} := by
  ext ⟨r, c⟩; rw [mem_removableCorners, isRemovableCorner_iff_rowLen]
  simp only [isCompatiblePair_staircase21, true_and, rowLen_staircase21, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  rcases r with _ | _ | r
  · simp; omega
  · simp
  · simp only [show r + 2 ≠ 0 by omega, show r + 2 ≠ 1 by omega, show r + 2 + 1 ≠ 0 by omega,
      show r + 2 + 1 ≠ 1 by omega, ↓reduceIte, false_and, or_self, iff_false]
    rintro ⟨_, hlt, _⟩; omega

private theorem addableCorners_staircase21 :
    addableCorners staircase21 staircase21 = {(0, 2), (1, 1), (2, 0)} := by
  ext ⟨r, c⟩; rw [mem_addableCorners, isAddableCorner_iff_rowLen]
  simp only [isCompatiblePair_staircase21, true_and, rowLen_staircase21, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  rcases r with _ | _ | _ | r
  · simp
  · constructor
    · rintro ⟨hc, _, _⟩
      exact Or.inr (Or.inl ⟨rfl, by simpa only [Nat.succ_ne_zero, ↓reduceIte] using hc⟩)
    · intro h; simp only [Nat.reduceEqDiff, false_and, false_or, or_false, true_and] at h
      refine ⟨by simp [h], by simp, fun r' hr' => ?_⟩
      rw [show r' = 0 by omega]; simp [h]
  · constructor
    · rintro ⟨hc, _, _⟩
      exact Or.inr (Or.inr ⟨rfl, by simpa only [Nat.reduceEqDiff, ↓reduceIte] using hc⟩)
    · intro h; simp only [Nat.reduceEqDiff, false_and, false_or, true_and] at h
      refine ⟨by simp [h], by simp, fun r' hr' => ?_⟩
      rw [show r' = 1 by omega]; simp [h]
  · simp only [show r + 3 ≠ 0 by omega, show r + 3 ≠ 1 by omega, show r + 3 ≠ 2 by omega,
      ↓reduceIte, false_and, or_self, iff_false]
    rintro ⟨_, _, hlt⟩; have hp := hlt (r + 2) (by omega)
    simp only [show r + 2 ≠ 0 by omega, show r + 2 ≠ 1 by omega, ↓reduceIte] at hp; omega

/-- The staircase diagram `(2, 1)` has exactly `2` removable inner corners. -/
theorem remCount_staircase21 : remCount staircase21 staircase21 = 2 := by
  rw [remCount_def, removableCorners_staircase21]; decide

private theorem staircase21_corners :
    remCorner staircase21 staircase21 ⟨0, by rw [remCount_staircase21]; omega⟩ = (0, 1) ∧
    remCorner staircase21 staircase21 ⟨1, by rw [remCount_staircase21]; omega⟩ = (1, 0) ∧
    addCorner staircase21 staircase21 isCompatiblePair_staircase21
        ⟨0, by rw [remCount_staircase21]; omega⟩ = (0, 2) ∧
    addCorner staircase21 staircase21 isCompatiblePair_staircase21
        ⟨1, by rw [remCount_staircase21]; omega⟩ = (1, 1) ∧
    addCorner staircase21 staircase21 isCompatiblePair_staircase21
        ⟨2, by rw [remCount_staircase21]; omega⟩ = (2, 0) := by
  have hc := isCompatiblePair_staircase21
  set i0 : Fin (remCount staircase21 staircase21) := ⟨0, by rw [remCount_staircase21]; omega⟩
  set i1 : Fin (remCount staircase21 staircase21) := ⟨1, by rw [remCount_staircase21]; omega⟩
  set j0 : Fin (remCount staircase21 staircase21 + 1) := ⟨0, by rw [remCount_staircase21]; omega⟩
  set j1 : Fin (remCount staircase21 staircase21 + 1) := ⟨1, by rw [remCount_staircase21]; omega⟩
  set j2 : Fin (remCount staircase21 staircase21 + 1) := ⟨2, by rw [remCount_staircase21]; omega⟩
  have hrm0 := remCorner_mem staircase21 staircase21 i0
  have hrm1 := remCorner_mem staircase21 staircase21 i1
  have hrlt : (remCorner staircase21 staircase21 i0).1 < (remCorner staircase21 staircase21 i1).1 :=
    remCorner_fst_strictMono staircase21 staircase21 (show i0 < i1 from Nat.zero_lt_one)
  rw [removableCorners_staircase21] at hrm0 hrm1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrm0 hrm1
  have hrem : remCorner staircase21 staircase21 i0 = (0, 1) ∧
      remCorner staircase21 staircase21 i1 = (1, 0) := by
    rcases hrm0 with h0 | h0 <;> rcases hrm1 with h1 | h1 <;> rw [h0, h1] at hrlt <;> simp at hrlt
    exact ⟨h0, h1⟩
  have hm0 := addCorner_mem staircase21 staircase21 hc j0
  have hm1 := addCorner_mem staircase21 staircase21 hc j1
  have hm2 := addCorner_mem staircase21 staircase21 hc j2
  have h01 : (addCorner staircase21 staircase21 hc j0).1 <
      (addCorner staircase21 staircase21 hc j1).1 :=
    addCorner_fst_strictMono staircase21 staircase21 hc (show j0 < j1 from Nat.zero_lt_one)
  have h12 : (addCorner staircase21 staircase21 hc j1).1 <
      (addCorner staircase21 staircase21 hc j2).1 :=
    addCorner_fst_strictMono staircase21 staircase21 hc (show j1 < j2 from Nat.lt_succ_self 1)
  rw [addableCorners_staircase21] at hm0 hm1 hm2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;>
    rcases hm2 with h2 | h2 | h2 <;>
    rw [h0, h1] at h01 <;> rw [h1, h2] at h12 <;> simp at h01 h12
  exact ⟨hrem.1, hrem.2, h0, h1, h2⟩

private theorem balDiff_singleton_eq {d : ℕ} (r : Fin d) (s : Fin (d + 1)) (k : ℕ) :
    balDiff ({r} : Finset (Fin d)) ({s} : Finset (Fin (d + 1))) k =
      (if k ≤ r.1 then (1 : ℤ) else 0) - (if k < s.1 then (1 : ℤ) else 0) := by
  rw [balDiff_def, Finset.filter_singleton, Finset.filter_singleton]; split_ifs <;> simp

private theorem staircase21_tauExpT_eq {R : Finset (Fin (remCount staircase21 staircase21))}
    {S : Finset (Fin (remCount staircase21 staircase21 + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    (tauExpT staircase21 staircase21 isCompatiblePair_staircase21 R S : ℤ) =
      (if (⟨0, by rw [remCount_staircase21]; omega⟩ : Fin (remCount staircase21 staircase21)) ∈ R
        then balDiff R S 0 * (balDiff R S 0 - 1) else balDiff R S 0 ^ 2) +
      (if (⟨1, by rw [remCount_staircase21]; omega⟩ : Fin (remCount staircase21 staircase21)) ∈ R
        then balDiff R S 1 * (balDiff R S 1 - 1) else balDiff R S 1 ^ 2) := by
  have hrc := remCount_staircase21
  let r0 : Fin (remCount staircase21 staircase21) := ⟨0, by rw [hrc]; omega⟩
  let r1 : Fin (remCount staircase21 staircase21) := ⟨1, by rw [hrc]; omega⟩
  have huniv : (Finset.univ : Finset (Fin (remCount staircase21 staircase21))) = {r0, r1} := by
    ext ⟨k, hk⟩; have hk2 : k < 2 := hrc ▸ hk
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      r0, r1, true_iff]; omega
  have hne : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
  obtain ⟨hrem0, hrem1, hadd0, hadd1, hadd2⟩ := staircase21_corners
  have hint := tauExpT_eq_sum staircase21 staircase21 isCompatiblePair_staircase21 hcard
  rw [huniv, Finset.sum_pair hne] at hint
  have h0cs : r0.castSucc = ⟨0, by rw [hrc]; omega⟩ := Fin.ext rfl
  have h1cs : r1.castSucc = ⟨1, by rw [hrc]; omega⟩ := Fin.ext rfl
  have h0s : r0.succ = ⟨1, by rw [hrc]; omega⟩ := Fin.ext rfl
  have h1s : r1.succ = ⟨2, by rw [hrc]; omega⟩ := Fin.ext rfl
  have hr0v : r0.1 = 0 := rfl; have hr1v : r1.1 = 1 := rfl
  rw [hr0v, hr1v, h0cs, h1cs, h0s, h1s, hadd0, hadd1, hadd2, hrem0, hrem1] at hint
  simpa using hint

private theorem staircase21_tauExpQ_eq {R : Finset (Fin (remCount staircase21 staircase21))}
    {S : Finset (Fin (remCount staircase21 staircase21 + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    (tauExpQ staircase21 staircase21 isCompatiblePair_staircase21 R S : ℤ) =
      (if (⟨0, by rw [remCount_staircase21]; omega⟩ : Fin (remCount staircase21 staircase21)) ∈ Rᶜ
        then balDiff Rᶜ Sᶜ 0 * (balDiff Rᶜ Sᶜ 0 - 1) else balDiff Rᶜ Sᶜ 0 ^ 2) +
      (if (⟨1, by rw [remCount_staircase21]; omega⟩ : Fin (remCount staircase21 staircase21)) ∈ Rᶜ
        then balDiff Rᶜ Sᶜ 1 * (balDiff Rᶜ Sᶜ 1 - 1) else balDiff Rᶜ Sᶜ 1 ^ 2) := by
  have hrc := remCount_staircase21
  let r0 : Fin (remCount staircase21 staircase21) := ⟨0, by rw [hrc]; omega⟩
  let r1 : Fin (remCount staircase21 staircase21) := ⟨1, by rw [hrc]; omega⟩
  have huniv : (Finset.univ : Finset (Fin (remCount staircase21 staircase21))) = {r0, r1} := by
    ext ⟨k, hk⟩; have hk2 : k < 2 := hrc ▸ hk
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      r0, r1, true_iff]; omega
  have hne : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
  obtain ⟨hrem0, hrem1, hadd0, hadd1, hadd2⟩ := staircase21_corners
  have hint := tauExpQ_eq_sum staircase21 staircase21 isCompatiblePair_staircase21 hcard
  rw [huniv, Finset.sum_pair hne] at hint
  have h0cs : r0.castSucc = ⟨0, by rw [hrc]; omega⟩ := Fin.ext rfl
  have h1cs : r1.castSucc = ⟨1, by rw [hrc]; omega⟩ := Fin.ext rfl
  have h0s : r0.succ = ⟨1, by rw [hrc]; omega⟩ := Fin.ext rfl
  have h1s : r1.succ = ⟨2, by rw [hrc]; omega⟩ := Fin.ext rfl
  have hr0v : r0.1 = 0 := rfl; have hr1v : r1.1 = 1 := rfl
  rw [hr0v, hr1v, h0cs, h1cs, h0s, h1s, hadd0, hadd1, hadd2, hrem0, hrem1] at hint
  simpa using hint

private theorem tendsto_qWhittaker_zero_of_pos {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) (ht : tauExpT lam rho hcompat R S ≠ 0) :
    Tendsto (fun t : ℝ => fwdProbIdx q t lam rho hcompat R S) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
  have h := tendsto_fwdProbIdx_qWhittaker hq lam rho hcompat hcard
  have hns : ¬ ((∀ i : Fin (remCount lam rho), 0 ≤ balDiff R S i.1) ∧
      shiftSet R S ⊆ alphaSet lam rho hcompat R) := by
    rw [← tauExpT_eq_zero_iff lam rho hcompat hcard]; exact ht
  simpa [hns] using h

private theorem tendsto_hallLittlewood_zero_of_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {lam rho : YoungDiagram} (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) (hq : tauExpQ lam rho hcompat R S ≠ 0) :
    Tendsto (fun q : ℝ => fwdProbIdx q t lam rho hcompat R S) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
  have h := tendsto_fwdProbIdx_hallLittlewood ht lam rho hcompat hcard
  have hns : ¬ ((∀ i : Fin (remCount lam rho), 0 ≤ balDiff Rᶜ Sᶜ i.1) ∧
      shiftSet Rᶜ Sᶜ ⊆ betaSet lam rho hcompat R) := by
    rw [← tauExpQ_eq_zero_iff lam rho hcompat hcard]; exact hq
  simpa [hns] using h

/-- Counterexample 1 to the unpatched Lemma 6.1 (spurious `∪ {0}`): on `λ = ρ = (2, 1)` with
`0`-indexed `R = {1}` (paper `{2}`) and `S = {0}`, we have `shift(R, S) ⊆ α ∪ {0}`, yet
`tauExpT = 1`, `lim_{t → 0⁺} p_{R, S}[1/2, t] = 0`, and eq. (6.1) evaluates to `1/6 ≠ 0`. -/
theorem lemma61_counterexample_zero_in_shift :
    let hcompat := isCompatiblePair_staircase21
    let r0 : Fin (remCount staircase21 staircase21) := ⟨0, by rw [remCount_staircase21]; omega⟩
    let r1 : Fin (remCount staircase21 staircase21) := ⟨1, by rw [remCount_staircase21]; omega⟩
    let s0 : Fin (remCount staircase21 staircase21 + 1) := ⟨0, by rw [remCount_staircase21]; omega⟩
    let R : Finset (Fin (remCount staircase21 staircase21)) := {r1}
    let S : Finset (Fin (remCount staircase21 staircase21 + 1)) := {s0}
    S.card = R.card ∧
      shiftSet R S ⊆ insert r0 (alphaSet staircase21 staircase21 hcompat R) ∧
      tauExpT staircase21 staircase21 hcompat R S = 1 ∧
      Tendsto (fun t : ℝ => fwdProbIdx (1 / 2 : ℝ) t staircase21 staircase21 hcompat R S)
        (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) ∧
      qWhittakerFormula (1 / 2 : ℝ) staircase21 staircase21 hcompat R S = 1 / 6 := by
  intro hcompat r0 r1 s0 R S
  have hrc := remCount_staircase21
  obtain ⟨hrem0, hrem1, hadd0, hadd1, _⟩ := staircase21_corners
  have hne01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
  have hbal0 : balDiff R S 0 = 1 := by simp [R, S, balDiff_singleton_eq, r1, s0]
  have hbal1 : balDiff R S 1 = 1 := by simp [R, S, balDiff_singleton_eq, r1, s0]
  have halpha : alphaSet staircase21 staircase21 hcompat R = {r1} := by
    ext i; simp only [mem_alphaSet, Finset.mem_singleton, R]
    exact ⟨(·.1), fun h => ⟨h, by
      subst h; rw [show r1.castSucc = ⟨1, by rw [hrc]; omega⟩ from Fin.ext rfl, hadd1, hrem1]⟩⟩
  have hshift : shiftSet R S = {r0, r1} := by
    ext ⟨k, hk⟩; have hk2 : k < 2 := hrc ▸ hk
    simp only [mem_shiftSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, r0, r1]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [simp [hbal0]; simp [hbal1]]
  have ht1 : tauExpT staircase21 staircase21 hcompat R S = 1 := by
    have h := staircase21_tauExpT_eq (R := R) (S := S) (Or.inl rfl)
    have h0n : (⟨0, by rw [remCount_staircase21]; omega⟩ :
        Fin (remCount staircase21 staircase21)) ∉ R := by simp [R, r1, Fin.ext_iff]
    have h1y : (⟨1, by rw [remCount_staircase21]; omega⟩ :
        Fin (remCount staircase21 staircase21)) ∈ R := by simp [R, r1]
    rw [hbal0, hbal1] at h
    simp only [h0n, h1y, ↓reduceIte] at h
    omega
  have hform : qWhittakerFormula (1 / 2 : ℝ) staircase21 staircase21 hcompat R S = 1 / 6 := by
    rw [qWhittakerFormula_def, qWhittakerZeta_def, halpha, hshift]
    have hRc : Rᶜ = {r0} := by
      ext ⟨k, hk⟩; have hk2 : k < 2 := hrc ▸ hk
      simp only [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff, R, r0, r1]; omega
    have hf1 : Rᶜ.filter (fun i => i.succ ∈ S) = ∅ := by
      rw [hRc]; ext i; simp [S, s0, r0, Fin.ext_iff]
    have hf2 : ({r1} : Finset _).filter (fun i => i.castSucc ∉ S) = {r1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_singleton, S, s0, r1, Fin.ext_iff,
        Fin.val_castSucc]; omega
    rw [hf1, hf2, Finset.prod_empty, one_mul, Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_pair hne01]
    have h0eq : (⟨r1.1 - 1, by omega⟩ : Fin (remCount staircase21 staircase21)) = r0 := Fin.ext rfl
    have h0n : r0 ∉ R := by simp [R, hne01]
    have hd : (if h : 0 < r1.1 then
        if (⟨r1.1 - 1, by omega⟩ : Fin (remCount staircase21 staircase21)) ∉ R then
          ptBinomQ (1 / 2 : ℝ) (ptI staircase21 staircase21 ⟨r1.1 - 1, by omega⟩)
            (ptR staircase21 staircase21 r1)
        else 1 else 1) =
        ptBinomQ (1 / 2 : ℝ) (ptI staircase21 staircase21 r0) (ptR staircase21 staircase21 r1) := by
      simp [show 0 < r1.1 from Nat.zero_lt_one, h0eq, h0n]
    rw [hd, show r0.castSucc = ⟨0, by rw [hrc]; omega⟩ from Fin.ext rfl,
      show r1.castSucc = ⟨1, by rw [hrc]; omega⟩ from Fin.ext rfl, ptBinomQ_def, ptBinomQ_def,
      ptO_def, ptR_def, ptI_def, ptLR_def, ptUL_def, hadd0, hadd1, hrem0, hrem1]; norm_num
  exact ⟨rfl, by rw [hshift, halpha], ht1,
    tendsto_qWhittaker_zero_of_pos (by norm_num) hcompat (Or.inl rfl) (by omega), hform⟩

/-- Counterexample 2 to the unpatched Lemma 6.1 (missing `0 ≤ balDiff`, failing even for
`shift(R, S) ⊆ α`): on `λ = ρ = (2, 1)` with `0`-indexed `R = {0}` (paper `{1}`) and `S = {2}`,
we have `shift(R, S) = ∅ ⊆ α`, yet `tauExpT = 1`, `lim_{t → 0⁺} p_{R, S}[1/2, t] = 0`, and
eq. (6.1) evaluates to `1/4 ≠ 0`. -/
theorem lemma61_counterexample_neg_balDiff :
    let hcompat := isCompatiblePair_staircase21
    let r0 : Fin (remCount staircase21 staircase21) := ⟨0, by rw [remCount_staircase21]; omega⟩
    let s2 : Fin (remCount staircase21 staircase21 + 1) := ⟨2, by rw [remCount_staircase21]; omega⟩
    let R : Finset (Fin (remCount staircase21 staircase21)) := {r0}
    let S : Finset (Fin (remCount staircase21 staircase21 + 1)) := {s2}
    S.card = R.card ∧
      shiftSet R S ⊆ alphaSet staircase21 staircase21 hcompat R ∧
      tauExpT staircase21 staircase21 hcompat R S = 1 ∧
      Tendsto (fun t : ℝ => fwdProbIdx (1 / 2 : ℝ) t staircase21 staircase21 hcompat R S)
        (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) ∧
      qWhittakerFormula (1 / 2 : ℝ) staircase21 staircase21 hcompat R S = 1 / 4 := by
  intro hcompat r0 s2 R S
  have hrc := remCount_staircase21
  let r1 : Fin (remCount staircase21 staircase21) := ⟨1, by rw [hrc]; omega⟩
  obtain ⟨hrem0, hrem1, hadd0, _, hadd2⟩ := staircase21_corners
  have hbal0 : balDiff R S 0 = 0 := by simp [R, S, balDiff_singleton_eq, r0, s2]
  have hbal1 : balDiff R S 1 = -1 := by simp [R, S, balDiff_singleton_eq, r0, s2]
  have halpha : alphaSet staircase21 staircase21 hcompat R = {r0} := by
    ext i; simp only [mem_alphaSet, Finset.mem_singleton, R]
    exact ⟨(·.1), fun h => ⟨h, by
      subst h; rw [show r0.castSucc = ⟨0, by rw [hrc]; omega⟩ from Fin.ext rfl, hadd0, hrem0]⟩⟩
  have hshift : shiftSet R S = ∅ := by
    ext ⟨k, hk⟩; have hk2 : k < 2 := hrc ▸ hk
    simp only [mem_shiftSet, Finset.notMem_empty, iff_false, not_lt]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [hbal0]
    · rw [hbal1]; omega
  have ht1 : tauExpT staircase21 staircase21 hcompat R S = 1 := by
    have h := staircase21_tauExpT_eq (R := R) (S := S) (Or.inl rfl)
    have h0y : (⟨0, by rw [remCount_staircase21]; omega⟩ :
        Fin (remCount staircase21 staircase21)) ∈ R := by simp [R, r0]
    have h1n : (⟨1, by rw [remCount_staircase21]; omega⟩ :
        Fin (remCount staircase21 staircase21)) ∉ R := by simp [R, r0, Fin.ext_iff]
    rw [hbal0, hbal1] at h
    simp only [h0y, h1n, ↓reduceIte] at h
    omega
  have hform : qWhittakerFormula (1 / 2 : ℝ) staircase21 staircase21 hcompat R S = 1 / 4 := by
    rw [qWhittakerFormula_def, qWhittakerZeta_def, halpha, hshift, Finset.prod_empty, mul_one]
    have hRc : Rᶜ = {r1} := by
      ext ⟨k, hk⟩; have hk2 : k < 2 := hrc ▸ hk
      simp only [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff, R, r0, r1]; omega
    have hf1 : Rᶜ.filter (fun i => i.succ ∈ S) = {r1} := by
      rw [hRc]; ext i; simp [S, s2, r1, Fin.ext_iff]
    have hf2 : ({r0} : Finset _).filter (fun i => i.castSucc ∉ S) = {r0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_singleton, S, s2, r0, Fin.ext_iff,
        Fin.val_castSucc]; omega
    rw [hf1, hf2, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
      dite_eq_right_iff.mpr fun h => absurd h (Nat.not_lt_zero 0), div_one,
      show r0.castSucc = ⟨0, by rw [hrc]; omega⟩ from Fin.ext rfl,
      show r1.succ = ⟨2, by rw [hrc]; omega⟩ from Fin.ext rfl,
      ptBinomQ_def, ptBinomQ_def, ptO_def, ptO_def, ptR_def, ptI_def, ptLR_def, ptLR_def,
      ptUL_def, hadd0, hadd2, hrem0, hrem1]; norm_num
  exact ⟨rfl, by rw [hshift]; exact Finset.empty_subset _, ht1,
    tendsto_qWhittaker_zero_of_pos (by norm_num) hcompat (Or.inl rfl) (by omega), hform⟩

/-- Counterexample to the unpatched Lemma 6.3 (missing `0 ≤ balDiff Rᶜ Sᶜ`): on `λ = ρ = (2, 1)`
with `0`-indexed `R = {1}` (paper `{2}`) and `S = {0}`, we have `shift(Rᶜ, Sᶜ) = ∅ ⊆ β`, yet
`tauExpQ = 3`, `lim_{q → 0⁺} p_{R, S}[q, 1/2] = 0`, and eq. (6.2) evaluates to `1/4 ≠ 0`. -/
theorem lemma63_counterexample_neg_balDiff :
    let hcompat := isCompatiblePair_staircase21
    let r1 : Fin (remCount staircase21 staircase21) := ⟨1, by rw [remCount_staircase21]; omega⟩
    let s0 : Fin (remCount staircase21 staircase21 + 1) := ⟨0, by rw [remCount_staircase21]; omega⟩
    let R : Finset (Fin (remCount staircase21 staircase21)) := {r1}
    let S : Finset (Fin (remCount staircase21 staircase21 + 1)) := {s0}
    S.card = R.card ∧
      shiftSet Rᶜ Sᶜ ⊆ betaSet staircase21 staircase21 hcompat R ∧
      tauExpQ staircase21 staircase21 hcompat R S = 3 ∧
      Tendsto (fun q : ℝ => fwdProbIdx q (1 / 2 : ℝ) staircase21 staircase21 hcompat R S)
        (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) ∧
      hallLittlewoodFormula (1 / 2 : ℝ) staircase21 staircase21 hcompat R S = 1 / 4 := by
  intro hcompat r1 s0 R S
  have hrc := remCount_staircase21
  let r0 : Fin (remCount staircase21 staircase21) := ⟨0, by rw [hrc]; omega⟩
  obtain ⟨hrem0, hrem1, hadd0, _, hadd2⟩ := staircase21_corners
  have hbal0 : balDiff Rᶜ Sᶜ 0 = -1 := by simp [R, S, balDiff_compl, balDiff_singleton_eq, r1, s0]
  have hbal1 : balDiff Rᶜ Sᶜ 1 = -1 := by simp [R, S, balDiff_compl, balDiff_singleton_eq, r1, s0]
  have hbeta : betaSet staircase21 staircase21 hcompat R = {r0} := by
    ext ⟨k, hk⟩; have hk2 : k < 2 := hrc ▸ hk
    simp only [mem_betaSet, Finset.mem_singleton, Fin.ext_iff, R, r0, r1]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [show (⟨0, hk⟩ : Fin (remCount staircase21 staircase21)).castSucc =
        ⟨0, by rw [hrc]; omega⟩ from Fin.ext rfl, hadd0, hrem0]; simp
    · simp
  have hshift : shiftSet Rᶜ Sᶜ = ∅ := by
    ext ⟨k, hk⟩; have hk2 : k < 2 := hrc ▸ hk
    simp only [mem_shiftSet, Finset.notMem_empty, iff_false, not_lt]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [rw [hbal0]; rw [hbal1]] <;> omega
  have hq3 : tauExpQ staircase21 staircase21 hcompat R S = 3 := by
    have h := staircase21_tauExpQ_eq (R := R) (S := S) (Or.inl rfl)
    have h0y : (⟨0, by rw [remCount_staircase21]; omega⟩ :
        Fin (remCount staircase21 staircase21)) ∈ Rᶜ := by simp [R, r1, Fin.ext_iff]
    have h1n : (⟨1, by rw [remCount_staircase21]; omega⟩ :
        Fin (remCount staircase21 staircase21)) ∉ Rᶜ := by simp [R, r1]
    rw [hbal0, hbal1] at h
    simp only [h0y, h1n, ↓reduceIte] at h
    omega
  have hform : hallLittlewoodFormula (1 / 2 : ℝ) staircase21 staircase21 hcompat R S = 1 / 4 := by
    rw [hallLittlewoodFormula_def, hallLittlewoodZeta_def, hbeta, hshift, Finset.prod_empty,
      mul_one]
    have hf1 : ({r0} : Finset _).filter (fun i => i.castSucc ∈ S) = {r0} := by
      ext i; simp [S, s0, r0, Fin.ext_iff]
    have hf2 : R.filter (fun r => r.succ ∉ S) = {r1} := by
      ext i; simp [R, S, s0, r1, Fin.ext_iff]
    rw [hf1, hf2, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
      dite_eq_right_iff.mpr fun h => absurd h (Nat.not_lt_zero 0), div_one,
      show r0.castSucc = ⟨0, by rw [hrc]; omega⟩ from Fin.ext rfl,
      show r1.succ = ⟨2, by rw [hrc]; omega⟩ from Fin.ext rfl,
      ptBinomT_def, ptBinomT_def, ptO_def, ptO_def, ptR_def, ptI_def, ptLR_def, ptLR_def,
      ptUL_def, hadd0, hadd2, hrem0, hrem1]; norm_num
  exact ⟨rfl, by rw [hshift]; exact Finset.empty_subset _, hq3,
    tendsto_hallLittlewood_zero_of_pos (by norm_num) hcompat (Or.inl rfl) (by omega), hform⟩

end Papers.arxiv_2403_16243
