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

public import Papers.arxiv_2403_16243.CellWeights
public import Papers.arxiv_2403_16243.ProbDefs

import all Papers.arxiv_2403_16243.CellWeights
import all Papers.arxiv_2403_16243.ProbDefs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Telescoping and Cell-Bijection Hook-Length Identities

This module establishes the eight row/column hook-length telescoping identities and the four
intersection cell-bijection hook-length identities (Lemmas 5.4 and 5.5 of Frieden--Schreier-Aigner)
used to express the rational factors `ζ_{R, S}` and `ζ̄_{R, S}` in terms of `(q, t)`-hook lengths.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open YoungDiagram

/-! ### 3. Unified Hook Function, Telescoping, and Column-Block Geometry -/

section InternalHelpers

private def hookFn {K : Type*} [CommRing K] (q t : K) (da dl : ℕ) (D : YoungDiagram)
    (c : ℕ × ℕ) : K :=
  if c ∈ D then 1 - q ^ (D.armLength c + da) * t ^ (D.legLength c + dl) else 1

private theorem hookFn_hl {K : Type*} [CommRing K] (q t : K) (D : YoungDiagram) (c : ℕ × ℕ) :
    hookFn q t 0 1 D c = hl q t D c := by simp [hookFn, hl_def]

private theorem hookFn_ha {K : Type*} [CommRing K] (q t : K) (D : YoungDiagram) (c : ℕ × ℕ) :
    hookFn q t 1 0 D c = ha q t D c := by simp [hookFn, ha_def]

private theorem hookFn_ne_zero {K : Type*} [CommRing K] {q t : K} (hqt : IsGenericQT q t)
    {da dl : ℕ} (hdl : da ≠ 0 ∨ dl ≠ 0) (D : YoungDiagram) (c : ℕ × ℕ) :
    hookFn q t da dl D c ≠ 0 := by
  by_cases hc : c ∈ D
  · simpa [hookFn, hc] using hqt.one_sub_pow_mul_pow_ne_zero (by omega)
  · simpa [hookFn, hc] using hqt.one_ne_zero

private theorem hookFn_transpose {K : Type*} [CommRing K] (q t : K) (da dl : ℕ)
    (D : YoungDiagram) (c : ℕ × ℕ) :
    hookFn t q dl da D.transpose c = hookFn q t da dl D c.swap := by
  simp only [hookFn, mem_transpose, armLength_transpose, legLength_transpose]
  by_cases hc : c.swap ∈ D <;> simp [hc, mul_comm]

private theorem hookFn_eq_mul {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    (da dl : ℕ) (dq dt : ℤ) {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) (p₁ p₂ : ℤ × ℤ)
    (h1 : ((D.rowLen c.1 - c.2 - 1 + da : ℕ) : ℤ) = dq + (p₂.1 - p₁.1))
    (h2 : ((D.colLen c.2 - c.1 - 1 + dl : ℕ) : ℤ) = dt + (p₂.2 - p₁.2)) :
    hookFn q t da dl D c = 1 - (q ^ dq * t ^ dt) * (ptVal q t p₂ / ptVal q t p₁) := by
  simp only [hookFn, hc, ↓reduceIte, armLength_def, legLength_def]; rw [ptVal_div hq ht]
  have : q ^ (D.rowLen c.1 - c.2 - 1 + da) * t ^ (D.colLen c.2 - c.1 - 1 + dl) =
      (q ^ dq * t ^ dt) * (q ^ (p₂.1 - p₁.1) * t ^ (p₂.2 - p₁.2)) := by
    calc _ = q ^ ((D.rowLen c.1 - c.2 - 1 + da : ℕ) : ℤ) *
            t ^ ((D.colLen c.2 - c.1 - 1 + dl : ℕ) : ℤ) := by rw [zpow_natCast, zpow_natCast]
      _ = (q ^ dq * q ^ (p₂.1 - p₁.1)) * (t ^ dt * t ^ (p₂.2 - p₁.2)) := by
            rw [h1, h2, zpow_add₀ hq, zpow_add₀ ht]
      _ = _ := by ring
  rw [this]

private theorem hookFn_eq_one_sub {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    (da dl : ℕ) {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) (p₁ p₂ : ℤ × ℤ)
    (h1 : ((D.rowLen c.1 - c.2 - 1 + da : ℕ) : ℤ) = p₂.1 - p₁.1)
    (h2 : ((D.colLen c.2 - c.1 - 1 + dl : ℕ) : ℤ) = p₂.2 - p₁.2) :
    hookFn q t da dl D c = 1 - ptVal q t p₂ / ptVal q t p₁ := by
  simpa using hookFn_eq_mul hq ht da dl 0 0 hc p₁ p₂ (by omega) (by omega)

private theorem prod_Icc_telescope_r {K : Type*} [Field K] {a b : ℕ} (hab : a ≤ b)
    {f g : ℕ → K} (htel : ∀ k, a ≤ k → k < b → f k = g (k + 1))
    (hg : ∀ k ∈ Finset.Icc a b, g k ≠ 0) : ∏ k ∈ Finset.Icc a b, f k / g k = f b / g a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Finset.Icc a (a + (n + 1)) = insert (a + n + 1) (Finset.Icc a (a + n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.prod_insert (by simp), ih (fun k h1 h2 => htel k h1 (by omega))
      (fun k hk => hg k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩)),
      htel (a + n) (by omega) (by omega), ← Nat.add_assoc]
    have := hg (a + n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); field_simp

private theorem prod_Icc_telescope_l {K : Type*} [Field K] {a b : ℕ} (hab : a ≤ b)
    {f g : ℕ → K} (htel : ∀ k, a ≤ k → k < b → f (k + 1) = g k)
    (hf : ∀ k ∈ Finset.Icc a b, f k ≠ 0) : ∏ k ∈ Finset.Icc a b, f k / g k = f a / g b := by
  have h := prod_Icc_telescope_r hab (f := g) (g := f) (fun k h1 h2 => (htel k h1 h2).symm) hf
  calc _ = (∏ k ∈ Finset.Icc a b, g k / f k)⁻¹ := by
        rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun _ _ => (inv_div _ _).symm
    _ = f a / g b := by rw [h, inv_div]

variable {lam rho : YoungDiagram}

private theorem exists_addCorner_snd_iff (hcompat : IsCompatiblePair lam rho) (k : ℕ) :
    (∃ j : Fin (remCount lam rho + 1), (addCorner lam rho hcompat j).2 = k) ↔
      lam.colLen k ≤ rho.colLen k ∧ (k = 0 ∨ rho.colLen k < lam.colLen (k - 1)) := by
  have htr := isCompatiblePair_transpose hcompat; constructor
  · rintro ⟨j, rfl⟩
    have hr := isAddableCorner_iff_rowLen.mp
      ((isAddableCorner_transpose (c := (addCorner lam rho hcompat j).swap)).mpr
        (by simpa using addCorner_isAddableCorner lam rho hcompat j))
    simp only [Prod.fst_swap, Prod.snd_swap, rowLen_transpose] at hr
    exact ⟨hr.2.2.1, (Nat.eq_zero_or_pos _).elim Or.inl fun _ =>
      Or.inr (hr.2.1 ▸ hr.2.2.2 ((addCorner lam rho hcompat j).2 - 1) (by omega))⟩
  · rintro ⟨hle, hor⟩
    have hsw : IsAddableCorner rho.transpose lam.transpose (k, rho.colLen k) :=
      isAddableCorner_iff_rowLen.mpr ⟨htr, by simp [rowLen_transpose],
        by simp [rowLen_transpose, hle], fun k' hk' => by
          simp only [rowLen_transpose]; rcases hor with h0 | hlt
          · omega
          · rwa [show k - 1 = k' by omega] at hlt⟩
    have hm : (rho.colLen k, k) ∈ Finset.univ.image (addCorner lam rho hcompat) := by
      rw [image_addCorner]; exact mem_addableCorners.mpr (isAddableCorner_transpose.mp hsw)
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact ⟨j, congrArg Prod.snd hj⟩

private theorem exists_remCorner_snd_iff (hcompat : IsCompatiblePair lam rho) (k : ℕ) :
    (∃ j : Fin (remCount lam rho), (remCorner lam rho j).2 = k) ↔
      rho.colLen (k + 1) < lam.colLen k ∧ lam.colLen k ≤ rho.colLen k := by
  have htr := isCompatiblePair_transpose hcompat; constructor
  · rintro ⟨j, rfl⟩
    have hr := isRemovableCorner_iff_rowLen.mp
      ((isRemovableCorner_transpose (c := (remCorner lam rho j).swap)).mpr
        (by simpa using remCorner_isRemovableCorner lam rho j))
    simp only [Prod.fst_swap, Prod.snd_swap, rowLen_transpose] at hr; omega
  · rintro ⟨hlt, hle⟩
    have hsw : IsRemovableCorner rho.transpose lam.transpose (k, lam.colLen k - 1) := by
      rw [isRemovableCorner_iff_rowLen]; simp only [rowLen_transpose]
      exact ⟨htr, by omega, by omega, by omega⟩
    have hm : (lam.colLen k - 1, k) ∈ Finset.univ.image (remCorner lam rho) := by
      rw [image_remCorner]; exact mem_removableCorners.mpr (isRemovableCorner_transpose.mp hsw)
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact ⟨j, congrArg Prod.snd hj⟩

private theorem col_block_step (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho)) {k : ℕ}
    (hk1 : (addCorner lam rho hcompat j.succ).2 ≤ k) (hk2 : k ≤ (remCorner lam rho j).2) :
    lam.colLen k ≤ rho.colLen k ∧
      ((addCorner lam rho hcompat j.succ).2 < k → rho.colLen k = lam.colLen (k - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk1; clear hk1
  induction n with
  | zero =>
    exact ⟨by simpa using ((exists_addCorner_snd_iff hcompat _).mp ⟨j.succ, rfl⟩).1, by omega⟩
  | succ n ih =>
    have hprev := (ih (by omega)).1; set k0 := (addCorner lam rho hcompat j.succ).2 + n
    have hnr : ¬ ∃ l : Fin (remCount lam rho), (remCorner lam rho l).2 = k0 := by
      rintro ⟨l, hl⟩; rcases lt_trichotomy l j with hlt | rfl | hgt
      · have h1 := remCorner_snd_strictAnti lam rho hlt; dsimp only at h1; omega
      · omega
      · have := remCorner_snd_lt_addCorner_snd lam rho hcompat l
        have := (addCorner_snd_strictAnti lam rho hcompat).antitone
          (show j.succ ≤ l.castSucc by change j.1 + 1 ≤ l.1; omega); omega
    rw [exists_remCorner_snd_iff hcompat k0] at hnr
    have hc1 : rho.colLen (k0 + 1) ≤ lam.colLen k0 := by
      simpa only [rowLen_transpose] using
        (isCompatiblePair_iff_rowLen.mp (isCompatiblePair_transpose hcompat) k0).1
    have heq : rho.colLen (k0 + 1) = lam.colLen k0 := le_antisymm hc1 (by omega)
    have hanti := lam.colLen_anti k0 (k0 + 1) (Nat.le_succ k0)
    rw [show (addCorner lam rho hcompat j.succ).2 + (n + 1) = k0 + 1 by omega]
    exact ⟨by omega, fun _ => by simpa using heq⟩

private theorem colLen_le_iff_exists_block (hcompat : IsCompatiblePair lam rho) {k : ℕ}
    (hk : k < (addCorner lam rho hcompat 0).2) :
    lam.colLen k ≤ rho.colLen k ↔ ∃ j : Fin (remCount lam rho),
      (addCorner lam rho hcompat j.succ).2 ≤ k ∧ k ≤ (remCorner lam rho j).2 := by
  refine ⟨fun hle => ?_, fun ⟨j, h1, h2⟩ => (col_block_step hcompat j h1 h2).1⟩
  by_contra hnot
  induction k with
  | zero =>
    rcases (exists_addCorner_snd_iff hcompat 0).mpr ⟨hle, Or.inl rfl⟩ with ⟨l, hl⟩
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
    · omega
    · have := addCorner_snd_le_remCorner_snd lam rho hcompat j
      exact hnot ⟨j, by omega, by omega⟩
  | succ k' ih =>
    have hna : ¬ ∃ l : Fin (remCount lam rho + 1), (addCorner lam rho hcompat l).2 = k' + 1 := by
      rintro ⟨l, hl⟩; rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
      · omega
      · have := addCorner_snd_le_remCorner_snd lam rho hcompat j
        exact hnot ⟨j, by omega, by omega⟩
    rw [exists_addCorner_snd_iff hcompat (k' + 1)] at hna
    have hge : lam.colLen k' ≤ rho.colLen (k' + 1) := by
      have : ¬ rho.colLen (k' + 1) < lam.colLen k' := fun h =>
        hna ⟨hle, Or.inr (by simpa using h)⟩
      omega
    have hnot' : ¬ ∃ j : Fin (remCount lam rho),
        (addCorner lam rho hcompat j.succ).2 ≤ k' ∧ k' ≤ (remCorner lam rho j).2 := by
      rintro ⟨j, hj1, hj2⟩; by_cases heq : k' = (remCorner lam rho j).2
      · have := ((exists_remCorner_snd_iff hcompat k').mp ⟨j, heq.symm⟩).1; omega
      · exact hnot ⟨j, by omega, by omega⟩
    exact ih (by omega) (le_trans hge (rho.colLen_anti k' (k' + 1) (Nat.le_succ k'))) hnot'

private theorem mem_col_block_iff (hcompat : IsCompatiblePair lam rho)
    (i : Fin (remCount lam rho + 1)) (k : ℕ) :
    (k < (addCorner lam rho hcompat i).2 ∧ lam.colLen k ≤ rho.colLen k) ↔
      ∃ j : Fin (remCount lam rho),
        i.1 ≤ j.1 ∧ (addCorner lam rho hcompat j.succ).2 ≤ k ∧ k ≤ (remCorner lam rho j).2 := by
  constructor
  · rintro ⟨hk, hle⟩
    have := (addCorner_snd_strictAnti lam rho hcompat).antitone (Fin.zero_le i)
    rcases (colLen_le_iff_exists_block hcompat (by omega)).mp hle with ⟨j, h1, h2⟩
    refine ⟨j, by_contra fun hgt => ?_, h1, h2⟩
    have := (addCorner_snd_strictAnti lam rho hcompat).antitone
      (show j.succ ≤ i by change j.1 + 1 ≤ i.1; omega); omega
  · rintro ⟨j, hij, h1, h2⟩
    have := remCorner_snd_lt_addCorner_snd lam rho hcompat j
    have := (addCorner_snd_strictAnti lam rho hcompat).antitone (show i ≤ j.castSucc from hij)
    exact ⟨by omega, (col_block_step hcompat j h1 h2).1⟩

private theorem col_blocks_disj (hcompat : IsCompatiblePair lam rho) (r : ℕ)
    (Js : Finset (Fin (remCount lam rho))) :
    Set.PairwiseDisjoint (Js : Set _) fun j =>
      (Finset.Icc (addCorner lam rho hcompat j.succ).2 (remCorner lam rho j).2).image (r, ·) := by
  intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.mpr fun _ hc1 hc2 => hne ?_
  rcases Finset.mem_image.mp hc1 with ⟨k₁, hk₁, rfl⟩
  rcases Finset.mem_image.mp hc2 with ⟨k₂, hk₂, heq⟩
  have hkeq : k₁ = k₂ := (congrArg Prod.snd heq).symm; subst hkeq; rw [Finset.mem_Icc] at hk₁ hk₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := (addCorner_snd_strictAnti lam rho hcompat).antitone
      (show j₁.succ ≤ j₂.castSucc by change j₁.1 + 1 ≤ j₂.1; omega)
    have := remCorner_snd_lt_addCorner_snd lam rho hcompat j₂; omega
  · rfl
  · have := (addCorner_snd_strictAnti lam rho hcompat).antitone
      (show j₂.succ ≤ j₁.castSucc by change j₂.1 + 1 ≤ j₁.1; omega)
    have := remCorner_snd_lt_addCorner_snd lam rho hcompat j₁; omega

private theorem lam_colLen_remCorner (j : Fin (remCount lam rho)) :
    lam.colLen (remCorner lam rho j).2 = (remCorner lam rho j).1 + 1 := by
  have h := isRemovableCorner_iff_rowLen.mp (remCorner_isRemovableCorner lam rho j)
  refine le_antisymm (by_contra fun hlt => ?_)
    (Nat.succ_le_of_lt (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))))
  have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt)); omega

private theorem rho_colLen_addCorner_succ (hcompat : IsCompatiblePair lam rho)
    (j : Fin (remCount lam rho)) :
    rho.colLen (addCorner lam rho hcompat j.succ).2 = (addCorner lam rho hcompat j.succ).1 := by
  have h := isAddableCorner_iff_rowLen.mp (addCorner_isAddableCorner lam rho hcompat j.succ)
  have := remCorner_fst_lt_addCorner_fst lam rho hcompat j; apply le_antisymm
  · by_contra hlt
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt)); omega
  · have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
      (h.2.2.2 ((addCorner lam rho hcompat j.succ).1 - 1) (by omega))); omega

private theorem rowLen_nu_add (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) {i : Fin (remCount lam rho + 1)} (hi : i ∈ S) :
    (nuOfIdx lam rho hcompat S).rowLen (addCorner lam rho hcompat i).1 =
      (addCorner lam rho hcompat i).2 + 1 := by
  have hc := isAddableCorner_iff_rowLen.mp (addCorner_isAddableCorner lam rho hcompat i)
  refine le_antisymm (by_contra fun h => ?_) (Nat.succ_le_of_lt (mem_iff_lt_rowLen.mp
    ((mem_nuOfIdx_iff lam rho hcompat S).mpr (Or.inr (Finset.mem_image_of_mem _ hi)))))
  rcases (mem_nuOfIdx_iff lam rho hcompat S).mp (mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le h))
    with hsup | himg
  · have := mem_iff_lt_rowLen.mp hsup; rw [rowLen_sup] at this; omega
  · rcases Finset.mem_image.mp himg with ⟨j, _, hj⟩
    have hij := (addCorner_fst_strictMono lam rho hcompat).injective
      (by simpa using congrArg Prod.fst hj)
    have : (addCorner lam rho hcompat j).2 = (addCorner lam rho hcompat i).2 + 1 := by
      simpa using congrArg Prod.snd hj
    subst hij; omega

private theorem colLen_nu_add (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) {j : Fin (remCount lam rho + 1)} (hj : j ∈ S) :
    (nuOfIdx lam rho hcompat S).colLen (addCorner lam rho hcompat j).2 =
      (addCorner lam rho hcompat j).1 + 1 := by
  refine le_antisymm (by_contra fun h => ?_) (Nat.succ_le_of_lt (mem_iff_lt_colLen.mp
    ((mem_nuOfIdx_iff lam rho hcompat S).mpr (Or.inr (Finset.mem_image_of_mem _ hj)))))
  rcases (mem_nuOfIdx_iff lam rho hcompat S).mp (mem_iff_lt_colLen.mpr (Nat.lt_of_not_le h))
    with hsup | himg
  · exact (addCorner_isAddableCorner lam rho hcompat j).isAddable.notMem
      ((lam ⊔ rho).up_left_mem (Nat.le_succ _) le_rfl hsup)
  · rcases Finset.mem_image.mp himg with ⟨l, _, hl⟩
    have hlj := (addCorner_snd_strictAnti lam rho hcompat).injective
      (by simpa using congrArg Prod.snd hl)
    have : (addCorner lam rho hcompat l).1 = (addCorner lam rho hcompat j).1 + 1 := by
      simpa using congrArg Prod.fst hl
    subst hlj; omega

private theorem colLen_nu_notMem (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) {k : ℕ}
    (hk : ∀ j ∈ S, (addCorner lam rho hcompat j).2 ≠ k) :
    (nuOfIdx lam rho hcompat S).colLen k = (lam ⊔ rho).colLen k := by
  refine le_antisymm (by_contra fun h => ?_)
    (by rw [nuOfIdx_def]; exact colLen_le_of_le (sup_le_nuOfCorners _ _ _) k)
  rcases (mem_nuOfIdx_iff lam rho hcompat S).mp (mem_iff_lt_colLen.mpr (Nat.lt_of_not_le h))
    with hsup | himg
  · have := mem_iff_lt_colLen.mp hsup; omega
  · rcases Finset.mem_image.mp himg with ⟨j, hj, heq⟩; exact hk j hj (congrArg Prod.snd heq)

private theorem rowLen_mu_rem (R : Finset (Fin (remCount lam rho)))
    {i : Fin (remCount lam rho)} (hi : i ∈ R) :
    (muOfIdx lam rho R).rowLen (remCorner lam rho i).1 = (remCorner lam rho i).2 := by
  have hr := isRemovableCorner_iff_rowLen.mp (remCorner_isRemovableCorner lam rho i)
  refine le_antisymm (by_contra fun h => ((mem_muOfIdx_iff lam rho R).mp (mem_iff_lt_rowLen.mpr
    (Nat.lt_of_not_le h))).2 (Finset.mem_image_of_mem _ hi))
    (le_rowLen_of_forall_mem fun k hk => (mem_muOfIdx_iff lam rho R).mpr
      ⟨mem_iff_lt_rowLen.mpr (by rw [rowLen_inf]; omega), fun himg => by
        rcases Finset.mem_image.mp himg with ⟨j, _, hj⟩
        have hji := (remCorner_fst_strictMono lam rho).injective
          (by simpa using congrArg Prod.fst hj)
        have : (remCorner lam rho j).2 = k := by simpa using congrArg Prod.snd hj
        subst hji; omega⟩)

private theorem colLen_mu_rem (R : Finset (Fin (remCount lam rho)))
    {j : Fin (remCount lam rho)} (hj : j ∈ R) :
    (muOfIdx lam rho R).colLen (remCorner lam rho j).2 = (remCorner lam rho j).1 := by
  refine le_antisymm (by_contra fun h => ((mem_muOfIdx_iff lam rho R).mp (mem_iff_lt_colLen.mpr
    (Nat.lt_of_not_le h))).2 (Finset.mem_image_of_mem _ hj)) (by_contra fun h => ?_)
  have := mem_iff_lt_colLen.mp ((mem_muOfIdx_iff lam rho R).mpr
    ⟨(lam ⊓ rho).up_left_mem (Nat.le_of_lt (Nat.lt_of_not_le h)) le_rfl
      (remCorner_isRemovableCorner lam rho j).isCorner.mem, fun himg => by
        rcases Finset.mem_image.mp himg with ⟨l, _, hl⟩
        have hlj := (remCorner_snd_strictAnti lam rho).injective
          (by simpa using congrArg Prod.snd hl)
        have : (remCorner lam rho l).1 = (muOfIdx lam rho R).colLen (remCorner lam rho j).2 := by
          simpa using congrArg Prod.fst hl
        subst hlj; omega⟩); omega

private theorem colLen_mu_notMem (R : Finset (Fin (remCount lam rho))) {k : ℕ}
    (hk : ∀ j ∈ R, (remCorner lam rho j).2 ≠ k) :
    (muOfIdx lam rho R).colLen k = (lam ⊓ rho).colLen k := by
  refine le_antisymm (by rw [muOfIdx_def]; exact colLen_le_of_le (muOfCorners_le_inf _ _ _) k)
    (by_contra fun h => ?_)
  have := mem_iff_lt_colLen.mp ((mem_muOfIdx_iff lam rho R).mpr
    ⟨mem_iff_lt_colLen.mpr (Nat.lt_of_not_le h), fun himg => by
      rcases Finset.mem_image.mp himg with ⟨j, hj, heq⟩; exact hk j hj (congrArg Prod.snd heq)⟩)
  omega

private theorem mem_rowCells_nu_iff (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) {c : ℕ × ℕ} :
    c ∈ rowCells (nuOfIdx lam rho hcompat S) (lam ⊔ rho) ↔
      c ∈ nuOfIdx lam rho hcompat S ∧ ∃ i ∈ S, c.1 = (addCorner lam rho hcompat i).1 := by
  rw [mem_rowCells]; refine and_congr_right fun _ => ⟨fun ⟨_, h1, h2, hr⟩ => by
    rcases (mem_nuOfIdx_iff lam rho hcompat S).mp h1 with h | h
    · exact absurd h h2
    · rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩; exact ⟨i, hi, hr.symm⟩,
    fun ⟨i, hi, hr⟩ => ⟨addCorner lam rho hcompat i, (mem_nuOfIdx_iff lam rho hcompat S).mpr
      (Or.inr (Finset.mem_image_of_mem _ hi)),
      (addCorner_isAddableCorner lam rho hcompat i).isAddable.notMem, hr.symm⟩⟩

private theorem mem_colCells_nu_iff (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) {c : ℕ × ℕ} :
    c ∈ colCells (nuOfIdx lam rho hcompat S) (lam ⊔ rho) ↔
      c ∈ nuOfIdx lam rho hcompat S ∧ ∃ j ∈ S, c.2 = (addCorner lam rho hcompat j).2 := by
  rw [mem_colCells]; refine and_congr_right fun _ => ⟨fun ⟨_, h1, h2, hc⟩ => by
    rcases (mem_nuOfIdx_iff lam rho hcompat S).mp h1 with h | h
    · exact absurd h h2
    · rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩; exact ⟨j, hj, hc.symm⟩,
    fun ⟨j, hj, hc⟩ => ⟨addCorner lam rho hcompat j, (mem_nuOfIdx_iff lam rho hcompat S).mpr
      (Or.inr (Finset.mem_image_of_mem _ hj)),
      (addCorner_isAddableCorner lam rho hcompat j).isAddable.notMem, hc.symm⟩⟩

private theorem mem_rowCells_mu_iff (R : Finset (Fin (remCount lam rho))) {c : ℕ × ℕ} :
    c ∈ rowCells (lam ⊓ rho) (muOfIdx lam rho R) ↔
      c ∈ lam ⊓ rho ∧ ∃ i ∈ R, c.1 = (remCorner lam rho i).1 := by
  rw [mem_rowCells]; refine and_congr_right fun _ => ⟨fun ⟨_, h1, h2, hr⟩ => by
    rcases Finset.mem_image.mp (by_contra fun hn =>
      h2 ((mem_muOfIdx_iff lam rho R).mpr ⟨h1, hn⟩)) with ⟨i, hi, rfl⟩
    exact ⟨i, hi, hr.symm⟩,
    fun ⟨i, hi, hr⟩ => ⟨remCorner lam rho i, (remCorner_isRemovableCorner lam rho i).isCorner.mem,
      fun hm => ((mem_muOfIdx_iff lam rho R).mp hm).2 (Finset.mem_image_of_mem _ hi), hr.symm⟩⟩

private theorem mem_colCells_mu_iff (R : Finset (Fin (remCount lam rho))) {c : ℕ × ℕ} :
    c ∈ colCells (lam ⊓ rho) (muOfIdx lam rho R) ↔
      c ∈ lam ⊓ rho ∧ ∃ j ∈ R, c.2 = (remCorner lam rho j).2 := by
  rw [mem_colCells]; refine and_congr_right fun _ => ⟨fun ⟨_, h1, h2, hc⟩ => by
    rcases Finset.mem_image.mp (by_contra fun hn =>
      h2 ((mem_muOfIdx_iff lam rho R).mpr ⟨h1, hn⟩)) with ⟨j, hj, rfl⟩
    exact ⟨j, hj, hc.symm⟩,
    fun ⟨j, hj, hc⟩ => ⟨remCorner lam rho j, (remCorner_isRemovableCorner lam rho j).isCorner.mem,
      fun hm => ((mem_muOfIdx_iff lam rho R).mp hm).2 (Finset.mem_image_of_mem _ hj), hc.symm⟩⟩

/-! ### 4. Hook-Length Identities (Telescoping and Cell-Bijection Pieces) -/

private def ptAddOf (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) :
    ℕ → Fin (remCount lam rho + 1) → ℤ × ℤ
  | 0 => ptO lam rho hcompat
  | _ => ptSbar lam rho hcompat

private def ptRemOf (lam rho : YoungDiagram) : ℕ → Fin (remCount lam rho) → ℤ × ℤ
  | 0 => ptR lam rho
  | _ => ptI lam rho

private theorem ptAddOf_coords (hcompat : IsCompatiblePair lam rho) {da : ℕ}
    (hda : da = 0 ∨ da = 1) (i : Fin (remCount lam rho + 1)) :
    (ptAddOf lam rho hcompat da i).1 = -((addCorner lam rho hcompat i).2 : ℤ) - (da : ℤ) ∧
      (ptAddOf lam rho hcompat da i).2 = ((addCorner lam rho hcompat i).1 : ℤ) + (da : ℤ) := by
  rcases hda with rfl | rfl <;> simp [ptAddOf, ptO_def, ptSbar_def]

private theorem ptRemOf_coords {da : ℕ} (hda : da = 0 ∨ da = 1) (i : Fin (remCount lam rho)) :
    (ptRemOf lam rho da i).1 = -((remCorner lam rho i).2 : ℤ) - (da : ℤ) ∧
      (ptRemOf lam rho da i).2 = ((remCorner lam rho i).1 : ℤ) + (da : ℤ) := by
  rcases hda with rfl | rfl <;> simp [ptRemOf, ptR_def, ptI_def]

private theorem filter_ge_eq_insert_gt {n : ℕ} (A : Finset (Fin n)) {i : Fin n} (hi : i ∈ A) :
    A.filter (fun j => i.1 ≤ j.1) = insert i (A.filter (fun j => i.1 < j.1)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hj, h⟩ => (eq_or_lt_of_le h).elim (fun e => Or.inl (Fin.ext e.symm))
    fun h => Or.inr ⟨hj, h⟩, fun h => h.elim (fun e => by subst e; exact ⟨hi, le_rfl⟩)
      fun ⟨hj, h⟩ => ⟨hj, le_of_lt h⟩⟩

private theorem prod_by_row {α M : Type*} [CommMonoid M] (A : Finset (ℕ × ℕ)) (I : Finset α)
    (corner : α → ℕ × ℕ) (hinj : Function.Injective fun i => (corner i).1)
    (hcov : ∀ c ∈ A, ∃ i ∈ I, c.1 = (corner i).1) (f : ℕ × ℕ → M) :
    ∏ c ∈ A, f c = ∏ i ∈ I, ∏ c ∈ A.filter (fun c => c.1 = (corner i).1), f c := by
  have hp : A = I.biUnion fun i => A.filter fun c => c.1 = (corner i).1 := by
    ext c; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hc => let ⟨i, hi, hr⟩ := hcov c hc; ⟨i, hi, hc, hr⟩, fun ⟨_, _, hc, _⟩ => hc⟩
  have hd : Set.PairwiseDisjoint (I : Set _) fun i => A.filter fun c => c.1 = (corner i).1 :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne (hinj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  conv_lhs => rw [hp]; rw [Finset.prod_biUnion hd]

private theorem prod_filter_succ_eq {d : ℕ} {M : Type*} [CommMonoid M] (k : ℕ)
    (A : Finset (Fin (d + 1))) (f : Fin (d + 1) → M) :
    (∏ j ∈ (Finset.univ.filter fun j : Fin d => k ≤ j.1).filter (fun j => j.succ ∈ A), f j.succ) =
      ∏ j ∈ A.filter (fun j => k < j.1), f j :=
  Finset.prod_bij (fun j _ => j.succ)
    (fun _ hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.2, Nat.lt_succ_of_le hj.1⟩)
    (fun _ _ _ _ h => Fin.succ_injective _ h)
    (fun j' hj' => by
      simp only [Finset.mem_filter] at hj'; rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j, rfl⟩
      · simp at hj'
      · exact ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hj'.2⟩, hj'.1⟩, rfl⟩)
    (fun _ _ => rfl)

private theorem prod_equiv_eq {α β M : Type*} [CommMonoid M] (e : α ≃ β)
    (A : Finset α) (B : Finset β) (hAB : ∀ x, x ∈ A ↔ e x ∈ B) {f : α → M} {g : β → M}
    (hfg : ∀ x ∈ A, f x = g (e x)) : ∏ y ∈ B, g y = ∏ x ∈ A, f x :=
  (Finset.prod_bij (fun x _ => e x) (fun x hx => (hAB x).mp hx) (fun _ _ _ _ h => e.injective h)
    (fun y hy => ⟨e.symm y, (hAB _).mpr (by simpa using hy), e.apply_symm_apply y⟩) hfg).symm

private theorem prod_equiv_filter {α β M : Type*} [CommMonoid M] (e : α ≃ β)
    (A : Finset α) (B : Finset β) (hAB : ∀ x, x ∈ A ↔ e x ∈ B) (P : α → Prop) (Q : β → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, P x ↔ Q (e x)) {f : α → M} {g : β → M}
    (hfg : ∀ x, f x = g (e x)) : ∏ y ∈ B.filter Q, g y = ∏ x ∈ A.filter P, f x :=
  prod_equiv_eq e (A.filter P) (B.filter Q) (fun x => by simp only [Finset.mem_filter, hAB, hPQ])
    (fun x _ => hfg x)

private theorem prod_row_add_hookFn {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {da dl : ℕ} (hdl : da + dl = 1) (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) :
    let nu := nuOfIdx lam rho hcompat S
    ∏ c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho,
        hookFn q t da dl lam c / hookFn q t da dl nu c =
      ∏ i ∈ S,
        (∏ j ∈ Finset.univ.filter (fun j : Fin (remCount lam rho) => i.1 ≤ j.1),
          (1 - ptVal q t (ptI lam rho j) / ptVal q t (ptAddOf lam rho hcompat da i))) /
        ((∏ j ∈ Sᶜ.filter (fun j => i.1 < j.1),
            (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptAddOf lam rho hcompat da i))) *
         (∏ j ∈ S.filter (fun j => i.1 ≤ j.1),
            (1 - t * (ptVal q t (ptO lam rho hcompat j) /
              ptVal q t (ptAddOf lam rho hcompat da i))))) := by
  intro nu; have hda : da = 0 ∨ da = 1 := by omega
  have hqt' := isGenericQT_iff.mp hqt; have hq := hqt'.1; have ht := hqt'.2.1
  set A := rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho
  rw [prod_by_row A S (addCorner lam rho hcompat)
    (addCorner_fst_strictMono lam rho hcompat).injective
    (fun _ hc => ((mem_rowCells_nu_iff hcompat S).mp (Finset.mem_sdiff.mp hc).1).2)]
  refine Finset.prod_congr rfl fun i hi => ?_
  set r := (addCorner lam rho hcompat i).1
  set Js := Finset.univ.filter fun j : Fin (remCount lam rho) => i.1 ≤ j.1
  have hblk_part : A.filter (fun c => c.1 = r) = insert (addCorner lam rho hcompat i)
      (Js.biUnion fun j =>
        (Finset.Icc (addCorner lam rho hcompat j.succ).2
          (remCorner lam rho j).2).image (r, ·)) := by
    ext ⟨r', k⟩
    simp only [A, nu, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_rowCells_nu_iff,
      mem_colCells_iff_colLen_lt, colLen_sup, Js]
    constructor
    · rintro ⟨⟨⟨hmn, _⟩, hnc⟩, rfl⟩
      have hk := mem_iff_lt_rowLen.mp hmn; dsimp only [r] at hk
      rw [rowLen_nu_add hcompat S hi] at hk
      by_cases hkeq : k = (addCorner lam rho hcompat i).2
      · exact Or.inl (Prod.ext rfl hkeq)
      · right; have hle : lam.colLen k ≤ rho.colLen k := by_contra fun hlt =>
          hnc ⟨mem_sup.mpr (Or.inl (mem_iff_lt_rowLen.mpr
            (by rw [← addCorner_snd_eq_rowLen lam rho hcompat i]; omega))), by omega⟩
        rcases (mem_col_block_iff hcompat i k).mp ⟨by omega, hle⟩ with ⟨j, hij, h1, h2⟩
        exact ⟨j, hij, k, ⟨h1, h2⟩, rfl⟩
    · rintro (heq | ⟨j, hij, _, ⟨hk1, hk2⟩, heq⟩)
      · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨(mem_nuOfIdx_iff lam rho hcompat S).mpr (Or.inr (Finset.mem_image_of_mem _ hi)),
          i, hi, rfl⟩, fun h => (addCorner_isAddableCorner lam rho hcompat i).isAddable.notMem h.1⟩,
          rfl⟩
      · cases heq; rcases (mem_col_block_iff hcompat i k).mpr ⟨j, hij, hk1, hk2⟩ with ⟨hk, hle⟩
        have hml : (r, k) ∈ lam := mem_iff_lt_rowLen.mpr
          (by rw [← addCorner_snd_eq_rowLen lam rho hcompat i]; omega)
        exact ⟨⟨⟨(mem_nuOfIdx_iff lam rho hcompat S).mpr (Or.inl (mem_sup.mpr (Or.inl hml))),
          i, hi, rfl⟩, fun h => by omega⟩, rfl⟩
  have hci_not : addCorner lam rho hcompat i ∉ Js.biUnion fun j =>
      (Finset.Icc (addCorner lam rho hcompat j.succ).2 (remCorner lam rho j).2).image (r, ·) := by
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_univ, true_and, Js]; rintro ⟨j, hij, k, ⟨hk1, hk2⟩, heq⟩
    have := ((mem_col_block_iff hcompat i k).mpr ⟨j, hij, hk1, hk2⟩).1
    have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
  rw [hblk_part, Finset.prod_insert hci_not, Finset.prod_biUnion (col_blocks_disj hcompat r Js)]
  have hcoords := ptAddOf_coords hcompat hda i
  have hdiag : hookFn q t da dl lam (addCorner lam rho hcompat i) /
      hookFn q t da dl nu (addCorner lam rho hcompat i) = 1 / (1 - t *
        (ptVal q t (ptO lam rho hcompat i) / ptVal q t (ptAddOf lam rho hcompat da i))) := by
    have hnl : addCorner lam rho hcompat i ∉ lam := fun hm =>
      (addCorner_isAddableCorner lam rho hcompat i).isAddable.notMem (mem_sup.mpr (Or.inl hm))
    have hmn : addCorner lam rho hcompat i ∈ nu :=
      (mem_nuOfIdx_iff lam rho hcompat S).mpr (Or.inr (Finset.mem_image_of_mem _ hi))
    rw [show hookFn q t da dl lam (addCorner lam rho hcompat i) = 1 by simp [hookFn, hnl],
      hookFn_eq_mul hq ht da dl 0 1 hmn (ptAddOf lam rho hcompat da i) (ptO lam rho hcompat i)
        (by rw [rowLen_nu_add hcompat S hi, hcoords.1]; simp [ptO_def])
        (by rw [colLen_nu_add hcompat S hi, hcoords.2]; simp [ptO_def]; omega),
      zpow_zero, zpow_one, one_mul]
  have hblk_val : ∀ j ∈ Js,
      ∏ c ∈ (Finset.Icc (addCorner lam rho hcompat j.succ).2 (remCorner lam rho j).2).image (r, ·),
        hookFn q t da dl lam c / hookFn q t da dl nu c =
        (1 - ptVal q t (ptI lam rho j) / ptVal q t (ptAddOf lam rho hcompat da i)) /
        (1 - (if j.succ ∈ S then t else 1) * (ptVal q t (ptO lam rho hcompat j.succ) /
            ptVal q t (ptAddOf lam rho hcompat da i))) := fun j hj => by
    have hij : i.1 ≤ j.1 := (Finset.mem_filter.mp hj).2
    have := remCorner_snd_lt_addCorner_snd lam rho hcompat j
    have := (addCorner_snd_strictAnti lam rho hcompat).antitone (show i ≤ j.castSucc from hij)
    have := addCorner_fst_le_remCorner_fst lam rho hcompat j
    have := (addCorner_fst_strictMono lam rho hcompat).monotone (show i ≤ j.castSucc from hij)
    have := remCorner_fst_lt_addCorner_fst lam rho hcompat j
    have hab := addCorner_snd_le_remCorner_snd lam rho hcompat j
    rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h),
      prod_Icc_telescope_r hab (fun k hk1 hk2 => by
        have hml : (r, k) ∈ lam := mem_iff_lt_rowLen.mpr
          (by rw [← addCorner_snd_eq_rowLen lam rho hcompat i]; omega)
        have hmn : (r, k + 1) ∈ nu := mem_iff_lt_rowLen.mpr
          (by rw [rowLen_nu_add hcompat S hi]; omega)
        have hno : ∀ l ∈ S, (addCorner lam rho hcompat l).2 ≠ k + 1 := fun l _ hl => by
          rcases lt_or_ge l j.succ with hlt | hge
          · have := (addCorner_snd_strictAnti lam rho hcompat).antitone
              (show l ≤ j.castSucc from Nat.le_of_lt_succ hlt); omega
          · have := (addCorner_snd_strictAnti lam rho hcompat).antitone hge; omega
        have hst := col_block_step hcompat j (by omega : _ ≤ k + 1) (by omega)
        have hcol : nu.colLen (k + 1) = lam.colLen k := by
          rw [colLen_nu_notMem hcompat S hno, colLen_sup, max_eq_right hst.1,
            hst.2 (by omega)]; simp
        simp only [hookFn, hml, hmn, ↓reduceIte, armLength_def, legLength_def, hcol]
        rw [rowLen_nu_add hcompat S hi, (addCorner_snd_eq_rowLen lam rho hcompat i).symm]
        congr 3; omega) (fun k _ => hookFn_ne_zero hqt (by omega) nu (r, k))]
    have hml : (r, (remCorner lam rho j).2) ∈ lam := mem_iff_lt_rowLen.mpr
      (by rw [← addCorner_snd_eq_rowLen lam rho hcompat i]; omega)
    have hmn : (r, (addCorner lam rho hcompat j.succ).2) ∈ nu := mem_iff_lt_rowLen.mpr
      (by rw [rowLen_nu_add hcompat S hi]; omega)
    congr 1
    · exact hookFn_eq_one_sub hq ht da dl hml (ptAddOf lam rho hcompat da i) (ptI lam rho j)
        (by rw [← addCorner_snd_eq_rowLen lam rho hcompat i, hcoords.1]; simp [ptI_def]; omega)
        (by rw [lam_colLen_remCorner j, hcoords.2]; simp [ptI_def]; dsimp only [r]; omega)
    · have hcol : nu.colLen (addCorner lam rho hcompat j.succ).2 =
          (addCorner lam rho hcompat j.succ).1 + if j.succ ∈ S then 1 else 0 := by
        split_ifs with hjs
        · exact colLen_nu_add hcompat S hjs
        · rw [colLen_nu_notMem hcompat S (fun l hl heq => by
            have : l = j.succ := (addCorner_snd_strictAnti lam rho hcompat).injective heq
            exact hjs (this ▸ hl)), colLen_sup,
            max_eq_right (col_block_step hcompat j le_rfl hab).1,
            rho_colLen_addCorner_succ hcompat j, Nat.add_zero]
      rw [hookFn_eq_mul hq ht da dl 0 (if j.succ ∈ S then 1 else 0) hmn
        (ptAddOf lam rho hcompat da i) (ptO lam rho hcompat j.succ)
        (by rw [rowLen_nu_add hcompat S hi, hcoords.1]; simp [ptO_def]; omega)
        (by rw [hcol, hcoords.2]; simp [ptO_def]; dsimp only [r]; split_ifs <;> omega)]
      split_ifs <;> simp
  rw [hdiag, Finset.prod_congr rfl hblk_val, Finset.prod_div_distrib, div_mul_div_comm, one_mul]
  congr 1; rw [← Finset.prod_filter_mul_prod_filter_not Js (fun j => j.succ ∈ S)]
  let f1 := fun j =>
    1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptAddOf lam rho hcompat da i)
  let f2 := fun j => 1 - t * (ptVal q t (ptO lam rho hcompat j) /
    ptVal q t (ptAddOf lam rho hcompat da i))
  have h1 : ∏ j ∈ Js.filter (fun j => j.succ ∉ S), (1 - (if j.succ ∈ S then t else 1) *
      (ptVal q t (ptO lam rho hcompat j.succ) / ptVal q t (ptAddOf lam rho hcompat da i))) =
      ∏ j ∈ Sᶜ.filter (fun j => i.1 < j.1), f1 j :=
    (Finset.prod_congr (Finset.filter_congr fun _ _ => Finset.mem_compl.symm) fun j hj => by
      simp [f1, Finset.mem_compl.mp (Finset.mem_filter.mp hj).2]).trans
      (prod_filter_succ_eq i.1 Sᶜ f1)
  have h2 : f2 i * (∏ j ∈ Js.filter (fun j => j.succ ∈ S), (1 - (if j.succ ∈ S then t else 1) *
      (ptVal q t (ptO lam rho hcompat j.succ) / ptVal q t (ptAddOf lam rho hcompat da i)))) =
      ∏ j ∈ S.filter (fun j => i.1 ≤ j.1), f2 j := by
    rw [filter_ge_eq_insert_gt S hi, Finset.prod_insert (by simp)]; congr 1
    exact (Finset.prod_congr rfl fun j hj => by simp [f2, (Finset.mem_filter.mp hj).2]).trans
      (prod_filter_succ_eq i.1 S f2)
  change _ = (∏ j ∈ Sᶜ.filter (fun j => i.1 < j.1), f1 j) *
    (∏ j ∈ S.filter (fun j => i.1 ≤ j.1), f2 j)
  rw [← h1, ← h2]; dsimp only [f2]; ring

private theorem prod_row_rem_hookFn {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {da dl : ℕ} (hdl : da + dl = 1) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) :
    let mu := muOfIdx lam rho R
    ∏ c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho),
        hookFn q t da dl rho c / hookFn q t da dl mu c =
      ∏ i ∈ R,
        (∏ j ∈ Finset.univ.filter (fun j : Fin (remCount lam rho + 1) => i.1 < j.1),
          (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptRemOf lam rho da i))) /
        ((∏ j ∈ Rᶜ.filter (fun j => i.1 < j.1),
            (1 - ptVal q t (ptI lam rho j) / ptVal q t (ptRemOf lam rho da i))) *
         (∏ j ∈ R.filter (fun j => i.1 < j.1),
            (1 - t⁻¹ * (ptVal q t (ptI lam rho j) / ptVal q t (ptRemOf lam rho da i))))) := by
  intro mu; have hda : da = 0 ∨ da = 1 := by omega
  have hqt' := isGenericQT_iff.mp hqt; have hq := hqt'.1; have ht := hqt'.2.1
  set A := rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho)
  rw [prod_by_row A R (remCorner lam rho) (remCorner_fst_strictMono lam rho).injective
    (fun _ hc => ((mem_rowCells_mu_iff R).mp (Finset.mem_sdiff.mp hc).1).2)]
  refine Finset.prod_congr rfl fun i hi => ?_
  set r := (remCorner lam rho i).1
  set Js := Finset.univ.filter fun j : Fin (remCount lam rho) => i.1 ≤ j.1
  have hri := isRemovableCorner_iff_rowLen.mp (remCorner_isRemovableCorner lam rho i)
  have hblk_part : A.filter (fun c => c.1 = r) = Js.biUnion fun j =>
      (Finset.Icc (addCorner lam rho hcompat j.succ).2 (remCorner lam rho j).2).image (r, ·) := by
    ext ⟨r', k⟩
    simp only [A, mu, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_univ, true_and, mem_rowCells_mu_iff, mem_colCells_iff_colLen_lt,
      colLen_inf, Js]
    constructor
    · rintro ⟨⟨⟨hinf, _⟩, hnc⟩, rfl⟩
      have hk := mem_iff_lt_rowLen.mp hinf; rw [rowLen_inf] at hk; dsimp only [r] at hk
      have hle : lam.colLen k ≤ rho.colLen k := by_contra fun hlt =>
        hnc ⟨(mem_inf.mp hinf).1, by omega⟩
      have := remCorner_snd_lt_addCorner_snd lam rho hcompat i
      rcases (mem_col_block_iff hcompat i.castSucc k).mp ⟨by omega, hle⟩ with ⟨j, hij, h1, h2⟩
      exact ⟨j, hij, k, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨j, hij, _, ⟨hk1, hk2⟩, heq⟩; cases heq
      have := (remCorner_snd_strictAnti lam rho).antitone (show i ≤ j from hij)
      have hle := (col_block_step hcompat j hk1 hk2).1
      exact ⟨⟨⟨mem_iff_lt_rowLen.mpr (by rw [rowLen_inf]; dsimp only [r]; omega), i, hi, rfl⟩,
        fun h => by omega⟩, rfl⟩
  rw [hblk_part, Finset.prod_biUnion (col_blocks_disj hcompat r Js)]
  have hcoords := ptRemOf_coords (lam := lam) (rho := rho) hda i
  have hblk_val : ∀ j ∈ Js,
      ∏ c ∈ (Finset.Icc (addCorner lam rho hcompat j.succ).2 (remCorner lam rho j).2).image (r, ·),
        hookFn q t da dl rho c / hookFn q t da dl mu c =
        (1 - ptVal q t (ptO lam rho hcompat j.succ) / ptVal q t (ptRemOf lam rho da i)) /
        (if j = i then 1 else 1 - (if j ∈ R then t⁻¹ else 1) *
          (ptVal q t (ptI lam rho j) / ptVal q t (ptRemOf lam rho da i))) := fun j hj => by
    have hij : i.1 ≤ j.1 := (Finset.mem_filter.mp hj).2
    have := (remCorner_snd_strictAnti lam rho).antitone (show i ≤ j from hij)
    have := (remCorner_fst_strictMono lam rho).monotone (show i ≤ j from hij)
    have := remCorner_fst_lt_addCorner_fst lam rho hcompat j
    have hab := addCorner_snd_le_remCorner_snd lam rho hcompat j
    rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h),
      prod_Icc_telescope_l hab (fun k hk1 hk2 => by
        have hmr : (r, k + 1) ∈ rho := mem_iff_lt_rowLen.mpr (by dsimp only [r]; omega)
        have hmm : (r, k) ∈ mu := mem_iff_lt_rowLen.mpr (by rw [rowLen_mu_rem R hi]; omega)
        have hno : ∀ l ∈ R, (remCorner lam rho l).2 ≠ k := fun l _ hl => by
          rcases lt_or_ge j l with hlt | hge
          · have := (addCorner_snd_strictAnti lam rho hcompat).antitone
              (show j.succ ≤ l.castSucc by change j.1 + 1 ≤ l.1; omega)
            have := remCorner_snd_lt_addCorner_snd lam rho hcompat l; omega
          · rcases eq_or_lt_of_le hge with rfl | hlt
            · omega
            · have ha := remCorner_snd_strictAnti lam rho hlt; dsimp only at ha; omega
        have hst1 := (col_block_step hcompat j hk1 (by omega)).1
        have hst2 := (col_block_step hcompat j (by omega : _ ≤ k + 1) (by omega)).2 (by omega)
        have hcol : rho.colLen (k + 1) = mu.colLen k := by
          rw [colLen_mu_notMem R hno, colLen_inf, min_eq_left hst1, hst2]; simp
        simp only [hookFn, hmr, hmm, ↓reduceIte, armLength_def, legLength_def, hcol]
        rw [hri.2.1, rowLen_mu_rem R hi]; congr 3; omega)
        (fun k _ => hookFn_ne_zero hqt (by omega) rho (r, k))]
    have hmr : (r, (addCorner lam rho hcompat j.succ).2) ∈ rho :=
      mem_iff_lt_rowLen.mpr (by dsimp only [r]; omega)
    congr 1
    · exact hookFn_eq_one_sub hq ht da dl hmr (ptRemOf lam rho da i) (ptO lam rho hcompat j.succ)
        (by rw [hri.2.1, hcoords.1]; simp [ptO_def]; omega)
        (by rw [rho_colLen_addCorner_succ hcompat j, hcoords.2]; simp [ptO_def]
            dsimp only [r]; omega)
    · by_cases hjeq : j = i
      · subst hjeq; have hnm : (r, (remCorner lam rho j).2) ∉ mu := fun hm =>
          ((mem_muOfIdx_iff lam rho R).mp hm).2 (Finset.mem_image_of_mem _ hi)
        simp [hookFn, hnm]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hjeq)]
        have hij_lt : i < j := lt_of_le_of_ne hij (Ne.symm hjeq)
        have hlt_snd := remCorner_snd_strictAnti lam rho hij_lt
        have hlt_fst := remCorner_fst_strictMono lam rho hij_lt; dsimp only at hlt_snd hlt_fst
        have hmm : (r, (remCorner lam rho j).2) ∈ mu := mem_iff_lt_rowLen.mpr
          (by rw [rowLen_mu_rem R hi]; omega)
        have hcol : mu.colLen (remCorner lam rho j).2 =
            (remCorner lam rho j).1 + if j ∈ R then 0 else 1 := by
          split_ifs with hjr
          · exact colLen_mu_rem R hjr
          · rw [colLen_mu_notMem R (fun l hl heq => by
              have : l = j := (remCorner_snd_strictAnti lam rho).injective heq
              exact hjr (this ▸ hl)), colLen_inf,
              min_eq_left (col_block_step hcompat j hab le_rfl).1, lam_colLen_remCorner j]
        rw [hookFn_eq_mul hq ht da dl 0 (if j ∈ R then -1 else 0) hmm (ptRemOf lam rho da i)
          (ptI lam rho j) (by rw [rowLen_mu_rem R hi, hcoords.1]; simp [ptI_def]; omega)
          (by rw [hcol, hcoords.2]; simp [ptI_def]; dsimp only [r]; split_ifs <;> omega)]
        split_ifs <;> simp
  rw [Finset.prod_congr rfl hblk_val, Finset.prod_div_distrib]; congr 1
  · simpa [Js] using prod_filter_succ_eq i.1 Finset.univ
      (fun j => 1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptRemOf lam rho da i))
  · rw [show Js = insert i (Finset.univ.filter fun j => i.1 < j.1) from
        filter_ge_eq_insert_gt Finset.univ (Finset.mem_univ i),
      Finset.prod_insert (by simp), ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul,
      ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun j => i.1 < j.1) (· ∈ R),
      mul_comm]
    congr 1
    · refine Finset.prod_congr (by ext j; simp [and_comm]) fun j hj => ?_
      have h1 := Finset.mem_compl.mp (Finset.mem_filter.mp hj).1
      have h2 := (Finset.mem_filter.mp hj).2
      have hne : j ≠ i := fun h => by subst h; omega
      simp [hne, h1]
    · refine Finset.prod_congr (by ext j; simp [and_comm]) fun j hj => ?_
      have h1 := (Finset.mem_filter.mp hj).1; have h2 := (Finset.mem_filter.mp hj).2
      have hne : j ≠ i := fun h => by subst h; omega
      simp [hne, h1]

private def revIdx {m n : ℕ} (h : m = n) : Fin m ≃ Fin n :=
  Fin.revPerm.trans (finCongr h)

private theorem revIdx_val {m n : ℕ} (h : m = n) (x : Fin m) :
    (revIdx h x).1 = m - 1 - x.1 := by
  simp only [revIdx, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast,
    Fin.val_rev]; omega

private theorem ptVal_inv {K : Type*} [Field K] (q t : K) (p : ℤ × ℤ) :
    ptVal q⁻¹ t⁻¹ p = (ptVal q t p)⁻¹ := by simp [ptVal_def, mul_comm]

private theorem ptVal_ptR_rev {K : Type*} [Field K] (q t : K) (i : Fin (remCount lam rho)) :
    ptVal t q (ptR rho.transpose lam.transpose (revIdx (remCount_transpose lam rho).symm i)) =
      (ptVal q t (ptR lam rho i))⁻¹ := by rw [← ptVal_inv, ← ptVal_ptR_transpose]; rfl

private theorem ptVal_ptI_rev {K : Type*} [Field K] (q t : K) (i : Fin (remCount lam rho)) :
    ptVal t q (ptI rho.transpose lam.transpose (revIdx (remCount_transpose lam rho).symm i)) =
      (ptVal q t (ptI lam rho i))⁻¹ := by rw [← ptVal_inv, ← ptVal_ptI_transpose]; rfl

private theorem ptVal_ptO_rev {K : Type*} [Field K] (q t : K) (hcompat : IsCompatiblePair lam rho)
    (i : Fin (remCount lam rho + 1)) :
    ptVal t q (ptO rho.transpose lam.transpose (isCompatiblePair_transpose hcompat)
      (revIdx (congrArg (· + 1) (remCount_transpose lam rho).symm) i)) =
      (ptVal q t (ptO lam rho hcompat i))⁻¹ := by rw [← ptVal_inv, ← ptVal_ptO_transpose]; rfl

private theorem ptVal_ptAddOf_tr {K : Type*} [Field K] (q t : K)
    (hcompat : IsCompatiblePair lam rho) (da : ℕ) (j : Fin (remCount lam rho + 1)) :
    ptVal t q (ptAddOf rho.transpose lam.transpose (isCompatiblePair_transpose hcompat) da
      (revIdx (congrArg (· + 1) (remCount_transpose lam rho).symm) j)) =
      (ptVal q t (ptAddOf lam rho hcompat da j))⁻¹ := by
  cases da with
  | zero => exact ptVal_ptO_rev q t hcompat j
  | succ _ => simp only [ptAddOf]; rw [← ptVal_inv, ← ptVal_ptSbar_transpose]; rfl

private theorem ptVal_ptRemOf_tr {K : Type*} [Field K] (q t : K) (da : ℕ)
    (j : Fin (remCount lam rho)) :
    ptVal t q (ptRemOf rho.transpose lam.transpose da
      (revIdx (remCount_transpose lam rho).symm j)) =
      (ptVal q t (ptRemOf lam rho da j))⁻¹ := by
  cases da with
  | zero => exact ptVal_ptR_rev q t j
  | succ _ => exact ptVal_ptI_rev q t j

private theorem prod_sdiff_col_eq_row_tr {K : Type*} [Field K] (q t : K) (da dl : ℕ)
    (A B C D X Y : YoungDiagram) :
    ∏ c ∈ colCells A B \ rowCells C D, hookFn q t da dl X c / hookFn q t da dl Y c =
      ∏ c ∈ rowCells A.transpose B.transpose \ colCells C.transpose D.transpose,
        hookFn t q dl da X.transpose c / hookFn t q dl da Y.transpose c := by
  rw [rowCells_transpose, colCells_transpose]
  have hs : (colCells A B).map (Equiv.prodComm ℕ ℕ).toEmbedding \
      (rowCells C D).map (Equiv.prodComm ℕ ℕ).toEmbedding =
      (colCells A B \ rowCells C D).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
    ext c; simp [Finset.mem_map_equiv]
  rw [hs, Finset.prod_map]; exact Finset.prod_congr rfl fun _ _ => by
    simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, hookFn_transpose, Prod.swap_swap]

private theorem prod_col_add_hookFn {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {da dl : ℕ} (hdl : da + dl = 1) (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) :
    let nu := nuOfIdx lam rho hcompat S
    ∏ c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam,
        hookFn q t da dl rho c / hookFn q t da dl nu c =
      ∏ j ∈ S,
        (∏ i ∈ Finset.univ.filter (fun i : Fin (remCount lam rho) => i.1 < j.1),
          (1 - ptVal q t (ptAddOf lam rho hcompat dl j) / ptVal q t (ptI lam rho i))) /
        ((∏ i ∈ Sᶜ.filter (fun i => i.1 < j.1),
            (1 - ptVal q t (ptAddOf lam rho hcompat dl j) / ptVal q t (ptO lam rho hcompat i))) *
         (∏ i ∈ S.filter (fun i => i.1 ≤ j.1),
            (1 - q * (ptVal q t (ptAddOf lam rho hcompat dl j) /
              ptVal q t (ptO lam rho hcompat i))))) := by
  intro nu; set eR := revIdx (remCount_transpose lam rho).symm
  set eS := revIdx (congrArg (· + 1) (remCount_transpose lam rho).symm)
  set S' := S.map eS.toEmbedding; have htr := isCompatiblePair_transpose hcompat
  have hnu_tr : nu.transpose = nuOfIdx rho.transpose lam.transpose htr S' := by
    rw [nuOfIdx_transpose]; dsimp only [S']; rw [Finset.map_eq_image]; rfl
  rw [prod_sdiff_col_eq_row_tr, transpose_sup, sup_comm lam.transpose rho.transpose, hnu_tr,
    prod_row_add_hookFn (isGenericQT_symm hqt) (by omega : dl + da = 1) htr S', Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hX := ptVal_ptAddOf_tr q t hcompat dl j; simp only [Equiv.coe_toEmbedding]; congr 1
  · exact prod_equiv_filter eR Finset.univ Finset.univ (fun _ => by simp) _ _
      (fun i => by have := i.2; have := j.2; dsimp only [eR, eS]; simp only [revIdx_val]; omega)
      (fun i => by dsimp only [eR, eS]; rw [ptVal_ptI_rev, hX, inv_div_inv])
  · congr 1
    · exact prod_equiv_filter eS Sᶜ S'ᶜ (fun i => by simp [S']) _ _
        (fun i => by have := i.2; have := j.2; dsimp only [eS]; simp only [revIdx_val]; omega)
        (fun i => by dsimp only [eS]; rw [ptVal_ptO_rev, hX, inv_div_inv])
    · exact prod_equiv_filter eS S S' (fun i => by simp [S']) _ _
        (fun i => by have := i.2; have := j.2; dsimp only [eS]; simp only [revIdx_val]; omega)
        (fun i => by dsimp only [eS]; rw [ptVal_ptO_rev, hX, inv_div_inv])

private theorem prod_col_rem_hookFn {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {da dl : ℕ} (hdl : da + dl = 1) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) :
    let mu := muOfIdx lam rho R
    ∏ c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho),
        hookFn q t da dl lam c / hookFn q t da dl mu c =
      ∏ j ∈ R,
        (∏ i ∈ Finset.univ.filter (fun i : Fin (remCount lam rho + 1) => i.1 ≤ j.1),
          (1 - ptVal q t (ptRemOf lam rho dl j) / ptVal q t (ptO lam rho hcompat i))) /
        ((∏ i ∈ Rᶜ.filter (fun i => i.1 < j.1),
            (1 - ptVal q t (ptRemOf lam rho dl j) / ptVal q t (ptI lam rho i))) *
         (∏ i ∈ R.filter (fun i => i.1 < j.1),
            (1 - q⁻¹ * (ptVal q t (ptRemOf lam rho dl j) / ptVal q t (ptI lam rho i))))) := by
  intro mu; set eR := revIdx (remCount_transpose lam rho).symm
  set eS := revIdx (congrArg (· + 1) (remCount_transpose lam rho).symm)
  set R' := R.map eR.toEmbedding; have htr := isCompatiblePair_transpose hcompat
  have hmu_tr : mu.transpose = muOfIdx rho.transpose lam.transpose R' := by
    rw [muOfIdx_transpose]; dsimp only [R']; rw [Finset.map_eq_image]; rfl
  rw [prod_sdiff_col_eq_row_tr, transpose_inf, inf_comm lam.transpose rho.transpose, hmu_tr,
    prod_row_rem_hookFn (isGenericQT_symm hqt) (by omega : dl + da = 1) htr R', Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hY := ptVal_ptRemOf_tr (lam := lam) (rho := rho) q t dl j
  simp only [Equiv.coe_toEmbedding]; congr 1
  · exact prod_equiv_filter eS Finset.univ Finset.univ (fun _ => by simp) _ _
      (fun i => by have := i.2; have := j.2; dsimp only [eR, eS]; simp only [revIdx_val]; omega)
      (fun i => by dsimp only [eR, eS]; rw [ptVal_ptO_rev, hY, inv_div_inv])
  · congr 1
    · exact prod_equiv_filter eR Rᶜ R'ᶜ (fun i => by simp [R']) _ _
        (fun i => by have := i.2; have := j.2; dsimp only [eR]; simp only [revIdx_val]; omega)
        (fun i => by dsimp only [eR]; rw [ptVal_ptI_rev, hY, inv_div_inv])
    · exact prod_equiv_filter eR R R' (fun i => by simp [R']) _ _
        (fun i => by have := i.2; have := j.2; dsimp only [eR]; simp only [revIdx_val]; omega)
        (fun i => by dsimp only [eR]; rw [ptVal_ptI_rev, hY, inv_div_inv])

end InternalHelpers

section TelescopingIdentities

variable {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t) (lam rho : YoungDiagram)
  (hcompat : IsCompatiblePair lam rho)
include hqt

/-- Row hook-length product along `ν / (λ ⊔ ρ)` outside columns of `(λ ⊔ ρ) / ρ` for `h^ℓ`. -/
theorem prod_row_add_hl (S : Finset (Fin (remCount lam rho + 1))) :
    let nu := nuOfIdx lam rho hcompat S
    ∏ c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho, hl q t lam c / hl q t nu c =
      ∏ i ∈ S, (∏ j ∈ Finset.univ.filter (fun j : Fin (remCount lam rho) => i.1 ≤ j.1),
          (1 - ptVal q t (ptI lam rho j) / ptVal q t (ptO lam rho hcompat i))) /
        ((∏ j ∈ Sᶜ.filter (fun j => i.1 < j.1),
            (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptO lam rho hcompat i))) *
         (∏ j ∈ S.filter (fun j => i.1 ≤ j.1),
            (1 - t * (ptVal q t (ptO lam rho hcompat j) /
              ptVal q t (ptO lam rho hcompat i))))) := by
  simpa only [hookFn_hl, ptAddOf] using prod_row_add_hookFn hqt (da := 0) (dl := 1) rfl hcompat S

/-- Companion row hook-length product along `ν / (λ ⊔ ρ)` outside columns of `(λ ⊔ ρ) / ρ`
for `h^a`. -/
theorem prod_row_add_ha (S : Finset (Fin (remCount lam rho + 1))) :
    let nu := nuOfIdx lam rho hcompat S
    ∏ c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho, ha q t lam c / ha q t nu c =
      ∏ i ∈ S, (∏ j ∈ Finset.univ.filter (fun j : Fin (remCount lam rho) => i.1 ≤ j.1),
          (1 - ptVal q t (ptI lam rho j) / ptVal q t (ptSbar lam rho hcompat i))) /
        ((∏ j ∈ Sᶜ.filter (fun j => i.1 < j.1),
            (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptSbar lam rho hcompat i))) *
         (∏ j ∈ S.filter (fun j => i.1 ≤ j.1),
            (1 - t * (ptVal q t (ptO lam rho hcompat j) /
              ptVal q t (ptSbar lam rho hcompat i))))) := by
  simpa only [hookFn_ha, ptAddOf] using prod_row_add_hookFn hqt (da := 1) (dl := 0) rfl hcompat S

/-- Column hook-length product along `ν / (λ ⊔ ρ)` outside rows of `(λ ⊔ ρ) / λ` for `h^a`. -/
theorem prod_col_add_ha (S : Finset (Fin (remCount lam rho + 1))) :
    let nu := nuOfIdx lam rho hcompat S
    ∏ c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam, ha q t rho c / ha q t nu c =
      ∏ j ∈ S, (∏ i ∈ Finset.univ.filter (fun i : Fin (remCount lam rho) => i.1 < j.1),
          (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptI lam rho i))) /
        ((∏ i ∈ Sᶜ.filter (fun i => i.1 < j.1),
            (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptO lam rho hcompat i))) *
         (∏ i ∈ S.filter (fun i => i.1 ≤ j.1),
            (1 - q * (ptVal q t (ptO lam rho hcompat j) /
              ptVal q t (ptO lam rho hcompat i))))) := by
  simpa only [hookFn_ha, ptAddOf] using prod_col_add_hookFn hqt (da := 1) (dl := 0) rfl hcompat S

/-- Companion column hook-length product along `ν / (λ ⊔ ρ)` outside rows of `(λ ⊔ ρ) / λ`
for `h^ℓ`. -/
theorem prod_col_add_hl (S : Finset (Fin (remCount lam rho + 1))) :
    let nu := nuOfIdx lam rho hcompat S
    ∏ c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam, hl q t rho c / hl q t nu c =
      ∏ j ∈ S, (∏ i ∈ Finset.univ.filter (fun i : Fin (remCount lam rho) => i.1 < j.1),
          (1 - ptVal q t (ptSbar lam rho hcompat j) / ptVal q t (ptI lam rho i))) /
        ((∏ i ∈ Sᶜ.filter (fun i => i.1 < j.1),
            (1 - ptVal q t (ptSbar lam rho hcompat j) / ptVal q t (ptO lam rho hcompat i))) *
         (∏ i ∈ S.filter (fun i => i.1 ≤ j.1),
            (1 - q * (ptVal q t (ptSbar lam rho hcompat j) /
              ptVal q t (ptO lam rho hcompat i))))) := by
  simpa only [hookFn_hl, ptAddOf] using prod_col_add_hookFn hqt (da := 0) (dl := 1) rfl hcompat S

/-- Row hook-length product along `(λ ⊓ ρ) / μ` outside columns of `λ / (λ ⊓ ρ)` for `h^ℓ`. -/
theorem prod_row_rem_hl (R : Finset (Fin (remCount lam rho))) :
    let mu := muOfIdx lam rho R
    ∏ c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho), hl q t rho c / hl q t mu c =
      ∏ i ∈ R, (∏ j ∈ Finset.univ.filter (fun j : Fin (remCount lam rho + 1) => i.1 < j.1),
          (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptR lam rho i))) /
        ((∏ j ∈ Rᶜ.filter (fun j => i.1 < j.1),
            (1 - ptVal q t (ptI lam rho j) / ptVal q t (ptR lam rho i))) *
         (∏ j ∈ R.filter (fun j => i.1 < j.1),
            (1 - t⁻¹ * (ptVal q t (ptI lam rho j) / ptVal q t (ptR lam rho i))))) := by
  simpa only [hookFn_hl, ptRemOf] using prod_row_rem_hookFn hqt (da := 0) (dl := 1) rfl hcompat R

/-- Companion row hook-length product along `(λ ⊓ ρ) / μ` outside columns of `λ / (λ ⊓ ρ)`
for `h^a`. -/
theorem prod_row_rem_ha (R : Finset (Fin (remCount lam rho))) :
    let mu := muOfIdx lam rho R
    ∏ c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho), ha q t rho c / ha q t mu c =
      ∏ i ∈ R, (∏ j ∈ Finset.univ.filter (fun j : Fin (remCount lam rho + 1) => i.1 < j.1),
          (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptI lam rho i))) /
        ((∏ j ∈ Rᶜ.filter (fun j => i.1 < j.1),
            (1 - ptVal q t (ptI lam rho j) / ptVal q t (ptI lam rho i))) *
         (∏ j ∈ R.filter (fun j => i.1 < j.1),
            (1 - t⁻¹ * (ptVal q t (ptI lam rho j) / ptVal q t (ptI lam rho i))))) := by
  simpa only [hookFn_ha, ptRemOf] using prod_row_rem_hookFn hqt (da := 1) (dl := 0) rfl hcompat R

/-- Column hook-length product along `(λ ⊓ ρ) / μ` outside rows of `ρ / (λ ⊓ ρ)` for `h^a`. -/
theorem prod_col_rem_ha (R : Finset (Fin (remCount lam rho))) :
    let mu := muOfIdx lam rho R
    ∏ c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho), ha q t lam c / ha q t mu c =
      ∏ j ∈ R, (∏ i ∈ Finset.univ.filter (fun i : Fin (remCount lam rho + 1) => i.1 ≤ j.1),
          (1 - ptVal q t (ptR lam rho j) / ptVal q t (ptO lam rho hcompat i))) /
        ((∏ i ∈ Rᶜ.filter (fun i => i.1 < j.1),
            (1 - ptVal q t (ptR lam rho j) / ptVal q t (ptI lam rho i))) *
         (∏ i ∈ R.filter (fun i => i.1 < j.1),
            (1 - q⁻¹ * (ptVal q t (ptR lam rho j) / ptVal q t (ptI lam rho i))))) := by
  simpa only [hookFn_ha, ptRemOf] using prod_col_rem_hookFn hqt (da := 1) (dl := 0) rfl hcompat R

/-- Companion column hook-length product along `(λ ⊓ ρ) / μ` outside rows of `ρ / (λ ⊓ ρ)`
for `h^ℓ`. -/
theorem prod_col_rem_hl (R : Finset (Fin (remCount lam rho))) :
    let mu := muOfIdx lam rho R
    ∏ c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho), hl q t lam c / hl q t mu c =
      ∏ j ∈ R, (∏ i ∈ Finset.univ.filter (fun i : Fin (remCount lam rho + 1) => i.1 ≤ j.1),
          (1 - ptVal q t (ptI lam rho j) / ptVal q t (ptO lam rho hcompat i))) /
        ((∏ i ∈ Rᶜ.filter (fun i => i.1 < j.1),
            (1 - ptVal q t (ptI lam rho j) / ptVal q t (ptI lam rho i))) *
         (∏ i ∈ R.filter (fun i => i.1 < j.1),
            (1 - q⁻¹ * (ptVal q t (ptI lam rho j) / ptVal q t (ptI lam rho i))))) := by
  simpa only [hookFn_hl, ptRemOf] using prod_col_rem_hookFn hqt (da := 0) (dl := 1) rfl hcompat R

end TelescopingIdentities

section CellBijectionIdentities

variable {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) (lam rho : YoungDiagram)

private theorem prod_bij_cells {α β M : Type*} [CommMonoid M] (C : Finset (ℕ × ℕ))
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)]
    (f : α → ℕ × ℕ) (g : β → ℕ × ℕ)
    (hf : Function.Injective fun a => (f a).1) (hg : Function.Injective fun b => (g b).2)
    (hmem : ∀ a ∈ A, ∀ b ∈ B, P a b → ((f a).1, (g b).2) ∈ C)
    (hsurj : ∀ c ∈ C, ∃ a ∈ A, ∃ b ∈ B, P a b ∧ c.1 = (f a).1 ∧ c.2 = (g b).2)
    {valC : ℕ × ℕ → M} {valP : α × β → M}
    (heq : ∀ a ∈ A, ∀ b ∈ B, P a b → ((f a).1, (g b).2) ∈ C →
      valC ((f a).1, (g b).2) = valP (a, b)) :
    ∏ c ∈ C, valC c = ∏ p ∈ (A ×ˢ B).filter (fun p => P p.1 p.2), valP p :=
  (Finset.prod_bij (fun p _ => ((f p.1).1, (g p.2).2))
    (fun _ hp => let ⟨hm, hP⟩ := Finset.mem_filter.mp hp
      let ⟨ha, hb⟩ := Finset.mem_product.mp hm; hmem _ ha _ hb hP)
    (fun _ _ _ _ h => Prod.ext (hf (by simpa using congrArg Prod.fst h))
      (hg (by simpa using congrArg Prod.snd h)))
    (fun c hc => let ⟨a, ha, b, hb, hP, h1, h2⟩ := hsurj c hc
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hP⟩,
        Prod.ext h1.symm h2.symm⟩)
    (fun _ hp => let ⟨hm, hP⟩ := Finset.mem_filter.mp hp
      let ⟨ha, hb⟩ := Finset.mem_product.mp hm; (heq _ ha _ hb hP (hmem _ ha _ hb hP)).symm)).symm

include hq ht

/-- Hook-length product identity over cells in both rows and columns of `ν / (λ ⊔ ρ)`. -/
theorem prod_add_add_hook (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) :
    let nu := nuOfIdx lam rho hcompat S
    ∏ c ∈ rowCells nu (lam ⊔ rho) ∩ colCells nu (lam ⊔ rho), hl q t nu c * ha q t nu c =
      ∏ p ∈ (S ×ˢ S).filter (fun p => p.1.1 ≤ p.2.1),
        (1 - t * (ptVal q t (ptO lam rho hcompat p.2) / ptVal q t (ptO lam rho hcompat p.1))) *
        (1 - q * (ptVal q t (ptO lam rho hcompat p.2) / ptVal q t (ptO lam rho hcompat p.1))) := by
  intro nu
  refine prod_bij_cells _ S S (fun i j => i.1 ≤ j.1)
    (addCorner lam rho hcompat) (addCorner lam rho hcompat)
    (addCorner_fst_strictMono lam rho hcompat).injective
    (addCorner_snd_strictAnti lam rho hcompat).injective (fun i hi j hj hle => ?_) (fun c hc => ?_)
    (fun i hi j hj hle hc => ?_)
  · have := (addCorner_snd_strictAnti lam rho hcompat).antitone (show i ≤ j from hle)
    have hmn : ((addCorner lam rho hcompat i).1, (addCorner lam rho hcompat j).2) ∈ nu :=
      mem_iff_lt_rowLen.mpr (by rw [rowLen_nu_add hcompat S hi]; omega)
    exact Finset.mem_inter.mpr ⟨(mem_rowCells_nu_iff hcompat S).mpr ⟨hmn, i, hi, rfl⟩,
      (mem_colCells_nu_iff hcompat S).mpr ⟨hmn, j, hj, rfl⟩⟩
  · rcases Finset.mem_inter.mp hc with ⟨hr, hcol⟩
    rcases (mem_rowCells_nu_iff hcompat S).mp hr with ⟨hmn, i, hi, h1⟩
    rcases (mem_colCells_nu_iff hcompat S).mp hcol with ⟨_, j, hj, h2⟩
    have hlt := mem_iff_lt_rowLen.mp hmn; rw [h1, h2, rowLen_nu_add hcompat S hi] at hlt
    exact ⟨i, hi, j, hj, by_contra fun hgt => by
      have hst := addCorner_snd_strictAnti lam rho hcompat (show j < i from Nat.lt_of_not_le hgt)
      dsimp only at hst; omega, h1, h2⟩
  · have := (addCorner_fst_strictMono lam rho hcompat).monotone (show i ≤ j from hle)
    have := (addCorner_snd_strictAnti lam rho hcompat).antitone (show i ≤ j from hle)
    have hmn := ((mem_rowCells_nu_iff hcompat S).mp (Finset.mem_inter.mp hc).1).1
    rw [← hookFn_hl, ← hookFn_ha,
      hookFn_eq_mul hq ht 0 1 0 1 hmn (ptO lam rho hcompat i) (ptO lam rho hcompat j)
        (by rw [rowLen_nu_add hcompat S hi]; simp [ptO_def]; omega)
        (by rw [colLen_nu_add hcompat S hj]; simp [ptO_def]; omega),
      hookFn_eq_mul hq ht 1 0 1 0 hmn (ptO lam rho hcompat i) (ptO lam rho hcompat j)
        (by rw [rowLen_nu_add hcompat S hi]; simp [ptO_def]; omega)
        (by rw [colLen_nu_add hcompat S hj]; simp [ptO_def]; omega)]
    simp only [zpow_zero, zpow_one, one_mul, mul_one]

/-- Hook-length product identity over cells in both rows and columns of `(λ ⊓ ρ) / μ`. -/
theorem prod_rem_rem_hook (R : Finset (Fin (remCount lam rho))) :
    let mu := muOfIdx lam rho R
    ∏ c ∈ rowCells (lam ⊓ rho) mu ∩ colCells (lam ⊓ rho) mu, hl q t mu c * ha q t mu c =
      ∏ p ∈ (R ×ˢ R).filter (fun p => p.1.1 < p.2.1),
        (1 - t⁻¹ * (ptVal q t (ptI lam rho p.2) / ptVal q t (ptR lam rho p.1))) *
        (1 - q⁻¹ * (ptVal q t (ptR lam rho p.2) / ptVal q t (ptI lam rho p.1))) := by
  intro mu; set D := rowCells (lam ⊓ rho) mu ∩ colCells (lam ⊓ rho) mu
  rw [← Finset.prod_subset (Finset.filter_subset (fun c => c ∈ mu) D) (fun c _ hnm => by
    have hnot : c ∉ mu := fun hm => hnm (Finset.mem_filter.mpr ⟨‹_›, hm⟩)
    simp [hl_of_notMem q t hnot, ha_of_notMem q t hnot])]
  refine prod_bij_cells _ R R (fun i j => i.1 < j.1) (remCorner lam rho) (remCorner lam rho)
    (remCorner_fst_strictMono lam rho).injective (remCorner_snd_strictAnti lam rho).injective
    (fun i hi j hj hlt => ?_) (fun c hc => ?_) (fun i hi j hj hlt hc => ?_)
  · have hsnd := remCorner_snd_strictAnti lam rho (show i < j from hlt); dsimp only at hsnd
    have hmm : ((remCorner lam rho i).1, (remCorner lam rho j).2) ∈ mu :=
      mem_iff_lt_rowLen.mpr (by rw [rowLen_mu_rem R hi]; omega)
    have hinf := ((mem_muOfIdx_iff lam rho R).mp hmm).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
      ⟨(mem_rowCells_mu_iff R).mpr ⟨hinf, i, hi, rfl⟩,
       (mem_colCells_mu_iff R).mpr ⟨hinf, j, hj, rfl⟩⟩, hmm⟩
  · rcases Finset.mem_filter.mp hc with ⟨hD, hmm⟩
    rcases Finset.mem_inter.mp hD with ⟨hr, hcol⟩
    rcases (mem_rowCells_mu_iff R).mp hr with ⟨_, i, hi, h1⟩
    rcases (mem_colCells_mu_iff R).mp hcol with ⟨_, j, hj, h2⟩
    have hlt := mem_iff_lt_rowLen.mp hmm; rw [h1, h2, rowLen_mu_rem R hi] at hlt
    exact ⟨i, hi, j, hj, by_contra fun hge => by
      have := (remCorner_snd_strictAnti lam rho).antitone (show j ≤ i from Nat.le_of_not_lt hge)
      omega, h1, h2⟩
  · have hfst := remCorner_fst_strictMono lam rho (show i < j from hlt)
    have hsnd := remCorner_snd_strictAnti lam rho (show i < j from hlt); dsimp only at hfst hsnd
    have hmm := (Finset.mem_filter.mp hc).2
    rw [← hookFn_hl, ← hookFn_ha,
      hookFn_eq_mul hq ht 0 1 0 (-1) hmm (ptR lam rho i) (ptI lam rho j)
        (by rw [rowLen_mu_rem R hi]; simp [ptR_def, ptI_def]; omega)
        (by rw [colLen_mu_rem R hj]; simp [ptR_def, ptI_def]; omega),
      hookFn_eq_mul hq ht 1 0 (-1) 0 hmm (ptI lam rho i) (ptR lam rho j)
        (by rw [rowLen_mu_rem R hi]; simp [ptR_def, ptI_def]; omega)
        (by rw [colLen_mu_rem R hj]; simp [ptR_def, ptI_def]; omega)]
    simp only [zpow_zero, zpow_neg_one, one_mul, mul_one]

/-- Hook-length product identity over cells in rows of `ν / (λ ⊔ ρ)` and columns of
`(λ ⊓ ρ) / μ`. -/
theorem prod_add_rem_hook (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    let mu := muOfIdx lam rho R; let nu := nuOfIdx lam rho hcompat S
    ∏ c ∈ rowCells nu (lam ⊔ rho) ∩ colCells (lam ⊓ rho) mu, hl q t lam c * ha q t lam c =
      ∏ p ∈ (S ×ˢ R).filter (fun p => p.1.1 ≤ p.2.1),
        (1 - ptVal q t (ptI lam rho p.2) / ptVal q t (ptO lam rho hcompat p.1)) *
        (1 - ptVal q t (ptR lam rho p.2) / ptVal q t (ptO lam rho hcompat p.1)) := by
  intro mu nu
  refine prod_bij_cells _ S R (fun i j => i.1 ≤ j.1)
    (addCorner lam rho hcompat) (remCorner lam rho)
    (addCorner_fst_strictMono lam rho hcompat).injective
    (remCorner_snd_strictAnti lam rho).injective
    (fun i hi j hj hle => ?_) (fun c hc => ?_) (fun i _ j _ hle hc => ?_)
  · have := (addCorner_snd_strictAnti lam rho hcompat).antitone (show i ≤ j.castSucc from hle)
    have := remCorner_snd_lt_addCorner_snd lam rho hcompat j
    have hml : ((addCorner lam rho hcompat i).1, (remCorner lam rho j).2) ∈ lam :=
      mem_iff_lt_rowLen.mpr (by rw [← addCorner_snd_eq_rowLen lam rho hcompat i]; omega)
    have hcl := (col_block_step hcompat j (addCorner_snd_le_remCorner_snd lam rho hcompat j)
      le_rfl).1
    have hinf : ((addCorner lam rho hcompat i).1, (remCorner lam rho j).2) ∈ lam ⊓ rho :=
      mem_inf.mpr ⟨hml, mem_iff_lt_colLen.mpr (lt_of_lt_of_le (mem_iff_lt_colLen.mp hml) hcl)⟩
    exact Finset.mem_inter.mpr ⟨(mem_rowCells_nu_iff hcompat S).mpr
        ⟨(mem_nuOfIdx_iff lam rho hcompat S).mpr (Or.inl (mem_sup.mpr (Or.inl hml))), i, hi, rfl⟩,
      (mem_colCells_mu_iff R).mpr ⟨hinf, j, hj, rfl⟩⟩
  · rcases Finset.mem_inter.mp hc with ⟨hr, hcol⟩
    rcases (mem_rowCells_nu_iff hcompat S).mp hr with ⟨_, i, hi, h1⟩
    rcases (mem_colCells_mu_iff R).mp hcol with ⟨hinf, j, hj, h2⟩
    have hlt := mem_iff_lt_rowLen.mp (mem_inf.mp hinf).1
    rw [h1, h2, ← addCorner_snd_eq_rowLen lam rho hcompat i] at hlt
    exact ⟨i, hi, j, hj, by_contra fun hgt => by
      have := (addCorner_snd_strictAnti lam rho hcompat).antitone
        (show j.succ ≤ i by change j.1 + 1 ≤ i.1; omega)
      have := addCorner_snd_le_remCorner_snd lam rho hcompat j; omega, h1, h2⟩
  · have := (addCorner_snd_strictAnti lam rho hcompat).antitone (show i ≤ j.castSucc from hle)
    have := remCorner_snd_lt_addCorner_snd lam rho hcompat j
    have := (addCorner_fst_strictMono lam rho hcompat).monotone (show i ≤ j.castSucc from hle)
    have := addCorner_fst_le_remCorner_fst lam rho hcompat j
    have hml := (mem_inf.mp ((mem_colCells_mu_iff R).mp (Finset.mem_inter.mp hc).2).1).1
    rw [← hookFn_hl, ← hookFn_ha,
      hookFn_eq_one_sub hq ht 0 1 hml (ptO lam rho hcompat i) (ptI lam rho j)
        (by rw [← addCorner_snd_eq_rowLen lam rho hcompat i]; simp [ptO_def, ptI_def]; omega)
        (by rw [lam_colLen_remCorner j]; simp [ptO_def, ptI_def]; omega),
      hookFn_eq_one_sub hq ht 1 0 hml (ptO lam rho hcompat i) (ptR lam rho j)
        (by rw [← addCorner_snd_eq_rowLen lam rho hcompat i]; simp [ptO_def, ptR_def]; omega)
        (by rw [lam_colLen_remCorner j]; simp [ptO_def, ptR_def]; omega)]

/-- Hook-length product identity over cells in columns of `ν / (λ ⊔ ρ)` and rows of
`(λ ⊓ ρ) / μ`. -/
theorem prod_rem_add_hook (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    let mu := muOfIdx lam rho R; let nu := nuOfIdx lam rho hcompat S
    ∏ c ∈ colCells nu (lam ⊔ rho) ∩ rowCells (lam ⊓ rho) mu, hl q t rho c * ha q t rho c =
      ∏ p ∈ (R ×ˢ S).filter (fun p => p.1.1 < p.2.1),
        (1 - ptVal q t (ptO lam rho hcompat p.2) / ptVal q t (ptR lam rho p.1)) *
        (1 - ptVal q t (ptO lam rho hcompat p.2) / ptVal q t (ptI lam rho p.1)) := by
  intro mu nu; set eR := revIdx (remCount_transpose lam rho).symm
  set eS := revIdx (congrArg (· + 1) (remCount_transpose lam rho).symm)
  set R' := R.map eR.toEmbedding; set S' := S.map eS.toEmbedding
  have htr := isCompatiblePair_transpose hcompat
  have hmu_tr : mu.transpose = muOfIdx rho.transpose lam.transpose R' := by
    rw [muOfIdx_transpose]; dsimp only [R']; rw [Finset.map_eq_image]; rfl
  have hnu_tr : nu.transpose = nuOfIdx rho.transpose lam.transpose htr S' := by
    rw [nuOfIdx_transpose]; dsimp only [S']; rw [Finset.map_eq_image]; rfl
  have hlhs : ∏ c ∈ colCells nu (lam ⊔ rho) ∩ rowCells (lam ⊓ rho) mu,
        hl q t rho c * ha q t rho c =
      ∏ c ∈ rowCells nu.transpose (rho.transpose ⊔ lam.transpose) ∩
          colCells (rho.transpose ⊓ lam.transpose) mu.transpose,
        hl t q rho.transpose c * ha t q rho.transpose c := by
    rw [← transpose_sup, ← transpose_inf, sup_comm rho lam, inf_comm rho lam,
      rowCells_transpose, colCells_transpose]
    have hi : (colCells nu (lam ⊔ rho)).map (Equiv.prodComm ℕ ℕ).toEmbedding ∩
        (rowCells (lam ⊓ rho) mu).map (Equiv.prodComm ℕ ℕ).toEmbedding =
        (colCells nu (lam ⊔ rho) ∩ rowCells (lam ⊓ rho) mu).map
          (Equiv.prodComm ℕ ℕ).toEmbedding := by ext c; simp [Finset.mem_map_equiv]
    rw [hi, Finset.prod_map]; exact Finset.prod_congr rfl fun _ _ => by
      simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, hl_transpose, ha_transpose,
        Prod.swap_swap, mul_comm]
  rw [hlhs, hmu_tr, hnu_tr, prod_add_rem_hook ht hq rho.transpose lam.transpose htr R' S']
  let e : Fin (remCount lam rho) × Fin (remCount lam rho + 1) ≃
      Fin (remCount rho.transpose lam.transpose + 1) × Fin (remCount rho.transpose lam.transpose) :=
    ⟨fun p => (eS p.2, eR p.1), fun q => (eR.symm q.2, eS.symm q.1),
      fun _ => by simp, fun _ => by simp⟩
  refine prod_equiv_filter e (R ×ˢ S) (S' ×ˢ R') (fun p => by simp [e, S', R', and_comm]) _ _
    (fun p => by
      have := p.1.2; have := p.2.2; dsimp only [e, eR, eS, Equiv.coe_fn_mk]
      simp only [revIdx_val]; omega)
    (fun p => by
      dsimp only [e, eR, eS, Equiv.coe_fn_mk]
      rw [ptVal_ptI_rev, ptVal_ptO_rev, ptVal_ptR_rev, inv_div_inv, inv_div_inv, mul_comm])

end CellBijectionIdentities


end Papers.arxiv_2403_16243
