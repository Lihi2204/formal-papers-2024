module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16417.CatastrophePaths
public import Papers.arxiv_2406_16417.ConeSplitting
import Mathlib.Algebra.BigOperators.Fin

/-!
# Strict Half-Pyramids and Motzkin Excursions

Formalizes Lemma 21 (`lemma:half_pyramids`) of Florian Schager and Michael Wallner,
*A Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
Catastrophes* (`arXiv:2406.16417v2`), under standard Lean axioms:

- `strictHalfPyramidMotzkinPathEquiv` and `strictHalfPyramidEquivMotzkinExcursion`:
  recursive bijection between strict half-pyramids of size `n + 1` and Motzkin excursions of
  length `n`, yielding `card_strictHalfPyramid : Fintype.card (StrictHalfPyramid (n + 1)) =
  Nat.motzkin n`.
- `heapWidth_add_motzkinPathSeCount_le` and `heapWidth_add_seStepCount_halfPyramid_le`:
  width plus `SE`-step bound `heapWidth + seStepCount ≤ n + 1`.
-/

public section

namespace Papers.arxiv_2406_16417

/-! ### Lemma 21: Strict Half-Pyramids and Motzkin Excursions -/

private def shiftDownRight (H : Finset (ℤ × ℕ)) : Finset (ℤ × ℕ) :=
  H.image fun p ↦ (p.1 + 1, p.2 - 1)

private def shiftUpLeft (H : Finset (ℤ × ℕ)) : Finset (ℤ × ℕ) :=
  H.image fun p ↦ (p.1 - 1, p.2 + 1)

private theorem mem_shiftDownRight_of_pos {H : Finset (ℤ × ℕ)} (hpos : ∀ p ∈ H, 0 < p.2)
    {q : ℤ × ℕ} : q ∈ shiftDownRight H ↔ (q.1 - 1, q.2 + 1) ∈ H := by
  simp only [shiftDownRight, Finset.mem_image]
  refine ⟨fun ⟨p, hp, hpq⟩ ↦ ?_, fun hq ↦ ⟨_, hq, Prod.ext (by simp) (by simp)⟩⟩
  have := hpos p hp; convert hp using 1
  exact Prod.ext (by rw [← hpq]; simp) (by rw [← hpq]; dsimp; omega)

private theorem mem_shiftUpLeft {H : Finset (ℤ × ℕ)} {q : ℤ × ℕ} :
    q ∈ shiftUpLeft H ↔ 0 < q.2 ∧ (q.1 + 1, q.2 - 1) ∈ H := by
  simp only [shiftUpLeft, Finset.mem_image]
  refine ⟨fun ⟨p, hp, hpq⟩ ↦ ⟨by rw [← hpq]; simp, ?_⟩, fun ⟨hy, hq⟩ ↦
    ⟨_, hq, Prod.ext (by simp) (by dsimp; omega)⟩⟩
  convert hp using 1; exact Prod.ext (by rw [← hpq]; simp) (by rw [← hpq]; dsimp)

private theorem heapCols_shiftUpLeft (H : Finset (ℤ × ℕ)) :
    heapCols (shiftUpLeft H) = (heapCols H).image (· - 1) := by
  ext x; simp only [mem_heapCols, mem_shiftUpLeft, Finset.mem_image]
  exact ⟨fun ⟨y, _, h⟩ ↦ ⟨x + 1, ⟨y - 1, h⟩, by omega⟩, fun ⟨z, ⟨y, h⟩, hzx⟩ ↦
    ⟨y + 1, Nat.succ_pos y, by convert h using 1; exact Prod.ext (by omega) rfl⟩⟩

/-- Positive-height dimer levels in column `0` of a heap `H`. -/
def posZeroCol (H : Finset (ℤ × ℕ)) : Finset ℕ :=
  (H.filter fun p ↦ p.1 = 0 ∧ 0 < p.2).image Prod.snd

theorem posZeroCol_def (H : Finset (ℤ × ℕ)) :
    posZeroCol H = (H.filter fun p ↦ p.1 = 0 ∧ 0 < p.2).image Prod.snd := by rfl

/-- Membership characterization for `posZeroCol H`: `y ∈ posZeroCol H ↔ 0 < y ∧ (0, y) ∈ H`. -/
@[simp] theorem mem_posZeroCol {H : Finset (ℤ × ℕ)} {y : ℕ} :
    y ∈ posZeroCol H ↔ 0 < y ∧ (0, y) ∈ H := by
  simp only [posZeroCol_def, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hmem, rfl, hy'⟩, rfl⟩ ↦ ⟨hy', hmem⟩,
    fun ⟨hy, hmem⟩ ↦ ⟨0, y, ⟨hmem, rfl, hy⟩, rfl⟩⟩

private theorem halfPyramid_mem_neg_of_noPosZero {n : ℕ} {Q : StrictHalfPyramid (n + 2)}
    (hno : ¬ (posZeroCol Q.1.1).Nonempty) {p : ℤ × ℕ} (hp : p ∈ Q.1.1.erase (0, 0)) :
    p.1 ≤ -1 ∧ 0 < p.2 := by
  obtain ⟨hpne, hpQ⟩ := Finset.mem_erase.mp hp
  have hy0 : 0 < p.2 := by
    by_contra h0; exact hpne (eq_min_of_snd_zero Q.1.2.2.1 hpQ (Nat.eq_zero_of_not_pos h0))
  have hle := halfPyramid_le_zero Q.2 Q.1.2.2.1 (mem_heapCols.mpr ⟨p.2, hpQ⟩)
  have hxne : p.1 ≠ 0 := fun h0 ↦ hno ⟨p.2, mem_posZeroCol.mpr ⟨hy0,
    by convert hpQ using 1; exact Prod.ext h0.symm rfl⟩⟩
  omega

private def halfPyramidNoPosZeroToFun (n : ℕ)
    (Q : { Q : StrictHalfPyramid (n + 2) // ¬ (posZeroCol Q.1.1).Nonempty }) :
    StrictHalfPyramid (n + 1) :=
  let H := shiftDownRight (Q.1.1.1.erase (0, 0))
  have h0Q : (0, 0) ∈ Q.1.1.1 := mem_origin_of_min Q.1.1.2.2.1
  have hpos : ∀ p ∈ Q.1.1.1.erase (0, 0), 0 < p.2 :=
    fun _ hp ↦ (halfPyramid_mem_neg_of_noPosZero Q.2 hp).2
  have hmem_iff : ∀ q : ℤ × ℕ,
      q ∈ H ↔ (q.1 - 1, q.2 + 1) ≠ (0, 0) ∧ (q.1 - 1, q.2 + 1) ∈ Q.1.1.1 :=
    fun _ ↦ (mem_shiftDownRight_of_pos hpos).trans Finset.mem_erase
  have hS : IsStrictHeap H := isStrictHeap_iff.mpr ⟨isDimerHeap_iff.mpr
    ⟨fun a ha b hb hab hy ↦ by
      have ha' := ((hmem_iff a).mp ha).2; have hb' := ((hmem_iff b).mp hb).2
      have hne : (a.1 - 1, a.2 + 1) ≠ (b.1 - 1, b.2 + 1) := fun h ↦
        hab (Prod.ext (by have := (Prod.mk.inj h).1; omega) (by have := (Prod.mk.inj h).2; omega))
      have := (isDimerHeap_iff.mp Q.1.1.2.1.isDimerHeap).1 _ ha' _ hb' hne (by simp [hy])
      dsimp at this; omega,
    fun a ha hy ↦ by
      obtain ⟨q, hqQ, hqy, hqx⟩ := (isDimerHeap_iff.mp Q.1.1.2.1.isDimerHeap).2
        (a.1 - 1, a.2 + 1) ((hmem_iff a).mp ha).2 (by omega)
      refine ⟨(q.1 + 1, q.2 - 1), (hmem_iff _).mpr ?_,
        by dsimp at hqy ⊢; omega, by dsimp at hqx ⊢; omega⟩
      rw [show ((q.1 + 1, q.2 - 1).1 - 1, (q.1 + 1, q.2 - 1).2 + 1) = q from
        Prod.ext (by simp) (by dsimp at hqy ⊢; omega)]
      exact ⟨fun h ↦ by dsimp at hqy; rw [h] at hqy; omega, hqQ⟩⟩,
    fun a ha hup ↦ (isStrictHeap_iff.mp Q.1.1.2.1).2 (a.1 - 1, a.2 + 1)
      ((hmem_iff a).mp ha).2 ((hmem_iff (a.1, a.2 + 1)).mp hup).2⟩
  have hmin : minimalDimers H = {(0, 0)} := by
    ext ⟨x, y⟩; simp only [mem_minimalDimers, hmem_iff, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hne, hxQ⟩, rfl⟩
      have hle := (halfPyramid_mem_neg_of_noPosZero Q.2 (Finset.mem_erase.mpr ⟨hne, hxQ⟩)).1
      obtain ⟨q, hqQ, hqy, hqx⟩ := (isDimerHeap_iff.mp Q.1.1.2.1.isDimerHeap).2
        (x - 1, 1) hxQ (Nat.succ_pos 0)
      have hq0 := eq_min_of_snd_zero Q.1.1.2.2.1 hqQ (by dsimp at hqy; omega)
      rw [hq0] at hqx; dsimp at hle hqx; exact ⟨by omega, rfl⟩
    · rintro ⟨rfl, rfl⟩
      have hne : (Q.1.1.1.erase (0, 0)).Nonempty := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem h0Q, Q.1.1.2.2.2]; omega)
      obtain ⟨p, hp, hpmin⟩ := (Q.1.1.1.erase (0, 0)).exists_min_image Prod.snd hne
      obtain ⟨_, hpQ⟩ := Finset.mem_erase.mp hp
      obtain ⟨hle, hypos⟩ := halfPyramid_mem_neg_of_noPosZero Q.2 hp
      obtain ⟨q, hqQ, hqy, hqx⟩ := (isDimerHeap_iff.mp Q.1.1.2.1.isDimerHeap).2 p hpQ hypos
      have hq0 : q = (0, 0) := by_contra fun hqne ↦ by
        have hq_min := hpmin q (Finset.mem_erase.mpr ⟨hqne, hqQ⟩)
        omega
      rw [hq0] at hqy hqx; dsimp at hle hqy hqx
      have hp1 : p = (-1, 1) := Prod.ext (by omega) (by omega)
      exact ⟨⟨by simp, by simpa [hp1] using hpQ⟩, rfl⟩
  have hcard : H.card = n + 1 := by
    dsimp only [H]
    rw [shiftDownRight, Finset.card_image_of_injOn (fun p hp q hq h ↦ by
        have := hpos p hp; have := hpos q hq; simp only [Prod.mk.injEq] at h
        exact Prod.ext (by omega) (by omega)), Finset.card_erase_of_mem h0Q, Q.1.1.2.2.2]; simp
  ⟨⟨H, hS, hmin, hcard⟩, isHalfPyramid_of_nonpos hS.isDimerHeap hmin fun x hx ↦ by
    obtain ⟨y, hy⟩ := mem_heapCols.mp hx
    have hle := (halfPyramid_mem_neg_of_noPosZero Q.2 ((mem_shiftDownRight_of_pos hpos).mp hy)).1
    dsimp at hle; omega⟩

private def halfPyramidNoPosZeroInvFun (n : ℕ) (Q' : StrictHalfPyramid (n + 1)) :
    { Q : StrictHalfPyramid (n + 2) // ¬ (posZeroCol Q.1.1).Nonempty } :=
  let H := insert (0, 0) (shiftUpLeft Q'.1.1)
  have hQ'_le : ∀ x ∈ heapCols Q'.1.1, x ≤ 0 := fun _ hx ↦ halfPyramid_le_zero Q'.2 Q'.1.2.2.1 hx
  have hS : IsStrictHeap H := isStrictHeap_iff.mpr ⟨isDimerHeap_iff.mpr
    ⟨fun a ha b hb hab hy ↦ by
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · rw [mem_shiftUpLeft] at hb'; dsimp at hy; omega
      · rw [mem_shiftUpLeft] at ha'; dsimp at hy; omega
      · rw [mem_shiftUpLeft] at ha' hb'
        have hne : (a.1 + 1, a.2 - 1) ≠ (b.1 + 1, b.2 - 1) := fun h ↦
          hab (Prod.ext (by have := (Prod.mk.inj h).1; omega)
            (by have := (Prod.mk.inj h).2; omega))
        have := (isDimerHeap_iff.mp Q'.1.2.1.isDimerHeap).1 _ ha'.2 _ hb'.2 hne (by simp; omega)
        dsimp at this; omega,
    fun a ha hy ↦ by
      rcases Finset.mem_insert.mp ha with rfl | ha'; · simp at hy
      rw [mem_shiftUpLeft] at ha'
      rcases Nat.eq_zero_or_pos (a.2 - 1) with h1 | hgt
      · have hmin := eq_min_of_snd_zero Q'.1.2.2.1 ha'.2 h1; rw [Prod.mk.injEq] at hmin
        exact ⟨(0, 0), Finset.mem_insert_self _ _, by dsimp; omega, by dsimp; omega⟩
      · obtain ⟨q, hqQ, hqy, hqx⟩ := (isDimerHeap_iff.mp Q'.1.2.1.isDimerHeap).2 _ ha'.2 hgt
        refine ⟨(q.1 - 1, q.2 + 1), Finset.mem_insert_of_mem (mem_shiftUpLeft.mpr
          ⟨Nat.succ_pos _, by convert hqQ using 1; exact Prod.ext (by simp) (by simp)⟩),
          by dsimp at hqy ⊢; omega, by dsimp at hqx ⊢; omega⟩⟩,
    fun a ha hup ↦ by
      rcases Finset.mem_insert.mp hup with h | hup'; · simp at h
      rw [mem_shiftUpLeft] at hup'
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · have := hQ'_le 1 (mem_heapCols.mpr ⟨_, hup'.2⟩); omega
      · rw [mem_shiftUpLeft] at ha'
        exact (isStrictHeap_iff.mp Q'.1.2.1).2 (a.1 + 1, a.2 - 1) ha'.2
          (by convert hup'.2 using 1; exact Prod.ext (by simp) (by dsimp; omega))⟩
  have hmin : minimalDimers H = {(0, 0)} := by
    ext ⟨x, y⟩; simp only [H, mem_minimalDimers, Finset.mem_insert, mem_shiftUpLeft,
      Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨h, hy⟩ ↦ h.elim id fun ⟨hgt, _⟩ ↦ by omega, fun h ↦ ⟨Or.inl h, h.2⟩⟩
  have hcard : H.card = n + 2 := by
    dsimp only [H]; rw [Finset.card_insert_of_notMem (by simp [mem_shiftUpLeft]), shiftUpLeft,
      Finset.card_image_of_injOn (fun p _ q _ h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)), Q'.1.2.2.2]
  have hHP := isHalfPyramid_of_nonpos hS.isDimerHeap hmin fun x hx ↦ by
    obtain ⟨y, hy⟩ := mem_heapCols.mp hx
    rcases Finset.mem_insert.mp hy with h | hy'
    · rw [(Prod.mk.inj h).1]
    · rw [mem_shiftUpLeft] at hy'
      have := hQ'_le (x + 1) (mem_heapCols.mpr ⟨y - 1, hy'.2⟩); omega
  have hno : ¬ (posZeroCol H).Nonempty := by
    rintro ⟨y, hy⟩; obtain ⟨_, hmem⟩ := mem_posZeroCol.mp hy
    rcases Finset.mem_insert.mp hmem with h | hy'
    · have := (Prod.mk.inj h).2; omega
    · rw [mem_shiftUpLeft] at hy'; have := hQ'_le 1 (mem_heapCols.mpr ⟨y - 1, hy'.2⟩); omega
  ⟨⟨⟨H, hS, hmin, hcard⟩, hHP⟩, hno⟩

private def halfPyramidNoPosZeroEquiv (n : ℕ) :
    { Q : StrictHalfPyramid (n + 2) // ¬ (posZeroCol Q.1.1).Nonempty } ≃
      StrictHalfPyramid (n + 1) where
  toFun := halfPyramidNoPosZeroToFun n
  invFun := halfPyramidNoPosZeroInvFun n
  left_inv Q := Subtype.ext <| Subtype.ext <| Subtype.ext (by
    have h0Q := mem_origin_of_min Q.1.1.2.2.1
    have hpos : ∀ p ∈ Q.1.1.1.erase (0, 0), 0 < p.2 :=
      fun _ hp ↦ (halfPyramid_mem_neg_of_noPosZero Q.2 hp).2
    ext ⟨x, y⟩; dsimp only [halfPyramidNoPosZeroInvFun, halfPyramidNoPosZeroToFun]
    simp only [Finset.mem_insert, mem_shiftUpLeft, mem_shiftDownRight_of_pos hpos,
      Finset.mem_erase, Prod.mk.injEq]
    refine ⟨fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ hx.symm ▸ hy.symm ▸ h0Q)
        fun ⟨hy_pos, _, hmem⟩ ↦ ?_,
      fun hxy ↦ if h0 : (x, y) = (0, 0) then Or.inl (Prod.mk.inj h0) else
        have hy_pos : 0 < y := hpos _ (Finset.mem_erase.mpr ⟨h0, hxy⟩)
        Or.inr ⟨hy_pos, fun h ↦ h0 (Prod.ext
          (by have := (Prod.mk.inj h).1; omega) (by have := (Prod.mk.inj h).2; omega)), ?_⟩⟩
    · convert hmem using 1; exact Prod.ext (by simp) (by change y = y - 1 + 1; omega)
    · convert hxy using 1; exact Prod.ext (by simp) (by change y - 1 + 1 = y; omega))
  right_inv Q' := Subtype.ext <| Subtype.ext (by
    have hpos : ∀ p ∈ (insert (0, 0) (shiftUpLeft Q'.1.1)).erase (0, 0), 0 < p.2 := fun _ hp ↦
      (Finset.mem_insert.mp (Finset.mem_erase.mp hp).2).elim
        (fun h ↦ absurd h (Finset.mem_erase.mp hp).1) (fun h ↦ (mem_shiftUpLeft.mp h).1)
    ext ⟨x, y⟩; dsimp only [halfPyramidNoPosZeroToFun, halfPyramidNoPosZeroInvFun]
    simp only [mem_shiftDownRight_of_pos hpos, Finset.mem_erase, Finset.mem_insert,
      mem_shiftUpLeft, Prod.mk.injEq]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ by omega) fun ⟨_, h⟩ ↦
        by convert h using 1; exact Prod.ext (by simp) (by simp),
      fun h ↦ ⟨by simp, Or.inr ⟨Nat.succ_pos _,
        by convert h using 1; exact Prod.ext (by simp) (by simp)⟩⟩⟩)

private theorem heapWidth_halfPyramidNoPosZeroEquiv_symm (n : ℕ)
    (Q' : StrictHalfPyramid (n + 1)) :
    heapWidth ((halfPyramidNoPosZeroEquiv n).symm Q').1.1.1 = heapWidth Q'.1.1 + 1 := by
  dsimp only [halfPyramidNoPosZeroEquiv, Equiv.coe_fn_symm_mk, halfPyramidNoPosZeroInvFun]
  have hcols : heapCols (insert (0, 0) (shiftUpLeft Q'.1.1)) =
      insert 0 ((heapCols Q'.1.1).image (· - 1)) := by
    rw [← heapCols_shiftUpLeft]; ext x; simp only [mem_heapCols, Finset.mem_insert, Prod.mk.injEq]
    exact ⟨fun ⟨y, h⟩ ↦ h.elim (fun ⟨hx, _⟩ ↦ Or.inl hx) (fun hS ↦ Or.inr ⟨y, hS⟩),
      fun h ↦ h.elim (fun hx ↦ ⟨0, Or.inl ⟨hx, rfl⟩⟩) (fun ⟨y, hS⟩ ↦ ⟨y, Or.inr hS⟩)⟩
  have h0_not : (0 : ℤ) ∉ (heapCols Q'.1.1).image (· - 1) := fun h ↦ by
    obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp h
    have := halfPyramid_le_zero Q'.2 Q'.1.2.2.1 hx; omega
  rw [heapWidth_def, hcols, Finset.card_insert_of_notMem h0_not,
    Finset.card_image_of_injective _ (fun a b h ↦ by omega), ← heapWidth_def]

private theorem two_le_dropHeight_halfPyramidNoPosZeroEquiv_symm (n : ℕ)
    (Q' : StrictHalfPyramid (n + 1)) :
    2 ≤ dropHeight ((halfPyramidNoPosZeroEquiv n).symm Q').1.1.1 0 :=
  le_dropHeight_of_mem (p := (-1, 1))
    (Finset.mem_insert_of_mem (mem_shiftUpLeft.mpr ⟨Nat.succ_pos 0,
      by simpa using mem_origin_of_min Q'.1.2.2.1⟩)) (x := 0) (by simp)

private theorem sigma_halfPyramid_eq {m : ℕ} {k₁ k₂ : Fin m}
    {A₁ : StrictHalfPyramid (k₁.1 + 1)} {A₂ : StrictHalfPyramid (k₂.1 + 1)}
    {B₁ : StrictHalfPyramid (m - 1 - k₁.1 + 1)} {B₂ : StrictHalfPyramid (m - 1 - k₂.1 + 1)}
    (hk : k₁ = k₂) (hA : A₁.1.1 = A₂.1.1) (hB : B₁.1.1 = B₂.1.1) :
    (⟨k₁, A₁, B₁⟩ : Σ k : Fin m, StrictHalfPyramid (k.1 + 1) ×
        StrictHalfPyramid (m - 1 - k.1 + 1)) = ⟨k₂, A₂, B₂⟩ := by
  subst hk; obtain rfl : A₁ = A₂ := Subtype.ext (Subtype.ext hA)
  obtain rfl : B₁ = B₂ := Subtype.ext (Subtype.ext hB); rfl

private theorem halfPyramidGlue_spec {m : ℕ} (k : Fin m) (Q₁ : StrictHalfPyramid (k.1 + 1))
    (Q₂ : StrictHalfPyramid (m - 1 - k.1 + 1)) :
    let L := (halfPyramidNoPosZeroEquiv k.1).symm Q₁
    let H := dropOnTop L.1.1.1 (heapSortedCols Q₂.1.1)
    let h₀ := dropHeight L.1.1.1 0
    2 ≤ h₀ ∧ IsStrictHeap H ∧ minimalDimers H = {(0, 0)} ∧ H.card = m + 2 ∧
      IsHalfPyramid H ∧ (0, h₀) ∈ H ∧ (∀ y, (0, y) ∈ H → y = 0 ∨ h₀ ≤ y) ∧
      H \ upperCone H {(0, h₀)} = L.1.1.1 ∧ reDrop (upperCone H {(0, h₀)}) = Q₂.1.1 := by
  intro L H h₀; have hdh : 2 ≤ h₀ := two_le_dropHeight_halfPyramidNoPosZeroEquiv_symm k.1 Q₁
  have hgap : ∀ y, (0, y) ∈ L.1.1.1 → y + 2 ≤ h₀ := fun y hy ↦ by
    have hy0 : y = 0 := by_contra fun hpos ↦
      L.2 ⟨y, mem_posZeroCol.mpr ⟨Nat.pos_of_ne_zero hpos, hy⟩⟩
    omega
  rcases dropOnTop_cone_spec L.1.1.2.1 Q₂.1.2.1 Q₂.1.2.2.1 (by omega) hgap with
    ⟨hS, hcard, hcols, hmin, h0h, hcol0, hL_eq, hR_eq⟩
  have hmin' : minimalDimers H = {(0, 0)} := hmin.trans L.1.1.2.2.1
  have hHP := isHalfPyramid_of_nonpos hS.isDimerHeap hmin' fun x hx ↦
    (Finset.mem_union.mp (hcols ▸ hx)).elim (fun h ↦ halfPyramid_le_zero L.1.2 L.1.1.2.2.1 h)
      (fun h ↦ halfPyramid_le_zero Q₂.2 Q₂.1.2.2.1 h)
  have hcol0' : ∀ y, (0, y) ∈ H → y = 0 ∨ h₀ ≤ y := fun y hy ↦ (hcol0 y hy).imp
    (fun hyL ↦ by_contra fun h0 ↦ L.2 ⟨y, mem_posZeroCol.mpr ⟨Nat.pos_of_ne_zero h0, hyL⟩⟩) id
  exact ⟨hdh, hS, hmin', by rw [hcard, L.1.1.2.2.2, Q₂.1.2.2.2]; have := k.2; omega,
    hHP, h0h, hcol0', hL_eq, hR_eq⟩

private noncomputable def strictHalfPyramidFirstReturnToFun (m : ℕ)
    (Q : StrictHalfPyramid (m + 2)) :
    StrictHalfPyramid (m + 1) ⊕
      Σ k : Fin m, StrictHalfPyramid (k.1 + 1) × StrictHalfPyramid (m - 1 - k.1 + 1) :=
  if hne : (posZeroCol Q.1.1).Nonempty then
    let y₀ := (posZeroCol Q.1.1).min' hne
    have hy₀ := mem_posZeroCol.mp (Finset.min'_mem _ hne)
    let hsp := upperCone_singleton_spec Q.1.2.1 hy₀.2 hy₀.1
    let U := upperCone Q.1.1 {(0, y₀)}; let L := Q.1.1 \ U; let Q₂_set := reDrop U
    have hy₀_ge2 : 2 ≤ y₀ := by
      have : Even (y₀ : ℤ) := by simpa using (Q.1.mem_parity_and_abs_le hy₀.2).1
      obtain ⟨t, ht⟩ := this; omega
    have hL_min : minimalDimers L = {(0, 0)} := hsp.2.1.trans Q.1.2.2.1
    have hL_ge2 : 2 ≤ L.card := by
      by_contra hlt; have hL1 := eq_singleton_zero hL_min (by omega)
      have hdh : dropHeight L 0 = 1 := by
        rw [hL1, dropHeight_def, Finset.filter_true_of_mem (by simp), Finset.sup_singleton]
      have hdh_y₀ : dropHeight L 0 = y₀ := hsp.2.2.1; omega
    have hU_pos : 1 ≤ Q₂_set.card := by
      rw [hsp.2.2.2.2.2.2.1]; exact Finset.card_pos.mpr
        ⟨(0, y₀), mem_upperCone.mpr ⟨hy₀.2, .base hy₀.2 (Finset.mem_singleton_self _)⟩⟩
    have hcard_sum : L.card + Q₂_set.card = m + 2 := hsp.2.2.2.2.2.2.2.1.trans Q.1.2.2.2
    let k : Fin m := ⟨L.card - 2, by omega⟩
    have hL_HP := isHalfPyramid_of_nonpos hsp.1.isDimerHeap hL_min fun x hx ↦ by
      obtain ⟨y, hy⟩ := mem_heapCols.mp hx
      exact halfPyramid_le_zero Q.2 Q.1.2.2.1 (mem_heapCols.mpr ⟨y, (Finset.mem_sdiff.mp hy).1⟩)
    have hL_noPos : ¬ (posZeroCol L).Nonempty := fun ⟨y, hy⟩ ↦ by
      obtain ⟨hy_pos, h0y⟩ := mem_posZeroCol.mp hy
      have := Finset.min'_le _ y (mem_posZeroCol.mpr ⟨hy_pos, (Finset.mem_sdiff.mp h0y).1⟩)
      have := hsp.2.2.2.1 y h0y; omega
    have hQ₂_HP := isHalfPyramid_of_nonpos hsp.2.2.2.2.1.isDimerHeap hsp.2.2.2.2.2.1 fun x hx ↦ by
      rw [hsp.2.2.2.2.2.2.2.2.1] at hx; obtain ⟨y, hy⟩ := mem_heapCols.mp hx
      exact halfPyramid_le_zero Q.2 Q.1.2.2.1 (mem_heapCols.mpr ⟨y, upperCone_subset Q.1.1 _ hy⟩)
    Sum.inr ⟨k, halfPyramidNoPosZeroEquiv k.1 ⟨⟨⟨L, hsp.1, hL_min, by dsimp [k]; omega⟩, hL_HP⟩,
      hL_noPos⟩, ⟨⟨Q₂_set, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, by dsimp [k]; omega⟩, hQ₂_HP⟩⟩
  else
    Sum.inl (halfPyramidNoPosZeroEquiv m ⟨Q, hne⟩)

private noncomputable def strictHalfPyramidFirstReturnEquiv (m : ℕ) :
    StrictHalfPyramid (m + 2) ≃
      StrictHalfPyramid (m + 1) ⊕
        Σ k : Fin m, StrictHalfPyramid (k.1 + 1) × StrictHalfPyramid (m - 1 - k.1 + 1) where
  toFun := strictHalfPyramidFirstReturnToFun m
  invFun
    | Sum.inl Q' => ((halfPyramidNoPosZeroEquiv m).symm Q').1
    | Sum.inr ⟨k, Q₁, Q₂⟩ =>
      let g := halfPyramidGlue_spec k Q₁ Q₂
      ⟨⟨dropOnTop ((halfPyramidNoPosZeroEquiv k.1).symm Q₁).1.1.1 (heapSortedCols Q₂.1.1),
        g.2.1, g.2.2.1, g.2.2.2.1⟩, g.2.2.2.2.1⟩
  left_inv Q := by
    dsimp only [strictHalfPyramidFirstReturnToFun]; split_ifs with hne
    · apply Subtype.ext; apply Subtype.ext; dsimp only
      have hy₀ := mem_posZeroCol.mp (Finset.min'_mem _ hne); rw [Equiv.symm_apply_apply]
      exact (upperCone_singleton_spec Q.1.2.1 hy₀.2 hy₀.1).2.2.2.2.2.2.2.2.2.2
    · exact congrArg Subtype.val ((halfPyramidNoPosZeroEquiv m).left_inv ⟨Q, hne⟩)
  right_inv x := by
    rcases x with Q' | ⟨k, Q₁, Q₂⟩
    · dsimp only
      rw [strictHalfPyramidFirstReturnToFun,
        dite_eq_right ((halfPyramidNoPosZeroEquiv m).symm Q').2]
      exact congrArg Sum.inl ((halfPyramidNoPosZeroEquiv m).right_inv Q')
    · dsimp only; let L := (halfPyramidNoPosZeroEquiv k.1).symm Q₁
      rcases halfPyramidGlue_spec k Q₁ Q₂ with
        ⟨hdh, hS, hmin, hcard, hHP, h0h, hcol0, hL_eq, hQ₂_eq⟩
      let Q : StrictHalfPyramid (m + 2) :=
        ⟨⟨dropOnTop L.1.1.1 (heapSortedCols Q₂.1.1), hS, hmin, hcard⟩, hHP⟩
      change strictHalfPyramidFirstReturnToFun m Q = Sum.inr ⟨k, Q₁, Q₂⟩
      have hne : (posZeroCol Q.1.1).Nonempty := ⟨_, mem_posZeroCol.mpr ⟨by omega, h0h⟩⟩
      rw [strictHalfPyramidFirstReturnToFun, dite_eq_left hne]
      have hmin_eq : (posZeroCol Q.1.1).min' hne = dropHeight L.1.1.1 0 := le_antisymm
        (Finset.min'_le _ _ (mem_posZeroCol.mpr ⟨by omega, h0h⟩))
        (Finset.le_min' _ _ _ fun y hy ↦ (hcol0 y (mem_posZeroCol.mp hy).2).elim
          (fun hy0 ↦ by have := (mem_posZeroCol.mp hy).1; omega)
          fun hle ↦ by dsimp only [L] at *; exact hle)
      have hL_eq' : Q.1.1 \ upperCone Q.1.1 {(0, (posZeroCol Q.1.1).min' hne)} = L.1.1.1 :=
        hmin_eq ▸ hL_eq
      have hQ₂_eq' : reDrop (upperCone Q.1.1 {(0, (posZeroCol Q.1.1).min' hne)}) = Q₂.1.1 :=
        hmin_eq ▸ hQ₂_eq
      have hk_eq : (⟨(Q.1.1 \ upperCone Q.1.1 {(0, (posZeroCol Q.1.1).min' hne)}).card - 2,
          by have := k.2; rw [hL_eq', L.1.1.2.2.2]; omega⟩ : Fin m) = k :=
        Fin.ext (by dsimp only; rw [hL_eq', L.1.1.2.2.2]; simp)
      refine congrArg Sum.inr (sigma_halfPyramid_eq hk_eq ?_ hQ₂_eq')
      have hcast : ∀ (r : Fin m) (_ : k = r)
          (A : { Q : StrictHalfPyramid (r.1 + 2) // ¬ (posZeroCol Q.1.1).Nonempty })
          (_ : A.1.1.1 = L.1.1.1),
          ((halfPyramidNoPosZeroEquiv r.1 A).1.1 : Finset (ℤ × ℕ)) = Q₁.1.1 := by
        rintro _ rfl A hA; rw [show A = L from Subtype.ext (Subtype.ext (Subtype.ext hA))]
        exact congrArg (fun u ↦ u.1.1) ((halfPyramidNoPosZeroEquiv k.1).right_inv Q₁)
      exact hcast _ hk_eq.symm _ hL_eq'

private theorem strictHalfPyramidFirstReturnEquiv_symm_inl {m : ℕ}
    (Q' : StrictHalfPyramid (m + 1)) :
    ((strictHalfPyramidFirstReturnEquiv m).symm (Sum.inl Q')).1.1 =
      ((halfPyramidNoPosZeroEquiv m).symm Q').1.1.1 := rfl

private theorem strictHalfPyramidFirstReturnEquiv_symm_inr {m : ℕ} (k : Fin m)
    (Q₁ : StrictHalfPyramid (k.1 + 1)) (Q₂ : StrictHalfPyramid (m - 1 - k.1 + 1)) :
    ((strictHalfPyramidFirstReturnEquiv m).symm (Sum.inr ⟨k, Q₁, Q₂⟩)).1.1 =
      dropOnTop ((halfPyramidNoPosZeroEquiv k.1).symm Q₁).1.1.1 (heapSortedCols Q₂.1.1) := rfl

private def firstZeroIdx : ∀ {n j : ℕ}, Combinatorics.MotzkinPath n (j + 1) 0 → Fin n
  | 0, _, ω => nomatch ω
  | _ + 1, 0, .cons .down _ _ => 0
  | _ + 1, _ + 1, .cons .down hst tail => (firstZeroIdx ((Option.some.inj hst) ▸ tail)).succ
  | _ + 1, _, .cons .level hst tail => (firstZeroIdx ((Option.some.inj hst) ▸ tail)).succ
  | _ + 1, _, .cons .up hst tail => (firstZeroIdx ((Option.some.inj hst) ▸ tail)).succ

private theorem firstZeroIdx_spec {n j : ℕ} (ω : Combinatorics.MotzkinPath n (j + 1) 0) :
    ω.height (firstZeroIdx ω).succ = 0 ∧
      ∀ t : Fin (n + 1), t.1 ≤ (firstZeroIdx ω).1 → 1 ≤ ω.height t := by
  induction n generalizing j with
  | zero => nomatch ω
  | succ m ih =>
    cases ω with
    | @cons _ _ _ _ s hs tail =>
      cases s with
      | down =>
        cases j with
        | zero =>
          obtain rfl := Option.some.inj hs
          refine ⟨?_, fun t ht ↦ ?_⟩
          · change (Combinatorics.MotzkinPath.cons .down hs tail).height
              (0 : Fin (m + 1)).succ = 0
            rw [Combinatorics.MotzkinPath.height_cons_succ, tail.height_zero]
          · obtain rfl : t = 0 := Fin.ext (by simpa [firstZeroIdx] using ht)
            simp
        | succ _ =>
          obtain rfl := Option.some.inj hs
          exact ⟨by simpa [firstZeroIdx] using (ih tail).1,
            Fin.cases (by simp) fun r hr ↦ (ih tail).2 r (by simpa [firstZeroIdx] using hr)⟩
      | level | up =>
        obtain rfl := Option.some.inj hs
        exact ⟨by simpa [firstZeroIdx] using (ih tail).1,
          Fin.cases (by simp) fun r hr ↦ (ih tail).2 r (by simpa [firstZeroIdx] using hr)⟩

private theorem motzkinStep_nextHeight?_iff_z {y y' : ℕ} {s : Combinatorics.MotzkinStep} :
    s.nextHeight? y = some y' ↔ (y' : ℤ) = (y : ℤ) + (motzkinStepEquiv s).1 := by
  cases s with | up => simp; omega | level => simp; omega | down => cases y <;> simp [eq_comm]

private def motzkinPathFromOneZeroJoin {n : ℕ}
    (x : Σ k : Fin n,
      Combinatorics.MotzkinPath k.1 0 0 × Combinatorics.MotzkinPath (n - 1 - k.1) 0 0) :
    Combinatorics.MotzkinPath n 1 0 :=
  let ⟨k, ω₁, ω₂⟩ := x
  motzkinPathOfSteps
    (fun i ↦ if hlt : i.1 < k.1 then ω₁.step ⟨i.1, hlt⟩
      else if heq : i.1 = k.1 then .down
      else ω₂.step ⟨i.1 - 1 - k.1, by have hk := k.2; have hi := i.2; omega⟩)
    (fun t ↦ if hle : t.1 ≤ k.1 then ω₁.height ⟨t.1, Nat.lt_succ_of_le hle⟩ + 1
      else ω₂.height ⟨t.1 - 1 - k.1, by have hk := k.2; have ht := t.2; omega⟩)
    (by simp)
    (by rw [dite_eq_right (show ¬ (Fin.last n).1 ≤ k.1 by simp),
          show (⟨(Fin.last n).1 - 1 - k.1, _⟩ : Fin _) = Fin.last _ from Fin.ext (by simp),
          ω₂.height_last])
    (fun i ↦ by
      have hklt := k.2; have hi := i.2; rw [motzkinStep_nextHeight?_iff_z]
      by_cases hlt : i.1 < k.1
      · simp only [Fin.val_castSucc, Fin.val_succ, hlt, Nat.le_of_lt hlt, Nat.succ_le_of_lt hlt,
          ↓reduceDIte]
        have hst := motzkinStep_nextHeight?_iff_z.mp (ω₁.nextHeight?_height_castSucc ⟨i.1, hlt⟩)
        simp at hst ⊢; omega
      · by_cases heq : i.1 = k.1
        · simp only [Fin.val_castSucc, Fin.val_succ, heq, lt_self_iff_false, le_refl,
            Nat.not_le.mpr (Nat.lt_succ_self k.1), ↓reduceDIte]
          rw [motzkinStepEquiv_down, show (⟨k.1, _⟩ : Fin (k.1 + 1)) = Fin.last k.1 from rfl,
            ω₁.height_last, show (⟨k.1 + 1 - 1 - k.1, _⟩ : Fin _) = 0 from Fin.ext (by simp),
            ω₂.height_zero]; omega
        · simp only [Fin.val_castSucc, Fin.val_succ, hlt, heq, show ¬ i.1 ≤ k.1 by omega,
            show ¬ i.1 + 1 ≤ k.1 by omega, ↓reduceDIte]
          rw [show (⟨i.1 + 1 - 1 - k.1, by omega⟩ : Fin _) =
            (⟨i.1 - 1 - k.1, by omega⟩ : Fin (n - 1 - k.1)).succ from Fin.ext (by simp; omega)]
          exact motzkinStep_nextHeight?_iff_z.mp
            (ω₂.nextHeight?_height_castSucc ⟨i.1 - 1 - k.1, by omega⟩))

private def motzkinPathFromOneZeroSplit {n : ℕ} (τ : Combinatorics.MotzkinPath n 1 0) (k : Fin n)
    (hk0 : τ.height k.succ = 0) (hkpos : ∀ t : Fin (n + 1), t.1 ≤ k.1 → 1 ≤ τ.height t) :
    Combinatorics.MotzkinPath k.1 0 0 × Combinatorics.MotzkinPath (n - 1 - k.1) 0 0 :=
  have hk_prev : τ.height k.castSucc = 1 := by
    have := hkpos k.castSucc (le_refl _)
    have hst := motzkinStep_nextHeight?_iff_z.mp (τ.nextHeight?_height_castSucc k)
    rcases (mem_motzkinStepSet _).mp (motzkinStepEquiv (τ.step k)).2 with h | h | h <;> omega
  (motzkinPathOfSteps (fun i ↦ τ.step ⟨i.1, by have := i.2; have := k.2; omega⟩)
    (fun t ↦ τ.height ⟨t.1, by have := t.2; have := k.2; omega⟩ - 1)
    (by rw [show (⟨(0 : Fin _).1, _⟩ : Fin (n + 1)) = 0 from rfl, τ.height_zero])
    (by rw [show (⟨(Fin.last k.1).1, _⟩ : Fin (n + 1)) = k.castSucc from rfl, hk_prev])
    (fun i ↦ by
      have hi := i.2; rw [motzkinStep_nextHeight?_iff_z]
      have := hkpos ⟨i.1, by have := k.2; omega⟩ (Nat.le_of_lt hi)
      have := hkpos ⟨i.1 + 1, by have := k.2; omega⟩ hi
      have hst := motzkinStep_nextHeight?_iff_z.mp
        (τ.nextHeight?_height_castSucc ⟨i.1, by have := k.2; omega⟩)
      simp at hst ⊢; omega),
   motzkinPathOfSteps (fun i ↦ τ.step ⟨k.1 + 1 + i.1, by have := i.2; omega⟩)
    (fun t ↦ τ.height ⟨k.1 + 1 + t.1, by have := t.2; omega⟩)
    (by rw [show (⟨k.1 + 1 + (0 : Fin _).1, _⟩ : Fin (n + 1)) = k.succ from Fin.ext (by simp),
          hk0])
    (by rw [show (⟨k.1 + 1 + (Fin.last _).1, _⟩ : Fin (n + 1)) = Fin.last n from
          Fin.ext (by have := k.2; simp; omega), τ.height_last])
    (fun i ↦ by
      have hi := i.2
      rw [show (⟨k.1 + 1 + i.succ.1, by omega⟩ : Fin (n + 1)) =
        (⟨k.1 + 1 + i.1, by omega⟩ : Fin n).succ from Fin.ext (by dsimp; omega)]
      exact τ.nextHeight?_height_castSucc ⟨k.1 + 1 + i.1, by omega⟩))

private def motzkinPathFromOneZeroEquiv (n : ℕ) :
    Combinatorics.MotzkinPath n 1 0 ≃
      Σ k : Fin n,
        Combinatorics.MotzkinPath k.1 0 0 × Combinatorics.MotzkinPath (n - 1 - k.1) 0 0 where
  toFun τ :=
    let k := firstZeroIdx (j := 0) τ; let hsp := firstZeroIdx_spec (j := 0) τ
    ⟨k, motzkinPathFromOneZeroSplit τ k hsp.1 hsp.2⟩
  invFun := motzkinPathFromOneZeroJoin
  left_inv τ := by
    apply Combinatorics.MotzkinPath.step_injective; ext i
    dsimp only [motzkinPathFromOneZeroJoin]; rw [step_motzkinPathOfSteps]
    set k := firstZeroIdx (j := 0) τ; obtain ⟨hk0, hkpos⟩ := firstZeroIdx_spec (j := 0) τ
    split_ifs with hlt heq
    · simp [motzkinPathFromOneZeroSplit]
    · rw [Fin.ext heq]; have hge := hkpos k.castSucc (le_refl _)
      have hst := motzkinStep_nextHeight?_iff_z.mp (τ.nextHeight?_height_castSucc k)
      rw [hk0] at hst; cases hs : τ.step k <;> rw [hs] at hst <;> simp at hst <;> omega
    · simp only [motzkinPathFromOneZeroSplit, step_motzkinPathOfSteps]
      congr 1; exact Fin.ext (by dsimp; omega)
  right_inv := fun ⟨k, ω₁, ω₂⟩ ↦ by
    dsimp only; set τ := motzkinPathFromOneZeroJoin ⟨k, ω₁, ω₂⟩
    obtain ⟨hk0, hkpos⟩ := firstZeroIdx_spec (j := 0) τ
    have hk_eq : firstZeroIdx (j := 0) τ = k := Fin.ext (le_antisymm
      (by by_contra hgt; have h1 := hkpos k.succ (by simp; omega)
          dsimp only [τ, motzkinPathFromOneZeroJoin] at h1; rw [height_motzkinPathOfSteps] at h1
          rw [dite_eq_right (show ¬ k.succ.1 ≤ k.1 by simp),
            show (⟨k.succ.1 - 1 - k.1, _⟩ : Fin _) = 0 from Fin.ext (by simp),
            ω₂.height_zero] at h1; omega)
      (by by_contra hlt
          have hle : (firstZeroIdx (j := 0) τ).succ.1 ≤ k.1 := by simp; omega
          dsimp only [τ, motzkinPathFromOneZeroJoin] at hk0 hle
          rw [height_motzkinPathOfSteps, dite_eq_left hle] at hk0; omega))
    have hsplit : ∀ (k' : Fin n) (_ : k = k') (hk0' : τ.height k'.succ = 0)
        (hkpos' : ∀ t : Fin (n + 1), t.1 ≤ k'.1 → 1 ≤ τ.height t),
        (⟨k', motzkinPathFromOneZeroSplit τ k' hk0' hkpos'⟩ : Σ r : Fin n,
          Combinatorics.MotzkinPath r.1 0 0 × Combinatorics.MotzkinPath (n - 1 - r.1) 0 0) =
          ⟨k, ω₁, ω₂⟩ := by
      rintro _ rfl hk0' hkpos'; refine congrArg (Sigma.mk k) (Prod.ext ?_ ?_)
      · exact Combinatorics.MotzkinPath.step_injective (funext fun i ↦ by
          simp only [motzkinPathFromOneZeroSplit, τ, motzkinPathFromOneZeroJoin,
            step_motzkinPathOfSteps, i.2, ↓reduceDIte])
      · refine Combinatorics.MotzkinPath.step_injective (funext fun i ↦ ?_)
        simp only [motzkinPathFromOneZeroSplit, τ, motzkinPathFromOneZeroJoin,
          step_motzkinPathOfSteps]
        rw [dite_eq_right (show ¬ k.1 + 1 + i.1 < k.1 by omega),
          dite_eq_right (show ¬ k.1 + 1 + i.1 = k.1 by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
    exact hsplit (firstZeroIdx (j := 0) τ) hk_eq.symm _ _

private def motzkinPathFirstReturnEquiv (n : ℕ) :
    Combinatorics.MotzkinPath (n + 1) 0 0 ≃
      Combinatorics.MotzkinPath n 0 0 ⊕
        Σ k : Fin n,
          Combinatorics.MotzkinPath k.1 0 0 × Combinatorics.MotzkinPath (n - 1 - k.1) 0 0 :=
  (Combinatorics.MotzkinPath.equivSuccLeft n 0 0).trans <|
    (Equiv.sumComm _ _).trans <|
      Equiv.sumCongr (Equiv.sumEmpty _ Empty) (motzkinPathFromOneZeroEquiv n)

private theorem motzkinPathFirstReturnEquiv_symm_inl {m : ℕ}
    (ω' : Combinatorics.MotzkinPath m 0 0) :
    (motzkinPathFirstReturnEquiv m).symm (Sum.inl ω') =
      .cons .level (Combinatorics.MotzkinStep.nextHeight?_level 0) ω' := rfl

private theorem motzkinPathFirstReturnEquiv_symm_inr {m : ℕ} (k : Fin m)
    (ω₁ : Combinatorics.MotzkinPath k.1 0 0) (ω₂ : Combinatorics.MotzkinPath (m - 1 - k.1) 0 0) :
    (motzkinPathFirstReturnEquiv m).symm (Sum.inr ⟨k, ω₁, ω₂⟩) =
      .cons .up (Combinatorics.MotzkinStep.nextHeight?_up 0)
        (motzkinPathFromOneZeroJoin ⟨k, ω₁, ω₂⟩) := rfl

/-- Recursive bijection (`lemma:half_pyramids`) between `StrictHalfPyramid (n + 1)` and
`Combinatorics.MotzkinPath n 0 0`. -/
noncomputable def strictHalfPyramidMotzkinPathEquiv (n : ℕ) :
    StrictHalfPyramid (n + 1) ≃ Combinatorics.MotzkinPath n 0 0 :=
  match n with
  | 0 =>
    { toFun := fun _ ↦ .nil 0
      invFun := fun _ ↦ singletonStrictHalfPyramid
      left_inv := fun Q ↦ Subtype.ext <| Subtype.ext <| by
        rw [singletonStrictHalfPyramid_val, singletonStrictPyramid_val]
        exact (eq_singleton_zero Q.1.2.2.1 Q.1.2.2.2.le).symm
      right_inv := fun ω ↦ by cases ω; rfl }
  | m + 1 =>
    (strictHalfPyramidFirstReturnEquiv m).trans <|
      (Equiv.sumCongr (strictHalfPyramidMotzkinPathEquiv m)
        (Equiv.sigmaCongrRight fun k : Fin m ↦
          Equiv.prodCongr (strictHalfPyramidMotzkinPathEquiv k.1)
            (strictHalfPyramidMotzkinPathEquiv (m - 1 - k.1)))).trans
      (motzkinPathFirstReturnEquiv m).symm
termination_by n
decreasing_by all_goals omega

/-- Bijection (`lemma:half_pyramids`) between strict half-pyramids of size `n + 1` and Motzkin
excursions of length `n`. -/
noncomputable def strictHalfPyramidEquivMotzkinExcursion (n : ℕ) :
    StrictHalfPyramid (n + 1) ≃ Excursion motzkinStepSet n :=
  ((strictHalfPyramidMotzkinPathEquiv n).trans (motzkinMeanderEquiv n 0).symm).trans
    (excursionEquivMeanderAtZero motzkinStepSet n).symm

theorem strictHalfPyramidEquivMotzkinExcursion_def (n : ℕ) :
    strictHalfPyramidEquivMotzkinExcursion n =
      ((strictHalfPyramidMotzkinPathEquiv n).trans (motzkinMeanderEquiv n 0).symm).trans
        (excursionEquivMeanderAtZero motzkinStepSet n).symm := by rfl

/-- Enumeration of strict half-pyramids of size `n + 1` by Motzkin numbers (`Nat.motzkin n`). -/
@[simp] theorem card_strictHalfPyramid (n : ℕ) :
    Fintype.card (StrictHalfPyramid (n + 1)) = Nat.motzkin n := by
  rw [Fintype.card_congr (strictHalfPyramidEquivMotzkinExcursion n), card_excursion_motzkin]

/-- Number of down steps `SE` along a `Combinatorics.MotzkinPath`. -/
def motzkinPathSeCount {n j l : ℕ} (ω : Combinatorics.MotzkinPath n j l) : ℕ :=
  ∑ i : Fin n, if ω.step i = .down then 1 else 0

theorem motzkinPathSeCount_def {n j l : ℕ} (ω : Combinatorics.MotzkinPath n j l) :
    motzkinPathSeCount ω = ∑ i : Fin n, if ω.step i = .down then 1 else 0 := by rfl

/-- The empty `Combinatorics.MotzkinPath` has zero `SE` down steps. -/
@[simp] theorem motzkinPathSeCount_nil (j : ℕ) :
    motzkinPathSeCount (Combinatorics.MotzkinPath.nil j) = 0 := by simp [motzkinPathSeCount_def]

/-- `SE`-step count splits additively across `Combinatorics.MotzkinPath.cons`. -/
@[simp] theorem motzkinPathSeCount_cons {n j k l : ℕ} (s : Combinatorics.MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : Combinatorics.MotzkinPath n k l) :
    motzkinPathSeCount (.cons s hs tail) =
      (if s = .down then 1 else 0) + motzkinPathSeCount tail := by
  rw [motzkinPathSeCount_def, Fin.sum_univ_succ]; rfl

private theorem sum_fin_split {n : ℕ} (k : Fin n) (g : Fin n → ℕ) :
    ∑ i : Fin n, g i = (∑ i : Fin k.1, g ⟨i.1, by omega⟩) + g k +
        ∑ i : Fin (n - 1 - k.1), g ⟨k.1 + 1 + i.1, by omega⟩ := by
  have hcast : k.1 + 1 + (n - 1 - k.1) = n := by have := k.2; omega
  rw [← Equiv.sum_comp (finCongr hcast) g, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  rfl

private theorem motzkinPathSeCount_firstReturn_inr {m : ℕ} (k : Fin m)
    (ω₁ : Combinatorics.MotzkinPath k.1 0 0) (ω₂ : Combinatorics.MotzkinPath (m - 1 - k.1) 0 0) :
    motzkinPathSeCount ((motzkinPathFirstReturnEquiv m).symm (Sum.inr ⟨k, ω₁, ω₂⟩)) =
      motzkinPathSeCount ω₁ + 1 + motzkinPathSeCount ω₂ := by
  rw [motzkinPathFirstReturnEquiv_symm_inr, motzkinPathSeCount_cons,
    ite_eq_right_iff.mpr (by decide), zero_add, motzkinPathSeCount_def, sum_fin_split k]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (by simp [motzkinPathFromOneZeroJoin])) ?_
  · rw [motzkinPathSeCount_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [motzkinPathFromOneZeroJoin, step_motzkinPathOfSteps, dite_eq_left i.2]
  · rw [motzkinPathSeCount_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [motzkinPathFromOneZeroJoin, step_motzkinPathOfSteps]
    rw [dite_eq_right (show ¬ k.1 + 1 + i.1 < k.1 by omega),
      dite_eq_right (show ¬ k.1 + 1 + i.1 = k.1 by omega),
      show (⟨k.1 + 1 + i.1 - 1 - k.1, by omega⟩ : Fin (m - 1 - k.1)) = i from
        Fin.ext (by dsimp; omega)]

/-- Width plus `SE`-step bound for strict half-pyramids (`motzkinPathSeCount` form). -/
theorem heapWidth_add_motzkinPathSeCount_le :
    ∀ (n : ℕ) (Q : StrictHalfPyramid (n + 1)),
      heapWidth Q.1.1 + motzkinPathSeCount (strictHalfPyramidMotzkinPathEquiv n Q) ≤ n + 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q; cases n with
    | zero =>
      have hw : heapWidth Q.1.1 = 1 := by
        simp [heapWidth_def, heapCols_def, eq_singleton_zero Q.1.2.2.1 Q.1.2.2.2.le]
      rw [strictHalfPyramidMotzkinPathEquiv]; simp [hw]
    | succ m =>
      by_cases hne : (posZeroCol Q.1.1).Nonempty
      · have hsp : ∃ p, strictHalfPyramidFirstReturnEquiv m Q = Sum.inr p := by
          change ∃ p, strictHalfPyramidFirstReturnToFun m Q = Sum.inr p
          rw [strictHalfPyramidFirstReturnToFun, dite_eq_left hne]; exact ⟨_, rfl⟩
        obtain ⟨⟨k, Q₁, Q₂⟩, hfr⟩ := hsp
        rw [show strictHalfPyramidMotzkinPathEquiv (m + 1) Q =
            (motzkinPathFirstReturnEquiv m).symm (Sum.inr ⟨k,
              strictHalfPyramidMotzkinPathEquiv k.1 Q₁,
              strictHalfPyramidMotzkinPathEquiv (m - 1 - k.1) Q₂⟩) by
              rw [strictHalfPyramidMotzkinPathEquiv]; simp [hfr],
          motzkinPathSeCount_firstReturn_inr]
        have hQ_eq := Equiv.symm_apply_apply (strictHalfPyramidFirstReturnEquiv m) Q
        rw [hfr] at hQ_eq; set L := (halfPyramidNoPosZeroEquiv k.1).symm Q₁
        have hcols : heapCols Q.1.1 = heapCols L.1.1.1 ∪ heapCols Q₂.1.1 := by
          rw [congrArg (fun x : StrictHalfPyramid (m + 2) ↦ x.1.1) hQ_eq.symm,
            strictHalfPyramidFirstReturnEquiv_symm_inr, heapCols_dropOnTop,
            toFinset_heapSortedCols_of_isDimerHeap Q₂.1.2.1.isDimerHeap]
        have hinter : 1 ≤ (heapCols L.1.1.1 ∩ heapCols Q₂.1.1).card := Finset.card_pos.mpr
          ⟨0, Finset.mem_inter.mpr ⟨mem_heapCols.mpr ⟨0, mem_origin_of_min L.1.1.2.2.1⟩,
            mem_heapCols.mpr ⟨0, mem_origin_of_min Q₂.1.2.2.1⟩⟩⟩
        have hcard_u := Finset.card_union_add_card_inter (heapCols L.1.1.1) (heapCols Q₂.1.1)
        have hwL := heapWidth_halfPyramidNoPosZeroEquiv_symm k.1 Q₁
        have hw_le : heapWidth Q.1.1 ≤ heapWidth Q₁.1.1 + heapWidth Q₂.1.1 := by
          rw [heapWidth_def, hcols]; rw [← heapWidth_def, ← heapWidth_def, hwL] at hcard_u; omega
        have ih1 := ih k.1 (Nat.lt_succ_of_lt k.2) Q₁
        have ih2 := ih (m - 1 - k.1) (by omega) Q₂; have hk := k.2; omega
      · set Q' := halfPyramidNoPosZeroEquiv m ⟨Q, hne⟩
        have hfr : strictHalfPyramidFirstReturnEquiv m Q = Sum.inl Q' := by
          change strictHalfPyramidFirstReturnToFun m Q = Sum.inl Q'
          rw [strictHalfPyramidFirstReturnToFun, dite_eq_right hne]
        rw [show strictHalfPyramidMotzkinPathEquiv (m + 1) Q =
              (motzkinPathFirstReturnEquiv m).symm
                (Sum.inl (strictHalfPyramidMotzkinPathEquiv m Q')) by
              rw [strictHalfPyramidMotzkinPathEquiv]; simp [hfr],
          motzkinPathFirstReturnEquiv_symm_inl, motzkinPathSeCount_cons,
          ite_eq_right_iff.mpr (by decide), zero_add]
        have hQ_eq := Equiv.symm_apply_apply (strictHalfPyramidFirstReturnEquiv m) Q
        rw [hfr] at hQ_eq
        have hw : heapWidth Q.1.1 = heapWidth Q'.1.1 + 1 := by
          rw [congrArg (fun x : StrictHalfPyramid (m + 2) ↦ x.1.1) hQ_eq.symm,
            strictHalfPyramidFirstReturnEquiv_symm_inl]
          exact heapWidth_halfPyramidNoPosZeroEquiv_symm m Q'
        have ih1 := ih m (Nat.lt_succ_self m) Q'; omega

/-- `SE`-step count equality between `StrictHalfPyramid` images under `Excursion` and
`Combinatorics.MotzkinPath`. -/
theorem seStepCount_halfPyramid_eq (n : ℕ) (Q : StrictHalfPyramid (n + 1)) :
    ((hasNoCatEquivMeanderAt motzkinStepSet n 0).symm
      (excursionEquivMeanderAtZero motzkinStepSet n
        (strictHalfPyramidEquivMotzkinExcursion n Q))).1.seStepCount =
      motzkinPathSeCount (strictHalfPyramidMotzkinPathEquiv n Q) := by
  set ω := strictHalfPyramidMotzkinPathEquiv n Q
  have h1 : excursionEquivMeanderAtZero motzkinStepSet n
      (strictHalfPyramidEquivMotzkinExcursion n Q) = (motzkinMeanderEquiv n 0).symm ω := by
    dsimp only [strictHalfPyramidEquivMotzkinExcursion, Equiv.trans_apply]
    exact (excursionEquivMeanderAtZero motzkinStepSet n).apply_symm_apply _
  rw [h1, CatMeander.seStepCount_def, motzkinPathSeCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [step_symm_hasNoCatEquivMeanderAt]
  have hstep := step_motzkinMeanderEquiv ((motzkinMeanderEquiv n 0).symm ω) i
  rw [Equiv.apply_symm_apply] at hstep
  rw [(Equiv.symm_apply_eq motzkinStepEquiv).mp hstep.symm]; cases ω.step i <;> simp

/-- Width plus `SE`-step bound for strict half-pyramids (`Excursion` / `seStepCount` form). -/
theorem heapWidth_add_seStepCount_halfPyramid_le (n : ℕ) (Q : StrictHalfPyramid (n + 1)) :
    heapWidth Q.1.1 +
      ((hasNoCatEquivMeanderAt motzkinStepSet n 0).symm
        (excursionEquivMeanderAtZero motzkinStepSet n
          (strictHalfPyramidEquivMotzkinExcursion n Q))).1.seStepCount ≤ n + 1 := by
  rw [seStepCount_halfPyramid_eq]; exact heapWidth_add_motzkinPathSeCount_le n Q

end Papers.arxiv_2406_16417
