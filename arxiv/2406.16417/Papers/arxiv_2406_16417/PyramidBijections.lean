module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16417.HalfPyramidBijection
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pyramid Bijections

Formalizes Section 3 (Lemma 22, `lemma:pyramids`) of Florian Schager and Michael Wallner,
*A Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
Catastrophes* (`arXiv:2406.16417v2`), building on `HalfPyramidBijection`, under standard Lean
axioms:

- `strictPyramidEquivHorizCatExcursion` (`lemma:pyramids`): recursive bijection between strict
  pyramids of size `n + 1` and Motzkin excursions of length `n` with catastrophes only at height
  `0`, tracking `horizCatCount = rightWidth`, `cumCatSize = 0`, and
  `heapWidth + seStepCount ≤ n + 1`.
-/

public section

namespace Papers.arxiv_2406_16417

/-! ### Lemma 22: Strict Pyramids and Horizontal-Catastrophe Motzkin Excursions -/

/-- Number of horizontal catastrophe steps `.cat 0` in a `MotzkinCatMeander`. -/
def horizCatCount {n j l : ℕ} (w : MotzkinCatMeander n j l) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ w.step i = .cat 0).card

theorem horizCatCount_def {n j l : ℕ} (w : MotzkinCatMeander n j l) :
    horizCatCount w = (Finset.univ.filter fun i : Fin n ↦ w.step i = .cat 0).card := by rfl

/-- The empty `MotzkinCatMeander` contains zero horizontal catastrophe steps. -/
@[simp] theorem horizCatCount_nil (j : ℕ) :
    horizCatCount (CatMeander.nil (S := motzkinStepSet) j) = 0 := by simp [horizCatCount_def]

/-- `horizCatCount` splits additively across `CatMeander.cons`. -/
@[simp] theorem horizCatCount_cons {n j k l : ℕ} (st : MotzkinCatStep)
    (hst : st.nextAlt? j = some k) (tail : MotzkinCatMeander n k l) :
    horizCatCount (.cons st hst tail) =
      (if st = .cat 0 then 1 else 0) + horizCatCount tail := by
  simp only [horizCatCount_def, Finset.card_filter, Fin.sum_univ_succ,
    CatMeander.step_cons_zero, CatMeander.step_cons_succ]

/-- `horizCatCount` splits additively across `CatMeander.snoc`. -/
@[simp] theorem horizCatCount_snoc {n j k l : ℕ} (w : MotzkinCatMeander n j k)
    (st : MotzkinCatStep) (hst : st.nextAlt? k = some l) :
    horizCatCount (w.snoc st hst) = horizCatCount w + (if st = .cat 0 then 1 else 0) := by
  simp only [horizCatCount_def, Finset.card_filter, Fin.sum_univ_castSucc,
    CatMeander.step_snoc_castSucc, CatMeander.step_snoc_last]

private theorem sum_step_appendCast {S : Finset ℤ} (f : CatStep S → ℕ) {m n r j k l : ℕ}
    (hr : m + n = r) (w₁ : CatMeander S m j k) (w₂ : CatMeander S n k l) :
    (∑ i : Fin r, f ((CatMeander.appendCast hr w₁ w₂).step i)) =
      (∑ i : Fin m, f (w₁.step i)) + ∑ i : Fin n, f (w₂.step i) := by
  subst hr; rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ by simp [CatMeander.step_appendCast, i.2])
    (Finset.sum_congr rfl fun i _ ↦ by
      simp [CatMeander.step_appendCast, show ¬ m + i.1 < m by omega, Fin.eta])

/-- `horizCatCount` splits additively across `CatMeander.append`. -/
@[simp] theorem horizCatCount_append {m n j k l : ℕ} (w₁ : MotzkinCatMeander m j k)
    (w₂ : MotzkinCatMeander n k l) :
    horizCatCount (w₁.append w₂) = horizCatCount w₁ + horizCatCount w₂ := by
  simp only [horizCatCount_def, Finset.card_filter, Fin.sum_univ_add]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ by simp [CatMeander.step_append, i.2])
    (Finset.sum_congr rfl fun i _ ↦ by
      simp [CatMeander.step_append, show ¬ m + i.1 < m by omega, Fin.eta])

/-- `horizCatCount` splits additively across `CatMeander.appendCast`. -/
theorem horizCatCount_appendCast {m n r j k l : ℕ} (hr : m + n = r)
    (w₁ : MotzkinCatMeander m j k) (w₂ : MotzkinCatMeander n k l) :
    horizCatCount (CatMeander.appendCast hr w₁ w₂) = horizCatCount w₁ + horizCatCount w₂ := by
  simp only [horizCatCount_def, Finset.card_filter]
  exact sum_step_appendCast (fun st ↦ if st = .cat 0 then 1 else 0) hr w₁ w₂

/-- `seStepCount` splits additively across `CatMeander.appendCast`. -/
theorem seStepCount_appendCast {S : Finset ℤ} {m n r j k l : ℕ} (hr : m + n = r)
    (w₁ : CatMeander S m j k) (w₂ : CatMeander S n k l) :
    (CatMeander.appendCast hr w₁ w₂).seStepCount = w₁.seStepCount + w₂.seStepCount := by
  simp only [CatMeander.seStepCount_def]
  exact sum_step_appendCast CatStep.seWeight hr w₁ w₂

/-- A catastrophe-free `MotzkinCatMeander` has zero horizontal catastrophes. -/
theorem horizCatCount_eq_zero_of_hasNoCat {n j l : ℕ} {w : MotzkinCatMeander n j l}
    (hw : w.HasNoCat) : horizCatCount w = 0 := by
  rw [horizCatCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ heq; exact CatStep.isReg_cat 0 (heq ▸ (CatMeander.hasNoCat_iff w).mp hw i)

/-- Every `CatMeander` whose catastrophes are all horizontal has `cumCatSize = 0`. -/
theorem cumCatSize_eq_zero_of_hasOnlyHorizCat {S : Finset ℤ} {n j l : ℕ}
    {w : CatMeander S n j l} (hw : w.HasOnlyHorizCat) : w.cumCatSize = 0 := by
  rw [CatMeander.cumCatSize_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := (CatMeander.hasOnlyHorizCat_iff w).mp hw i
  cases h : w.step i with
  | reg _ _ => simp
  | cat s => rw [h] at hi; rw [CatStep.isRegOrHorizCat_cat] at hi; simp [hi]

/-- Any catastrophe-free `CatMeander` satisfies `HasOnlyHorizCat`. -/
theorem hasOnlyHorizCat_of_hasNoCat {S : Finset ℤ} {n j l : ℕ}
    {w : CatMeander S n j l} (hw : w.HasNoCat) : w.HasOnlyHorizCat :=
  (CatMeander.hasOnlyHorizCat_iff _).mpr fun i ↦ by
    cases h : w.step i with
    | reg _ _ => simp
    | cat _ => exact False.elim (CatStep.isReg_cat _ (h ▸ (CatMeander.hasNoCat_iff _).mp hw i))

/-- Embed a catastrophe-free `Excursion` into
`{ w : MotzkinCatExcursion n // w.HasOnlyHorizCat }`. -/
def excursionToHorizCatExcursion (n : ℕ) (e : Excursion motzkinStepSet n) :
    { w : MotzkinCatExcursion n // w.HasOnlyHorizCat } :=
  let w := (hasNoCatEquivMeanderAt motzkinStepSet n 0).symm
    (excursionEquivMeanderAtZero motzkinStepSet n e)
  ⟨w.1, hasOnlyHorizCat_of_hasNoCat w.2⟩

theorem excursionToHorizCatExcursion_def (n : ℕ) (e : Excursion motzkinStepSet n) :
    excursionToHorizCatExcursion n e =
      let w := (hasNoCatEquivMeanderAt motzkinStepSet n 0).symm
        (excursionEquivMeanderAtZero motzkinStepSet n e)
      ⟨w.1, hasOnlyHorizCat_of_hasNoCat w.2⟩ := by rfl

@[simp] theorem excursionToHorizCatExcursion_val (n : ℕ) (e : Excursion motzkinStepSet n) :
    (excursionToHorizCatExcursion n e).1 =
      ((hasNoCatEquivMeanderAt motzkinStepSet n 0).symm
        (excursionEquivMeanderAtZero motzkinStepSet n e)).1 := by rfl

private def firstCatOpt {S : Finset ℤ} : ∀ {n j l : ℕ}, CatMeander S n j l → Option (Fin n)
  | 0, _, _, .nil _ => none
  | _ + 1, _, _, .cons st _ tail => if st.IsCat then some 0 else (firstCatOpt tail).map Fin.succ

private theorem firstCatOpt_spec {S : Finset ℤ} {n j l : ℕ} (w : CatMeander S n j l) :
    (firstCatOpt w = none ↔ w.HasNoCat) ∧
      ∀ k : Fin n, firstCatOpt w = some k →
        (∀ i : Fin n, i < k → (w.step i).IsReg) ∧ (w.step k).IsCat ∧ w.altitude k.succ = 0 := by
  induction w with
  | nil _ => simp [firstCatOpt]
  | cons st hst tail ih =>
    rcases ih with ⟨hnone, hsome⟩; rw [firstCatOpt]; split_ifs with hc
    · refine ⟨by simp [show ¬ st.IsReg by rwa [← CatStep.not_isCat_iff_isReg, not_not]],
          fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := Option.some.inj hk.symm
      cases st with
      | reg _ _ => exact False.elim (CatStep.isCat_reg _ _ hc)
      | cat s =>
        obtain ⟨rfl, rfl⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hst
        exact ⟨fun _ hi ↦ by simp at hi, by rw [CatMeander.step_cons_zero]; simp,
          by rw [CatMeander.altitude_cons_succ, CatMeander.altitude_zero]⟩
    · have hreg : st.IsReg := (CatStep.not_isCat_iff_isReg st).mp hc
      refine ⟨by simp [hreg, hnone], fun k hk ↦ ?_⟩
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨hr_reg, hr_cat, hr_alt⟩ := hsome r hr
      exact ⟨Fin.cases (fun _ ↦ by rw [CatMeander.step_cons_zero]; exact hreg)
          (fun i hi ↦ by
            rw [CatMeander.step_cons_succ]; exact hr_reg i (Fin.succ_lt_succ_iff.mp hi)),
        by rw [CatMeander.step_cons_succ]; exact hr_cat,
        by rw [CatMeander.altitude_cons_succ]; exact hr_alt⟩

private theorem step_eq_cat_zero {S : Finset ℤ} {n j l : ℕ} {w : CatMeander S n j l}
    (hw : w.HasOnlyHorizCat) {k : Fin n} (hc : (w.step k).IsCat) : w.step k = .cat 0 := by
  have hro := (CatMeander.hasOnlyHorizCat_iff _).mp hw k
  cases h : w.step k with
  | reg _ _ => rw [h] at hc; exact False.elim (CatStep.isCat_reg _ _ hc)
  | cat _ => rw [h, CatStep.isRegOrHorizCat_cat] at hro; rw [hro]

private def horizCatExcursionDecompToFun (m : ℕ)
    (x : { w : MotzkinCatExcursion (m + 1) // w.HasOnlyHorizCat }) :
    Excursion motzkinStepSet (m + 1) ⊕
      Σ k : Fin (m + 1), Excursion motzkinStepSet k.1 ×
        { w' : MotzkinCatExcursion (m - k.1) // w'.HasOnlyHorizCat } :=
  let ⟨w, hw⟩ := x
  if hnone : firstCatOpt w = none then
    Sum.inl ((excursionEquivMeanderAtZero motzkinStepSet (m + 1)).symm
      (hasNoCatEquivMeanderAt motzkinStepSet (m + 1) 0 ⟨w, (firstCatOpt_spec w).1.mp hnone⟩))
  else
    let k : Fin (m + 1) := (firstCatOpt w).get (Option.isSome_iff_ne_none.mpr hnone)
    have hk := (firstCatOpt_spec w).2 k (Option.some_get _).symm
    have hk_cast : w.altitude k.castSucc = 0 := by
      have hna := w.nextAlt?_altitude_castSucc k
      rw [step_eq_cat_zero hw hk.2.1, CatStep.nextAlt?_cat_eq_some_iff] at hna; exact hna.1.symm
    let w₁ := w.takeAt k.castSucc hk_cast
    have hw₁ : w₁.HasNoCat := w₁.hasNoCat_iff.mpr fun i ↦ by
      rw [CatMeander.step_takeAt]; exact hk.1 ⟨i.1, by have := i.2; have := k.2; omega⟩ i.2
    let w₂ := w.dropAtCast k.succ (Nat.succ_sub_succ_eq_sub m k.1) hk.2.2
    have hw₂ : w₂.HasOnlyHorizCat := (CatMeander.hasOnlyHorizCat_iff _).mpr fun i ↦ by
      rw [CatMeander.step_dropAtCast]; exact (CatMeander.hasOnlyHorizCat_iff _).mp hw _
    Sum.inr ⟨k, (excursionEquivMeanderAtZero motzkinStepSet k.1).symm
      (hasNoCatEquivMeanderAt motzkinStepSet k.1 0 ⟨w₁, hw₁⟩), ⟨w₂, hw₂⟩⟩

private def horizCatExcursionDecompInvFun (m : ℕ) :
    (Excursion motzkinStepSet (m + 1) ⊕
      Σ k : Fin (m + 1), Excursion motzkinStepSet k.1 ×
        { w' : MotzkinCatExcursion (m - k.1) // w'.HasOnlyHorizCat }) →
    { w : MotzkinCatExcursion (m + 1) // w.HasOnlyHorizCat }
  | Sum.inl e => excursionToHorizCatExcursion (m + 1) e
  | Sum.inr ⟨k, e, ⟨w₂, hw₂⟩⟩ =>
    let u₁ := (hasNoCatEquivMeanderAt motzkinStepSet k.1 0).symm
      (excursionEquivMeanderAtZero motzkinStepSet k.1 e)
    ⟨CatMeander.appendCast (show (k.1 + 1) + (m - k.1) = m + 1 by have := k.2; omega)
        (u₁.1.snoc (.cat 0) (by simp)) w₂,
      (CatMeander.hasOnlyHorizCat_iff _).mpr fun i ↦ by
        rw [CatMeander.step_appendCast]; by_cases hi : i.1 < k.1 + 1
        · rw [dite_eq_left hi]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · rw [show (⟨i.1, hi⟩ : Fin (k.1 + 1)) = (⟨i.1, hlt⟩ : Fin k.1).castSucc from rfl,
              CatMeander.step_snoc_castSucc]
            exact (CatMeander.hasOnlyHorizCat_iff _).mp (hasOnlyHorizCat_of_hasNoCat u₁.2) _
          · rw [show (⟨i.1, hi⟩ : Fin (k.1 + 1)) = Fin.last k.1 from Fin.ext heq,
              CatMeander.step_snoc_last]; simp
        · rw [dite_eq_right hi]; exact (CatMeander.hasOnlyHorizCat_iff _).mp hw₂ _⟩

/-- First-`cat 0` decomposition equivalence for horizontal-catastrophe Motzkin excursions of
positive length `m + 1`. -/
def horizCatExcursionDecompEquiv (m : ℕ) :
    { w : MotzkinCatExcursion (m + 1) // w.HasOnlyHorizCat } ≃
      Excursion motzkinStepSet (m + 1) ⊕
        Σ k : Fin (m + 1), Excursion motzkinStepSet k.1 ×
          { w' : MotzkinCatExcursion (m - k.1) // w'.HasOnlyHorizCat } where
  toFun := horizCatExcursionDecompToFun m
  invFun := horizCatExcursionDecompInvFun m
  left_inv := fun ⟨w, hw⟩ ↦ by
    dsimp only [horizCatExcursionDecompToFun]; split_ifs with hnone
    · apply Subtype.ext; dsimp only [horizCatExcursionDecompInvFun, excursionToHorizCatExcursion]
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    · apply Subtype.ext; dsimp only [horizCatExcursionDecompInvFun]
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]; apply CatMeander.step_injective; ext i
      set k := (firstCatOpt w).get (Option.isSome_iff_ne_none.mpr hnone)
      rw [CatMeander.step_appendCast]; by_cases hi : i.1 < k.1 + 1
      · rw [dite_eq_left hi]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · rw [show (⟨i.1, hi⟩ : Fin (k.1 + 1)) = (⟨i.1, hlt⟩ : Fin k.1).castSucc from rfl,
            CatMeander.step_snoc_castSucc, CatMeander.step_takeAt]
        · have hk := (firstCatOpt_spec w).2 k (Option.some_get _).symm
          rw [show (⟨i.1, hi⟩ : Fin (k.1 + 1)) = Fin.last k.1 from Fin.ext heq,
            CatMeander.step_snoc_last, ← step_eq_cat_zero hw hk.2.1]
          exact congrArg w.step (Fin.ext heq.symm)
      · rw [dite_eq_right hi, CatMeander.step_dropAtCast]; congr 1; exact Fin.ext (by simp; omega)
  right_inv x := by
    rcases x with e | ⟨k, e, ⟨w₂, hw₂⟩⟩
    · dsimp only [horizCatExcursionDecompInvFun, horizCatExcursionDecompToFun,
        excursionToHorizCatExcursion]
      set u := (hasNoCatEquivMeanderAt motzkinStepSet (m + 1) 0).symm
        (excursionEquivMeanderAtZero motzkinStepSet (m + 1) e)
      rw [dite_eq_left ((firstCatOpt_spec u.1).1.mpr u.2)]; congr 1
      change (excursionEquivMeanderAtZero motzkinStepSet (m + 1)).symm
        (hasNoCatEquivMeanderAt motzkinStepSet (m + 1) 0 u) = e
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    · dsimp only [horizCatExcursionDecompInvFun, horizCatExcursionDecompToFun]
      set u₁ := (hasNoCatEquivMeanderAt motzkinStepSet k.1 0).symm
        (excursionEquivMeanderAtZero motzkinStepSet k.1 e)
      set u := CatMeander.appendCast (show (k.1 + 1) + (m - k.1) = m + 1 by have := k.2; omega)
        (u₁.1.snoc (.cat 0) (by simp)) w₂
      have hstep_k : u.step k = .cat 0 := by
        dsimp only [u]; rw [CatMeander.step_appendCast, dite_eq_left (Nat.lt_succ_self k.1),
          show (⟨k.1, Nat.lt_succ_self k.1⟩ : Fin (k.1 + 1)) = Fin.last k.1 from rfl,
          CatMeander.step_snoc_last]
      have hk_some : firstCatOpt u = some k := by
        cases hfc : firstCatOpt u with
        | none => exact False.elim (CatStep.isReg_cat 0
            (hstep_k ▸ (CatMeander.hasNoCat_iff _).mp ((firstCatOpt_spec u).1.mp hfc) k))
        | some r =>
          have hr := (firstCatOpt_spec u).2 r hfc; congr 1; refine Fin.ext (le_antisymm ?_ ?_)
          · by_contra hgt; have := k.2; have := r.2
            exact CatStep.isReg_cat 0 (hstep_k ▸ hr.1 k (Fin.lt_def.mpr (by omega)))
          · by_contra hlt; have := k.2; have := r.2; have hrlt : r.1 < k.1 + 1 := by omega
            have hcat := hr.2.1; dsimp only [u] at hcat
            rw [CatMeander.step_appendCast, dite_eq_left hrlt,
              show (⟨r.1, hrlt⟩ : Fin (k.1 + 1)) = (⟨r.1, by omega⟩ : Fin k.1).castSucc from rfl,
              CatMeander.step_snoc_castSucc] at hcat
            exact (CatStep.not_isCat_iff_isReg _).mpr ((CatMeander.hasNoCat_iff _).mp u₁.2 _) hcat
      have hne : firstCatOpt u ≠ none := by rw [hk_some]; simp
      rw [dite_eq_right hne]
      have hget : (firstCatOpt u).get (Option.isSome_iff_ne_none.mpr hne) = k := by simp [hk_some]
      refine congrArg Sum.inr ?_
      have hsplit : ∀ (r : Fin (m + 1)) (_ : k = r) (ha_c : u.altitude r.castSucc = 0)
          (ha_s : u.altitude r.succ = 0) (hu₁ : (u.takeAt r.castSucc ha_c).HasNoCat)
          (hu₂ : (u.dropAtCast r.succ (Nat.succ_sub_succ_eq_sub m r.1) ha_s).HasOnlyHorizCat),
          (⟨r, (excursionEquivMeanderAtZero motzkinStepSet r.1).symm
              (hasNoCatEquivMeanderAt motzkinStepSet r.1 0 ⟨u.takeAt r.castSucc ha_c, hu₁⟩),
            ⟨u.dropAtCast r.succ (Nat.succ_sub_succ_eq_sub m r.1) ha_s, hu₂⟩⟩ :
            Σ j : Fin (m + 1), Excursion motzkinStepSet j.1 ×
              { w' : MotzkinCatExcursion (m - j.1) // w'.HasOnlyHorizCat }) =
            ⟨k, e, ⟨w₂, hw₂⟩⟩ := by
        rintro _ rfl ha_c ha_s hu₁ hu₂; refine congrArg (Sigma.mk k) (Prod.ext ?_ ?_)
        · have heq : (⟨u.takeAt k.castSucc ha_c, hu₁⟩ :
              { v : CatMeander motzkinStepSet k.1 0 0 // v.HasNoCat }) = u₁ := by
            ext1; apply CatMeander.step_injective; ext i
            have hi : i.1 < k.1 + 1 := by have := i.2; omega
            rw [CatMeander.step_takeAt]; dsimp only [u]
            rw [CatMeander.step_appendCast, dite_eq_left hi,
              show (⟨i.1, hi⟩ : Fin (k.1 + 1)) = i.castSucc from rfl,
              CatMeander.step_snoc_castSucc]
          rw [heq, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        · apply Subtype.ext; apply CatMeander.step_injective; ext i
          rw [CatMeander.step_dropAtCast]; dsimp only [u]
          have hnot : ¬ k.succ.1 + i.1 < k.1 + 1 := by simp only [Fin.val_succ]; omega
          rw [CatMeander.step_appendCast, dite_eq_right hnot]; congr 1; exact Fin.ext (by simp)
      exact hsplit _ hget.symm _ _ _ _

/-- Underlying meander of `(horizCatExcursionDecompEquiv m).symm (Sum.inr ⟨k, e, w'⟩)`. -/
theorem horizCatExcursionDecompEquiv_symm_inr {m : ℕ} (k : Fin (m + 1))
    (e : Excursion motzkinStepSet k.1)
    (w' : { u : MotzkinCatExcursion (m - k.1) // u.HasOnlyHorizCat }) :
    ((horizCatExcursionDecompEquiv m).symm (Sum.inr ⟨k, e, w'⟩)).1 =
      CatMeander.appendCast (by have := k.2; omega)
        (((hasNoCatEquivMeanderAt motzkinStepSet k.1 0).symm
          (excursionEquivMeanderAtZero motzkinStepSet k.1 e)).1.snoc (.cat 0) (by simp))
        w'.1 := by rfl

private theorem sigma_pyramid_eq {m : ℕ} {k₁ k₂ : Fin (m + 1)}
    {Q₁ : StrictHalfPyramid (k₁.1 + 1)} {Q₂ : StrictHalfPyramid (k₂.1 + 1)}
    {P₁ : StrictPyramid (m - k₁.1 + 1)} {P₂ : StrictPyramid (m - k₂.1 + 1)}
    (hk : k₁ = k₂) (hQ : Q₁.1.1 = Q₂.1.1) (hP : P₁.1 = P₂.1) :
    (⟨k₁, Q₁, P₁⟩ : Σ k : Fin (m + 1), StrictHalfPyramid (k.1 + 1) ×
      StrictPyramid (m - k.1 + 1)) = ⟨k₂, Q₂, P₂⟩ := by
  subst hk; obtain rfl : Q₁ = Q₂ := Subtype.ext (Subtype.ext hQ)
  exact congrArg (Sigma.mk _) (Prod.ext rfl (Subtype.ext hP))

private def oneCol (H : Finset (ℤ × ℕ)) : Finset ℕ := (H.filter fun p ↦ p.1 = 1).image Prod.snd
private theorem mem_oneCol {H : Finset (ℤ × ℕ)} {y : ℕ} : y ∈ oneCol H ↔ (1, y) ∈ H := by
  simp only [oneCol, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hmem, rfl⟩, rfl⟩ ↦ hmem, fun h ↦ ⟨1, y, ⟨h, rfl⟩, rfl⟩⟩

private theorem oneCol_nonempty_iff_rightWidth_pos {n : ℕ} (P : StrictPyramid n) :
    (oneCol P.1).Nonempty ↔ 0 < rightWidth P.1 := by
  have hcols := P.isPyramid.heapCols_eq_Icc P.2.2.1; rw [zero_sub, zero_add] at hcols
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hrw ↦ ?_⟩
  · have h1 : (1 : ℤ) ∈ heapCols P.1 := mem_heapCols.mpr ⟨y, mem_oneCol.mp hy⟩
    rw [hcols, Finset.mem_Icc] at h1; omega
  · have h1 : (1 : ℤ) ∈ heapCols P.1 := by rw [hcols, Finset.mem_Icc]; omega
    obtain ⟨y, hy⟩ := mem_heapCols.mp h1; exact ⟨y, mem_oneCol.mpr hy⟩

private theorem oneCol_pos {n : ℕ} (P : StrictPyramid n) {y : ℕ} (h1y : (1, y) ∈ P.1) :
    0 < y := by
  by_contra h0; have := eq_min_of_snd_zero P.2.2.1 h1y (Nat.eq_zero_of_not_pos h0)
  rw [Prod.mk.injEq] at this; omega

private theorem pyramidGlue_spec {m : ℕ} (k : Fin (m + 1)) (Q : StrictHalfPyramid (k.1 + 1))
    (P' : StrictPyramid (m - k.1 + 1)) :
    let R := translateHeap 1 P'.1; let H := dropOnTop Q.1.1 (heapSortedCols R)
    let h₀ := dropHeight Q.1.1 1
    (∀ x ∈ heapCols Q.1.1, x ≤ 0) ∧ IsStrictHeap H ∧ minimalDimers H = {(0, 0)} ∧
      H.card = m + 2 ∧ (1, h₀) ∈ H ∧ (∀ y, (1, y) ∈ H → h₀ ≤ y) ∧
      H \ upperCone H {(1, h₀)} = Q.1.1 ∧
      translateHeap (-1) (reDrop (upperCone H {(1, h₀)})) = P'.1 := by
  intro R H h₀; have hpos : 0 < h₀ := le_dropHeight_of_mem (mem_origin_of_min Q.1.2.2.1) (by simp)
  have hQ_le0 : ∀ x ∈ heapCols Q.1.1, x ≤ 0 := fun _ hx ↦ halfPyramid_le_zero Q.2 Q.1.2.2.1 hx
  have hgap : ∀ y, (1, y) ∈ Q.1.1 → y + 2 ≤ h₀ :=
    fun y hy ↦ by have := hQ_le0 1 (mem_heapCols.mpr ⟨y, hy⟩); omega
  have hRmin : minimalDimers R = {(1, 0)} := by
    rw [minimalDimers_translateHeap, P'.2.2.1]; ext ⟨x, y⟩
    simp only [mem_translateHeap, Finset.mem_singleton, Prod.mk.injEq]; omega
  rcases dropOnTop_cone_spec Q.1.2.1 ((isStrictHeap_translateHeap_iff 1 P'.1).mpr P'.2.1)
    hRmin hpos hgap with ⟨hS, hcard, _, hmin, h1h, hcol1, hQ_eq, hR_eq⟩
  exact ⟨hQ_le0, hS, hmin.trans Q.1.2.2.1,
    by rw [hcard, Q.1.2.2.2, card_translateHeap, P'.2.2.2]; have := k.2; omega, h1h,
    fun y hy ↦ (hcol1 y hy).elim
      (fun hyQ ↦ by have := hQ_le0 1 (mem_heapCols.mpr ⟨y, hyQ⟩); omega)
      id, hQ_eq, by rw [hR_eq, translateHeap_translateHeap]; simp⟩

private noncomputable def strictPyramidDecompToFun (m : ℕ) (P : StrictPyramid (m + 2)) :
    StrictHalfPyramid (m + 2) ⊕
      Σ k : Fin (m + 1), StrictHalfPyramid (k.1 + 1) × StrictPyramid (m - k.1 + 1) :=
  if hrw : rightWidth P.1 = 0 then
    Sum.inl ⟨P, isHalfPyramid_iff_rightWidth_eq_zero.mpr ⟨P.isPyramid, hrw⟩⟩
  else
    have hne := (oneCol_nonempty_iff_rightWidth_pos P).mpr (Nat.pos_of_ne_zero hrw)
    let y₁ := (oneCol P.1).min' hne
    have h1y₁ : (1, y₁) ∈ P.1 := mem_oneCol.mp (Finset.min'_mem _ hne)
    let U := upperCone P.1 {(1, y₁)}; let Q_set := P.1 \ U
    let P'_set := translateHeap (-1) (reDrop U)
    have hsp := upperCone_singleton_spec P.2.1 h1y₁ (oneCol_pos P h1y₁)
    have hQ_min : minimalDimers Q_set = {(0, 0)} := hsp.2.1.trans P.2.2.1
    have hQ_HP : IsHalfPyramid Q_set := by
      have hQpyr := isPyramid_iff.mpr ⟨hsp.1.isDimerHeap, by rw [hQ_min, Finset.card_singleton]⟩
      have hcols := hQpyr.heapCols_eq_Icc hQ_min; rw [zero_sub, zero_add] at hcols
      exact isHalfPyramid_iff_rightWidth_eq_zero.mpr ⟨hQpyr, by
        by_contra hpos
        have h1 : (1 : ℤ) ∈ heapCols Q_set := by
          rw [hcols, Finset.mem_Icc]; have := Int.natCast_nonneg (leftWidth Q_set)
          exact ⟨by omega, Int.ofNat_le.mpr (Nat.pos_of_ne_zero hpos)⟩
        obtain ⟨y', hy'⟩ := mem_heapCols.mp h1
        have := Finset.min'_le _ y' (mem_oneCol.mpr (Finset.mem_sdiff.mp hy').1)
        have := hsp.2.2.2.1 y' hy'; omega⟩
    have hQ_pos : 1 ≤ Q_set.card := Finset.card_pos.mpr ⟨(0, 0), mem_origin_of_min hQ_min⟩
    have hP'_pos : 1 ≤ P'_set.card := by
      rw [card_translateHeap, hsp.2.2.2.2.2.2.1]
      exact Finset.card_pos.mpr
        ⟨(1, y₁), mem_upperCone.mpr ⟨h1y₁, .base h1y₁ (Finset.mem_singleton_self _)⟩⟩
    have hcard_sum : Q_set.card + P'_set.card = m + 2 :=
      by rw [card_translateHeap]; exact hsp.2.2.2.2.2.2.2.1.trans P.2.2.2
    let k : Fin (m + 1) := ⟨Q_set.card - 1, by omega⟩
    have hP'_min : minimalDimers P'_set = {(0, 0)} := by
      rw [minimalDimers_translateHeap, hsp.2.2.2.2.2.1]; ext ⟨x, y⟩
      simp only [mem_translateHeap, Finset.mem_singleton, Prod.mk.injEq]; omega
    Sum.inr ⟨k, ⟨⟨Q_set, hsp.1, hQ_min, by dsimp [k]; omega⟩, hQ_HP⟩,
      ⟨P'_set, (isStrictHeap_translateHeap_iff (-1) _).mpr hsp.2.2.2.2.1, hP'_min,
        by dsimp [k]; omega⟩⟩

private noncomputable def strictPyramidDecompEquiv (m : ℕ) :
    StrictPyramid (m + 2) ≃
      StrictHalfPyramid (m + 2) ⊕
        Σ k : Fin (m + 1), StrictHalfPyramid (k.1 + 1) × StrictPyramid (m - k.1 + 1) where
  toFun := strictPyramidDecompToFun m
  invFun
    | Sum.inl Q => Q.1
    | Sum.inr ⟨k, Q, P'⟩ =>
      let g := pyramidGlue_spec k Q P'
      ⟨dropOnTop Q.1.1 (heapSortedCols (translateHeap 1 P'.1)), g.2.1, g.2.2.1, g.2.2.2.1⟩
  left_inv P := by
    dsimp only [strictPyramidDecompToFun]; split_ifs with hrw
    · rfl
    · apply Subtype.ext; dsimp only
      have hne := (oneCol_nonempty_iff_rightWidth_pos P).mpr (Nat.pos_of_ne_zero hrw)
      have h1y₁ : (1, (oneCol P.1).min' hne) ∈ P.1 := mem_oneCol.mp (Finset.min'_mem _ hne)
      rw [translateHeap_translateHeap, show (-1 : ℤ) + 1 = 0 by omega, translateHeap_zero]
      exact (upperCone_singleton_spec P.2.1 h1y₁ (oneCol_pos P h1y₁)).2.2.2.2.2.2.2.2.2.2
  right_inv x := by
    rcases x with Q | ⟨k, Q, P'⟩
    · dsimp only
      rw [strictPyramidDecompToFun, dite_eq_left (isHalfPyramid_iff_rightWidth_eq_zero.mp Q.2).2]
    · dsimp only
      rcases pyramidGlue_spec k Q P' with ⟨_, hS, hmin, hcard, h1h, hcol1, hQ_eq, hP'_eq⟩
      let P : StrictPyramid (m + 2) :=
        ⟨dropOnTop Q.1.1 (heapSortedCols (translateHeap 1 P'.1)), hS, hmin, hcard⟩
      change strictPyramidDecompToFun m P = Sum.inr ⟨k, Q, P'⟩
      have hrw_pos : 0 < rightWidth P.1 :=
        (oneCol_nonempty_iff_rightWidth_pos P).mp ⟨_, mem_oneCol.mpr h1h⟩
      rw [strictPyramidDecompToFun, dite_eq_right (Nat.ne_of_gt hrw_pos)]
      have hne := (oneCol_nonempty_iff_rightWidth_pos P).mpr hrw_pos
      have hmin_eq : (oneCol P.1).min' hne = dropHeight Q.1.1 1 := le_antisymm
        (Finset.min'_le _ _ (mem_oneCol.mpr h1h))
        (Finset.le_min' _ _ _ fun y hy ↦ hcol1 y (mem_oneCol.mp hy))
      have hQ_eq' : P.1 \ upperCone P.1 {(1, (oneCol P.1).min' hne)} = Q.1.1 := hmin_eq ▸ hQ_eq
      have hP'_eq' : translateHeap (-1) (reDrop (upperCone P.1 {(1, (oneCol P.1).min' hne)})) =
          P'.1 := hmin_eq ▸ hP'_eq
      have hk_eq : (⟨(P.1 \ upperCone P.1 {(1, (oneCol P.1).min' hne)}).card - 1,
          by rw [hQ_eq', Q.1.2.2.2]; exact k.2⟩ : Fin (m + 1)) = k :=
        Fin.ext (by dsimp only; rw [hQ_eq', Q.1.2.2.2]; simp)
      exact congrArg Sum.inr (sigma_pyramid_eq hk_eq hQ_eq' hP'_eq')

private theorem strictPyramidDecompEquiv_symm_inr {m : ℕ} (k : Fin (m + 1))
    (Q : StrictHalfPyramid (k.1 + 1)) (P' : StrictPyramid (m - k.1 + 1)) :
    ((strictPyramidDecompEquiv m).symm (Sum.inr ⟨k, Q, P'⟩)).1 =
      dropOnTop Q.1.1 (heapSortedCols (translateHeap 1 P'.1)) := rfl

private theorem rightWidth_eq_zero_of_card_one (P : StrictPyramid 1) : rightWidth P.1 = 0 := by
  simp [rightWidth_def, heapCols_def, minimalCols_def, eq_singleton_zero P.2.2.1 P.2.2.2.le]

/-- Recursive bijection (`lemma:pyramids`) between `StrictPyramid (n + 1)` and Motzkin excursions
of length `n` whose catastrophes occur only at height `0`. -/
noncomputable def strictPyramidEquivHorizCatExcursion (n : ℕ) :
    StrictPyramid (n + 1) ≃ { w : MotzkinCatExcursion n // w.HasOnlyHorizCat } :=
  match n with
  | 0 =>
    { toFun := fun P ↦ excursionToHorizCatExcursion 0
        (strictHalfPyramidEquivMotzkinExcursion 0
          ⟨P, isHalfPyramid_iff_rightWidth_eq_zero.mpr
            ⟨P.isPyramid, rightWidth_eq_zero_of_card_one P⟩⟩)
      invFun := fun _ ↦ singletonStrictPyramid
      left_inv := fun P ↦ Subtype.ext <| by
        rw [singletonStrictPyramid_val]
        exact (eq_singleton_zero P.2.2.1 P.2.2.2.le).symm
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (CatMeander.step_injective (funext fun i ↦ i.elim0)) }
  | m + 1 =>
    (strictPyramidDecompEquiv m).trans <|
      (Equiv.sumCongr (strictHalfPyramidEquivMotzkinExcursion (m + 1))
        (Equiv.sigmaCongrRight fun k : Fin (m + 1) ↦
          Equiv.prodCongr (strictHalfPyramidEquivMotzkinExcursion k.1)
            (strictPyramidEquivHorizCatExcursion (m - k.1)))).trans
      (horizCatExcursionDecompEquiv m).symm
termination_by n
decreasing_by omega

/-- When `P` is a strict half-pyramid, `strictPyramidEquivHorizCatExcursion` restricts to
`strictHalfPyramidEquivMotzkinExcursion`. -/
theorem strictPyramidEquivHorizCatExcursion_of_isHalfPyramid (n : ℕ) (P : StrictPyramid (n + 1))
    (hHP : IsHalfPyramid P.1) :
    (strictPyramidEquivHorizCatExcursion n P).1 =
      (excursionToHorizCatExcursion n (strictHalfPyramidEquivMotzkinExcursion n ⟨P, hHP⟩)).1 := by
  cases n with
  | zero => rw [strictPyramidEquivHorizCatExcursion]; rfl
  | succ m =>
    have hrw : rightWidth P.1 = 0 := (isHalfPyramid_iff_rightWidth_eq_zero.mp hHP).2
    have hdec : strictPyramidDecompEquiv m P = Sum.inl ⟨P, hHP⟩ := by
      change strictPyramidDecompToFun m P = Sum.inl ⟨P, hHP⟩
      rw [strictPyramidDecompToFun, dite_eq_left hrw]
    rw [strictPyramidEquivHorizCatExcursion]
    simp only [Equiv.trans_apply, hdec, Equiv.sumCongr_apply, Sum.map_inl]; rfl

private theorem strictPyramidEquivHorizCatExcursion_succ_pos {m : ℕ} (P : StrictPyramid (m + 2))
    (hrw : 0 < rightWidth P.1) :
    ∃ (k : Fin (m + 1)) (Q : StrictHalfPyramid (k.1 + 1)) (P' : StrictPyramid (m - k.1 + 1)),
      heapCols P.1 = heapCols Q.1.1 ∪ heapCols (translateHeap 1 P'.1) ∧
      strictPyramidEquivHorizCatExcursion (m + 1) P =
        (horizCatExcursionDecompEquiv m).symm
          (Sum.inr ⟨k, strictHalfPyramidEquivMotzkinExcursion k.1 Q,
            strictPyramidEquivHorizCatExcursion (m - k.1) P'⟩) := by
  have hsp : ∃ p, strictPyramidDecompEquiv m P = Sum.inr p := by
    change ∃ p, strictPyramidDecompToFun m P = Sum.inr p
    rw [strictPyramidDecompToFun, dite_eq_right (Nat.ne_of_gt hrw)]; exact ⟨_, rfl⟩
  obtain ⟨⟨k, Q, P'⟩, hdec⟩ := hsp
  have hP_eq := Equiv.symm_apply_apply (strictPyramidDecompEquiv m) P; rw [hdec] at hP_eq
  have hRS : IsStrictHeap (translateHeap 1 P'.1) :=
    (isStrictHeap_translateHeap_iff 1 P'.1).mpr P'.2.1
  refine ⟨k, Q, P', ?_, by rw [strictPyramidEquivHorizCatExcursion]; simp [hdec]⟩
  rw [congrArg Subtype.val hP_eq.symm, strictPyramidDecompEquiv_symm_inr, heapCols_dropOnTop,
    toFinset_heapSortedCols_of_isDimerHeap hRS.isDimerHeap]

/-- The number of horizontal catastrophes `.cat 0` under `strictPyramidEquivHorizCatExcursion`
equals the `rightWidth` of the strict pyramid (`lemma:pyramids`). -/
theorem horizCatCount_strictPyramidEquivHorizCatExcursion :
    ∀ (n : ℕ) (P : StrictPyramid (n + 1)),
      horizCatCount (strictPyramidEquivHorizCatExcursion n P).1 = rightWidth P.1 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P; by_cases hrw : rightWidth P.1 = 0
    · have hHP := isHalfPyramid_iff_rightWidth_eq_zero.mpr ⟨P.isPyramid, hrw⟩
      rw [strictPyramidEquivHorizCatExcursion_of_isHalfPyramid n P hHP, hrw]
      exact horizCatCount_eq_zero_of_hasNoCat
        ((hasNoCatEquivMeanderAt motzkinStepSet n 0).symm _).2
    · cases n with
      | zero => exact absurd (rightWidth_eq_zero_of_card_one P) hrw
      | succ m =>
        obtain ⟨k, Q, P', hcols_P, heq⟩ :=
          strictPyramidEquivHorizCatExcursion_succ_pos P (Nat.pos_of_ne_zero hrw)
        have hcat_inr : horizCatCount (strictPyramidEquivHorizCatExcursion (m + 1) P).1 =
            horizCatCount (strictPyramidEquivHorizCatExcursion (m - k.1) P').1 + 1 := by
          rw [heq, horizCatExcursionDecompEquiv_symm_inr, horizCatCount_appendCast,
            horizCatCount_snoc, horizCatCount_eq_zero_of_hasNoCat
              ((hasNoCatEquivMeanderAt motzkinStepSet k.1 0).symm _).2]
          simp; omega
        rw [hcat_inr, ih (m - k.1) (by omega) P']
        have hcols_P' := P'.isPyramid.heapCols_eq_Icc P'.2.2.1
        rw [zero_sub, zero_add] at hcols_P'
        have hcols_R : heapCols (translateHeap 1 P'.1) =
            Finset.Icc (1 - (leftWidth P'.1 : ℤ)) (1 + (rightWidth P'.1 : ℤ)) := by
          rw [heapCols_translateHeap, hcols_P']
          ext x; simp only [Finset.mem_image, Finset.mem_Icc]
          exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩,
            fun _ ↦ ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩⟩
        have hminC : minimalCols P.1 = {0} := by simp [minimalCols_def, P.2.2.1]
        have hne : (minimalCols P.1).Nonempty := hminC ▸ Finset.singleton_nonempty 0
        have hmax : (minimalCols P.1).max' hne = 0 := (Finset.max'_eq_iff _ hne _).mpr
          ⟨hminC ▸ Finset.mem_singleton_self 0,
            fun x hx ↦ by rw [hminC, Finset.mem_singleton] at hx; exact hx.le⟩
        have hfilt : (heapCols P.1).filter (fun x ↦ 0 < x) =
            Finset.Icc 1 (1 + (rightWidth P'.1 : ℤ)) := by
          ext x; simp only [Finset.mem_filter, hcols_P, Finset.mem_union, hcols_R, Finset.mem_Icc]
          exact ⟨fun ⟨hx, hx0⟩ ↦ hx.elim
              (fun h ↦ absurd (halfPyramid_le_zero Q.2 Q.1.2.2.1 h) (not_le.mpr hx0))
              (fun h ↦ ⟨by omega, h.2⟩), fun ⟨_, h2⟩ ↦ ⟨Or.inr ⟨by omega, h2⟩, by omega⟩⟩
        conv_rhs => rw [rightWidth_def, dite_eq_left hne, hmax]
        rw [hfilt, Int.card_Icc]; omega

/-- Every excursion produced by `strictPyramidEquivHorizCatExcursion` has `cumCatSize = 0`
(`lemma:pyramids`). -/
theorem cumCatSize_strictPyramidEquivHorizCatExcursion (n : ℕ) (P : StrictPyramid (n + 1)) :
    (strictPyramidEquivHorizCatExcursion n P).1.cumCatSize = 0 :=
  cumCatSize_eq_zero_of_hasOnlyHorizCat (strictPyramidEquivHorizCatExcursion n P).2

/-- Width plus `SE`-step bound for strict pyramids (`lemma:pyramids`):
`heapWidth P.1 + (strictPyramidEquivHorizCatExcursion n P).1.seStepCount ≤ n + 1`. -/
theorem heapWidth_add_seStepCount_strictPyramid_le :
    ∀ (n : ℕ) (P : StrictPyramid (n + 1)),
      heapWidth P.1 + (strictPyramidEquivHorizCatExcursion n P).1.seStepCount ≤ n + 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P; by_cases hrw : rightWidth P.1 = 0
    · have hHP := isHalfPyramid_iff_rightWidth_eq_zero.mpr ⟨P.isPyramid, hrw⟩
      rw [strictPyramidEquivHorizCatExcursion_of_isHalfPyramid n P hHP]
      exact heapWidth_add_seStepCount_halfPyramid_le n ⟨P, hHP⟩
    · cases n with
      | zero => exact absurd (rightWidth_eq_zero_of_card_one P) hrw
      | succ m =>
        obtain ⟨k, Q, P', hcols_P, heq⟩ :=
          strictPyramidEquivHorizCatExcursion_succ_pos P (Nat.pos_of_ne_zero hrw)
        have hse : (strictPyramidEquivHorizCatExcursion (m + 1) P).1.seStepCount =
            ((hasNoCatEquivMeanderAt motzkinStepSet k.1 0).symm
              (excursionEquivMeanderAtZero motzkinStepSet k.1
                (strictHalfPyramidEquivMotzkinExcursion k.1 Q))).1.seStepCount +
              (strictPyramidEquivHorizCatExcursion (m - k.1) P').1.seStepCount := by
          rw [heq, horizCatExcursionDecompEquiv_symm_inr, seStepCount_appendCast,
            CatMeander.seStepCount_snoc, CatStep.seWeight_cat, add_zero]
        have hw : heapWidth P.1 ≤ heapWidth Q.1.1 + heapWidth P'.1 := by
          rw [heapWidth_def, hcols_P]
          exact (Finset.card_union_le _ _).trans
            (by rw [← heapWidth_def, ← heapWidth_def, heapWidth_translateHeap])
        have hQ := heapWidth_add_seStepCount_halfPyramid_le k.1 Q
        have ihP := ih (m - k.1) (by omega) P'; have hk := k.2; omega

end Papers.arxiv_2406_16417
