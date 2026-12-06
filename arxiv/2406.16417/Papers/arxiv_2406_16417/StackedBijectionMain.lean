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

public import Papers.arxiv_2406_16417.StackedBijection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# Main Bijection Between Stacked Directed Animals and Motzkin Paths with Catastrophes

Formalizes Theorem `thm:bijection` (`arXiv:2406.16417v2`, Section 3) and the pointwise parameter
transport bounds needed for width asymptotics, proved under standard Lean axioms:

- `stackedPyramidEquivMotzkinCatExcursion` and `motzkinCatExcursionEquivStackedPyramid`:
  recursive bijection between `StackedPyramid (n + 1)` and `MotzkinCatExcursion n`.
- `motzkinCatExcursionEquivStackedAnimal`: composition with Viennot's $\overline{V}$ bijection
  (`stackedDirectedAnimalEquivStackedPyramid`) yielding `MotzkinCatExcursion n ≃
  StackedDirectedAnimal (n + 1)` (`thm:bijection`).
- `preHorizCatCount_stackedPyramidEquivMotzkinCatExcursion`: transports `stackedRightWidth` to
  `preHorizCatCount`.
- `cumCatSize_add_card_minimalDimers_le_heapWidth` and `heapWidth_add_seStepCount_le`: pointwise
  lower and upper width bounds relating `heapWidth`, `cumCatSize`, `(minimalDimers _).card`, and
  `seStepCount`.
-/

public section

namespace Papers.arxiv_2406_16417

/-! ### 1. Cast, Step, and Cumulative Statistic Helpers -/

private def castStrictPyramid {a b : ℕ} (h : a = b) (P : StrictPyramid a) : StrictPyramid b :=
  ⟨P.1, P.2.1, P.2.2.1, P.2.2.2.trans h⟩

private def castStackedPyramid {a b : ℕ} (h : a = b) (H : StackedPyramid a) :
    StackedPyramid b :=
  ⟨⟨H.1.1, H.1.2.1, H.1.2.2.1, H.1.2.2.2.1, H.1.2.2.2.2.1, H.1.2.2.2.2.2.trans h⟩, H.2⟩

private def castMeander {S : Finset ℤ} {m n j l : ℕ} (h : m = n) (w : CatMeander S m j l) :
    CatMeander S n j l :=
  CatMeander.ofSteps (fun i ↦ w.step ⟨i.1, h ▸ i.2⟩)
    (fun t ↦ w.altitude ⟨t.1, by omega⟩)
    ((congrArg w.altitude (Fin.ext (by simp))).trans w.altitude_zero)
    (by rw [show (⟨(Fin.last n).1, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp [h]),
          w.altitude_last])
    fun i ↦ by
      rw [show (⟨i.succ.1, _⟩ : Fin (m + 1)) = (⟨i.1, h ▸ i.2⟩ : Fin m).succ from
        Fin.ext (by dsimp)]
      exact w.nextAlt?_altitude_castSucc ⟨i.1, h ▸ i.2⟩

@[simp] private theorem step_castMeander {S : Finset ℤ} {m n j l : ℕ} (h : m = n)
    (w : CatMeander S m j l) (i : Fin n) :
    (castMeander h w).step i = w.step ⟨i.1, h ▸ i.2⟩ := by
  rw [castMeander, CatMeander.step_ofSteps]

private theorem castMeander_rfl {S : Finset ℤ} {m j l : ℕ} (w : CatMeander S m j l) :
    castMeander rfl w = w :=
  CatMeander.step_injective (funext fun i ↦ by simp)

private theorem hasNoCat_castMeander {S : Finset ℤ} {m n j l : ℕ} (h : m = n)
    (w : CatMeander S m j l) : (castMeander h w).HasNoCat ↔ w.HasNoCat := by
  subst h; rw [castMeander_rfl]

private theorem seStepCount_castMeander {S : Finset ℤ} {m n j l : ℕ} (h : m = n)
    (w : CatMeander S m j l) : (castMeander h w).seStepCount = w.seStepCount := by
  subst h; rw [castMeander_rfl]

private theorem cumCatSize_appendCast {S : Finset ℤ} {m n r j k l : ℕ} (hr : m + n = r)
    (w₁ : CatMeander S m j k) (w₂ : CatMeander S n k l) :
    (CatMeander.appendCast hr w₁ w₂).cumCatSize = w₁.cumCatSize + w₂.cumCatSize := by
  subst hr; simp only [CatMeander.cumCatSize_def, Fin.sum_univ_add]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ by simp [CatMeander.step_appendCast, i.2])
    (Finset.sum_congr rfl fun i _ ↦ by
      simp [CatMeander.step_appendCast, show ¬ m + i.1 < m by omega, Fin.eta])

private theorem appendCast_takeAt_dropAtCast {S : Finset ℤ} {n r j k l : ℕ}
    (w : CatMeander S n j l) (m : Fin (n + 1)) (hlen : n - m.1 = r) (hk : w.altitude m = k)
    (hr : m.1 + r = n) :
    CatMeander.appendCast hr (w.takeAt m hk) (w.dropAtCast m hlen hk) = w := by
  apply CatMeander.step_injective; ext i; rw [CatMeander.step_appendCast]
  split_ifs with hi
  · simp
  · rw [CatMeander.step_dropAtCast]; congr 1; exact Fin.ext (by simp; omega)

private theorem firstNonHorizCatOpt_eq_some_of_lt {n j l : ℕ} {w : MotzkinCatMeander n j l}
    {p : Fin n} (hpre : ∀ i : Fin n, i < p → (w.step i).IsRegOrHorizCat)
    (hp : ¬ (w.step p).IsRegOrHorizCat) : firstNonHorizCatOpt w = some p := by
  cases hfc : firstNonHorizCatOpt w with
  | none =>
    exact False.elim (hp ((CatMeander.hasOnlyHorizCat_iff w).mp
      ((firstNonHorizCatOpt_spec w).1.mp hfc) p))
  | some q =>
    obtain ⟨hqpre, ℓ, hpos, hqstep, _, _⟩ := (firstNonHorizCatOpt_spec w).2 q hfc
    have hqnot : ¬ (w.step q).IsRegOrHorizCat := by rw [hqstep, CatStep.isRegOrHorizCat_cat]; omega
    congr 1; refine Fin.ext (le_antisymm ?_ ?_)
    · by_contra hgt; exact hp (hqpre p (Fin.lt_def.mpr (not_le.mp hgt)))
    · by_contra hlt; exact hqnot (hpre q (Fin.lt_def.mpr (not_le.mp hlt)))

private theorem step_lastZeroMeanderEquiv_symm_apply {m l : ℕ} (r₀ : Fin m)
    (ek : { ek : MotzkinCatExcursion r₀.1 // ek.HasOnlyHorizCat })
    (v : { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat }) (i : Fin m) :
    ((lastZeroMeanderEquiv m l).symm ⟨r₀, ek, v⟩).1.step i =
      if h1 : i.1 < r₀.1 then ek.1.step ⟨i.1, h1⟩
      else if _ : i.1 = r₀.1 then .reg 1 (by simp)
      else v.1.step ⟨i.1 - (r₀.1 + 1), by have := i.2; have := r₀.2; omega⟩ := by
  rw [step_lastZeroMeanderEquiv_symm, CatMeander.step_appendCast]
  by_cases hi : i.1 < r₀.1 + 1
  · rw [dite_eq_left hi]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · rw [dite_eq_left hlt,
        show (⟨i.1, hi⟩ : Fin (r₀.1 + 1)) = (⟨i.1, hlt⟩ : Fin r₀.1).castSucc from rfl,
        CatMeander.step_snoc_castSucc]
    · rw [dite_eq_right (by omega), dite_eq_left heq,
        show (⟨i.1, hi⟩ : Fin (r₀.1 + 1)) = Fin.last r₀.1 from Fin.ext heq,
        CatMeander.step_snoc_last]
  · rw [dite_eq_right hi, dite_eq_right (by omega), dite_eq_right (by omega),
      step_shiftUpMeanderEquiv]

/-! ### 2. Index Shift for Multi-Pyramid Decomposition -/

private abbrev StackedPyramidInr (n : ℕ) : Type :=
  Σ m : Fin (n + 1), Σ (_Pk : StrictPyramid m.1) (H' : StackedPyramid (n + 1 - m.1)),
    Fin (stackedRightWidth H'.1.1)

private abbrev StackedPyramidShiftedInr (n : ℕ) : Type :=
  Σ r : Fin n, StrictPyramid (r.1 + 1) ×
    Σ H' : StackedPyramid ((n - 1 - r.1) + 1), Fin (stackedRightWidth H'.1.1)

private theorem sigma_stackedPyramidInr_eq {n : ℕ} {m₁ m₂ : Fin (n + 1)}
    {P₁ : StrictPyramid m₁.1} {P₂ : StrictPyramid m₂.1}
    {H₁ : StackedPyramid (n + 1 - m₁.1)} {H₂ : StackedPyramid (n + 1 - m₂.1)}
    {j₁ : Fin (stackedRightWidth H₁.1.1)} {j₂ : Fin (stackedRightWidth H₂.1.1)}
    (hm : m₁ = m₂) (hP : P₁.1 = P₂.1) (hH : H₁.1.1 = H₂.1.1) (hj : j₁.1 = j₂.1) :
    (⟨m₁, P₁, H₁, j₁⟩ : StackedPyramidInr n) = ⟨m₂, P₂, H₂, j₂⟩ := by
  subst hm
  have hPe : P₁ = P₂ := Subtype.ext hP
  have hHe : H₁ = H₂ := Subtype.ext (Subtype.ext hH)
  subst hPe; subst hHe
  rw [Fin.ext hj]

private theorem sigma_stackedPyramidShiftedInr_eq {n : ℕ} {r₁ r₂ : Fin n}
    {P₁ : StrictPyramid (r₁.1 + 1)} {P₂ : StrictPyramid (r₂.1 + 1)}
    {H₁ : StackedPyramid ((n - 1 - r₁.1) + 1)} {H₂ : StackedPyramid ((n - 1 - r₂.1) + 1)}
    {j₁ : Fin (stackedRightWidth H₁.1.1)} {j₂ : Fin (stackedRightWidth H₂.1.1)}
    (hr : r₁ = r₂) (hP : P₁.1 = P₂.1) (hH : H₁.1.1 = H₂.1.1) (hj : j₁.1 = j₂.1) :
    (⟨r₁, P₁, H₁, j₁⟩ : StackedPyramidShiftedInr n) = ⟨r₂, P₂, H₂, j₂⟩ := by
  subst hr
  have hPe : P₁ = P₂ := Subtype.ext hP
  have hHe : H₁ = H₂ := Subtype.ext (Subtype.ext hH)
  subst hPe; subst hHe
  rw [Fin.ext hj]

private def stackedPyramidInrShiftEquiv (n : ℕ) :
    StackedPyramidInr n ≃ StackedPyramidShiftedInr n where
  toFun := fun ⟨m, Pk, H', j⟩ ↦
    have hm : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ IsEmpty.false (castStrictPyramid h0 Pk)
    let r : Fin n := ⟨m.1 - 1, by have := m.2; omega⟩
    ⟨r, castStrictPyramid (by dsimp [r]; omega) Pk,
      castStackedPyramid (by have := m.2; dsimp [r]; omega) H', j⟩
  invFun := fun ⟨r, Pk, H', j⟩ ↦
    let m : Fin (n + 1) := ⟨r.1 + 1, by have := r.2; omega⟩
    ⟨m, Pk, castStackedPyramid (by have := r.2; dsimp [m]; omega) H', j⟩
  left_inv := fun ⟨m, Pk, H', j⟩ ↦ by
    have hm : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ IsEmpty.false (castStrictPyramid h0 Pk)
    exact sigma_stackedPyramidInr_eq (Fin.ext (by dsimp; omega)) rfl rfl rfl
  right_inv := fun ⟨r, Pk, H', j⟩ ↦
    sigma_stackedPyramidShiftedInr_eq (Fin.ext (by dsimp)) rfl rfl rfl

/-! ### 3. Non-Horizontal-Catastrophe Excursion Decomposition -/

private noncomputable def stackedJoinFromSplit (n : ℕ) (r : Fin n) (Pk : StrictPyramid (r.1 + 1))
    (j : ℕ) (s : Fin (n - 1 - r.1))
    (d : { d₀ : MotzkinCatExcursion (s.1 + 1) //
      d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = j + 1 ∧ d₀.EndsWithCatOrNil })
    (w_after : MotzkinCatExcursion ((n - 1 - r.1) - 1 - s.1)) : MotzkinCatExcursion n :=
  let v := (catAtEndShiftEquiv s.1 j).symm d
  let w_Pk := strictPyramidEquivHorizCatExcursion r.1 Pk
  let p₁ := r.1 + 1 + s.1
  have hs_eq : s.1 = p₁ - 1 - r.1 := by dsimp [p₁]; omega
  let v' : { v₀ : MotzkinCatMeander (p₁ - 1 - r.1) 0 j // v₀.HasNoCat } :=
    ⟨castMeander hs_eq v.1, (hasNoCat_castMeander hs_eq v.1).mpr v.2⟩
  let u := (lastZeroMeanderEquiv p₁ j).symm ⟨⟨r.1, by dsimp [p₁]; omega⟩, w_Pk, v'⟩
  CatMeander.appendCast (by have := r.2; have := s.2; dsimp [p₁] at *; omega)
    (u.1.snoc (.cat (j + 1)) (by simp)) w_after

private noncomputable def stackedForwardInr (n : ℕ) (r : Fin n) (Pk : StrictPyramid (r.1 + 1))
    (e' : MotzkinCatExcursion (n - 1 - r.1)) (j : Fin (preHorizCatCount e')) :
    MotzkinCatExcursion n :=
  let y := splitAfterNthHorizCatEquiv (n - 1 - r.1) ⟨e', j⟩
  stackedJoinFromSplit n r Pk y.1 y.2.1 y.2.2.1 y.2.2.2

private theorem firstNonHorizCatOpt_stackedJoinFromSplit (n : ℕ) (r : Fin n)
    (Pk : StrictPyramid (r.1 + 1)) (j : ℕ) (s : Fin (n - 1 - r.1))
    (d : { d₀ : MotzkinCatExcursion (s.1 + 1) //
      d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = j + 1 ∧ d₀.EndsWithCatOrNil })
    (w_after : MotzkinCatExcursion ((n - 1 - r.1) - 1 - s.1)) :
    let p : Fin n := ⟨r.1 + 1 + s.1, by have := r.2; have := s.2; omega⟩
    let w := stackedJoinFromSplit n r Pk j s d w_after
    firstNonHorizCatOpt w = some p ∧ w.step p = .cat (j + 1) ∧
      w.altitude p.castSucc = j + 1 ∧ w.altitude p.succ = 0 := by
  intro p w
  set v := (catAtEndShiftEquiv s.1 j).symm d
  set w_Pk := strictPyramidEquivHorizCatExcursion r.1 Pk
  set p₁ := r.1 + 1 + s.1
  have hs_eq : s.1 = p₁ - 1 - r.1 := by dsimp [p₁]; omega
  set v' : { v₀ : MotzkinCatMeander (p₁ - 1 - r.1) 0 j // v₀.HasNoCat } :=
    ⟨castMeander hs_eq v.1, (hasNoCat_castMeander hs_eq v.1).mpr v.2⟩
  set u := (lastZeroMeanderEquiv p₁ j).symm ⟨⟨r.1, by dsimp [p₁]; omega⟩, w_Pk, v'⟩
  have hpre : ∀ i : Fin n, i < p → (w.step i).IsRegOrHorizCat := by
    intro i hi
    have hi_lt : i.1 < p₁ + 1 := Nat.lt_trans (Fin.lt_def.mp hi) (Nat.lt_succ_self p₁)
    dsimp only [w, stackedJoinFromSplit]
    rw [CatMeander.step_appendCast, dite_eq_left hi_lt]
    have hi_u : i.1 < p₁ := Fin.lt_def.mp hi
    rw [show (⟨i.1, hi_lt⟩ : Fin (p₁ + 1)) = (⟨i.1, hi_u⟩ : Fin p₁).castSucc from rfl,
      CatMeander.step_snoc_castSucc]
    exact (CatMeander.hasOnlyHorizCat_iff u.1).mp u.2 ⟨i.1, hi_u⟩
  have hstep : w.step p = .cat (j + 1) := by
    dsimp only [w, stackedJoinFromSplit]
    rw [CatMeander.step_appendCast, dite_eq_left (Nat.lt_succ_self p₁),
      show (⟨p.1, Nat.lt_succ_self p₁⟩ : Fin (p₁ + 1)) = Fin.last p₁ from rfl,
      CatMeander.step_snoc_last]
  have hpnot : ¬ (w.step p).IsRegOrHorizCat := by
    rw [hstep, CatStep.isRegOrHorizCat_cat]; omega
  have hfc := firstNonHorizCatOpt_eq_some_of_lt hpre hpnot
  have hna := w.nextAlt?_altitude_castSucc p
  rw [hstep, CatStep.nextAlt?_cat_eq_some_iff] at hna
  exact ⟨hfc, hstep, hna.1.symm, hna.2⟩

private theorem not_hasOnlyHorizCat_stackedForwardInr (n : ℕ) (r : Fin n)
    (Pk : StrictPyramid (r.1 + 1)) (e' : MotzkinCatExcursion (n - 1 - r.1))
    (j : Fin (preHorizCatCount e')) :
    ¬ (stackedForwardInr n r Pk e' j).HasOnlyHorizCat := by
  let y := splitAfterNthHorizCatEquiv (n - 1 - r.1) ⟨e', j⟩
  have hsp := firstNonHorizCatOpt_stackedJoinFromSplit n r Pk y.1 y.2.1 y.2.2.1 y.2.2.2
  intro hhor
  have hnone := (firstNonHorizCatOpt_spec (stackedForwardInr n r Pk e' j)).1.mpr hhor
  rw [stackedForwardInr] at hnone
  rw [hsp.1] at hnone; simp at hnone

private theorem preHorizCatCount_stackedJoinFromSplit (n : ℕ) (r : Fin n)
    (Pk : StrictPyramid (r.1 + 1)) (j : ℕ) (s : Fin (n - 1 - r.1))
    (d : { d₀ : MotzkinCatExcursion (s.1 + 1) //
      d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = j + 1 ∧ d₀.EndsWithCatOrNil })
    (w_after : MotzkinCatExcursion ((n - 1 - r.1) - 1 - s.1)) :
    preHorizCatCount (stackedJoinFromSplit n r Pk j s d w_after) = rightWidth Pk.1 := by
  have hsp := firstNonHorizCatOpt_stackedJoinFromSplit n r Pk j s d w_after
  set p : Fin n := ⟨r.1 + 1 + s.1, by have := r.2; have := s.2; omega⟩
  set w := stackedJoinFromSplit n r Pk j s d w_after
  rw [preHorizCatCount_of_firstNonHorizCatOpt_eq_some hsp.1,
    ← horizCatCount_strictPyramidEquivHorizCatExcursion r.1 Pk, horizCatCount_def,
    Finset.card_filter, Finset.card_filter]
  set v := (catAtEndShiftEquiv s.1 j).symm d
  set w_Pk := strictPyramidEquivHorizCatExcursion r.1 Pk
  set p₁ := r.1 + 1 + s.1
  have hs_eq : s.1 = p₁ - 1 - r.1 := by dsimp [p₁]; omega
  set v' : { v₀ : MotzkinCatMeander (p₁ - 1 - r.1) 0 j // v₀.HasNoCat } :=
    ⟨castMeander hs_eq v.1, (hasNoCat_castMeander hs_eq v.1).mpr v.2⟩
  set r₀ : Fin p₁ := ⟨r.1, by dsimp [p₁]; omega⟩
  have hsplit : ∑ i : Fin n, (if i < p ∧ w.step i = .cat 0 then 1 else 0) =
      (∑ i : Fin r.1, if (⟨i.1, by have := i.2; have := r.2; omega⟩ : Fin n) < p ∧
        w.step ⟨i.1, by have := i.2; have := r.2; omega⟩ = .cat 0 then 1 else 0) +
      ∑ i : Fin (n - r.1), if (⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ : Fin n) < p ∧
        w.step ⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ = .cat 0 then 1 else 0 := by
    have hcast : r.1 + (n - r.1) = n := Nat.add_sub_of_le r.2.le
    rw [← Equiv.sum_comp (finCongr hcast) (fun i ↦ if i < p ∧ w.step i = .cat 0 then 1 else 0),
      Fin.sum_univ_add]
    rfl
  have hzero : ∑ i : Fin (n - r.1),
      (if (⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ : Fin n) < p ∧
        w.step ⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ = .cat 0 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right_iff]; rintro ⟨hlt, hcat⟩
    have hi_lt : r.1 + i.1 < p₁ := Fin.lt_def.mp hlt
    have hi_lt' : r.1 + i.1 < p₁ + 1 := Nat.lt_trans hi_lt (Nat.lt_succ_self _)
    have hstep_w : w.step ⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ =
        ((lastZeroMeanderEquiv p₁ j).symm ⟨r₀, w_Pk, v'⟩).1.step ⟨r.1 + i.1, hi_lt⟩ := by
      dsimp only [w, stackedJoinFromSplit]
      rw [CatMeander.step_appendCast, dite_eq_left hi_lt',
        show (⟨r.1 + i.1, hi_lt'⟩ : Fin (p₁ + 1)) = (⟨r.1 + i.1, hi_lt⟩ : Fin p₁).castSucc from rfl,
        CatMeander.step_snoc_castSucc]
    rw [hstep_w, step_lastZeroMeanderEquiv_symm_apply] at hcat
    rw [dite_eq_right (show ¬ r.1 + i.1 < r₀.1 by dsimp [r₀]; omega)] at hcat
    by_cases heq : r.1 + i.1 = r₀.1
    · rw [dite_eq_left heq] at hcat; simp at hcat
    · rw [dite_eq_right heq] at hcat
      exact False.elim (CatStep.isReg_cat 0 (hcat ▸ (CatMeander.hasNoCat_iff v'.1).mp v'.2 _))
  rw [hsplit, hzero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt : (⟨i.1, by have := i.2; have := r.2; omega⟩ : Fin n) < p :=
    Fin.lt_def.mpr (by dsimp [p]; omega)
  have hi_lt : i.1 < p₁ := by dsimp [p₁]; omega
  have hi_lt' : i.1 < p₁ + 1 := Nat.lt_trans hi_lt (Nat.lt_succ_self _)
  have hstep_w : w.step ⟨i.1, by have := i.2; have := r.2; omega⟩ = w_Pk.1.step i := by
    dsimp only [w, stackedJoinFromSplit]
    rw [CatMeander.step_appendCast, dite_eq_left hi_lt',
      show (⟨i.1, hi_lt'⟩ : Fin (p₁ + 1)) = (⟨i.1, hi_lt⟩ : Fin p₁).castSucc from rfl,
      CatMeander.step_snoc_castSucc, step_lastZeroMeanderEquiv_symm_apply,
      dite_eq_left i.2]
  simp [hlt, hstep_w]

private theorem cumCatSize_stackedJoinFromSplit (n : ℕ) (r : Fin n)
    (Pk : StrictPyramid (r.1 + 1)) (j : ℕ) (s : Fin (n - 1 - r.1))
    (d : { d₀ : MotzkinCatExcursion (s.1 + 1) //
      d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = j + 1 ∧ d₀.EndsWithCatOrNil })
    (w_after : MotzkinCatExcursion ((n - 1 - r.1) - 1 - s.1)) :
    (stackedJoinFromSplit n r Pk j s d w_after).cumCatSize = w_after.cumCatSize + j + 1 := by
  dsimp only [stackedJoinFromSplit]
  rw [cumCatSize_appendCast, CatMeander.cumCatSize_snoc,
    cumCatSize_eq_zero_of_hasOnlyHorizCat ((lastZeroMeanderEquiv _ j).symm _).2,
    zero_add, CatStep.catSize_cat]
  omega

private theorem seStepCount_stackedJoinFromSplit (n : ℕ) (r : Fin n)
    (Pk : StrictPyramid (r.1 + 1)) (j : ℕ) (s : Fin (n - 1 - r.1))
    (d : { d₀ : MotzkinCatExcursion (s.1 + 1) //
      d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = j + 1 ∧ d₀.EndsWithCatOrNil })
    (w_after : MotzkinCatExcursion ((n - 1 - r.1) - 1 - s.1)) :
    (stackedJoinFromSplit n r Pk j s d w_after).seStepCount =
      (strictPyramidEquivHorizCatExcursion r.1 Pk).1.seStepCount +
        d.1.seStepCount + w_after.seStepCount := by
  dsimp only [stackedJoinFromSplit]
  rw [seStepCount_appendCast, CatMeander.seStepCount_snoc, CatStep.seWeight_cat, add_zero,
    seStepCount_lastZeroMeanderEquiv_symm, seStepCount_castMeander,
    seStepCount_symm_catAtEndShiftEquiv]

private noncomputable def stackedSplitAtCat (n : ℕ) (w : MotzkinCatExcursion n) (p : Fin n)
    (j : ℕ) (hpre : ∀ i : Fin n, i < p → (w.step i).IsRegOrHorizCat)
    (halt_p : w.altitude p.castSucc = j + 1) (halt_s : w.altitude p.succ = 0) :
    Σ r : Fin n, StrictPyramid (r.1 + 1) ×
      Σ e' : MotzkinCatExcursion (n - 1 - r.1), Fin (preHorizCatCount e') :=
  let u₀ := w.takeAt p.castSucc halt_p
  have hu₀ : u₀.HasOnlyHorizCat := (CatMeander.hasOnlyHorizCat_iff u₀).mpr fun i ↦ by
    rw [CatMeander.step_takeAt]; exact hpre ⟨i.1, by have := i.2; have := p.2; omega⟩ i.2
  let x := lastZeroMeanderEquiv p.1 j ⟨u₀, hu₀⟩
  let r₀ := x.1
  let w_Pk := x.2.1
  let v := x.2.2
  let r : Fin n := ⟨r₀.1, by have := r₀.2; have := p.2; omega⟩
  let m' := n - 1 - r.1
  let s : Fin m' := ⟨p.1 - 1 - r₀.1, by have := r₀.2; have := p.2; dsimp [m', r]; omega⟩
  let d := catAtEndShiftEquiv s.1 j v
  let w_after₀ := w.dropAtCast p.succ rfl halt_s
  let w_after := castMeander (by have := r₀.2; have := p.2; simp [m', r, s]; omega :
    n - p.succ.1 = m' - 1 - s.1) w_after₀
  let y := (splitAfterNthHorizCatEquiv m').symm ⟨j, s, d, w_after⟩
  let Pk := (strictPyramidEquivHorizCatExcursion r.1).symm w_Pk
  ⟨r, Pk, y.1, y.2⟩

private theorem stackedSplitAtCat_congr {n : ℕ} {w : MotzkinCatExcursion n}
    {p₁ p₂ : Fin n} (hp : p₁ = p₂) {j₁ j₂ : ℕ} (hj : j₁ = j₂)
    {hpre₁ halt_p₁ halt_s₁ hpre₂ halt_p₂ halt_s₂} :
    stackedSplitAtCat n w p₁ j₁ hpre₁ halt_p₁ halt_s₁ =
      stackedSplitAtCat n w p₂ j₂ hpre₂ halt_p₂ halt_s₂ := by
  subst hp hj; rfl

private theorem sigma_stackedNonHorizTarget_eq {n : ℕ} {r₁ r₂ : Fin n}
    {P₁ : StrictPyramid (r₁.1 + 1)} {P₂ : StrictPyramid (r₂.1 + 1)}
    {e₁ : MotzkinCatExcursion (n - 1 - r₁.1)} {e₂ : MotzkinCatExcursion (n - 1 - r₂.1)}
    {j₁ : Fin (preHorizCatCount e₁)} {j₂ : Fin (preHorizCatCount e₂)}
    (hr : r₁ = r₂) (hP : P₁.1 = P₂.1) (he : e₁ = hr ▸ e₂) (hj : j₁.1 = j₂.1) :
    (⟨r₁, P₁, e₁, j₁⟩ : Σ r : Fin n, StrictPyramid (r.1 + 1) ×
      Σ e' : MotzkinCatExcursion (n - 1 - r.1), Fin (preHorizCatCount e')) =
      ⟨r₂, P₂, e₂, j₂⟩ := by
  subst hr; dsimp only at he; subst he
  obtain rfl : P₁ = P₂ := Subtype.ext hP
  rw [Fin.ext hj]

private theorem sigma_splitAfterNth_eq {m : ℕ} {j₁ j₂ : ℕ} {s₁ s₂ : Fin m}
    {d₁ : { d : MotzkinCatExcursion (s₁.1 + 1) //
      d.HasOnlyHorizCat ∧ horizCatCount d = j₁ + 1 ∧ d.EndsWithCatOrNil }}
    {d₂ : { d : MotzkinCatExcursion (s₂.1 + 1) //
      d.HasOnlyHorizCat ∧ horizCatCount d = j₂ + 1 ∧ d.EndsWithCatOrNil }}
    {w₁ : MotzkinCatExcursion (m - 1 - s₁.1)} {w₂ : MotzkinCatExcursion (m - 1 - s₂.1)}
    (hj : j₁ = j₂) (hs : s₁ = s₂)
    (hd : ∀ i : Fin (s₁.1 + 1),
      d₁.1.step i = d₂.1.step (Fin.cast (congrArg (fun x : Fin m ↦ x.1 + 1) hs) i))
    (hw : ∀ i : Fin (m - 1 - s₁.1),
      w₁.step i = w₂.step (Fin.cast (congrArg (fun x : Fin m ↦ m - 1 - x.1) hs) i)) :
    (⟨j₁, s₁, d₁, w₁⟩ : Σ j : ℕ, Σ s : Fin m,
      { d : MotzkinCatExcursion (s.1 + 1) //
        d.HasOnlyHorizCat ∧ horizCatCount d = j + 1 ∧ d.EndsWithCatOrNil } ×
      MotzkinCatExcursion (m - 1 - s.1)) = ⟨j₂, s₂, d₂, w₂⟩ := by
  subst hj hs
  refine congrArg (Sigma.mk j₁) (congrArg (Sigma.mk s₁) (Prod.ext ?_ ?_))
  · exact Subtype.ext (CatMeander.step_injective (funext hd))
  · exact CatMeander.step_injective (funext hw)

private theorem stackedSplitAtCat_stackedForwardInr (n : ℕ) (r : Fin n)
    (Pk : StrictPyramid (r.1 + 1)) (e' : MotzkinCatExcursion (n - 1 - r.1))
    (j_fin : Fin (preHorizCatCount e')) :
    let m' := n - 1 - r.1
    let y := splitAfterNthHorizCatEquiv m' ⟨e', j_fin⟩
    let w := stackedForwardInr n r Pk e' j_fin
    let p : Fin n := ⟨r.1 + 1 + y.2.1.1, by have := r.2; have := y.2.1.2; dsimp [m'] at *; omega⟩
    ∀ (hpre : ∀ i : Fin n, i < p → (w.step i).IsRegOrHorizCat)
      (halt_p : w.altitude p.castSucc = j_fin.1 + 1) (halt_s : w.altitude p.succ = 0),
      stackedSplitAtCat n w p j_fin.1 hpre halt_p halt_s = ⟨r, Pk, e', j_fin⟩ := by
  intro m' y w p hpre halt_p halt_s
  have hj_eq : y.1 = j_fin.1 := by
    have hinv : (splitAfterNthHorizCatEquiv m').symm ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩ =
        ⟨e', j_fin⟩ := (splitAfterNthHorizCatEquiv m').left_inv ⟨e', j_fin⟩
    have hval := congrArg (fun x ↦ x.2.1) hinv
    rw [splitAfterNthHorizCatEquiv_symm_snd_val] at hval; exact hval
  let d' : { d₀ : MotzkinCatExcursion (y.2.1.1 + 1) //
      d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = j_fin.1 + 1 ∧ d₀.EndsWithCatOrNil } :=
    ⟨y.2.2.1.1, y.2.2.1.2.1, hj_eq ▸ y.2.2.1.2.2.1, y.2.2.1.2.2.2⟩
  let v := (catAtEndShiftEquiv y.2.1.1 j_fin.1).symm d'
  let w_Pk := strictPyramidEquivHorizCatExcursion r.1 Pk
  have hs_eq : y.2.1.1 = p.1 - 1 - r.1 := by dsimp [p]; omega
  let v' : { v₀ : MotzkinCatMeander (p.1 - 1 - r.1) 0 j_fin.1 // v₀.HasNoCat } :=
    ⟨castMeander hs_eq v.1, (hasNoCat_castMeander hs_eq v.1).mpr v.2⟩
  let r₀_in : Fin p.1 := ⟨r.1, by dsimp [p]; omega⟩
  let u := (lastZeroMeanderEquiv p.1 j_fin.1).symm ⟨r₀_in, w_Pk, v'⟩
  have hu_eq : (⟨w.takeAt p.castSucc halt_p, (CatMeander.hasOnlyHorizCat_iff _).mpr fun i ↦ by
        rw [CatMeander.step_takeAt]
        exact hpre ⟨i.1, by have := i.2; have := p.2; omega⟩ i.2⟩ :
      { u₀ : MotzkinCatMeander p.1 0 (j_fin.1 + 1) // u₀.HasOnlyHorizCat }) = u := by
    apply Subtype.ext; apply CatMeander.step_injective; ext i
    rw [CatMeander.step_takeAt]
    have hi_lt : i.1 < p.1 + 1 := Nat.lt_trans i.2 (Nat.lt_succ_self p.1)
    have hstep_w : w.step ⟨i.1, by have := i.2; have := p.2; omega⟩ =
        ((lastZeroMeanderEquiv p.1 y.1).symm ⟨r₀_in, w_Pk,
          ⟨castMeander hs_eq ((catAtEndShiftEquiv y.2.1.1 y.1).symm y.2.2.1).1,
            (hasNoCat_castMeander hs_eq _).mpr
              ((catAtEndShiftEquiv y.2.1.1 y.1).symm y.2.2.1).2⟩⟩).1.step i := by
      dsimp only [w, stackedForwardInr, stackedJoinFromSplit]
      rw [CatMeander.step_appendCast, dite_eq_left hi_lt,
        show (⟨i.1, hi_lt⟩ : Fin (p.1 + 1)) = i.castSucc from rfl,
        CatMeander.step_snoc_castSucc]
    rw [hstep_w, step_lastZeroMeanderEquiv_symm_apply, step_lastZeroMeanderEquiv_symm_apply]
    by_cases h1 : i.1 < r₀_in.1
    · rw [dite_eq_left h1, dite_eq_left h1]
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h2 : i.1 = r₀_in.1
      · rw [dite_eq_left h2, dite_eq_left h2]
      · rw [dite_eq_right h2, dite_eq_right h2, step_castMeander, step_castMeander]
        have hcast : ∀ (k₁ k₂ : ℕ) (_ : k₁ = k₂)
            (d₁ : { d₀ : MotzkinCatExcursion (y.2.1.1 + 1) //
              d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = k₁ + 1 ∧ d₀.EndsWithCatOrNil })
            (d₂ : { d₀ : MotzkinCatExcursion (y.2.1.1 + 1) //
              d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = k₂ + 1 ∧ d₀.EndsWithCatOrNil }),
            d₁.1 = d₂.1 →
            ((catAtEndShiftEquiv y.2.1.1 k₁).symm d₁).1.step
              ⟨i.1 - (r.1 + 1), by
                change ¬ i.1 < r.1 at h1; change i.1 ≠ r.1 at h2
                have : i.1 < r.1 + 1 + y.2.1.1 := i.2; omega⟩ =
            ((catAtEndShiftEquiv y.2.1.1 k₂).symm d₂).1.step
              ⟨i.1 - (r.1 + 1), by
                change ¬ i.1 < r.1 at h1; change i.1 ≠ r.1 at h2
                have : i.1 < r.1 + 1 + y.2.1.1 := i.2; omega⟩ := by
          rintro _ _ rfl d₁ d₂ hd
          obtain rfl : d₁ = d₂ := Subtype.ext hd; rfl
        exact hcast y.1 j_fin.1 hj_eq y.2.2.1 d' rfl
  have hwrap : ∀ (x' : Σ r₀ : Fin p.1,
      { ek : MotzkinCatExcursion r₀.1 // ek.HasOnlyHorizCat } ×
      { v : MotzkinCatMeander (p.1 - 1 - r₀.1) 0 j_fin.1 // v.HasNoCat }),
      x' = ⟨r₀_in, w_Pk, v'⟩ →
      (let r_out : Fin n := ⟨x'.1.1, by have := x'.1.2; have := p.2; omega⟩
       let m_out := n - 1 - r_out.1
       let s_out : Fin m_out :=
         ⟨p.1 - 1 - x'.1.1, by have := x'.1.2; have := p.2; dsimp [m_out, r_out]; omega⟩
       let d_out := catAtEndShiftEquiv s_out.1 j_fin.1 x'.2.2
       let w_after_out := castMeander
         (by have := x'.1.2; have := p.2; simp [m_out, r_out, s_out]; omega :
           n - p.succ.1 = m_out - 1 - s_out.1)
         (w.dropAtCast p.succ rfl halt_s)
       let y_out := (splitAfterNthHorizCatEquiv m_out).symm ⟨j_fin.1, s_out, d_out, w_after_out⟩
       (⟨r_out, (strictPyramidEquivHorizCatExcursion r_out.1).symm x'.2.1, y_out.1, y_out.2⟩ :
         Σ r : Fin n, StrictPyramid (r.1 + 1) ×
           Σ e' : MotzkinCatExcursion (n - 1 - r.1), Fin (preHorizCatCount e'))) =
        ⟨r, Pk, e', j_fin⟩ := by
    rintro _ rfl
    have hr_eq : (⟨r₀_in.1, by have := r₀_in.2; have := p.2; omega⟩ : Fin n) = r := Fin.ext rfl
    have hPk_eq : ((strictPyramidEquivHorizCatExcursion r.1).symm w_Pk).1 = Pk.1 := by
      dsimp only [w_Pk]; rw [Equiv.symm_apply_apply]
    set s_out : Fin m' := ⟨p.1 - 1 - r.1, by have := p.2; dsimp [m', p]; omega⟩
    set w_after_out := castMeander (by have := p.2; simp [m', s_out, p]; omega :
      n - p.succ.1 = m' - 1 - s_out.1) (w.dropAtCast p.succ rfl halt_s)
    have hsplit_eq : (⟨j_fin.1, s_out, catAtEndShiftEquiv s_out.1 j_fin.1 v', w_after_out⟩ :
        Σ j₀ : ℕ, Σ s₀ : Fin m',
          { d₀ : MotzkinCatExcursion (s₀.1 + 1) //
            d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = j₀ + 1 ∧ d₀.EndsWithCatOrNil } ×
          MotzkinCatExcursion (m' - 1 - s₀.1)) = y := by
      refine sigma_splitAfterNth_eq hj_eq.symm (Fin.ext hs_eq.symm) (fun i ↦ ?_) (fun i ↦ ?_)
      · have hcast_d : ∀ (k₁ k₂ : ℕ) (_ : k₁ = k₂)
            (m₁ m₂ : ℕ) (hm : m₁ = m₂)
            (v₁ : { v₀ : MotzkinCatMeander m₁ 0 k₁ // v₀.HasNoCat })
            (v₂ : { v₀ : MotzkinCatMeander m₂ 0 k₂ // v₀.HasNoCat })
            (_ : ∀ a : Fin m₁, v₁.1.step a = v₂.1.step ⟨a.1, hm ▸ a.2⟩)
            (j : Fin (m₁ + 1)),
            (catAtEndShiftEquiv m₁ k₁ v₁).1.step j =
              (catAtEndShiftEquiv m₂ k₂ v₂).1.step (Fin.cast (congrArg (· + 1) hm) j) := by
          rintro _ _ rfl _ _ rfl v₁ v₂ hv j
          obtain rfl : v₁ = v₂ := Subtype.ext (CatMeander.step_injective (funext hv))
          rfl
        have hstep1 := hcast_d j_fin.1 y.1 hj_eq.symm s_out.1 y.2.1.1 hs_eq.symm v'
          ((catAtEndShiftEquiv y.2.1.1 y.1).symm y.2.2.1)
          (fun a ↦ by
            dsimp only [v', v]; rw [step_castMeander]
            have hcast_symm : ∀ (k₁ k₂ : ℕ) (_ : k₁ = k₂)
                (d₁ : { d₀ : MotzkinCatExcursion (y.2.1.1 + 1) //
                  d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = k₁ + 1 ∧ d₀.EndsWithCatOrNil })
                (d₂ : { d₀ : MotzkinCatExcursion (y.2.1.1 + 1) //
                  d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = k₂ + 1 ∧ d₀.EndsWithCatOrNil }),
                d₁.1 = d₂.1 →
                ((catAtEndShiftEquiv y.2.1.1 k₁).symm d₁).1.step ⟨a.1, hs_eq ▸ a.2⟩ =
                  ((catAtEndShiftEquiv y.2.1.1 k₂).symm d₂).1.step ⟨a.1, hs_eq ▸ a.2⟩ := by
              rintro _ _ rfl d₁ d₂ hd; obtain rfl : d₁ = d₂ := Subtype.ext hd; rfl
            exact hcast_symm j_fin.1 y.1 hj_eq.symm d' y.2.2.1 rfl) i
        rw [hstep1]
        have happ : catAtEndShiftEquiv y.2.1.1 y.1 ((catAtEndShiftEquiv y.2.1.1 y.1).symm y.2.2.1) =
            y.2.2.1 := Equiv.apply_symm_apply _ _
        rw [happ]; rfl
      · rw [step_castMeander, CatMeander.step_dropAtCast]
        dsimp only [w, stackedForwardInr, stackedJoinFromSplit]
        have hnot : ¬ p.succ.1 + i.1 < p.1 + 1 := by simp; omega
        rw [CatMeander.step_appendCast, dite_eq_right hnot]
        congr 1; exact Fin.ext (by simp [p, m', y])
    have hres : (splitAfterNthHorizCatEquiv m').symm
        ⟨j_fin.1, s_out, catAtEndShiftEquiv s_out.1 j_fin.1 v', w_after_out⟩ = ⟨e', j_fin⟩ := by
      rw [hsplit_eq]; exact (splitAfterNthHorizCatEquiv m').left_inv ⟨e', j_fin⟩
    refine sigma_stackedNonHorizTarget_eq hr_eq hPk_eq ?_ ?_
    · exact congrArg Sigma.fst hres
    · exact congrArg (fun x ↦ x.2.1) hres
  exact hwrap (lastZeroMeanderEquiv p.1 j_fin.1 ⟨w.takeAt p.castSucc halt_p, _⟩)
    ((Equiv.eq_symm_apply (lastZeroMeanderEquiv p.1 j_fin.1)).mp hu_eq)

private theorem stackedForwardInr_stackedSplitAtCat (n : ℕ) (w : MotzkinCatExcursion n)
    (p : Fin n) (j : ℕ) (hpre : ∀ i : Fin n, i < p → (w.step i).IsRegOrHorizCat)
    (hp_step : w.step p = .cat (j + 1))
    (halt_p : w.altitude p.castSucc = j + 1) (halt_s : w.altitude p.succ = 0) :
    let t := stackedSplitAtCat n w p j hpre halt_p halt_s
    stackedForwardInr n t.1 t.2.1 t.2.2.1 t.2.2.2 = w := by
  intro t
  set u₀ := w.takeAt p.castSucc halt_p
  have hu₀ : u₀.HasOnlyHorizCat := (CatMeander.hasOnlyHorizCat_iff u₀).mpr fun i ↦ by
    rw [CatMeander.step_takeAt]; exact hpre ⟨i.1, by have := i.2; have := p.2; omega⟩ i.2
  set x := lastZeroMeanderEquiv p.1 j ⟨u₀, hu₀⟩
  set r₀ := x.1
  set w_Pk := x.2.1
  set v := x.2.2
  set r : Fin n := ⟨r₀.1, by have := r₀.2; have := p.2; omega⟩
  set m' := n - 1 - r.1
  set s : Fin m' := ⟨p.1 - 1 - r₀.1, by have := r₀.2; have := p.2; dsimp [m', r]; omega⟩
  set d := catAtEndShiftEquiv s.1 j v
  have hdrop : n - p.succ.1 = m' - 1 - s.1 := by
    have := r₀.2; have := p.2; simp [m', r, s]; omega
  set w_after := castMeander hdrop (w.dropAtCast p.succ rfl halt_s)
  set y := (splitAfterNthHorizCatEquiv m').symm ⟨j, s, d, w_after⟩
  set Pk := (strictPyramidEquivHorizCatExcursion r.1).symm w_Pk
  have hy_inv : splitAfterNthHorizCatEquiv m' ⟨y.1, y.2⟩ = ⟨j, s, d, w_after⟩ :=
    (splitAfterNthHorizCatEquiv m').right_inv ⟨j, s, d, w_after⟩
  have hwrap : ∀ (z : Σ j₀ : ℕ, Σ s₀ : Fin m',
      { d₀ : MotzkinCatExcursion (s₀.1 + 1) //
        d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = j₀ + 1 ∧ d₀.EndsWithCatOrNil } ×
      MotzkinCatExcursion (m' - 1 - s₀.1)),
      z = ⟨j, s, d, w_after⟩ →
      stackedJoinFromSplit n r Pk z.1 z.2.1 z.2.2.1 z.2.2.2 = w := by
    rintro _ rfl
    apply CatMeander.step_injective; ext i
    have hv_eq : (catAtEndShiftEquiv s.1 j).symm d = v := (catAtEndShiftEquiv s.1 j).left_inv v
    have hwPk_eq : strictPyramidEquivHorizCatExcursion r.1 Pk = w_Pk :=
      (strictPyramidEquivHorizCatExcursion r.1).right_inv w_Pk
    set p₁ := r.1 + 1 + s.1
    have hp₁ : p₁ = p.1 := by have := r₀.2; dsimp [p₁, r, s]; omega
    have hu₀_eq : (lastZeroMeanderEquiv p.1 j).symm x = ⟨u₀, hu₀⟩ :=
      (lastZeroMeanderEquiv p.1 j).left_inv ⟨u₀, hu₀⟩
    dsimp only [stackedJoinFromSplit]
    rw [CatMeander.step_appendCast]
    by_cases hi_le : i.1 < p₁ + 1
    · rw [dite_eq_left hi_le]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_le) with hlt | heq
      · rw [show (⟨i.1, hi_le⟩ : Fin (p₁ + 1)) = (⟨i.1, hlt⟩ : Fin p₁).castSucc from rfl,
          CatMeander.step_snoc_castSucc, step_lastZeroMeanderEquiv_symm_apply]
        have hi_p : i.1 < p.1 := hp₁ ▸ hlt
        have hu₀_step : ((lastZeroMeanderEquiv p.1 j).symm ⟨r₀, w_Pk, v⟩).1.step ⟨i.1, hi_p⟩ =
            w.step i := by
          have h1 := congrArg (fun a : { u : MotzkinCatMeander p.1 0 (j + 1) //
            u.HasOnlyHorizCat } ↦ a.1.step ⟨i.1, hi_p⟩) hu₀_eq
          change ((lastZeroMeanderEquiv p.1 j).symm ⟨r₀, w_Pk, v⟩).1.step ⟨i.1, hi_p⟩ =
            u₀.step ⟨i.1, hi_p⟩ at h1
          rw [h1]; dsimp only [u₀]; rw [CatMeander.step_takeAt]
        rw [← hu₀_step, step_lastZeroMeanderEquiv_symm_apply]
        by_cases h1 : i.1 < r₀.1
        · rw [dite_eq_left h1, dite_eq_left h1, hwPk_eq]
        · rw [dite_eq_right h1, dite_eq_right h1]
          by_cases h2 : i.1 = r₀.1
          · rw [dite_eq_left h2, dite_eq_left h2]
          · rw [dite_eq_right h2, dite_eq_right h2, step_castMeander, hv_eq]
      · rw [show (⟨i.1, hi_le⟩ : Fin (p₁ + 1)) = Fin.last p₁ from Fin.ext heq,
          CatMeander.step_snoc_last]
        have hip : i = p := Fin.ext (heq.trans hp₁)
        rw [hip, hp_step]
    · rw [dite_eq_right hi_le, step_castMeander, CatMeander.step_dropAtCast]
      congr 1; exact Fin.ext (by simp; omega)
  exact hwrap (splitAfterNthHorizCatEquiv m' ⟨t.2.2.1, t.2.2.2⟩) hy_inv

private noncomputable def nonHorizCatExcursionEquiv (n : ℕ) :
    { w : MotzkinCatExcursion n // ¬ w.HasOnlyHorizCat } ≃
      Σ r : Fin n, StrictPyramid (r.1 + 1) ×
        Σ e' : MotzkinCatExcursion (n - 1 - r.1), Fin (preHorizCatCount e') where
  toFun := fun ⟨w, hw⟩ ↦
    have hne : firstNonHorizCatOpt w ≠ none := fun hn ↦ hw ((firstNonHorizCatOpt_spec w).1.mp hn)
    let p : Fin n := (firstNonHorizCatOpt w).get (Option.isSome_iff_ne_none.mpr hne)
    have hp : firstNonHorizCatOpt w = some p := (Option.some_get _).symm
    have hsp := (firstNonHorizCatOpt_spec w).2 p hp
    let ℓ : ℕ := match w.step p with | .cat k => k | .reg _ _ => 0
    have hℓ : 1 ≤ ℓ ∧ w.step p = .cat ℓ ∧ w.altitude p.castSucc = ℓ ∧ w.altitude p.succ = 0 := by
      obtain ⟨k, hk, hst, ha1, ha2⟩ := hsp.2
      have hℓk : ℓ = k := by simp [ℓ, hst]
      exact ⟨hℓk ▸ hk, hℓk ▸ hst, hℓk ▸ ha1, ha2⟩
    stackedSplitAtCat n w p (ℓ - 1) hsp.1 (by rw [hℓ.2.2.1]; omega) hℓ.2.2.2
  invFun := fun ⟨r, Pk, e', j⟩ ↦
    ⟨stackedForwardInr n r Pk e' j, not_hasOnlyHorizCat_stackedForwardInr n r Pk e' j⟩
  left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
    dsimp only
    have hne : firstNonHorizCatOpt w ≠ none := fun hn ↦ hw ((firstNonHorizCatOpt_spec w).1.mp hn)
    let p : Fin n := (firstNonHorizCatOpt w).get (Option.isSome_iff_ne_none.mpr hne)
    have hp : firstNonHorizCatOpt w = some p := (Option.some_get _).symm
    have hsp := (firstNonHorizCatOpt_spec w).2 p hp
    let ℓ : ℕ := match w.step p with | .cat k => k | .reg _ _ => 0
    have hℓ : 1 ≤ ℓ ∧ w.step p = .cat ℓ ∧ w.altitude p.castSucc = ℓ ∧ w.altitude p.succ = 0 := by
      obtain ⟨k, hk, hst, ha1, ha2⟩ := hsp.2
      have hℓk : ℓ = k := by simp [ℓ, hst]
      exact ⟨hℓk ▸ hk, hℓk ▸ hst, hℓk ▸ ha1, ha2⟩
    exact stackedForwardInr_stackedSplitAtCat n w p (ℓ - 1) hsp.1
      (hℓ.2.1.trans (congrArg CatStep.cat (by have := hℓ.1; omega)))
      (hℓ.2.2.1.trans (by have := hℓ.1; omega)) hℓ.2.2.2)
  right_inv := fun ⟨r, Pk, e', j_fin⟩ ↦ by
    dsimp only
    let m' := n - 1 - r.1
    let y := splitAfterNthHorizCatEquiv m' ⟨e', j_fin⟩
    let w := stackedForwardInr n r Pk e' j_fin
    let p₀ : Fin n :=
      ⟨r.1 + 1 + y.2.1.1, by have := r.2; have := y.2.1.2; dsimp [m'] at *; omega⟩
    have hsp := firstNonHorizCatOpt_stackedJoinFromSplit n r Pk y.1 y.2.1 y.2.2.1 y.2.2.2
    have hfc : firstNonHorizCatOpt w = some p₀ := hsp.1
    have hj_eq : y.1 = j_fin.1 := by
      have hinv : (splitAfterNthHorizCatEquiv m').symm ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩ =
          ⟨e', j_fin⟩ := (splitAfterNthHorizCatEquiv m').left_inv ⟨e', j_fin⟩
      have hval := congrArg (fun x ↦ x.2.1) hinv
      rw [splitAfterNthHorizCatEquiv_symm_snd_val] at hval; exact hval
    have hp_get : ∀ hne : (firstNonHorizCatOpt w).isSome = true,
        (firstNonHorizCatOpt w).get hne = p₀ := fun _ ↦
      Option.some.inj ((Option.some_get _).trans hfc)
    have hstep0 : w.step p₀ = .cat (j_fin.1 + 1) :=
      hsp.2.1.trans (congrArg (fun k ↦ CatStep.cat (k + 1)) hj_eq)
    have hpre₀ : ∀ i : Fin n, i < p₀ → (w.step i).IsRegOrHorizCat :=
      ((firstNonHorizCatOpt_spec w).2 p₀ hfc).1
    have halt_p₀ : w.altitude p₀.castSucc = j_fin.1 + 1 :=
      hsp.2.2.1.trans (congrArg (· + 1) hj_eq)
    have halt_s₀ : w.altitude p₀.succ = 0 := hsp.2.2.2
    refine (stackedSplitAtCat_congr (hp_get _) ?_).trans
      (stackedSplitAtCat_stackedForwardInr n r Pk e' j_fin hpre₀ halt_p₀ halt_s₀)
    have hstep_wrap : ∀ p' : Fin n, p' = p₀ →
        (match w.step p' with | .cat k => k | .reg _ _ => 0) - 1 = j_fin.1 := by
      rintro _ rfl; rw [hstep0]; simp
    exact hstep_wrap _ (hp_get _)

/-! ### 4. Main Recursive Bijection (`thm:bijection`) -/

private def horizCatSumEquiv (n : ℕ) :
    { w : MotzkinCatExcursion n // w.HasOnlyHorizCat } ⊕
      { w : MotzkinCatExcursion n // ¬ w.HasOnlyHorizCat } ≃ MotzkinCatExcursion n where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun w :=
    if h : firstNonHorizCatOpt w = none then
      Sum.inl ⟨w, (firstNonHorizCatOpt_spec w).1.mp h⟩
    else
      Sum.inr ⟨w, fun hw ↦ h ((firstNonHorizCatOpt_spec w).1.mpr hw)⟩
  left_inv x := by
    rcases x with ⟨w, hw⟩ | ⟨w, hw⟩
    · dsimp only; split_ifs with h
      · rfl
      · exact absurd ((firstNonHorizCatOpt_spec w).1.mpr hw) h
    · dsimp only; split_ifs with h
      · exact absurd ((firstNonHorizCatOpt_spec w).1.mp h) hw
      · rfl
  right_inv w := by dsimp only; split_ifs <;> rfl

private structure StackedBijectionStep (n : ℕ) where
  equiv : StackedPyramid (n + 1) ≃ MotzkinCatExcursion n
  preHorizCatCount_eq : ∀ H : StackedPyramid (n + 1),
    preHorizCatCount (equiv H) = stackedRightWidth H.1.1

private noncomputable def stackedBijectionStep (n : ℕ)
    (ih : ∀ m : ℕ, m < n → StackedBijectionStep m) : StackedBijectionStep n :=
  let e_inr : StackedPyramidShiftedInr n ≃
      Σ r : Fin n, StrictPyramid (r.1 + 1) ×
        Σ e' : MotzkinCatExcursion (n - 1 - r.1), Fin (preHorizCatCount e') :=
    Equiv.sigmaCongrRight fun r : Fin n ↦
      let step := ih (n - 1 - r.1) (by have := r.2; omega)
      Equiv.prodCongr (Equiv.refl _)
        (Equiv.sigmaCongr step.equiv fun H' ↦ finCongr (step.preHorizCatCount_eq H').symm)
  let eq : StackedPyramid (n + 1) ≃ MotzkinCatExcursion n :=
    (stackedPyramidDecompEquiv (n + 1)).trans <|
      (Equiv.sumCongr (strictPyramidEquivHorizCatExcursion n)
        (stackedPyramidInrShiftEquiv n)).trans <|
      (Equiv.sumCongr (Equiv.refl _) (e_inr.trans (nonHorizCatExcursionEquiv n).symm)).trans
      (horizCatSumEquiv n)
  { equiv := eq
    preHorizCatCount_eq := fun H ↦ by
      rcases hdec : stackedPyramidDecompEquiv (n + 1) H with P | ⟨m, Pk, H', j⟩
      · have hH : H = (stackedPyramidDecompEquiv (n + 1)).symm (Sum.inl P) :=
          (Equiv.eq_symm_apply _).mpr hdec
        rw [hH]
        have heq : eq ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inl P)) =
            (strictPyramidEquivHorizCatExcursion n P).1 := by
          dsimp only [eq, horizCatSumEquiv]; simp
        rw [heq, preHorizCatCount_of_hasOnlyHorizCat (strictPyramidEquivHorizCatExcursion n P).2,
          horizCatCount_strictPyramidEquivHorizCatExcursion,
          stackedRightWidth_stackedPyramidDecompEquiv_symm_inl]
      · have hH : H = (stackedPyramidDecompEquiv (n + 1)).symm (Sum.inr ⟨m, Pk, H', j⟩) :=
          (Equiv.eq_symm_apply _).mpr hdec
        rw [hH]
        have hm : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ IsEmpty.false (castStrictPyramid h0 Pk)
        let r : Fin n := ⟨m.1 - 1, by have := m.2; omega⟩
        let Pk' : StrictPyramid (r.1 + 1) := castStrictPyramid (by dsimp [r]; omega) Pk
        let H'' : StackedPyramid ((n - 1 - r.1) + 1) :=
          castStackedPyramid (by have := m.2; dsimp [r]; omega) H'
        let step := ih (n - 1 - r.1) (by have := r.2; omega)
        let y := splitAfterNthHorizCatEquiv (n - 1 - r.1)
          ⟨step.equiv H'', ⟨j.1, by rw [step.preHorizCatCount_eq H'']; exact j.2⟩⟩
        have heq : eq ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inr ⟨m, Pk, H', j⟩)) =
            stackedJoinFromSplit n r Pk' y.1 y.2.1 y.2.2.1 y.2.2.2 := by
          dsimp only [eq]; rw [Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
        rw [heq, preHorizCatCount_stackedJoinFromSplit,
          stackedRightWidth_stackedPyramidDecompEquiv_symm_inr]
        rfl }

private noncomputable def stackedBijectionAux (n : ℕ) : StackedBijectionStep n :=
  stackedBijectionStep n fun m _ ↦ stackedBijectionAux m
termination_by n

private theorem stackedBijectionAux_inl (n : ℕ) (P : StrictPyramid (n + 1)) :
    (stackedBijectionAux n).equiv ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inl P)) =
      (strictPyramidEquivHorizCatExcursion n P).1 := by
  rw [stackedBijectionAux]; dsimp only [stackedBijectionStep, horizCatSumEquiv]; simp

private theorem stackedBijectionAux_inr (n : ℕ) (m : Fin (n + 1)) (Pk : StrictPyramid m.1)
    (H' : StackedPyramid (n + 1 - m.1)) (j : Fin (stackedRightWidth H'.1.1)) :
    have hm : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ IsEmpty.false (castStrictPyramid h0 Pk)
    let r : Fin n := ⟨m.1 - 1, by have := m.2; omega⟩
    let Pk' : StrictPyramid (r.1 + 1) := castStrictPyramid (by dsimp [r]; omega) Pk
    let H'' : StackedPyramid ((n - 1 - r.1) + 1) :=
      castStackedPyramid (by have := m.2; dsimp [r]; omega) H'
    let e' := (stackedBijectionAux (n - 1 - r.1)).equiv H''
    let j' : Fin (preHorizCatCount e') :=
      ⟨j.1, by rw [(stackedBijectionAux (n - 1 - r.1)).preHorizCatCount_eq H'']; exact j.2⟩
    let y := splitAfterNthHorizCatEquiv (n - 1 - r.1) ⟨e', j'⟩
    (stackedBijectionAux n).equiv
        ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inr ⟨m, Pk, H', j⟩)) =
      stackedJoinFromSplit n r Pk' y.1 y.2.1 y.2.2.1 y.2.2.2 := by
  rw [stackedBijectionAux]; dsimp only [stackedBijectionStep]
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

/-- Bijection between stacked pyramids of size `n + 1` and Motzkin excursions with catastrophes
of length `n` (`thm:bijection`, pyramid form). -/
noncomputable def stackedPyramidEquivMotzkinCatExcursion (n : ℕ) :
    StackedPyramid (n + 1) ≃ MotzkinCatExcursion n :=
  (stackedBijectionAux n).equiv

/-- Main bijection (`thm:bijection`) between Motzkin excursions with catastrophes of length `n`
and stacked pyramids of size `n + 1`. -/
noncomputable def motzkinCatExcursionEquivStackedPyramid (n : ℕ) :
    MotzkinCatExcursion n ≃ StackedPyramid (n + 1) :=
  (stackedPyramidEquivMotzkinCatExcursion n).symm

theorem motzkinCatExcursionEquivStackedPyramid_def (n : ℕ) :
    motzkinCatExcursionEquivStackedPyramid n =
      (stackedPyramidEquivMotzkinCatExcursion n).symm := by rfl

@[simp] theorem symm_motzkinCatExcursionEquivStackedPyramid (n : ℕ) :
    (motzkinCatExcursionEquivStackedPyramid n).symm =
      stackedPyramidEquivMotzkinCatExcursion n := by rfl

/-- Main bijection (`thm:bijection`) between Motzkin excursions with catastrophes of length `n`
and stacked directed animals of size `n + 1` on the square grid. -/
noncomputable def motzkinCatExcursionEquivStackedAnimal (n : ℕ) :
    MotzkinCatExcursion n ≃ StackedDirectedAnimal (n + 1) :=
  (motzkinCatExcursionEquivStackedPyramid n).trans
    (stackedDirectedAnimalEquivStackedPyramid (n + 1)).symm

theorem motzkinCatExcursionEquivStackedAnimal_def (n : ℕ) :
    motzkinCatExcursionEquivStackedAnimal n =
      (motzkinCatExcursionEquivStackedPyramid n).trans
        (stackedDirectedAnimalEquivStackedPyramid (n + 1)).symm := by rfl

theorem motzkinCatExcursionEquivStackedAnimal_apply_val (n : ℕ) (e : MotzkinCatExcursion n) :
    (motzkinCatExcursionEquivStackedAnimal n e).1 =
      (multiDirectedHeapEquiv (n + 1) (motzkinCatExcursionEquivStackedPyramid n e).1).1 := by
  rw [motzkinCatExcursionEquivStackedAnimal_def]; simp

/-- Equinumerosity of `StackedPyramid (n + 1)` and `MotzkinCatExcursion n`. -/
theorem card_stackedPyramid_eq_card_motzkinCatExcursion (n : ℕ) :
    Fintype.card (StackedPyramid (n + 1)) = Fintype.card (MotzkinCatExcursion n) :=
  Fintype.card_congr (stackedPyramidEquivMotzkinCatExcursion n)

/-- Equinumerosity (`thm:bijection`) of `StackedDirectedAnimal (n + 1)` and
`MotzkinCatExcursion n`. -/
theorem card_stackedDirectedAnimal_eq_card_motzkinCatExcursion (n : ℕ) :
    Fintype.card (StackedDirectedAnimal (n + 1)) = Fintype.card (MotzkinCatExcursion n) :=
  Fintype.card_congr (motzkinCatExcursionEquivStackedAnimal n).symm

/-! ### 5. Pointwise Parameter Transport Bounds for Width Asymptotics -/

/-- Under `stackedPyramidEquivMotzkinCatExcursion`, the number of horizontal catastrophes before
the first non-horizontal catastrophe equals the `stackedRightWidth` of the stacked pyramid. -/
theorem preHorizCatCount_stackedPyramidEquivMotzkinCatExcursion (n : ℕ)
    (H : StackedPyramid (n + 1)) :
    preHorizCatCount (stackedPyramidEquivMotzkinCatExcursion n H) = stackedRightWidth H.1.1 :=
  (stackedBijectionAux n).preHorizCatCount_eq H

/-- Inverse form of `preHorizCatCount_stackedPyramidEquivMotzkinCatExcursion`. -/
theorem preHorizCatCount_eq_stackedRightWidth_motzkinCatExcursionEquivStackedPyramid (n : ℕ)
    (e : MotzkinCatExcursion n) :
    preHorizCatCount e =
      stackedRightWidth (motzkinCatExcursionEquivStackedPyramid n e).1.1 := by
  have h := preHorizCatCount_stackedPyramidEquivMotzkinCatExcursion n
    (motzkinCatExcursionEquivStackedPyramid n e)
  rwa [motzkinCatExcursionEquivStackedPyramid, Equiv.apply_symm_apply] at h

private theorem cumCatSize_add_card_minimalDimers_sub_one_le :
    ∀ (n : ℕ) (H : StackedPyramid (n + 1)),
      (stackedPyramidEquivMotzkinCatExcursion n H).cumCatSize +
        (minimalDimers H.1.1).card - 1 ≤ (-minMinimalCol H.1.1).toNat := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H
    rcases hdec : stackedPyramidDecompEquiv (n + 1) H with P | ⟨m, Pk, H', j⟩
    · have hH : H = (stackedPyramidDecompEquiv (n + 1)).symm (Sum.inl P) :=
        (Equiv.eq_symm_apply _).mpr hdec
      rw [hH]
      change ((stackedBijectionAux n).equiv
        ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inl P))).cumCatSize + _ - 1 ≤ _
      rw [stackedBijectionAux_inl, cumCatSize_strictPyramidEquivHorizCatExcursion,
        card_minimalDimers_stackedPyramidDecompEquiv_symm_inl,
        minMinimalCol_stackedPyramidDecompEquiv_symm_inl]
      simp
    · have hH : H = (stackedPyramidDecompEquiv (n + 1)).symm (Sum.inr ⟨m, Pk, H', j⟩) :=
        (Equiv.eq_symm_apply _).mpr hdec
      rw [hH]
      have hm : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ IsEmpty.false (castStrictPyramid h0 Pk)
      let r : Fin n := ⟨m.1 - 1, by have := m.2; omega⟩
      let Pk' : StrictPyramid (r.1 + 1) := castStrictPyramid (by dsimp [r]; omega) Pk
      let H'' : StackedPyramid ((n - 1 - r.1) + 1) :=
        castStackedPyramid (by have := m.2; dsimp [r]; omega) H'
      let e' := stackedPyramidEquivMotzkinCatExcursion (n - 1 - r.1) H''
      let j' : Fin (preHorizCatCount e') :=
        ⟨j.1, by rw [preHorizCatCount_stackedPyramidEquivMotzkinCatExcursion]; exact j.2⟩
      let y := splitAfterNthHorizCatEquiv (n - 1 - r.1) ⟨e', j'⟩
      have heq : stackedPyramidEquivMotzkinCatExcursion n
          ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inr ⟨m, Pk, H', j⟩)) =
          stackedJoinFromSplit n r Pk' y.1 y.2.1 y.2.2.1 y.2.2.2 :=
        stackedBijectionAux_inr n m Pk H' j
      have hy_left : (splitAfterNthHorizCatEquiv (n - 1 - r.1)).symm
          ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩ = ⟨e', j'⟩ :=
        (splitAfterNthHorizCatEquiv (n - 1 - r.1)).left_inv ⟨e', j'⟩
      have hy1 : y.1 = j.1 := by
        have hval := congrArg (fun x ↦ x.2.1) hy_left
        rw [splitAfterNthHorizCatEquiv_symm_snd_val] at hval; exact hval
      have hy_cum : e'.cumCatSize = y.2.2.2.cumCatSize := by
        have hfst := congrArg Sigma.fst hy_left
        dsimp only at hfst; rw [← hfst]
        exact cumCatSize_splitAfterNthHorizCatEquiv_symm _ y.1 y.2.1 y.2.2.1 y.2.2.2
      have hcum : (stackedPyramidEquivMotzkinCatExcursion n
          ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inr ⟨m, Pk, H', j⟩))).cumCatSize =
          e'.cumCatSize + j.1 + 1 := by
        rw [heq, cumCatSize_stackedJoinFromSplit]; omega
      have hIH : e'.cumCatSize + (minimalDimers H'.1.1).card - 1 ≤
          (-minMinimalCol H'.1.1).toNat := by
        simpa [H'', castStackedPyramid, e'] using ih (n - 1 - r.1) (by have := r.2; omega) H''
      have hH'_card_pos : 1 ≤ (minimalDimers H'.1.1).card :=
        Finset.card_pos.mpr ⟨(0, 0), H'.1.2.2.2.1⟩
      have hmin_ge := neg_minMinimalCol_toNat_stackedPyramidDecompEquiv_symm_inr_ge m Pk H' j
      rw [hcum, card_minimalDimers_stackedPyramidDecompEquiv_symm_inr]
      calc e'.cumCatSize + j.1 + 1 + ((minimalDimers H'.1.1).card + 1) - 1
          = (e'.cumCatSize + (minimalDimers H'.1.1).card - 1) + (j.1 + 1) + 1 := by omega
        _ ≤ (-minMinimalCol H'.1.1).toNat + (j.1 + 1) + 1 := by omega
        _ ≤ _ := hmin_ge

/-- Pointwise lower bound on `heapWidth` in terms of `cumCatSize` and minimal dimers
(Section 4): `cumCatSize + (minimalDimers H.1.1).card ≤ heapWidth H.1.1`. -/
theorem cumCatSize_add_card_minimalDimers_le_heapWidth (n : ℕ) (H : StackedPyramid (n + 1)) :
    (stackedPyramidEquivMotzkinCatExcursion n H).cumCatSize + (minimalDimers H.1.1).card ≤
      heapWidth H.1.1 := by
  have h1 : 1 ≤ (minimalDimers H.1.1).card := Finset.card_pos.mpr ⟨(0, 0), H.1.2.2.2.1⟩
  have hsub := cumCatSize_add_card_minimalDimers_sub_one_le n H
  have hw := neg_minMinimalCol_toNat_add_one_le_heapWidth H.1
  omega

/-- Inverse form of `cumCatSize_add_card_minimalDimers_le_heapWidth`. -/
theorem cumCatSize_add_card_minimalDimers_le_heapWidth_symm (n : ℕ)
    (e : MotzkinCatExcursion n) :
    e.cumCatSize +
        (minimalDimers (motzkinCatExcursionEquivStackedPyramid n e).1.1).card ≤
      heapWidth (motzkinCatExcursionEquivStackedPyramid n e).1.1 := by
  have h := cumCatSize_add_card_minimalDimers_le_heapWidth n
    (motzkinCatExcursionEquivStackedPyramid n e)
  rwa [motzkinCatExcursionEquivStackedPyramid, Equiv.apply_symm_apply] at h

/-- Pointwise upper bound on `heapWidth` plus `SE`-step count (Section 4):
`heapWidth H.1.1 + (stackedPyramidEquivMotzkinCatExcursion n H).seStepCount ≤ n + 1`. -/
theorem heapWidth_add_seStepCount_le :
    ∀ (n : ℕ) (H : StackedPyramid (n + 1)),
      heapWidth H.1.1 + (stackedPyramidEquivMotzkinCatExcursion n H).seStepCount ≤ n + 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H
    rcases hdec : stackedPyramidDecompEquiv (n + 1) H with P | ⟨m, Pk, H', j⟩
    · have hH : H = (stackedPyramidDecompEquiv (n + 1)).symm (Sum.inl P) :=
        (Equiv.eq_symm_apply _).mpr hdec
      rw [hH]
      change heapWidth ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inl P)).1.1 +
        ((stackedBijectionAux n).equiv
          ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inl P))).seStepCount ≤ n + 1
      rw [stackedBijectionAux_inl, heapWidth_stackedPyramidDecompEquiv_symm_inl]
      exact heapWidth_add_seStepCount_strictPyramid_le n P
    · have hH : H = (stackedPyramidDecompEquiv (n + 1)).symm (Sum.inr ⟨m, Pk, H', j⟩) :=
        (Equiv.eq_symm_apply _).mpr hdec
      rw [hH]
      have hm : 0 < m.1 := Nat.pos_of_ne_zero fun h0 ↦ IsEmpty.false (castStrictPyramid h0 Pk)
      let r : Fin n := ⟨m.1 - 1, by have := m.2; omega⟩
      let Pk' : StrictPyramid (r.1 + 1) := castStrictPyramid (by dsimp [r]; omega) Pk
      let H'' : StackedPyramid ((n - 1 - r.1) + 1) :=
        castStackedPyramid (by have := m.2; dsimp [r]; omega) H'
      let e' := stackedPyramidEquivMotzkinCatExcursion (n - 1 - r.1) H''
      let j' : Fin (preHorizCatCount e') :=
        ⟨j.1, by rw [preHorizCatCount_stackedPyramidEquivMotzkinCatExcursion]; exact j.2⟩
      let y := splitAfterNthHorizCatEquiv (n - 1 - r.1) ⟨e', j'⟩
      have heq : stackedPyramidEquivMotzkinCatExcursion n
          ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inr ⟨m, Pk, H', j⟩)) =
          stackedJoinFromSplit n r Pk' y.1 y.2.1 y.2.2.1 y.2.2.2 :=
        stackedBijectionAux_inr n m Pk H' j
      have hy_left : (splitAfterNthHorizCatEquiv (n - 1 - r.1)).symm
          ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩ = ⟨e', j'⟩ :=
        (splitAfterNthHorizCatEquiv (n - 1 - r.1)).left_inv ⟨e', j'⟩
      have hy_se : e'.seStepCount = y.2.2.1.1.seStepCount + y.2.2.2.seStepCount := by
        have hfst := congrArg Sigma.fst hy_left
        dsimp only at hfst; rw [← hfst]
        exact seStepCount_splitAfterNthHorizCatEquiv_symm _ y.1 y.2.1 y.2.2.1 y.2.2.2
      have hse : (stackedPyramidEquivMotzkinCatExcursion n
          ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inr ⟨m, Pk, H', j⟩))).seStepCount =
          (strictPyramidEquivHorizCatExcursion r.1 Pk').1.seStepCount + e'.seStepCount := by
        rw [heq, seStepCount_stackedJoinFromSplit, hy_se, add_assoc]
      have hw_le := heapWidth_stackedPyramidDecompEquiv_symm_inr_le m Pk H' j
      have hPk_le := heapWidth_add_seStepCount_strictPyramid_le r.1 Pk'
      have hIH : heapWidth H''.1.1 + e'.seStepCount ≤ (n - 1 - r.1) + 1 :=
        ih (n - 1 - r.1) (by have := r.2; omega) H''
      have hPk_w : heapWidth Pk'.1 = heapWidth Pk.1 := rfl
      have hH''_w : heapWidth H''.1.1 = heapWidth H'.1.1 := rfl
      rw [hse]
      calc heapWidth ((stackedPyramidDecompEquiv (n + 1)).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1 +
          ((strictPyramidEquivHorizCatExcursion r.1 Pk').1.seStepCount + e'.seStepCount)
          ≤ (heapWidth Pk'.1 + heapWidth H''.1.1) +
            ((strictPyramidEquivHorizCatExcursion r.1 Pk').1.seStepCount + e'.seStepCount) := by
              rw [hPk_w, hH''_w]; exact Nat.add_le_add_right hw_le _
        _ = (heapWidth Pk'.1 + (strictPyramidEquivHorizCatExcursion r.1 Pk').1.seStepCount) +
            (heapWidth H''.1.1 + e'.seStepCount) := by omega
        _ ≤ (r.1 + 1) + ((n - 1 - r.1) + 1) := Nat.add_le_add hPk_le hIH
        _ = n + 1 := by have := r.2; omega

/-- Inverse form of `heapWidth_add_seStepCount_le`. -/
theorem heapWidth_add_seStepCount_le_symm (n : ℕ) (e : MotzkinCatExcursion n) :
    heapWidth (motzkinCatExcursionEquivStackedPyramid n e).1.1 + e.seStepCount ≤ n + 1 := by
  have h := heapWidth_add_seStepCount_le n (motzkinCatExcursionEquivStackedPyramid n e)
  rwa [motzkinCatExcursionEquivStackedPyramid, Equiv.apply_symm_apply] at h

end Papers.arxiv_2406_16417
