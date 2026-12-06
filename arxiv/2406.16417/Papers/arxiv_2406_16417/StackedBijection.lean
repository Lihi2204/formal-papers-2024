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

public import Papers.arxiv_2406_16417.PyramidBijections
public import Papers.arxiv_2406_16417.StackedAnimals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# Bijection Between Motzkin Excursions with Catastrophes and Stacked Directed Animals

Formalizes the main recursive bijection (`thm:bijection`) of Florian Schager and Michael Wallner,
*A Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
Catastrophes* (`arXiv:2406.16417v2`, Section 3), between `MotzkinCatExcursion n` and
`StackedPyramid (n + 1)` / `StackedDirectedAnimal (n + 1)`, together with the pointwise
`cumCatSize`, `minimalDimers`, `minMinimalCol`, `seStepCount`, and `heapWidth` bounds needed for
width asymptotics, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16417

/-! ### Generic Catastrophe-Meander Transport and Altitude Helpers -/

private theorem altitude_eq_of_nextAlt? {S : Finset ℤ} {n j l : ℕ} (w : CatMeander S n j l)
    (h : Fin (n + 1) → ℕ) (h0 : h 0 = j)
    (hs : ∀ i : Fin n, (w.step i).nextAlt? (h i.castSucc) = some (h i.succ))
    (t : Fin (n + 1)) : w.altitude t = h t := by
  refine Fin.induction (by rw [w.altitude_zero, h0]) (fun i ih ↦ ?_) t
  have h1 := w.nextAlt?_altitude_castSucc i
  rw [ih, hs i, Option.some.injEq] at h1
  exact h1.symm

private theorem altitude_snoc {S : Finset ℤ} {n j k l : ℕ} (w : CatMeander S n j k)
    (st : CatStep S) (hst : st.nextAlt? k = some l) (t : Fin (n + 2)) :
    (w.snoc st hst).altitude t =
      if h : t.1 ≤ n then w.altitude ⟨t.1, Nat.lt_succ_of_le h⟩ else l := by
  refine altitude_eq_of_nextAlt? (w.snoc st hst)
    (fun t : Fin (n + 2) ↦
      if h : t.1 ≤ n then w.altitude ⟨t.1, Nat.lt_succ_of_le h⟩ else l)
    (by
      rw [dite_eq_left (by simp)]
      exact (congrArg w.altitude (Fin.ext (by simp))).trans w.altitude_zero)
    (fun i ↦ ?_) t
  by_cases hi : i.1 < n
  · have h1 : i.castSucc.1 ≤ n := Nat.le_of_lt hi
    have h2 : i.succ.1 ≤ n := hi
    have hstep : (w.snoc st hst).step i = w.step ⟨i.1, hi⟩ := by
      conv_lhs => rw [show i = (⟨i.1, hi⟩ : Fin n).castSucc from Fin.ext rfl]
      exact CatMeander.step_snoc_castSucc w st hst ⟨i.1, hi⟩
    rw [dite_eq_left h1, dite_eq_left h2, hstep,
      show (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (n + 1)) =
        (⟨i.1, hi⟩ : Fin n).castSucc from Fin.ext rfl,
      show (⟨i.succ.1, Nat.lt_succ_of_le h2⟩ : Fin (n + 1)) =
        (⟨i.1, hi⟩ : Fin n).succ from Fin.ext rfl]
    exact w.nextAlt?_altitude_castSucc ⟨i.1, hi⟩
  · have hin : i.1 = n := by have := i.2; omega
    have h1 : i.castSucc.1 ≤ n := by simp [hin]
    have h2 : ¬ i.succ.1 ≤ n := by simp [hin]
    have hstep : (w.snoc st hst).step i = st := by
      rw [show i = Fin.last n from Fin.ext hin, CatMeander.step_snoc_last]
    rw [dite_eq_left h1, dite_eq_right h2, hstep,
      show (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (n + 1)) = Fin.last n from
        Fin.ext (by simp [hin]),
      w.altitude_last]
    exact hst

private theorem altitude_appendCast {S : Finset ℤ} {m n r j k l : ℕ} (hr : m + n = r)
    (w₁ : CatMeander S m j k) (w₂ : CatMeander S n k l) (t : Fin (r + 1)) :
    (CatMeander.appendCast hr w₁ w₂).altitude t =
      if h : t.1 ≤ m then w₁.altitude ⟨t.1, Nat.lt_succ_of_le h⟩
      else w₂.altitude ⟨t.1 - m, by have := t.2; omega⟩ := by
  refine altitude_eq_of_nextAlt? (CatMeander.appendCast hr w₁ w₂)
    (fun t : Fin (r + 1) ↦
      if h : t.1 ≤ m then w₁.altitude ⟨t.1, Nat.lt_succ_of_le h⟩
      else w₂.altitude ⟨t.1 - m, by have := t.2; omega⟩)
    (by
      rw [dite_eq_left (by simp)]
      exact (congrArg w₁.altitude (Fin.ext (by simp))).trans w₁.altitude_zero)
    (fun i ↦ ?_) t
  rw [CatMeander.step_appendCast]; by_cases hlt : i.1 < m
  · rw [dite_eq_left hlt]
    have h1 : i.castSucc.1 ≤ m := Nat.le_of_lt hlt
    have h2 : i.succ.1 ≤ m := hlt
    rw [dite_eq_left h1, dite_eq_left h2,
      show (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (m + 1)) =
        (⟨i.1, hlt⟩ : Fin m).castSucc from Fin.ext rfl,
      show (⟨i.succ.1, Nat.lt_succ_of_le h2⟩ : Fin (m + 1)) =
        (⟨i.1, hlt⟩ : Fin m).succ from Fin.ext rfl]
    exact w₁.nextAlt?_altitude_castSucc ⟨i.1, hlt⟩
  · rw [dite_eq_right hlt]
    have h2 : ¬ i.succ.1 ≤ m := by simp; omega
    rw [dite_eq_right h2]
    let idx : Fin n := ⟨i.1 - m, by have := i.2; omega⟩
    have hst := w₂.nextAlt?_altitude_castSucc idx
    have e3 : w₂.altitude idx.succ = w₂.altitude ⟨i.succ.1 - m, by have := i.2; omega⟩ :=
      congrArg w₂.altitude (Fin.ext (by simp [idx]; omega))
    by_cases heq : i.1 = m
    · have h1 : i.castSucc.1 ≤ m := by simp [heq]
      rw [dite_eq_left h1,
        show (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (m + 1)) = Fin.last m from
          Fin.ext (by simp [heq]),
        w₁.altitude_last]
      rwa [show idx.castSucc = 0 from Fin.ext (by simp [idx, heq]), w₂.altitude_zero, e3] at hst
    · have h1 : ¬ i.castSucc.1 ≤ m := by simp; omega
      rw [dite_eq_right h1,
        show (⟨i.castSucc.1 - m, by have := i.2; omega⟩ : Fin (n + 1)) = idx.castSucc from
          Fin.ext (by simp [idx])]
      rwa [e3] at hst

private theorem altitude_takeAt {S : Finset ℤ} {n j l k : ℕ} (w : CatMeander S n j l)
    (m : Fin (n + 1)) (hk : w.altitude m = k) (t : Fin (m.1 + 1)) :
    (w.takeAt m hk).altitude t = w.altitude ⟨t.1, by have := t.2; have := m.2; omega⟩ := by
  refine altitude_eq_of_nextAlt? (w.takeAt m hk)
    (fun t : Fin (m.1 + 1) ↦ w.altitude ⟨t.1, by have := t.2; have := m.2; omega⟩)
    ((congrArg w.altitude (Fin.ext (by simp))).trans w.altitude_zero) (fun i ↦ ?_) t
  rw [CatMeander.step_takeAt]
  exact w.nextAlt?_altitude_castSucc ⟨i.1, by have := i.2; have := m.2; omega⟩

private theorem altitude_dropAtCast {S : Finset ℤ} {n r j k l : ℕ} (w : CatMeander S n j l)
    (m : Fin (n + 1)) (hlen : n - m.1 = r) (hk : w.altitude m = k) (t : Fin (r + 1)) :
    (w.dropAtCast m hlen hk).altitude t =
      w.altitude ⟨m.1 + t.1, by have := t.2; omega⟩ := by
  refine altitude_eq_of_nextAlt? (w.dropAtCast m hlen hk)
    (fun t : Fin (r + 1) ↦ w.altitude ⟨m.1 + t.1, by have := t.2; omega⟩)
    (by rw [show (⟨m.1 + (0 : Fin (r + 1)).1, _⟩ : Fin (n + 1)) = m from Fin.ext (by simp), hk])
    (fun i ↦ ?_) t
  rw [CatMeander.step_dropAtCast,
    show (⟨m.1 + i.succ.1, _⟩ : Fin (n + 1)) =
      (⟨m.1 + i.1, by have := i.2; omega⟩ : Fin n).succ from Fin.ext (by dsimp; omega)]
  exact w.nextAlt?_altitude_castSucc ⟨m.1 + i.1, by have := i.2; omega⟩

private theorem appendCast_takeAt_dropAtCast {S : Finset ℤ} {n r j k l : ℕ}
    (w : CatMeander S n j l) (m : Fin (n + 1)) (hlen : n - m.1 = r) (hk : w.altitude m = k)
    (hr : m.1 + r = n) :
    CatMeander.appendCast hr (w.takeAt m hk) (w.dropAtCast m hlen hk) = w := by
  apply CatMeander.step_injective; ext i; rw [CatMeander.step_appendCast]
  split_ifs with hi
  · simp
  · rw [CatMeander.step_dropAtCast]; congr 1; exact Fin.ext (by simp; omega)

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

@[simp] private theorem castMeander_castMeander {S : Finset ℤ} {a b c j l : ℕ} (h1 : a = b)
    (h2 : b = c) (w : CatMeander S a j l) :
    castMeander h2 (castMeander h1 w) = castMeander (h1.trans h2) w := by
  subst h1 h2; simp [castMeander_rfl]

private theorem horizCatCount_castMeander {m n j l : ℕ} (h : m = n)
    (w : MotzkinCatMeander m j l) : horizCatCount (castMeander h w) = horizCatCount w := by
  subst h; rw [castMeander_rfl]

private theorem hasOnlyHorizCat_castMeander {S : Finset ℤ} {m n j l : ℕ} (h : m = n)
    (w : CatMeander S m j l) : (castMeander h w).HasOnlyHorizCat ↔ w.HasOnlyHorizCat := by
  subst h; rw [castMeander_rfl]

private theorem endsWithCatOrNil_castMeander {S : Finset ℤ} {m n j l : ℕ} (h : m = n)
    (w : CatMeander S m j l) : (castMeander h w).EndsWithCatOrNil ↔ w.EndsWithCatOrNil := by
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

private theorem hasOnlyHorizCat_appendCast {S : Finset ℤ} {m n r j k l : ℕ} (hr : m + n = r)
    (w₁ : CatMeander S m j k) (w₂ : CatMeander S n k l) :
    (CatMeander.appendCast hr w₁ w₂).HasOnlyHorizCat ↔
      w₁.HasOnlyHorizCat ∧ w₂.HasOnlyHorizCat := by
  subst hr; simp only [CatMeander.hasOnlyHorizCat_iff, CatMeander.step_appendCast]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [i.2] using h ⟨i.1, by omega⟩, fun i ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ i ↦ by
      split_ifs with hi
      · exact h₁ ⟨i.1, hi⟩
      · exact h₂ ⟨i.1 - m, by have := i.2; omega⟩⟩
  have hi := h ⟨m + i.1, by omega⟩
  have hnot : ¬ m + i.1 < m := by omega
  simpa [hnot, Fin.eta] using hi

private theorem endsWithCatOrNil_appendCast_succ {S : Finset ℤ} {m n r j k l : ℕ}
    (hr : m + (n + 1) = r) (w₁ : CatMeander S m j k) (w₂ : CatMeander S (n + 1) k l) :
    (CatMeander.appendCast hr w₁ w₂).EndsWithCatOrNil ↔ w₂.EndsWithCatOrNil := by
  subst hr
  rw [CatMeander.endsWithCatOrNil_succ_iff, CatMeander.endsWithCatOrNil_succ_iff,
    CatMeander.step_appendCast]
  split_ifs with hlt
  · simp at hlt
  · exact iff_of_eq <| congrArg CatStep.IsCat <| congrArg w₂.step <| Fin.ext <| by dsimp; omega

/-! ### 1. First Non-Horizontal Catastrophe and Prefix Horizontal-Catastrophe Count -/

/-- Index of the first non-horizontal catastrophe step `cat ℓ` (`1 ≤ ℓ`) in a
`MotzkinCatMeander`, or `none` if all catastrophes occur at height `0`. -/
def firstNonHorizCatOpt {n j l : ℕ} : MotzkinCatMeander n j l → Option (Fin n)
  | .nil _ => none
  | .cons st _ tail =>
    if ¬ st.IsRegOrHorizCat then some 0 else (firstNonHorizCatOpt tail).map Fin.succ

theorem firstNonHorizCatOpt_def {n j l : ℕ} (w : MotzkinCatMeander n j l) :
    firstNonHorizCatOpt w = match w with
      | .nil _ => none
      | .cons st _ tail =>
        if ¬ st.IsRegOrHorizCat then some 0 else (firstNonHorizCatOpt tail).map Fin.succ := by
  cases w <;> rfl

/-- Specification of `firstNonHorizCatOpt`: it returns `none` iff `w.HasOnlyHorizCat`, and when
it returns `some p`, all steps before `p` satisfy `IsRegOrHorizCat` while `w.step p = .cat ℓ`
for some `ℓ ≥ 1` with `w.altitude p.castSucc = ℓ` and `w.altitude p.succ = 0`. -/
theorem firstNonHorizCatOpt_spec {n j l : ℕ} (w : MotzkinCatMeander n j l) :
    (firstNonHorizCatOpt w = none ↔ w.HasOnlyHorizCat) ∧
      ∀ p : Fin n, firstNonHorizCatOpt w = some p →
        (∀ i : Fin n, i < p → (w.step i).IsRegOrHorizCat) ∧
          ∃ ℓ : ℕ, 1 ≤ ℓ ∧ w.step p = .cat ℓ ∧
            w.altitude p.castSucc = ℓ ∧ w.altitude p.succ = 0 := by
  induction w with
  | nil _ => simp [firstNonHorizCatOpt_def]
  | cons st hst tail ih =>
    rcases ih with ⟨hnone, hsome⟩; rw [firstNonHorizCatOpt_def]; dsimp only
    by_cases hok : st.IsRegOrHorizCat
    · simp only [hok, not_true_eq_false, ↓reduceIte]
      refine ⟨by simp [hok, hnone], fun p hp ↦ ?_⟩
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨hpre, ℓ, hpos, hstep, halt_c, halt_s⟩ := hsome r hr
      exact ⟨Fin.cases (fun _ ↦ by rw [CatMeander.step_cons_zero]; exact hok)
          (fun i hi ↦ by
            rw [CatMeander.step_cons_succ]; exact hpre i (Fin.succ_lt_succ_iff.mp hi)),
        ℓ, hpos, by rw [CatMeander.step_cons_succ]; exact hstep,
        by rw [← Fin.succ_castSucc, CatMeander.altitude_cons_succ]; exact halt_c,
        by rw [CatMeander.altitude_cons_succ]; exact halt_s⟩
    · simp only [hok, not_false_eq_true, ↓reduceIte]
      refine ⟨by simp [hok], fun p hp ↦ ?_⟩
      obtain rfl : p = 0 := (Option.some.inj hp).symm
      cases st with
      | reg s hs => exact False.elim (hok (CatStep.isRegOrHorizCat_reg s hs))
      | cat ℓ =>
        have hpos : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 ↦ hok (by simp [h0])
        obtain ⟨rfl, rfl⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hst
        exact ⟨fun i hi ↦ False.elim (Fin.not_lt_zero i hi), ℓ, hpos,
          CatMeander.step_cons_zero _ _ _,
          by rw [Fin.castSucc_zero, CatMeander.altitude_zero],
          by rw [CatMeander.altitude_cons_succ, CatMeander.altitude_zero]⟩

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

/-- Count of horizontal catastrophe steps `.cat 0` strictly before any non-horizontal
catastrophe in `w : MotzkinCatExcursion n`. -/
def preHorizCatCount {n : ℕ} (w : MotzkinCatExcursion n) : ℕ :=
  match firstNonHorizCatOpt w with
  | none => horizCatCount w
  | some p => (Finset.univ.filter fun i : Fin n ↦ i < p ∧ w.step i = .cat 0).card

theorem preHorizCatCount_def {n : ℕ} (w : MotzkinCatExcursion n) :
    preHorizCatCount w = match firstNonHorizCatOpt w with
      | none => horizCatCount w
      | some p => (Finset.univ.filter fun i : Fin n ↦ i < p ∧ w.step i = .cat 0).card := by rfl

@[simp] theorem preHorizCatCount_of_hasOnlyHorizCat {n : ℕ} {w : MotzkinCatExcursion n}
    (hw : w.HasOnlyHorizCat) : preHorizCatCount w = horizCatCount w := by
  rw [preHorizCatCount_def, (firstNonHorizCatOpt_spec w).1.mpr hw]

theorem preHorizCatCount_of_firstNonHorizCatOpt_eq_some {n : ℕ} {w : MotzkinCatExcursion n}
    {p : Fin n} (hp : firstNonHorizCatOpt w = some p) :
    preHorizCatCount w = (Finset.univ.filter fun i : Fin n ↦ i < p ∧ w.step i = .cat 0).card := by
  rw [preHorizCatCount_def, hp]

private theorem preHorizCatCount_le_horizCatCount {n : ℕ} (w : MotzkinCatExcursion n) :
    preHorizCatCount w ≤ horizCatCount w := by
  cases hfc : firstNonHorizCatOpt w with
  | none =>
    rw [preHorizCatCount_of_hasOnlyHorizCat ((firstNonHorizCatOpt_spec w).1.mp hfc)]
  | some p =>
    rw [preHorizCatCount_of_firstNonHorizCatOpt_eq_some hfc, horizCatCount_def]
    exact Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩

private theorem preHorizCatCount_appendCast_of_hasOnlyHorizCat {m k n : ℕ} (h : m + k = n)
    {w₁ : MotzkinCatExcursion m} (hw₁ : w₁.HasOnlyHorizCat) (w₂ : MotzkinCatExcursion k) :
    preHorizCatCount (CatMeander.appendCast h w₁ w₂) = horizCatCount w₁ + preHorizCatCount w₂ := by
  subst h; set w := CatMeander.appendCast rfl w₁ w₂
  cases hfc : firstNonHorizCatOpt w₂ with
  | none =>
    have hw₂ : w₂.HasOnlyHorizCat := (firstNonHorizCatOpt_spec w₂).1.mp hfc
    have hw : w.HasOnlyHorizCat := (hasOnlyHorizCat_appendCast rfl w₁ w₂).mpr ⟨hw₁, hw₂⟩
    rw [preHorizCatCount_of_hasOnlyHorizCat hw, preHorizCatCount_of_hasOnlyHorizCat hw₂,
      horizCatCount_appendCast]
  | some q =>
    obtain ⟨hqpre, ℓ, hpos, hqstep, _, _⟩ := (firstNonHorizCatOpt_spec w₂).2 q hfc
    let p : Fin (m + k) := ⟨m + q.1, by omega⟩
    have hpre : ∀ i : Fin (m + k), i < p → (w.step i).IsRegOrHorizCat := fun i hi ↦ by
      rw [CatMeander.step_appendCast]; split_ifs with hm
      · exact (CatMeander.hasOnlyHorizCat_iff w₁).mp hw₁ ⟨i.1, hm⟩
      · rw [Fin.lt_def] at hi; dsimp [p] at hi
        exact hqpre ⟨i.1 - m, by have := i.2; omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    have hpnot : ¬ (w.step p).IsRegOrHorizCat := by
      rw [CatMeander.step_appendCast, dite_eq_right (show ¬ (m + q.1 < m) by omega),
        show (⟨m + q.1 - m, _⟩ : Fin k) = q from Fin.ext (by simp), hqstep,
        CatStep.isRegOrHorizCat_cat]
      omega
    have hfcw : firstNonHorizCatOpt w = some p := firstNonHorizCatOpt_eq_some_of_lt hpre hpnot
    rw [preHorizCatCount_of_firstNonHorizCatOpt_eq_some hfcw,
      preHorizCatCount_of_firstNonHorizCatOpt_eq_some hfc, horizCatCount_def,
      Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    · have hi : Fin.castAdd k i < p := Fin.lt_def.mpr (by dsimp [p]; omega)
      have hst : w.step (Fin.castAdd k i) = w₁.step i := by
        simp [w, CatMeander.step_appendCast, i.2]
      rw [hst, if_congr (and_iff_right hi) rfl rfl]
    · have hlt : Fin.natAdd m i < p ↔ i < q := Fin.lt_def.trans (by dsimp [p]; omega)
      have hst : w.step (Fin.natAdd m i) = w₂.step i := by
        have hnot : ¬ m + i.1 < m := by omega
        simp [w, CatMeander.step_appendCast, hnot, Fin.eta]
      rw [hst, if_congr (and_congr_left fun _ ↦ hlt) rfl rfl]

/-! ### 2. Altitude Shift, Last-Zero-Visit Splitting, and `catAtEndShiftEquiv` -/

private theorem hasNoCat_of_hasOnlyHorizCat_of_altitude_pos {n j l : ℕ}
    {u : MotzkinCatMeander n j l} (hhor : u.HasOnlyHorizCat)
    (halt : ∀ t : Fin (n + 1), 1 ≤ u.altitude t) : u.HasNoCat := by
  rw [CatMeander.hasNoCat_iff]; intro i
  have hro := (CatMeander.hasOnlyHorizCat_iff u).mp hhor i
  cases h : u.step i with
  | reg _ _ => simp
  | cat c =>
    exfalso; have hna := u.nextAlt?_altitude_castSucc i
    rw [h, CatStep.nextAlt?_cat_eq_some_iff] at hna
    have := halt i.succ; omega

private theorem nextAlt?_shift_add {j k : ℕ} (s : ℕ) {st : MotzkinCatStep} (hreg : st.IsReg)
    (hst : st.nextAlt? j = some k) : st.nextAlt? (j + s) = some (k + s) := by
  cases st with
  | reg c hc =>
    rw [CatStep.nextAlt?_reg] at hst ⊢
    by_cases h0 : 0 ≤ (j : ℤ) + c
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hst
      simp only [show 0 ≤ ((j + s : ℕ) : ℤ) + c by omega, ↓reduceIte, Option.some.injEq]
      omega
    · simp only [h0, ↓reduceIte] at hst; simp at hst
  | cat _ => exact False.elim (CatStep.isReg_cat _ hreg)

private theorem nextAlt?_shift_sub {j k s : ℕ} {st : MotzkinCatStep} (hreg : st.IsReg)
    (hj : s ≤ j) (hk : s ≤ k) (hst : st.nextAlt? j = some k) :
    st.nextAlt? (j - s) = some (k - s) := by
  cases st with
  | reg c hc =>
    rw [CatStep.nextAlt?_reg] at hst ⊢
    by_cases h0 : 0 ≤ (j : ℤ) + c
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hst
      simp only [show 0 ≤ ((j - s : ℕ) : ℤ) + c by omega, ↓reduceIte, Option.some.injEq]
      omega
    · simp only [h0, ↓reduceIte] at hst; simp at hst
  | cat _ => exact False.elim (CatStep.isReg_cat _ hreg)

/-- Vertical altitude-shift equivalence for catastrophe-free Motzkin meanders, preserving
steps and `seStepCount`. -/
def shiftUpMeanderEquiv (r s j l : ℕ) :
    { v : MotzkinCatMeander r j l // v.HasNoCat } ≃
      { u : MotzkinCatMeander r (j + s) (l + s) // u.HasNoCat ∧ ∀ t, s ≤ u.altitude t } where
  toFun v :=
    let u := CatMeander.ofSteps (fun i ↦ v.1.step i) (fun t ↦ v.1.altitude t + s)
      (by simp) (by simp) fun i ↦
        nextAlt?_shift_add s ((CatMeander.hasNoCat_iff v.1).mp v.2 i)
          (v.1.nextAlt?_altitude_castSucc i)
    ⟨u, (CatMeander.hasNoCat_iff u).mpr fun i ↦ by
        rw [CatMeander.step_ofSteps]; exact (CatMeander.hasNoCat_iff v.1).mp v.2 i,
      fun t ↦ by rw [CatMeander.altitude_ofSteps]; omega⟩
  invFun u :=
    let v := CatMeander.ofSteps (fun i ↦ u.1.step i) (fun t ↦ u.1.altitude t - s)
      (by simp) (by simp) fun i ↦
        nextAlt?_shift_sub ((CatMeander.hasNoCat_iff u.1).mp u.2.1 i)
          (u.2.2 i.castSucc) (u.2.2 i.succ) (u.1.nextAlt?_altitude_castSucc i)
    ⟨v, (CatMeander.hasNoCat_iff v).mpr fun i ↦ by
        rw [CatMeander.step_ofSteps]; exact (CatMeander.hasNoCat_iff u.1).mp u.2.1 i⟩
  left_inv v := Subtype.ext (CatMeander.step_injective (funext fun i ↦ by simp))
  right_inv u := Subtype.ext (CatMeander.step_injective (funext fun i ↦ by simp))

@[simp] theorem step_shiftUpMeanderEquiv {r s j l : ℕ}
    (v : { v : MotzkinCatMeander r j l // v.HasNoCat }) (i : Fin r) :
    (shiftUpMeanderEquiv r s j l v).1.step i = v.1.step i := by
  change (CatMeander.ofSteps _ _ _ _ _).step i = _; simp

@[simp] theorem step_symm_shiftUpMeanderEquiv {r s j l : ℕ}
    (u : { u : MotzkinCatMeander r (j + s) (l + s) // u.HasNoCat ∧ ∀ t, s ≤ u.altitude t })
    (i : Fin r) : ((shiftUpMeanderEquiv r s j l).symm u).1.step i = u.1.step i := by
  change (CatMeander.ofSteps _ _ _ _ _).step i = _; simp

theorem seStepCount_shiftUpMeanderEquiv (r s j l : ℕ)
    (v : { v : MotzkinCatMeander r j l // v.HasNoCat }) :
    (shiftUpMeanderEquiv r s j l v).1.seStepCount = v.1.seStepCount := by
  simp [CatMeander.seStepCount_def]

theorem seStepCount_symm_shiftUpMeanderEquiv (r s j l : ℕ)
    (u : { u : MotzkinCatMeander r (j + s) (l + s) // u.HasNoCat ∧ ∀ t, s ≤ u.altitude t }) :
    ((shiftUpMeanderEquiv r s j l).symm u).1.seStepCount = u.1.seStepCount := by
  simp [CatMeander.seStepCount_def]

private def lastZeroVisitIdx {m l : ℕ} (u : MotzkinCatMeander m 0 (l + 1)) : Fin m :=
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun t ↦ u.altitude t = 0
  have h0 : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.altitude_zero⟩
  let tMax := S.max' ⟨0, h0⟩
  have hlt : tMax.1 < m := by
    have hne : tMax ≠ Fin.last m := fun heq ↦ by
      have hmem : u.altitude tMax = 0 := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2
      rw [heq, u.altitude_last] at hmem; omega
    have hle : tMax.1 ≤ m := Nat.le_of_lt_succ tMax.2
    have hne1 : tMax.1 ≠ m := fun h ↦ hne (Fin.ext h)
    omega
  ⟨tMax.1, hlt⟩

private theorem lastZeroVisitIdx_spec {m l : ℕ} (u : MotzkinCatMeander m 0 (l + 1))
    (hhor : u.HasOnlyHorizCat) :
    let a := lastZeroVisitIdx u
    u.altitude a.castSucc = 0 ∧ u.step a = .reg 1 (by simp) ∧ u.altitude a.succ = 1 ∧
      ∀ t : Fin (m + 1), a.1 < t.1 → 1 ≤ u.altitude t := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun t ↦ u.altitude t = 0
  have h0 : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.altitude_zero⟩
  set tMax := S.max' ⟨0, h0⟩
  set a := lastZeroVisitIdx u
  have ha_eq : a.castSucc = tMax := Fin.ext rfl
  have ha0 : u.altitude a.castSucc = 0 :=
    ha_eq ▸ (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2
  have hpos : ∀ t : Fin (m + 1), a.1 < t.1 → 1 ≤ u.altitude t := fun t ht ↦ by
    by_contra hlt; have ht0 : u.altitude t = 0 := by omega
    have hle := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0⟩)
    change t ≤ tMax at hle; rw [← ha_eq, Fin.le_def] at hle; simp at hle; omega
  have ha_succ_pos : 1 ≤ u.altitude a.succ := hpos a.succ (by simp)
  have hna := u.nextAlt?_altitude_castSucc a
  rw [ha0] at hna
  have hstep : u.step a = .reg 1 (by simp) := by
    have hro := (CatMeander.hasOnlyHorizCat_iff u).mp hhor a
    cases h : u.step a with
    | cat c =>
      rw [h, CatStep.isRegOrHorizCat_cat] at hro; subst hro
      rw [h, CatStep.nextAlt?_cat_eq_some_iff] at hna; omega
    | reg s hs =>
      rw [h] at hna; rcases (mem_motzkinStepSet s).mp hs with rfl | rfl | rfl
      · simp at hna
      · simp at hna; omega
      · rfl
  have ha1 : u.altitude a.succ = 1 := by rw [hstep] at hna; simp at hna; exact hna.symm
  exact ⟨ha0, hstep, ha1, hpos⟩

private theorem lastZeroVisitIdx_eq {m l : ℕ} {u : MotzkinCatMeander m 0 (l + 1)} {a : Fin m}
    (ha0 : u.altitude a.castSucc = 0) (hpos : ∀ t : Fin (m + 1), a.1 < t.1 → 1 ≤ u.altitude t) :
    lastZeroVisitIdx u = a := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun t ↦ u.altitude t = 0
  have h0 : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.altitude_zero⟩
  have hmax : S.max' ⟨0, h0⟩ = a.castSucc :=
    le_antisymm (Finset.max'_le S ⟨0, h0⟩ _ fun t ht ↦ by
      rw [Fin.le_def]; by_contra hgt
      have := hpos t (by simp at hgt; omega)
      have := (Finset.mem_filter.mp ht).2; omega)
      (Finset.le_max' S a.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩))
  exact Fin.ext (by change (S.max' ⟨0, h0⟩).1 = a.1; rw [hmax]; rfl)

private def lastZeroMeanderToFun (m l : ℕ)
    (u : { u : MotzkinCatMeander m 0 (l + 1) // u.HasOnlyHorizCat }) :
    Σ r₀ : Fin m, { ek : MotzkinCatExcursion r₀.1 // ek.HasOnlyHorizCat } ×
      { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat } :=
  let r₀ := lastZeroVisitIdx u.1
  have hsp := lastZeroVisitIdx_spec u.1 u.2
  let ek := u.1.takeAt r₀.castSucc hsp.1
  have hek : ek.HasOnlyHorizCat := (CatMeander.hasOnlyHorizCat_iff ek).mpr fun i ↦ by
    rw [CatMeander.step_takeAt]; exact (CatMeander.hasOnlyHorizCat_iff u.1).mp u.2 _
  let u_up := u.1.dropAtCast r₀.succ (by have := r₀.2; simp; omega) hsp.2.2.1
  have hu_up_hor : u_up.HasOnlyHorizCat := (CatMeander.hasOnlyHorizCat_iff u_up).mpr fun i ↦ by
    rw [CatMeander.step_dropAtCast]; exact (CatMeander.hasOnlyHorizCat_iff u.1).mp u.2 _
  have hu_up_alt : ∀ t : Fin (m - 1 - r₀.1 + 1), 1 ≤ u_up.altitude t := fun t ↦ by
    rw [altitude_dropAtCast]; exact hsp.2.2.2 _ (show r₀.1 < r₀.succ.1 + t.1 by simp; omega)
  have hu_up_no : u_up.HasNoCat := hasNoCat_of_hasOnlyHorizCat_of_altitude_pos hu_up_hor hu_up_alt
  ⟨r₀, ⟨ek, hek⟩,
    (shiftUpMeanderEquiv (m - 1 - r₀.1) 1 0 l).symm
      ⟨u_up, hu_up_no, fun t ↦ by simpa using hu_up_alt t⟩⟩

private def lastZeroMeanderInvFun (m l : ℕ)
    (x : Σ r₀ : Fin m, { ek : MotzkinCatExcursion r₀.1 // ek.HasOnlyHorizCat } ×
      { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat }) :
    { u : MotzkinCatMeander m 0 (l + 1) // u.HasOnlyHorizCat } :=
  let ⟨r₀, ⟨ek, hek⟩, v⟩ := x
  let u_up := (shiftUpMeanderEquiv (m - 1 - r₀.1) 1 0 l v).1
  let u := CatMeander.appendCast (show (r₀.1 + 1) + (m - 1 - r₀.1) = m by have := r₀.2; omega)
    (ek.snoc (.reg 1 (by simp)) (by simp)) u_up
  have hu : u.HasOnlyHorizCat := (hasOnlyHorizCat_appendCast _ _ _).mpr
    ⟨(CatMeander.hasOnlyHorizCat_snoc _ _ _).mpr ⟨hek, by simp⟩,
      hasOnlyHorizCat_of_hasNoCat (shiftUpMeanderEquiv (m - 1 - r₀.1) 1 0 l v).2.1⟩
  ⟨u, hu⟩

/-- Last-zero-visit splitting equivalence for horizontal-catastrophe Motzkin meanders ending at
positive altitude `l + 1`. -/
def lastZeroMeanderEquiv (m l : ℕ) :
    { u : MotzkinCatMeander m 0 (l + 1) // u.HasOnlyHorizCat } ≃
      Σ r₀ : Fin m, { ek : MotzkinCatExcursion r₀.1 // ek.HasOnlyHorizCat } ×
        { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat } where
  toFun := lastZeroMeanderToFun m l
  invFun := lastZeroMeanderInvFun m l
  left_inv u := Subtype.ext <| CatMeander.step_injective <| funext fun i ↦ by
    dsimp only [lastZeroMeanderToFun, lastZeroMeanderInvFun]
    set r₀ := lastZeroVisitIdx u.1
    have hsp := lastZeroVisitIdx_spec u.1 u.2
    rw [CatMeander.step_appendCast]; by_cases hi : i.1 < r₀.1 + 1
    · rw [dite_eq_left hi]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · rw [show (⟨i.1, hi⟩ : Fin (r₀.1 + 1)) = (⟨i.1, hlt⟩ : Fin r₀.1).castSucc from rfl,
          CatMeander.step_snoc_castSucc, CatMeander.step_takeAt]
      · rw [show (⟨i.1, hi⟩ : Fin (r₀.1 + 1)) = Fin.last r₀.1 from Fin.ext heq,
          CatMeander.step_snoc_last, ← hsp.2.1]
        exact congrArg u.1.step (Fin.ext heq.symm)
    · rw [dite_eq_right hi, step_shiftUpMeanderEquiv, step_symm_shiftUpMeanderEquiv,
        CatMeander.step_dropAtCast]
      congr 1; exact Fin.ext (by simp; omega)
  right_inv := fun ⟨r₀, ⟨ek, hek⟩, v⟩ ↦ by
    dsimp only [lastZeroMeanderToFun, lastZeroMeanderInvFun]
    set u_up := (shiftUpMeanderEquiv (m - 1 - r₀.1) 1 0 l v).1
    set u := CatMeander.appendCast (show (r₀.1 + 1) + (m - 1 - r₀.1) = m by have := r₀.2; omega)
      (ek.snoc (.reg 1 (by simp)) (by simp)) u_up
    have hr₀_eq : lastZeroVisitIdx u = r₀ := lastZeroVisitIdx_eq
      (by dsimp only [u]; rw [altitude_appendCast, dite_eq_left (by simp), altitude_snoc,
            dite_eq_left (by simp)]; exact ek.altitude_last)
      fun t ht ↦ by
        dsimp only [u]; by_cases hle : t.1 ≤ r₀.1 + 1
        · rw [altitude_appendCast, dite_eq_left hle, altitude_snoc,
            dite_eq_right (by dsimp; omega)]
        · rw [altitude_appendCast, dite_eq_right hle]
          exact (shiftUpMeanderEquiv (m - 1 - r₀.1) 1 0 l v).2.2 _
    have hsplit : ∀ (r' : Fin m) (_ : r₀ = r') (ha0 : u.altitude r'.castSucc = 0)
        (ha1 : u.altitude r'.succ = 1) (hek' : (u.takeAt r'.castSucc ha0).HasOnlyHorizCat)
        (hno' : (u.dropAtCast r'.succ (by have := r'.2; simp; omega) ha1).HasNoCat)
        (hpos' : ∀ t, 1 ≤ (u.dropAtCast r'.succ (by have := r'.2; simp; omega) ha1).altitude t),
        (⟨r', ⟨u.takeAt r'.castSucc ha0, hek'⟩,
          (shiftUpMeanderEquiv (m - 1 - r'.1) 1 0 l).symm
            ⟨u.dropAtCast r'.succ (by have := r'.2; simp; omega) ha1, hno', hpos'⟩⟩ :
          Σ x : Fin m, { ek : MotzkinCatExcursion x.1 // ek.HasOnlyHorizCat } ×
            { v : MotzkinCatMeander (m - 1 - x.1) 0 l // v.HasNoCat }) =
          ⟨r₀, ⟨ek, hek⟩, v⟩ := by
      rintro _ rfl ha0 ha1 hek' hno' hpos'
      refine congrArg (Sigma.mk r₀) (Prod.ext (Subtype.ext (CatMeander.step_injective
        (funext fun i ↦ ?_))) ?_)
      · rw [CatMeander.step_takeAt]; dsimp only [u]
        have hi : i.1 < r₀.1 + 1 := Nat.lt_trans i.2 (Nat.lt_succ_self r₀.1)
        rw [CatMeander.step_appendCast, dite_eq_left hi,
          show (⟨i.1, hi⟩ : Fin (r₀.1 + 1)) = i.castSucc from rfl, CatMeander.step_snoc_castSucc]
      · suffices hsuff : (⟨u.dropAtCast r₀.succ (by have := r₀.2; simp; omega) ha1, hno', hpos'⟩ :
            { u' : MotzkinCatMeander (m - 1 - r₀.1) (0 + 1) (l + 1) //
              u'.HasNoCat ∧ ∀ t, 1 ≤ u'.altitude t }) =
            shiftUpMeanderEquiv (m - 1 - r₀.1) 1 0 l v by
          rw [hsuff, Equiv.symm_apply_apply]
        ext1; apply CatMeander.step_injective; ext i
        rw [CatMeander.step_dropAtCast]; dsimp only [u, u_up]
        have hnot : ¬ r₀.succ.1 + i.1 < r₀.1 + 1 := by simp; omega
        rw [CatMeander.step_appendCast, dite_eq_right hnot]
        simp only [step_shiftUpMeanderEquiv]
        congr 1; exact Fin.ext (by simp)
    set r' := lastZeroVisitIdx u
    have hr'_val : r'.1 = r₀.1 := congrArg Fin.val hr₀_eq
    have hr'_succ : r'.succ.1 = r₀.1 + 1 := by simp [hr'_val]
    have ha0 : u.altitude r'.castSucc = 0 := by
      have h : r' = r₀ := hr₀_eq
      rw [h]; dsimp only [u]; rw [altitude_appendCast, dite_eq_left (by simp), altitude_snoc,
        dite_eq_left (by simp)]
      exact (congrArg ek.altitude (Fin.ext (by simp))).trans ek.altitude_last
    have ha1 : u.altitude r'.succ = 1 := by
      have h : r' = r₀ := hr₀_eq
      rw [h]; dsimp only [u]; rw [altitude_appendCast, dite_eq_left (by simp), altitude_snoc,
        dite_eq_right (by dsimp; omega)]
    have hlen : m - r'.succ.1 = m - 1 - r'.1 := by simp; omega
    have hpos' : ∀ t : Fin (m - 1 - r'.1 + 1),
        1 ≤ (u.dropAtCast r'.succ hlen ha1).altitude t :=
      fun t ↦ by
        rw [altitude_dropAtCast]; dsimp only [u]; rw [altitude_appendCast]
        by_cases hle : r'.succ.1 + t.1 ≤ r₀.1 + 1
        · have ht0 : t.1 = 0 := by rw [hr'_succ] at hle; omega
          rw [dite_eq_left hle, altitude_snoc,
            dite_eq_right (by dsimp; have := hr'_val; omega)]
        · rw [dite_eq_right hle]
          exact (shiftUpMeanderEquiv (m - 1 - r₀.1) 1 0 l v).2.2 _
    have hno' : (u.dropAtCast r'.succ hlen ha1).HasNoCat :=
      (CatMeander.hasNoCat_iff _).mpr fun i ↦ by
        rw [CatMeander.step_dropAtCast]; dsimp only [u]
        rw [CatMeander.step_appendCast,
          dite_eq_right (show ¬ (r'.succ.1 + i.1 < r₀.1 + 1) by rw [hr'_succ]; omega),
          step_shiftUpMeanderEquiv]
        exact (CatMeander.hasNoCat_iff _).mp v.2 _
    exact hsplit r' hr₀_eq.symm ha0 ha1 _ hno' hpos'

theorem step_lastZeroMeanderEquiv_symm {m l : ℕ} (r₀ : Fin m)
    (ek : { ek : MotzkinCatExcursion r₀.1 // ek.HasOnlyHorizCat })
    (v : { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat }) :
    ((lastZeroMeanderEquiv m l).symm ⟨r₀, ek, v⟩).1 =
      CatMeander.appendCast (by have := r₀.2; omega)
        (ek.1.snoc (.reg 1 (by simp)) (by simp))
        (shiftUpMeanderEquiv (m - 1 - r₀.1) 1 0 l v).1 := by rfl

theorem seStepCount_lastZeroMeanderEquiv_symm {m l : ℕ} (r₀ : Fin m)
    (ek : { ek : MotzkinCatExcursion r₀.1 // ek.HasOnlyHorizCat })
    (v : { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat }) :
    ((lastZeroMeanderEquiv m l).symm ⟨r₀, ek, v⟩).1.seStepCount =
      ek.1.seStepCount + v.1.seStepCount := by
  rw [step_lastZeroMeanderEquiv_symm, seStepCount_appendCast, CatMeander.seStepCount_snoc,
    seStepCount_shiftUpMeanderEquiv, CatStep.seWeight_reg,
    ite_eq_right_iff.mpr (by omega), add_zero]

private def hasNoCatExcursionEquiv (m : ℕ) :
    { ek : MotzkinCatExcursion m // ek.HasNoCat } ≃ Excursion motzkinStepSet m :=
  (hasNoCatEquivMeanderAt motzkinStepSet m 0).trans
    (excursionEquivMeanderAtZero motzkinStepSet m).symm

private theorem hasNoCat_lastZeroMeanderEquiv_symm_iff {m l : ℕ}
    (x : Σ r₀ : Fin m, { ek : MotzkinCatExcursion r₀.1 // ek.HasOnlyHorizCat } ×
      { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat }) :
    ((lastZeroMeanderEquiv m l).symm x).1.HasNoCat ↔ x.2.1.1.HasNoCat := by
  rcases x with ⟨r₀, ek, v⟩
  rw [step_lastZeroMeanderEquiv_symm, CatMeander.hasNoCat_iff, CatMeander.hasNoCat_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h ⟨i.1, by have := i.2; have := r₀.2; omega⟩
    rw [CatMeander.step_appendCast, dite_eq_left (Nat.lt_trans i.2 (Nat.lt_succ_self _)),
      show (⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self _)⟩ : Fin (r₀.1 + 1)) =
        i.castSucc from rfl, CatMeander.step_snoc_castSucc] at hi
    exact hi
  · rw [CatMeander.step_appendCast]; by_cases hi : i.1 < r₀.1 + 1
    · rw [dite_eq_left hi]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · rw [show (⟨i.1, hi⟩ : Fin (r₀.1 + 1)) = (⟨i.1, hlt⟩ : Fin r₀.1).castSucc from rfl,
          CatMeander.step_snoc_castSucc]
        exact h _
      · rw [show (⟨i.1, hi⟩ : Fin (r₀.1 + 1)) = Fin.last r₀.1 from Fin.ext heq,
          CatMeander.step_snoc_last]
        simp
    · rw [dite_eq_right hi, step_shiftUpMeanderEquiv]
      exact (CatMeander.hasNoCat_iff _).mp v.2 ⟨i.1 - (r₀.1 + 1), by have := i.2; omega⟩

private def lastZeroNoCatEquiv (m l : ℕ) :
    { u : MotzkinCatMeander m 0 (l + 1) // u.HasNoCat } ≃
      Σ r₀ : Fin m, Excursion motzkinStepSet r₀.1 ×
        { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat } :=
  let e₀ : { u : MotzkinCatMeander m 0 (l + 1) // u.HasNoCat } ≃
      { u : { u : MotzkinCatMeander m 0 (l + 1) // u.HasOnlyHorizCat } // u.1.HasNoCat } :=
    ⟨fun u ↦ ⟨⟨u.1, hasOnlyHorizCat_of_hasNoCat u.2⟩, u.2⟩, fun u ↦ ⟨u.1.1, u.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₁ := Equiv.subtypeEquiv (lastZeroMeanderEquiv m l) fun u ↦
    by rw [← hasNoCat_lastZeroMeanderEquiv_symm_iff, Equiv.symm_apply_apply]
  let e₂ : { x : Σ r₀ : Fin m, { ek : MotzkinCatExcursion r₀.1 // ek.HasOnlyHorizCat } ×
      { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat } // x.2.1.1.HasNoCat } ≃
      Σ r₀ : Fin m, { ek : MotzkinCatExcursion r₀.1 // ek.HasNoCat } ×
        { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat } :=
    ⟨fun ⟨⟨r₀, ek, v⟩, h⟩ ↦ ⟨r₀, ⟨ek.1, h⟩, v⟩,
      fun ⟨r₀, ek, v⟩ ↦ ⟨⟨r₀, ⟨ek.1, hasOnlyHorizCat_of_hasNoCat ek.2⟩, v⟩, ek.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  ((e₀.trans e₁).trans e₂).trans
    (Equiv.sigmaCongrRight fun r₀ : Fin m ↦
      Equiv.prodCongr (hasNoCatExcursionEquiv r₀.1) (Equiv.refl _))

private theorem seStepCount_lastZeroNoCatEquiv_symm {m l : ℕ} (r₀ : Fin m)
    (q : Excursion motzkinStepSet r₀.1)
    (v : { v : MotzkinCatMeander (m - 1 - r₀.1) 0 l // v.HasNoCat }) :
    ((lastZeroNoCatEquiv m l).symm ⟨r₀, q, v⟩).1.seStepCount =
      ((hasNoCatEquivMeanderAt motzkinStepSet r₀.1 0).symm
        (excursionEquivMeanderAtZero motzkinStepSet r₀.1 q)).1.seStepCount + v.1.seStepCount := by
  let ek' := (hasNoCatExcursionEquiv r₀.1).symm q
  change ((lastZeroMeanderEquiv m l).symm
    ⟨r₀, ⟨ek'.1, hasOnlyHorizCat_of_hasNoCat ek'.2⟩, v⟩).1.seStepCount =
    ek'.1.seStepCount + v.1.seStepCount
  exact seStepCount_lastZeroMeanderEquiv_symm r₀ _ v

private theorem hasNoCat_horizCatExcursionDecompEquiv_symm_inl (m : ℕ)
    (e : Excursion motzkinStepSet (m + 1)) :
    ((horizCatExcursionDecompEquiv m).symm (Sum.inl e)).1.HasNoCat := by
  let T := { x : { w : MotzkinCatExcursion (m + 1) // w.HasOnlyHorizCat } // x.1.HasNoCat }
  let g : T → Excursion motzkinStepSet (m + 1) := fun x ↦
    match h : horizCatExcursionDecompEquiv m x.1 with
    | Sum.inl e₀ => e₀
    | Sum.inr ⟨k, e₀, w'⟩ => False.elim <| by
      have hx : x.1 = (horizCatExcursionDecompEquiv m).symm (Sum.inr ⟨k, e₀, w'⟩) :=
        (Equiv.eq_symm_apply (horizCatExcursionDecompEquiv m)).mpr h
      have hstep : x.1.1.step k = .cat 0 := by
        rw [hx, horizCatExcursionDecompEquiv_symm_inr, CatMeander.step_appendCast,
          dite_eq_left (Nat.lt_succ_self k.1),
          show (⟨k.1, Nat.lt_succ_self k.1⟩ : Fin (k.1 + 1)) = Fin.last k.1 from rfl,
          CatMeander.step_snoc_last]
      exact CatStep.isReg_cat 0 (hstep ▸ (CatMeander.hasNoCat_iff _).mp x.2 k)
  have hg_eq : ∀ x : T, Sum.inl (g x) = horizCatExcursionDecompEquiv m x.1 := fun x ↦ by
    dsimp only [g]
    split
    · next _ h => exact h.symm
    · next k e₀ w' h =>
      exfalso
      have hx : x.1 = (horizCatExcursionDecompEquiv m).symm (Sum.inr ⟨k, e₀, w'⟩) :=
        (Equiv.eq_symm_apply (horizCatExcursionDecompEquiv m)).mpr h
      have hstep : x.1.1.step k = .cat 0 := by
        rw [hx, horizCatExcursionDecompEquiv_symm_inr, CatMeander.step_appendCast,
          dite_eq_left (Nat.lt_succ_self k.1),
          show (⟨k.1, Nat.lt_succ_self k.1⟩ : Fin (k.1 + 1)) = Fin.last k.1 from rfl,
          CatMeander.step_snoc_last]
      exact CatStep.isReg_cat 0 (hstep ▸ (CatMeander.hasNoCat_iff _).mp x.2 k)
  have hg_inj : Function.Injective g := fun x₁ x₂ h12 ↦ Subtype.ext <|
    (horizCatExcursionDecompEquiv m).injective ((hg_eq x₁).symm.trans (by rw [h12, hg_eq x₂]))
  have hTeq : T ≃ Excursion motzkinStepSet (m + 1) :=
    { toFun := fun x ↦ hasNoCatExcursionEquiv (m + 1) ⟨x.1.1, x.2⟩
      invFun := fun b ↦ let u := (hasNoCatExcursionEquiv (m + 1)).symm b
        ⟨⟨u.1, hasOnlyHorizCat_of_hasNoCat u.2⟩, u.2⟩
      left_inv := fun ⟨⟨x, h1⟩, h2⟩ ↦ by
        have hl := congrArg Subtype.val ((hasNoCatExcursionEquiv (m + 1)).left_inv ⟨x, h2⟩)
        exact Subtype.ext (Subtype.ext hl)
      right_inv := fun b ↦ (hasNoCatExcursionEquiv (m + 1)).right_inv b }
  have hsurj := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, Fintype.card_congr hTeq⟩ |>.2
  obtain ⟨x, hx⟩ := hsurj e
  have h1 : horizCatExcursionDecompEquiv m x.1 = Sum.inl e := by rw [← hg_eq x, hx]
  have hdec : (horizCatExcursionDecompEquiv m).symm (Sum.inl e) = x.1 :=
    (Equiv.symm_apply_eq (horizCatExcursionDecompEquiv m)).mpr h1.symm
  rw [hdec]; exact x.2

private theorem horizCatCount_eq_zero_of_len_zero :
    ∀ {k : ℕ}, k = 0 → ∀ u : MotzkinCatExcursion k, horizCatCount u = 0
  | 0, _, u => by cases u; simp

private def horizCatCountSuccEquiv (r k : ℕ) :
    { d : MotzkinCatExcursion (r + 1) //
        d.HasOnlyHorizCat ∧ horizCatCount d = k + 2 ∧ d.EndsWithCatOrNil } ≃
      Σ r₀ : Fin r, Excursion motzkinStepSet r₀.1 ×
        { d' : MotzkinCatExcursion ((r - 1 - r₀.1) + 1) //
          d'.HasOnlyHorizCat ∧ horizCatCount d' = k + 1 ∧ d'.EndsWithCatOrNil } :=
  let P : { w : MotzkinCatExcursion (r + 1) // w.HasOnlyHorizCat } → Prop :=
    fun w ↦ horizCatCount w.1 = k + 2 ∧ w.1.EndsWithCatOrNil
  let Q : Excursion motzkinStepSet (r + 1) ⊕
      (Σ r₀ : Fin (r + 1), Excursion motzkinStepSet r₀.1 ×
        { w' : MotzkinCatExcursion (r - r₀.1) // w'.HasOnlyHorizCat }) → Prop
    | Sum.inl _ => False
    | Sum.inr ⟨r₀, _, d'⟩ => r₀.1 < r ∧ horizCatCount d'.1 = k + 1 ∧ d'.1.EndsWithCatOrNil
  have hPQ : ∀ y, P ((horizCatExcursionDecompEquiv r).symm y) ↔ Q y := by
    rintro (e | ⟨r₀, q, d'⟩)
    · refine ⟨fun h ↦ ?_, False.elim⟩
      have h0 : horizCatCount ((horizCatExcursionDecompEquiv r).symm (Sum.inl e)).1 = 0 :=
        horizCatCount_eq_zero_of_hasNoCat (hasNoCat_horizCatExcursionDecompEquiv_symm_inl r e)
      have h1 := h.1; omega
    · simp only [P, Q]
      have hcnt : horizCatCount ((horizCatExcursionDecompEquiv r).symm (Sum.inr ⟨r₀, q, d'⟩)).1 =
          horizCatCount d'.1 + 1 := by
        rw [horizCatExcursionDecompEquiv_symm_inr, horizCatCount_appendCast, horizCatCount_snoc,
          horizCatCount_eq_zero_of_hasNoCat
            ((hasNoCatEquivMeanderAt motzkinStepSet r₀.1 0).symm _).2]
        simp; omega
      rw [hcnt]
      refine ⟨fun ⟨hc, hend⟩ ↦ ?_, fun ⟨hr₀, hc, hend⟩ ↦ ⟨by omega, ?_⟩⟩
      · have hr₀_lt : r₀.1 < r := by
          by_contra hge; have hr₀_eq : r₀.1 = r := by have := r₀.2; omega
          have hnil := horizCatCount_eq_zero_of_len_zero (by omega : r - r₀.1 = 0) d'.1
          omega
        refine ⟨hr₀_lt, by omega, ?_⟩
        have hsub : r - r₀.1 = (r - 1 - r₀.1) + 1 := by omega
        have hend' := hend
        rw [horizCatExcursionDecompEquiv_symm_inr] at hend'
        have hstep_eq : CatMeander.appendCast (by have := r₀.2; omega)
            (((hasNoCatEquivMeanderAt motzkinStepSet r₀.1 0).symm
              (excursionEquivMeanderAtZero motzkinStepSet r₀.1 q)).1.snoc (.cat 0) (by simp))
            d'.1 = CatMeander.appendCast (show (r₀.1 + 1) + ((r - 1 - r₀.1) + 1) = r + 1 by omega)
              (((hasNoCatEquivMeanderAt motzkinStepSet r₀.1 0).symm
                (excursionEquivMeanderAtZero motzkinStepSet r₀.1 q)).1.snoc (.cat 0) (by simp))
              (castMeander hsub d'.1) := by
          apply CatMeander.step_injective; ext i
          rw [CatMeander.step_appendCast, CatMeander.step_appendCast]
          by_cases hi : i.1 < r₀.1 + 1
          · rw [dite_eq_left hi, dite_eq_left hi]
          · rw [dite_eq_right hi, dite_eq_right hi, step_castMeander]
        rw [hstep_eq, endsWithCatOrNil_appendCast_succ] at hend'
        exact (endsWithCatOrNil_castMeander hsub d'.1).mp hend'
      · have hsub : r - r₀.1 = (r - 1 - r₀.1) + 1 := by omega
        rw [horizCatExcursionDecompEquiv_symm_inr]
        have hstep_eq : CatMeander.appendCast (by have := r₀.2; omega)
            (((hasNoCatEquivMeanderAt motzkinStepSet r₀.1 0).symm
              (excursionEquivMeanderAtZero motzkinStepSet r₀.1 q)).1.snoc (.cat 0) (by simp))
            d'.1 = CatMeander.appendCast (show (r₀.1 + 1) + ((r - 1 - r₀.1) + 1) = r + 1 by omega)
              (((hasNoCatEquivMeanderAt motzkinStepSet r₀.1 0).symm
                (excursionEquivMeanderAtZero motzkinStepSet r₀.1 q)).1.snoc (.cat 0) (by simp))
              (castMeander hsub d'.1) := by
          apply CatMeander.step_injective; ext i
          rw [CatMeander.step_appendCast, CatMeander.step_appendCast]
          by_cases hi : i.1 < r₀.1 + 1
          · rw [dite_eq_left hi, dite_eq_left hi]
          · rw [dite_eq_right hi, dite_eq_right hi, step_castMeander]
        rw [hstep_eq, endsWithCatOrNil_appendCast_succ]
        exact (endsWithCatOrNil_castMeander hsub d'.1).mpr hend
  let e₀ : { d : MotzkinCatExcursion (r + 1) //
        d.HasOnlyHorizCat ∧ horizCatCount d = k + 2 ∧ d.EndsWithCatOrNil } ≃
      { w : { w : MotzkinCatExcursion (r + 1) // w.HasOnlyHorizCat } // P w } :=
    ⟨fun d ↦ ⟨⟨d.1, d.2.1⟩, d.2.2⟩, fun w ↦ ⟨w.1.1, w.1.2, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₁ := Equiv.subtypeEquiv (horizCatExcursionDecompEquiv r) fun w ↦ by
    have := hPQ (horizCatExcursionDecompEquiv r w); rwa [Equiv.symm_apply_apply] at this
  let e₂ : { y // Q y } ≃
      Σ r₀ : Fin r, Excursion motzkinStepSet r₀.1 ×
        { d' : MotzkinCatExcursion ((r - 1 - r₀.1) + 1) //
          d'.HasOnlyHorizCat ∧ horizCatCount d' = k + 1 ∧ d'.EndsWithCatOrNil } :=
    { toFun := fun ⟨y, hy⟩ ↦ match y, hy with
        | Sum.inl _, hy => False.elim hy
        | Sum.inr ⟨r₀, q, d'⟩, ⟨hr₀, hcnt, hend⟩ =>
          have hsub : r - r₀.1 = (r - 1 - r₀.1) + 1 := by omega
          ⟨⟨r₀.1, hr₀⟩, q, ⟨castMeander hsub d'.1, (hasOnlyHorizCat_castMeander hsub d'.1).mpr d'.2,
            (horizCatCount_castMeander hsub d'.1).trans hcnt,
            (endsWithCatOrNil_castMeander hsub d'.1).mpr hend⟩⟩
      invFun := fun ⟨r₀, q, d'⟩ ↦
        have hsub : (r - 1 - r₀.1) + 1 = r - r₀.1 := by have := r₀.2; omega
        ⟨Sum.inr ⟨⟨r₀.1, Nat.lt_succ_of_lt r₀.2⟩, q,
          ⟨castMeander hsub d'.1, (hasOnlyHorizCat_castMeander hsub d'.1).mpr d'.2.1⟩⟩,
          r₀.2, (horizCatCount_castMeander hsub d'.1).trans d'.2.2.1,
          (endsWithCatOrNil_castMeander hsub d'.1).mpr d'.2.2.2⟩
      left_inv := fun ⟨y, hy⟩ ↦ match y, hy with
        | Sum.inl _, hy => False.elim hy
        | Sum.inr ⟨r₀, q, d'⟩, ⟨hr₀, hcnt, hend⟩ => Subtype.ext <| congrArg Sum.inr <|
          congrArg (Sigma.mk r₀) <| congrArg (Prod.mk q) <| Subtype.ext <| by
            dsimp only; rw [castMeander_castMeander, castMeander_rfl]
      right_inv := fun ⟨r₀, q, d'⟩ ↦ congrArg (Sigma.mk r₀) <| congrArg (Prod.mk q) <|
        Subtype.ext <| by dsimp only; rw [castMeander_castMeander, castMeander_rfl] }
  (e₀.trans e₁).trans e₂

private theorem seStepCount_horizCatCountSuccEquiv_symm (r k : ℕ) (r₀ : Fin r)
    (q : Excursion motzkinStepSet r₀.1)
    (d' : { d' : MotzkinCatExcursion ((r - 1 - r₀.1) + 1) //
      d'.HasOnlyHorizCat ∧ horizCatCount d' = k + 1 ∧ d'.EndsWithCatOrNil }) :
    ((horizCatCountSuccEquiv r k).symm ⟨r₀, q, d'⟩).1.seStepCount =
      ((hasNoCatEquivMeanderAt motzkinStepSet r₀.1 0).symm
        (excursionEquivMeanderAtZero motzkinStepSet r₀.1 q)).1.seStepCount + d'.1.seStepCount := by
  change ((horizCatExcursionDecompEquiv r).symm
    (Sum.inr ⟨⟨r₀.1, Nat.lt_succ_of_lt r₀.2⟩, q, ⟨castMeander _ d'.1, _⟩⟩)).1.seStepCount = _
  rw [horizCatExcursionDecompEquiv_symm_inr, seStepCount_appendCast, CatMeander.seStepCount_snoc,
    CatStep.seWeight_cat, add_zero, seStepCount_castMeander]

/-- Multi-arch altitude-shift equivalence identifying catastrophe-free Motzkin meanders of length
`r` ending at altitude `k` with length-`(r + 1)` horizontal-catastrophe excursions ending in a
catastrophe and having `k + 1` horizontal catastrophes. -/
noncomputable def catAtEndShiftEquiv (r k : ℕ) :
    { v : MotzkinCatMeander r 0 k // v.HasNoCat } ≃
      { d : MotzkinCatExcursion (r + 1) //
        d.HasOnlyHorizCat ∧ horizCatCount d = k + 1 ∧ d.EndsWithCatOrNil } :=
  match k with
  | 0 =>
    { toFun := fun v ↦
        ⟨v.1.snoc (.cat 0) (by simp),
          (CatMeander.hasOnlyHorizCat_snoc _ _ _).mpr ⟨hasOnlyHorizCat_of_hasNoCat v.2, by simp⟩,
          by rw [horizCatCount_snoc, horizCatCount_eq_zero_of_hasNoCat v.2]; simp,
          (CatMeander.endsWithCatOrNil_snoc _ _ _).mpr (by simp)⟩
      invFun := fun d ↦
        have hlast : d.1.step (Fin.last r) = .cat 0 := by
          have hc := (CatMeander.endsWithCatOrNil_succ_iff d.1).mp d.2.2.2
          have hro := (CatMeander.hasOnlyHorizCat_iff d.1).mp d.2.1 (Fin.last r)
          cases h : d.1.step (Fin.last r) with
          | reg s hs => rw [h] at hc; exact False.elim (CatStep.isCat_reg s hs hc)
          | cat _ => rw [h, CatStep.isRegOrHorizCat_cat] at hro; rw [hro]
        have halt : d.1.altitude (Fin.last r).castSucc = 0 := by
          have hna := d.1.nextAlt?_altitude_castSucc (Fin.last r)
          rw [hlast, CatStep.nextAlt?_cat_eq_some_iff] at hna; exact hna.1.symm
        let v := d.1.takeAt (Fin.last r).castSucc halt
        have hv : v.HasNoCat := (CatMeander.hasNoCat_iff v).mpr fun i ↦ by
          rw [CatMeander.step_takeAt]
          have hro := (CatMeander.hasOnlyHorizCat_iff d.1).mp d.2.1 i.castSucc
          cases h : d.1.step i.castSucc with
          | reg _ _ =>
            rw [show (⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self r)⟩ : Fin (r + 1)) =
              i.castSucc from rfl, h]; simp
          | cat c =>
            rw [h, CatStep.isRegOrHorizCat_cat] at hro; subst hro
            exfalso; have hc := d.2.2.1
            have hle : ({i.castSucc, Fin.last r} : Finset (Fin (r + 1))) ⊆
                Finset.univ.filter fun j : Fin (r + 1) ↦ d.1.step j = .cat 0 := by
              intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              · rw [Finset.mem_singleton.mp hj']
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
            have hne : i.castSucc ≠ Fin.last r := Fin.ne_of_lt (Fin.castSucc_lt_last i)
            have hcard := Finset.card_le_card hle
            rw [Finset.card_pair hne, ← horizCatCount_def, hc] at hcard; omega
        ⟨v, hv⟩
      left_inv := fun v ↦ Subtype.ext <| CatMeander.step_injective <| funext fun i ↦ by
        dsimp only; rw [CatMeander.step_takeAt,
          show (⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self r)⟩ : Fin (r + 1)) = i.castSucc from rfl,
          CatMeander.step_snoc_castSucc]
      right_inv := fun d ↦ Subtype.ext <| CatMeander.step_injective <| funext fun i ↦ by
        dsimp only; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [CatMeander.step_snoc_last]
          have hc := (CatMeander.endsWithCatOrNil_succ_iff d.1).mp d.2.2.2
          have hro := (CatMeander.hasOnlyHorizCat_iff d.1).mp d.2.1 (Fin.last r)
          cases h : d.1.step (Fin.last r) with
          | reg s hs => rw [h] at hc; exact False.elim (CatStep.isCat_reg s hs hc)
          | cat _ => rw [h, CatStep.isRegOrHorizCat_cat] at hro; rw [hro]
        · rw [CatMeander.step_snoc_castSucc, CatMeander.step_takeAt]; rfl }
  | k + 1 =>
    (lastZeroNoCatEquiv r k).trans <|
      (Equiv.sigmaCongrRight fun r₀ : Fin r ↦
        Equiv.prodCongr (Equiv.refl _) (catAtEndShiftEquiv (r - 1 - r₀.1) k)).trans
      (horizCatCountSuccEquiv r k).symm
termination_by k

theorem seStepCount_catAtEndShiftEquiv :
    ∀ (k r : ℕ) (v : { v : MotzkinCatMeander r 0 k // v.HasNoCat }),
      (catAtEndShiftEquiv r k v).1.seStepCount = v.1.seStepCount
  | 0, r, v => by
    rw [catAtEndShiftEquiv]; dsimp only; simp
  | k + 1, r, v => by
    set x := lastZeroNoCatEquiv r k v
    have hv : v = (lastZeroNoCatEquiv r k).symm x := ((lastZeroNoCatEquiv r k).left_inv v).symm
    have hse_v : v.1.seStepCount =
        ((hasNoCatEquivMeanderAt motzkinStepSet x.1.1 0).symm
          (excursionEquivMeanderAtZero motzkinStepSet x.1.1 x.2.1)).1.seStepCount +
          x.2.2.1.seStepCount := by
      conv_lhs => rw [hv]
      exact seStepCount_lastZeroNoCatEquiv_symm x.1 x.2.1 x.2.2
    rw [catAtEndShiftEquiv]
    change ((horizCatCountSuccEquiv r k).symm
      ⟨x.1, x.2.1, catAtEndShiftEquiv (r - 1 - x.1.1) k x.2.2⟩).1.seStepCount = v.1.seStepCount
    rw [seStepCount_horizCatCountSuccEquiv_symm,
      seStepCount_catAtEndShiftEquiv k (r - 1 - x.1.1) x.2.2, hse_v]

theorem seStepCount_symm_catAtEndShiftEquiv (r k : ℕ)
    (d : { d : MotzkinCatExcursion (r + 1) //
      d.HasOnlyHorizCat ∧ horizCatCount d = k + 1 ∧ d.EndsWithCatOrNil }) :
    ((catAtEndShiftEquiv r k).symm d).1.seStepCount = d.1.seStepCount := by
  have h := seStepCount_catAtEndShiftEquiv k r ((catAtEndShiftEquiv r k).symm d)
  rw [Equiv.apply_symm_apply] at h; exact h.symm

/-! ### 3. Splitting at the `(j + 1)`-th Horizontal Catastrophe Before Any Higher Catastrophe -/

private def nthHorizCatOpt : ℕ → ∀ {n j l : ℕ}, MotzkinCatMeander n j l → Option (Fin n)
  | _, 0, _, _, .nil _ => none
  | k, _ + 1, _, _, .cons st _ tail =>
    if st = .cat 0 then
      match k with
      | 0 => some 0
      | k' + 1 => (nthHorizCatOpt k' tail).map Fin.succ
    else (nthHorizCatOpt k tail).map Fin.succ

private theorem nthHorizCatOpt_cons (k : ℕ) {n j m l : ℕ} (st : MotzkinCatStep)
    (hst : st.nextAlt? j = some m) (tail : MotzkinCatMeander n m l) :
    nthHorizCatOpt k (.cons st hst tail) =
      if st = .cat 0 then
        match k with
        | 0 => some 0
        | k' + 1 => (nthHorizCatOpt k' tail).map Fin.succ
      else (nthHorizCatOpt k tail).map Fin.succ := rfl

private theorem nthHorizCatOpt_spec :
    ∀ (k : ℕ) {n j l : ℕ} (w : MotzkinCatMeander n j l),
      (nthHorizCatOpt k w = none ↔ horizCatCount w ≤ k) ∧
        ∀ r : Fin n, nthHorizCatOpt k w = some r →
          w.step r = .cat 0 ∧
            (Finset.univ.filter fun i : Fin n ↦ i < r ∧ w.step i = .cat 0).card = k := by
  intro k n j l w; induction w generalizing k with
  | nil _ => simp [nthHorizCatOpt]
  | cons st hst tail ih =>
    rw [nthHorizCatOpt_cons]; split_ifs with hc
    · subst hc; cases k with
      | zero =>
        simp only [horizCatCount_cons, ↓reduceIte]
        refine ⟨⟨fun h ↦ by simp at h, fun h ↦ by omega⟩, fun r hr ↦ ?_⟩
        obtain rfl : r = 0 := Option.some.inj hr.symm
        refine ⟨by rw [CatMeander.step_cons_zero], ?_⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi; exact Fin.not_lt_zero i hi.1
      | succ k' =>
        rcases ih k' with ⟨ih_none, ih_some⟩
        simp only [horizCatCount_cons, ↓reduceIte, Option.map_eq_none_iff]
        refine ⟨ih_none.trans (by omega), fun r hr ↦ ?_⟩
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
        obtain ⟨hr_step, hr_card⟩ := ih_some r' hr'
        refine ⟨by simpa using hr_step, ?_⟩
        rw [Finset.card_filter, Fin.sum_univ_succ]
        have h0 : (if (0 : Fin (_ + 1)) < r'.succ ∧
            (CatMeander.cons (CatStep.cat 0) hst tail).step 0 = CatStep.cat 0
            then 1 else 0) = 1 := by
          simp [CatMeander.step_cons_zero, Fin.lt_def]
        rw [h0, ← hr_card, Finset.card_filter]
        have hsum : ∑ i : Fin _,
            (if i.succ < r'.succ ∧
                (CatMeander.cons (CatStep.cat 0) hst tail).step i.succ = CatStep.cat 0
              then 1 else 0) =
            ∑ i : Fin _, (if i < r' ∧ tail.step i = CatStep.cat 0 then 1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [CatMeander.step_cons_succ, Fin.succ_lt_succ_iff]
        omega
    · rcases ih k with ⟨ih_none, ih_some⟩
      simp only [horizCatCount_cons, hc, ↓reduceIte, zero_add, Option.map_eq_none_iff]
      refine ⟨ih_none, fun r hr ↦ ?_⟩
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨hr_step, hr_card⟩ := ih_some r' hr'
      refine ⟨by simpa using hr_step, ?_⟩
      rw [Finset.card_filter, Fin.sum_univ_succ]
      have h0 : (if (0 : Fin (_ + 1)) < r'.succ ∧
          (CatMeander.cons st hst tail).step 0 = CatStep.cat 0 then 1 else 0) = 0 := by
        simp [hc]
      rw [h0, zero_add, ← hr_card, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [CatMeander.step_cons_succ, Fin.succ_lt_succ_iff]

private theorem nthHorizCatOpt_eq_some_iff {k n j l : ℕ} {w : MotzkinCatMeander n j l}
    {r : Fin n} :
    nthHorizCatOpt k w = some r ↔
      w.step r = .cat 0 ∧
        (Finset.univ.filter fun i : Fin n ↦ i < r ∧ w.step i = .cat 0).card = k := by
  constructor
  · exact (nthHorizCatOpt_spec k w).2 r
  · rintro ⟨hr_step, hr_card⟩
    let S := Finset.univ.filter fun i : Fin n ↦ i < r ∧ w.step i = .cat 0
    let T := Finset.univ.filter fun i : Fin n ↦ w.step i = .cat 0
    have hsub : insert r S ⊆ T := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_step⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiS).2.2⟩
    have hr_not : r ∉ S := fun h ↦ lt_irrefl r (Finset.mem_filter.mp h).2.1
    have hSc : S.card = k := hr_card
    have hlt : k < horizCatCount w := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hr_not, ← horizCatCount_def] at hc
      omega
    have hne : nthHorizCatOpt k w ≠ none := fun hn ↦ by
      have := (nthHorizCatOpt_spec k w).1.mp hn; omega
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨hr'_step, hr'_card⟩ := (nthHorizCatOpt_spec k w).2 r' hr'
    have heq : r' = r := Fin.ext (le_antisymm
      (by by_contra hgt
          let S' := Finset.univ.filter fun i : Fin n ↦ i < r' ∧ w.step i = .cat 0
          have hS'c : S'.card = k := hr'_card
          have hsub' : insert r S ⊆ S' := fun i hi ↦ by
            rcases Finset.mem_insert.mp hi with rfl | hiS
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega), hr_step⟩
            · have hi' := (Finset.mem_filter.mp hiS).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_trans hi'.1 (Fin.lt_def.mpr (by omega)), hi'.2⟩
          have hc := Finset.card_le_card hsub'
          rw [Finset.card_insert_of_notMem hr_not] at hc
          omega)
      (by by_contra hlt'
          let S' := Finset.univ.filter fun i : Fin n ↦ i < r' ∧ w.step i = .cat 0
          have hS'c : S'.card = k := hr'_card
          have hr'_not : r' ∉ S' := fun h ↦ lt_irrefl r' (Finset.mem_filter.mp h).2.1
          have hsub' : insert r' S' ⊆ S := fun i hi ↦ by
            rcases Finset.mem_insert.mp hi with rfl | hiS'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega), hr'_step⟩
            · have hi' := (Finset.mem_filter.mp hiS').2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_trans hi'.1 (Fin.lt_def.mpr (by omega)), hi'.2⟩
          have hc := Finset.card_le_card hsub'
          rw [Finset.card_insert_of_notMem hr'_not] at hc
          omega))
    rwa [heq] at hr'

private def splitAfterNthHorizCatToFun (m : ℕ)
    (x : Σ e' : MotzkinCatExcursion m, Fin (preHorizCatCount e')) :
    Σ j : ℕ, Σ r : Fin m,
      { d : MotzkinCatExcursion (r.1 + 1) //
        d.HasOnlyHorizCat ∧ horizCatCount d = j + 1 ∧ d.EndsWithCatOrNil } ×
      MotzkinCatExcursion (m - 1 - r.1) :=
  let ⟨e', j⟩ := x
  have hne : nthHorizCatOpt j.1 e' ≠ none := fun hn ↦ by
    have h1 := (nthHorizCatOpt_spec j.1 e').1.mp hn
    have h2 := preHorizCatCount_le_horizCatCount e'
    have h3 := j.2; omega
  let r : Fin m := (nthHorizCatOpt j.1 e').get (Option.isSome_iff_ne_none.mpr hne)
  have hr := (nthHorizCatOpt_spec j.1 e').2 r (Option.some_get _).symm
  have hreg : ∀ i : Fin m, i ≤ r → (e'.step i).IsRegOrHorizCat := by
    cases hfc : firstNonHorizCatOpt e' with
    | none =>
      exact fun i _ ↦ (CatMeander.hasOnlyHorizCat_iff e').mp
        ((firstNonHorizCatOpt_spec e').1.mp hfc) i
    | some p =>
      obtain ⟨hpre, ℓ, hpos, hpstep, _, _⟩ := (firstNonHorizCatOpt_spec e').2 p hfc
      have hrp : r < p := by
        by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
        · rw [hr.1] at hpstep; injection hpstep with h0; omega
        · have hsub : (Finset.univ.filter fun i : Fin m ↦ i < p ∧ e'.step i = .cat 0) ⊆
              Finset.univ.filter fun i : Fin m ↦ i < r ∧ e'.step i = .cat 0 := fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans this.1 hlt, this.2⟩
          have hc := Finset.card_le_card hsub
          rw [← preHorizCatCount_of_firstNonHorizCatOpt_eq_some hfc, hr.2] at hc
          have := j.2; omega
      exact fun i hi ↦ hpre i (lt_of_le_of_lt hi hrp)
  have halt : e'.altitude r.succ = 0 := by
    have hna := e'.nextAlt?_altitude_castSucc r
    rw [hr.1, CatStep.nextAlt?_cat_eq_some_iff] at hna; exact hna.2
  let d := e'.takeAt r.succ halt
  have hd_hor : d.HasOnlyHorizCat := (CatMeander.hasOnlyHorizCat_iff d).mpr fun i ↦ by
    rw [CatMeander.step_takeAt]
    have hi : i.1 ≤ r.1 := by have := i.2; simp only [Fin.val_succ] at this; omega
    exact hreg ⟨i.1, Nat.lt_of_le_of_lt hi r.2⟩ (Fin.le_def.mpr hi)
  have hd_cnt : horizCatCount d = j.1 + 1 := by
    rw [horizCatCount_def, Finset.card_filter]
    change (∑ i : Fin (r.1 + 1), if d.step i = .cat 0 then 1 else 0) = j.1 + 1
    rw [Fin.sum_univ_castSucc]
    have hlast : (if d.step (Fin.last r.1) = .cat 0 then 1 else 0) = 1 := by
      rw [show d.step (Fin.last r.1) = e'.step r by
        rw [CatMeander.step_takeAt]; exact congrArg e'.step (Fin.ext (by simp)), hr.1]
      simp
    rw [hlast, ← hr.2, Finset.card_filter]
    have hsum : (∑ i : Fin r.1, if d.step i.castSucc = .cat 0 then 1 else 0) =
        ∑ i : Fin m, if i < r ∧ e'.step i = .cat 0 then 1 else 0 := by
      have hsplit : ∑ i : Fin m, (if i < r ∧ e'.step i = .cat 0 then 1 else 0) =
          (∑ i : Fin r.1, if e'.step ⟨i.1, by have := i.2; have := r.2; omega⟩ = .cat 0
            then 1 else 0) +
          ∑ i : Fin (m - r.1),
            if (⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ : Fin m) < r ∧
              e'.step ⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ = .cat 0 then 1 else 0 := by
        have hcast : r.1 + (m - r.1) = m := Nat.add_sub_of_le r.2.le
        rw [← Equiv.sum_comp (finCongr hcast) (fun i ↦ if i < r ∧ e'.step i = .cat 0 then 1 else 0),
          Fin.sum_univ_add]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
        have hidx : (finCongr hcast) (Fin.castAdd (m - r.1) i) =
            ⟨i.1, by have := i.2; have := r.2; omega⟩ := Fin.ext rfl
        have hlt : (⟨i.1, by have := i.2; have := r.2; omega⟩ : Fin m) < r :=
          Fin.lt_def.mpr i.2
        rw [hidx]; simp [hlt]
      have hzero : ∑ i : Fin (m - r.1),
          (if (⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ : Fin m) < r ∧
            e'.step ⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ = .cat 0
            then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [ite_eq_right_iff]; intro h; exact absurd h.1 (by simp [Fin.lt_def])
      rw [hsplit, hzero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [d, CatMeander.step_takeAt]
    omega
  have hd_end : d.EndsWithCatOrNil := (CatMeander.endsWithCatOrNil_succ_iff d).mpr (by
    rw [CatMeander.step_takeAt]; exact hr.1 ▸ CatStep.isCat_cat 0)
  let w_after := e'.dropAtCast r.succ (by have := r.2; simp; omega) halt
  ⟨j.1, r, ⟨d, hd_hor, hd_cnt, hd_end⟩, w_after⟩

private def splitAfterNthHorizCatInvFun (m : ℕ)
    (y : Σ j : ℕ, Σ r : Fin m,
      { d : MotzkinCatExcursion (r.1 + 1) //
        d.HasOnlyHorizCat ∧ horizCatCount d = j + 1 ∧ d.EndsWithCatOrNil } ×
      MotzkinCatExcursion (m - 1 - r.1)) :
    Σ e' : MotzkinCatExcursion m, Fin (preHorizCatCount e') :=
  let ⟨j, r, d, w_after⟩ := y
  let e' := CatMeander.appendCast (by have := r.2; omega : (r.1 + 1) + (m - 1 - r.1) = m)
    d.1 w_after
  have hj_lt : j < preHorizCatCount e' := by
    rw [preHorizCatCount_appendCast_of_hasOnlyHorizCat _ d.2.1 w_after, d.2.2.1]; omega
  ⟨e', ⟨j, hj_lt⟩⟩

/-- Splitting equivalence between `(e', j)` with `j < preHorizCatCount e'` and triples
`(d, w_after)` at the `(j + 1)`-th `.cat 0` step of `e'` before any higher catastrophe. -/
def splitAfterNthHorizCatEquiv (m : ℕ) :
    (Σ e' : MotzkinCatExcursion m, Fin (preHorizCatCount e')) ≃
      Σ j : ℕ, Σ r : Fin m,
        { d : MotzkinCatExcursion (r.1 + 1) //
          d.HasOnlyHorizCat ∧ horizCatCount d = j + 1 ∧ d.EndsWithCatOrNil } ×
        MotzkinCatExcursion (m - 1 - r.1) where
  toFun := splitAfterNthHorizCatToFun m
  invFun := splitAfterNthHorizCatInvFun m
  left_inv := fun ⟨e', j⟩ ↦ by
    dsimp only [splitAfterNthHorizCatToFun, splitAfterNthHorizCatInvFun]
    have hne : nthHorizCatOpt j.1 e' ≠ none := fun hn ↦ by
      have h1 := (nthHorizCatOpt_spec j.1 e').1.mp hn
      have h2 := preHorizCatCount_le_horizCatCount e'
      have h3 := j.2; omega
    let r : Fin m := (nthHorizCatOpt j.1 e').get (Option.isSome_iff_ne_none.mpr hne)
    have hr := (nthHorizCatOpt_spec j.1 e').2 r (Option.some_get _).symm
    have halt : e'.altitude r.succ = 0 := by
      have hna := e'.nextAlt?_altitude_castSucc r
      rw [hr.1, CatStep.nextAlt?_cat_eq_some_iff] at hna; exact hna.2
    have heq : CatMeander.appendCast (show (r.1 + 1) + (m - 1 - r.1) = m by
          have := r.2; omega)
        (e'.takeAt r.succ halt)
        (e'.dropAtCast r.succ (by have := r.2; simp; omega) halt) = e' :=
      appendCast_takeAt_dropAtCast e' r.succ (by have := r.2; simp; omega) halt
        (by have := r.2; simp; omega)
    have hpair : ∀ (x : MotzkinCatExcursion m) (hx : e' = x) (hjx : j.1 < preHorizCatCount x),
        (⟨x, ⟨j.1, hjx⟩⟩ : Σ a : MotzkinCatExcursion m, Fin (preHorizCatCount a)) = ⟨e', j⟩ := by
      rintro _ rfl _; exact congrArg (Sigma.mk e') (Fin.ext rfl)
    exact hpair _ heq.symm _
  right_inv := fun ⟨j, r, d, w_after⟩ ↦ by
    dsimp only [splitAfterNthHorizCatToFun, splitAfterNthHorizCatInvFun]
    set e' := CatMeander.appendCast (by have := r.2; omega : (r.1 + 1) + (m - 1 - r.1) = m)
      d.1 w_after
    have hr_last : d.1.step (Fin.last r.1) = .cat 0 := by
      have hc := (CatMeander.endsWithCatOrNil_succ_iff d.1).mp d.2.2.2
      have hro := (CatMeander.hasOnlyHorizCat_iff d.1).mp d.2.1 (Fin.last r.1)
      cases h : d.1.step (Fin.last r.1) with
      | reg s hs => rw [h] at hc; exact False.elim (CatStep.isCat_reg s hs hc)
      | cat _ => rw [h, CatStep.isRegOrHorizCat_cat] at hro; rw [hro]
    have hr_step : e'.step r = .cat 0 := by
      dsimp only [e']; rw [CatMeander.step_appendCast, dite_eq_left (Nat.lt_succ_self r.1)]
      exact hr_last
    have hr_card : (Finset.univ.filter fun i : Fin m ↦ i < r ∧ e'.step i = .cat 0).card = j := by
      have hd_cnt := d.2.2.1
      rw [horizCatCount_def, Finset.card_filter, Fin.sum_univ_castSucc, hr_last] at hd_cnt
      have h1 : (if (.cat 0 : MotzkinCatStep) = .cat 0 then 1 else 0) = 1 := by simp
      rw [h1] at hd_cnt
      rw [Finset.card_filter]
      have hsplit : ∑ i : Fin m, (if i < r ∧ e'.step i = .cat 0 then 1 else 0) =
          (∑ i : Fin r.1, if d.1.step i.castSucc = .cat 0 then 1 else 0) +
          ∑ i : Fin (m - r.1),
            if (⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ : Fin m) < r ∧
              e'.step ⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ = .cat 0 then 1 else 0 := by
        have hcast : r.1 + (m - r.1) = m := Nat.add_sub_of_le r.2.le
        rw [← Equiv.sum_comp (finCongr hcast) (fun i ↦ if i < r ∧ e'.step i = .cat 0 then 1 else 0),
          Fin.sum_univ_add]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
        have hidx : Fin.cast hcast (Fin.castAdd (m - r.1) i) =
            ⟨i.1, by have := i.2; have := r.2; omega⟩ := Fin.ext rfl
        have hlt : Fin.cast hcast (Fin.castAdd (m - r.1) i) < r := Fin.lt_def.mpr i.2
        have hst : e'.step (Fin.cast hcast (Fin.castAdd (m - r.1) i)) = d.1.step i.castSucc := by
          rw [hidx]; dsimp only [e']
          rw [CatMeander.step_appendCast, dite_eq_left (Nat.lt_trans i.2 (Nat.lt_succ_self _))]
          rfl
        simp [hlt, hst]
      have hzero : ∑ i : Fin (m - r.1),
          (if (⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ : Fin m) < r ∧
            e'.step ⟨r.1 + i.1, by have := i.2; have := r.2; omega⟩ = .cat 0
            then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [ite_eq_right_iff]; intro h; exact absurd h.1 (by simp [Fin.lt_def])
      rw [hsplit, hzero, add_zero]; omega
    have hopt : nthHorizCatOpt j e' = some r := nthHorizCatOpt_eq_some_iff.mpr ⟨hr_step, hr_card⟩
    have hsplit : ∀ (r' : Fin m) (_ : r = r') (ha : e'.altitude r'.succ = 0)
        (hd_hor : (e'.takeAt r'.succ ha).HasOnlyHorizCat)
        (hd_cnt : horizCatCount (e'.takeAt r'.succ ha) = j + 1)
        (hd_end : (e'.takeAt r'.succ ha).EndsWithCatOrNil),
        (⟨j, r', ⟨e'.takeAt r'.succ ha, hd_hor, hd_cnt, hd_end⟩,
          e'.dropAtCast r'.succ (by have := r'.2; simp; omega) ha⟩ :
          Σ j₀ : ℕ, Σ r₀ : Fin m,
            { d₀ : MotzkinCatExcursion (r₀.1 + 1) //
              d₀.HasOnlyHorizCat ∧ horizCatCount d₀ = j₀ + 1 ∧ d₀.EndsWithCatOrNil } ×
            MotzkinCatExcursion (m - 1 - r₀.1)) = ⟨j, r, d, w_after⟩ := by
      rintro _ rfl ha hd_hor hd_cnt hd_end
      refine congrArg (Sigma.mk j) (congrArg (Sigma.mk r) (Prod.ext ?_ ?_))
      · exact Subtype.ext <| CatMeander.step_injective <| funext fun i ↦ by
          rw [CatMeander.step_takeAt]; dsimp only [e']
          rw [CatMeander.step_appendCast, dite_eq_left i.2]
      · exact CatMeander.step_injective <| funext fun i ↦ by
          rw [CatMeander.step_dropAtCast]; dsimp only [e']
          have hnot : ¬ r.succ.1 + i.1 < r.1 + 1 := by simp; omega
          rw [CatMeander.step_appendCast, dite_eq_right hnot]; congr 1
          exact Fin.ext (by simp only [Fin.val_succ]; have := r.2; omega)
    have hne : nthHorizCatOpt j e' ≠ none := by rw [hopt]; simp
    have hr'_eq : r = (nthHorizCatOpt j e').get (Option.isSome_iff_ne_none.mpr hne) :=
      (Option.some.inj ((Option.some_get _).trans hopt)).symm
    set r' := (nthHorizCatOpt j e').get (Option.isSome_iff_ne_none.mpr hne)
    have hr'_val : r'.1 = r.1 := congrArg Fin.val hr'_eq.symm
    have hr'_succ : r'.succ.1 = r.1 + 1 := by simp [hr'_val]
    have ha : e'.altitude r'.succ = 0 := by
      have hr'_self : r' = r := hr'_eq.symm
      rw [hr'_self]; dsimp only [e']
      rw [altitude_appendCast, dite_eq_left (by simp),
        show (⟨r.succ.1, by simp⟩ : Fin (r.1 + 1 + 1)) = Fin.last (r.1 + 1) from
          Fin.ext (by simp),
        d.1.altitude_last]
    refine hsplit r' hr'_eq ha ?_ ?_ ?_
    · exact (CatMeander.hasOnlyHorizCat_iff _).mpr fun i ↦ by
        rw [CatMeander.step_takeAt]; dsimp only [e']
        rw [CatMeander.step_appendCast, dite_eq_left (Nat.lt_of_lt_of_eq i.2 hr'_succ)]
        exact (CatMeander.hasOnlyHorizCat_iff d.1).mp d.2.1 _
    · have hsub : r'.1 + 1 = r.1 + 1 := by omega
      have hcast : e'.takeAt r'.succ ha = castMeander hsub.symm d.1 := by
        apply CatMeander.step_injective; ext i
        rw [CatMeander.step_takeAt, step_castMeander]; dsimp only [e']
        rw [CatMeander.step_appendCast, dite_eq_left (Nat.lt_of_lt_of_eq i.2 hr'_succ)]
      rw [hcast, horizCatCount_castMeander, d.2.2.1]
    · exact (CatMeander.endsWithCatOrNil_succ_iff _).mpr (by
        rw [CatMeander.step_takeAt]; dsimp only [e']
        rw [CatMeander.step_appendCast]; split_ifs with hlt
        · exact Eq.mpr (congrArg (fun idx ↦ (d.1.step idx).IsCat) (Fin.ext (by
            dsimp; exact hr'_val)))
            (hr_last ▸ CatStep.isCat_cat 0)
        · exfalso; apply hlt; dsimp; change r'.1 < r.1 + 1; omega)

theorem splitAfterNthHorizCatEquiv_symm_fst (m : ℕ) (j : ℕ) (r : Fin m)
    (d : { d : MotzkinCatExcursion (r.1 + 1) //
      d.HasOnlyHorizCat ∧ horizCatCount d = j + 1 ∧ d.EndsWithCatOrNil })
    (w_after : MotzkinCatExcursion (m - 1 - r.1)) :
    ((splitAfterNthHorizCatEquiv m).symm ⟨j, r, d, w_after⟩).1 =
      CatMeander.appendCast (by have := r.2; omega) d.1 w_after := by rfl

theorem splitAfterNthHorizCatEquiv_symm_snd_val (m : ℕ) (j : ℕ) (r : Fin m)
    (d : { d : MotzkinCatExcursion (r.1 + 1) //
      d.HasOnlyHorizCat ∧ horizCatCount d = j + 1 ∧ d.EndsWithCatOrNil })
    (w_after : MotzkinCatExcursion (m - 1 - r.1)) :
    ((splitAfterNthHorizCatEquiv m).symm ⟨j, r, d, w_after⟩).2.1 = j := by rfl

theorem cumCatSize_splitAfterNthHorizCatEquiv_symm (m : ℕ) (j : ℕ) (r : Fin m)
    (d : { d : MotzkinCatExcursion (r.1 + 1) //
      d.HasOnlyHorizCat ∧ horizCatCount d = j + 1 ∧ d.EndsWithCatOrNil })
    (w_after : MotzkinCatExcursion (m - 1 - r.1)) :
    ((splitAfterNthHorizCatEquiv m).symm ⟨j, r, d, w_after⟩).1.cumCatSize =
      w_after.cumCatSize := by
  rw [splitAfterNthHorizCatEquiv_symm_fst, cumCatSize_appendCast,
    cumCatSize_eq_zero_of_hasOnlyHorizCat d.2.1, zero_add]

theorem seStepCount_splitAfterNthHorizCatEquiv_symm (m : ℕ) (j : ℕ) (r : Fin m)
    (d : { d : MotzkinCatExcursion (r.1 + 1) //
      d.HasOnlyHorizCat ∧ horizCatCount d = j + 1 ∧ d.EndsWithCatOrNil })
    (w_after : MotzkinCatExcursion (m - 1 - r.1)) :
    ((splitAfterNthHorizCatEquiv m).symm ⟨j, r, d, w_after⟩).1.seStepCount =
      d.1.seStepCount + w_after.seStepCount := by
  rw [splitAfterNthHorizCatEquiv_symm_fst, seStepCount_appendCast]

end Papers.arxiv_2406_16417
