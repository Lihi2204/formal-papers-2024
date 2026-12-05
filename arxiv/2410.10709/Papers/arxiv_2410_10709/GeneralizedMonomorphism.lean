module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakuan Frankson, "Finding an Isomorphism
   between the Riordan Group and a Subgroup of the Double Riordan Group", arXiv:2410.10709,
   https://arxiv.org/abs/2410.10709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.MultipleGroup

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generalized Monomorphism Theorems for Multiple Riordan Groups

Formalizes Section 2.1 (`main.tex`, `arXiv:2410.10709v1`, lines
303–402: Lemma 2, Definition 6, Monomorphism Theorem II, and Generalized Monomorphism Theorem)
over any commutative ring `R` under standard Lean axioms: lifting operators (`liftSuccG`,
`liftSuccF`, `insertXFin`), constructors (`multipleRiordanOfFamily`, `doubleRiordanOfPair`),
almost Appell subgroups (`almostAppellSubgroup`, `tripleAlmostAppellSubgroup`,
`type{1,2,3}TripleAlmostAppellSubgroup`), monomorphisms (`chiK`,
`multipleRiordanEquivAlmostAppell`, `generalized_monomorphism`, `chiAt`, `chi`,
`doubleRiordanEquivTripleAlmostAppell`), formal-root identities (`chiK_prodF_eq_liftSuccG`,
`chiK_root_pow_eq`, `chiK_root_mul_identities`, `exists_chiK_roots_prodF`), and separation
witnesses over `ℤ` and `ℚ`.
-/

public section

namespace Papers.arxiv_2410_10709

open scoped PowerSeries
open Combinatorics Combinatorics.MultipleRiordanArray PowerSeries

/-! ### 1. Lifting Operators on Multiplier Families -/
section LiftingOperators
variable {R : Type*} [CommRing R]
/-- Lift `g(X^k)` to `(k + 1)`-aerated form `g(X^(k + 1))`. -/
noncomputable def liftSuccG (k : ℕ) (g : R⟦X⟧) : R⟦X⟧ :=
  (contract k g).expand (k + 1) (Nat.succ_ne_zero k)
/-- Unfolding formula for `liftSuccG`. -/
theorem liftSuccG_def (k : ℕ) (g : R⟦X⟧) :
    liftSuccG k g = (contract k g).expand (k + 1) (Nat.succ_ne_zero k) := by rfl
/-- `liftSuccG k g` preserves the constant coefficient of `g`. -/
@[simp, grind =] theorem constantCoeff_liftSuccG (k : ℕ) (g : R⟦X⟧) :
    constantCoeff (liftSuccG k g) = constantCoeff g := by
  rw [liftSuccG_def, PowerSeries.constantCoeff_expand, constantCoeff_contract]
/-- `liftSuccG k g` is supported on multiples of `k + 1`. -/
theorem isSupportedOnDvd_liftSuccG (k : ℕ) (g : R⟦X⟧) :
    IsSupportedOnDvd (k + 1) (liftSuccG k g) :=
  liftSuccG_def k g ▸ isSupportedOnDvd_expand (Nat.succ_ne_zero k) _
/-- Contracting `liftSuccG k g` by `k + 1` recovers `contract k g`. -/
@[simp] theorem contract_succ_liftSuccG (k : ℕ) (g : R⟦X⟧) :
    contract (k + 1) (liftSuccG k g) = contract k g :=
  liftSuccG_def k g ▸ PowerSeries.contract_expand (Nat.succ_ne_zero k) _
/-- Lifting `1` yields `1` for nonzero `k`. -/
@[simp] theorem liftSuccG_one {k : ℕ} (hk : k ≠ 0) : liftSuccG k (1 : R⟦X⟧) = 1 := by
  rw [liftSuccG_def, PowerSeries.contract_one hk, map_one]
/-- `liftSuccG k` maps `g₀(X^k)` directly to `g₀(X^(k + 1))`. -/
theorem liftSuccG_expand {k : ℕ} (hk : k ≠ 0) (g₀ : R⟦X⟧) :
    liftSuccG k (g₀.expand k hk) = g₀.expand (k + 1) (Nat.succ_ne_zero k) := by
  rw [liftSuccG_def, PowerSeries.contract_expand hk]
/-- Lift `f(X^k) / X^(k - 1)` to `(k + 1)`-aerated form `f(X^(k + 1)) / X^k`. -/
noncomputable def liftSuccF (k : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.X * (contract k (shift f)).expand (k + 1) (Nat.succ_ne_zero k)
/-- Unfolding formula for `liftSuccF`. -/
theorem liftSuccF_def (k : ℕ) (f : R⟦X⟧) : liftSuccF k f =
    PowerSeries.X * (contract k (shift f)).expand (k + 1) (Nat.succ_ne_zero k) := by rfl
/-- `liftSuccF k f` has zero constant coefficient. -/
@[simp, grind =] theorem constantCoeff_liftSuccF (k : ℕ) (f : R⟦X⟧) :
    constantCoeff (liftSuccF k f) = 0 := by rw [liftSuccF_def, map_mul, constantCoeff_X, zero_mul]
/-- Shifting `liftSuccF k f` gives `(contract k (shift f)).expand (k + 1) _`. -/
@[simp, grind =] theorem shift_liftSuccF (k : ℕ) (f : R⟦X⟧) :
    shift (liftSuccF k f) = (contract k (shift f)).expand (k + 1) (Nat.succ_ne_zero k) := by
  rw [liftSuccF_def, shift_X_mul]
/-- `shift (liftSuccF k f)` is supported on multiples of `k + 1`. -/
theorem isSupportedOnDvd_shift_liftSuccF (k : ℕ) (f : R⟦X⟧) :
    IsSupportedOnDvd (k + 1) (shift (liftSuccF k f)) :=
  shift_liftSuccF k f ▸ isSupportedOnDvd_expand (Nat.succ_ne_zero k) _
/-- Contracting `shift (liftSuccF k f)` by `k + 1` recovers `contract k (shift f)`. -/
theorem contract_shift_liftSuccF (k : ℕ) (f : R⟦X⟧) :
    contract (k + 1) (shift (liftSuccF k f)) = contract k (shift f) :=
  (shift_liftSuccF k f).symm ▸ PowerSeries.contract_expand (Nat.succ_ne_zero k) _
/-- `liftSuccF k f` preserves the linear coefficient `[X¹] f`. -/
@[simp] theorem coeff_one_liftSuccF (k : ℕ) (f : R⟦X⟧) : coeff 1 (liftSuccF k f) = coeff 1 f := by
  rw [liftSuccF_def, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_expand, constantCoeff_contract, ← coeff_zero_eq_constantCoeff_apply,
    coeff_shift]
/-- Lifting `X` yields `X` for nonzero `k`. -/
@[simp] theorem liftSuccF_X {k : ℕ} (hk : k ≠ 0) :
    liftSuccF k (PowerSeries.X : R⟦X⟧) = PowerSeries.X := by
  rw [liftSuccF_def, PowerSeries.shift_X, PowerSeries.contract_one hk, map_one, mul_one]
/-- `liftSuccF k` maps `aeratedShift k hk f₀` directly to `aeratedShift (k + 1) _ f₀`. -/
theorem liftSuccF_aeratedShift {k : ℕ} (hk : k ≠ 0) (f₀ : R⟦X⟧) :
    liftSuccF k (aeratedShift k hk f₀) = aeratedShift (k + 1) (Nat.succ_ne_zero k) f₀ := by
  rw [liftSuccF_def, contract_shift_aeratedShift hk f₀, aeratedShift_def]
/-- Cleared-denominator correspondence between `f(X^k) / X^(k - 1)` and `f(X^(k + 1)) / X^k`. -/
theorem X_pow_mul_liftSuccF {k : ℕ} (hk : k ≠ 0) {f : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hfs : IsSupportedOnDvd k (shift f)) :
    PowerSeries.X ^ (k - 1) * f = (PowerSeries.X * contract k (shift f)).expand k hk ∧
      PowerSeries.X ^ k * liftSuccF k f =
        (PowerSeries.X * contract k (shift f)).expand (k + 1) (Nat.succ_ne_zero k) := by
  have hf_eq : f = aeratedShift k hk (PowerSeries.X * contract k (shift f)) := by
    rw [aeratedShift_def, shift_X_mul, expand_contract_of_isSupportedOnDvd hk hfs,
      X_mul_shift_of_constantCoeff_zero hf₀]
  have hc : constantCoeff (PowerSeries.X * contract k (shift f)) = 0 := by simp
  exact ⟨by conv_lhs => rw [hf_eq]; exact X_pow_sub_one_mul_aeratedShift hk hc, by
    conv_lhs => rw [(congrArg (liftSuccF k) hf_eq).trans (liftSuccF_aeratedShift hk _)]
    simpa [Nat.succ_sub_one] using X_pow_sub_one_mul_aeratedShift (Nat.succ_ne_zero k) hc⟩
/-- Insert `PowerSeries.X` at slot `i : Fin (k + 1)` into a `Fin k`-indexed family. -/
noncomputable def insertXFin {k : ℕ} (i : Fin (k + 1)) (f : Fin k → R⟦X⟧) : Fin (k + 1) → R⟦X⟧ :=
  Fin.insertNth (α := fun _ ↦ R⟦X⟧) i PowerSeries.X f
/-- Unfolding formula for `insertXFin`. -/
theorem insertXFin_def {k : ℕ} (i : Fin (k + 1)) (f : Fin k → R⟦X⟧) :
    insertXFin i f = Fin.insertNth (α := fun _ ↦ R⟦X⟧) i PowerSeries.X f := by rfl
/-- At the inserted index `i`, `insertXFin i f i = PowerSeries.X`. -/
@[simp] theorem insertXFin_apply_same {k : ℕ} (i : Fin (k + 1)) (f : Fin k → R⟦X⟧) :
    insertXFin i f i = PowerSeries.X := Fin.insertNth_apply_same ..
/-- At `i.succAbove j`, `insertXFin i f` evaluates to `f j`. -/
@[simp] theorem insertXFin_apply_succAbove {k : ℕ} (i : Fin (k + 1)) (f : Fin k → R⟦X⟧)
    (j : Fin k) : insertXFin i f (i.succAbove j) = f j := Fin.insertNth_apply_succAbove ..
/-- `insertXFin i` is injective on `Fin k → R⟦X⟧`. -/
theorem insertXFin_inj {k : ℕ} (i : Fin (k + 1)) {f₁ f₂ : Fin k → R⟦X⟧} :
    insertXFin i f₁ = insertXFin i f₂ ↔ f₁ = f₂ := by
  rw [insertXFin_def, insertXFin_def, Fin.insertNth_inj, and_iff_right rfl]
/-- The product of all entries of `insertXFin i f` equals `PowerSeries.X * ∏ j, f j`. -/
theorem prod_insertXFin {k : ℕ} (i : Fin (k + 1)) (f : Fin k → R⟦X⟧) :
    (∏ s : Fin (k + 1), insertXFin i f s) = PowerSeries.X * ∏ j : Fin k, f j :=
  Fin.prod_insertNth ..
end LiftingOperators

/-! ### 2. Constructors from Un-Aerated Power Series Families -/
section Constructors
variable {R : Type*} [CommRing R]

private lemma coeff_iterate_shift (m n : ℕ) (s : R⟦X⟧) :
    coeff n ((shift^[m]) s) = coeff (n + m) s := by
  induction m generalizing n with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', coeff_shift, ih]; ring_nf

private lemma iterate_shift_expand_eq_aeratedShift {k : ℕ} (hk : k ≠ 0) {s : R⟦X⟧}
    (hs₀ : constantCoeff s = 0) : (shift^[k - 1]) (s.expand k hk) = aeratedShift k hk s := by
  rcases eq_or_ne k 1 with rfl | hk1
  · simp [PowerSeries.aeratedShift_one hs₀]
  · ext n; rw [coeff_iterate_shift, aeratedShift_def]
    cases n with
    | zero =>
      rw [zero_add, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
      exact coeff_expand_of_not_dvd k hk s
        fun hd ↦ absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    | succ m =>
      rw [coeff_succ_X_mul]; by_cases hd : k ∣ m
      · obtain ⟨q, rfl⟩ := hd
        rw [coeff_expand_mul, coeff_shift, Nat.add_assoc,
          Nat.add_sub_cancel' (Nat.pos_of_ne_zero hk), ← Nat.mul_succ, coeff_expand_mul]
      · refine (coeff_expand_of_not_dvd k hk _ fun h ↦ hd ?_).trans
          (coeff_expand_of_not_dvd k hk _ hd).symm
        rw [show m + 1 + (k - 1) = m + k by omega] at h
        exact (Nat.dvd_add_left (dvd_refl k)).mp h

/-- Construct `(g(X^k), f₀(X^k)/X^(k-1), ..., f_{k-1}(X^k)/X^(k-1))` in
`MultipleRiordanArray R k`. -/
noncomputable def multipleRiordanOfFamily (k : ℕ) [NeZero k] (g : R⟦X⟧) (f : Fin k → R⟦X⟧)
    (hg₀ : IsUnit (constantCoeff g)) (hf₀ : ∀ j : Fin k, constantCoeff (f j) = 0)
    (hf₁ : ∀ j : Fin k, IsUnit (coeff 1 (f j))) : MultipleRiordanArray R k where
  g := g.expand k (NeZero.ne k)
  f j := (shift^[k - 1]) ((f j).expand k (NeZero.ne k))
  isUnit_constantCoeff_g := by rw [PowerSeries.constantCoeff_expand]; exact hg₀
  isSupportedOnDvd_g := isSupportedOnDvd_expand (NeZero.ne k) g
  constantCoeff_f j := by rw [iterate_shift_expand_eq_aeratedShift (NeZero.ne k) (hf₀ j)]; simp
  isSupportedOnDvd_shift_f j := by
    rw [iterate_shift_expand_eq_aeratedShift (NeZero.ne k) (hf₀ j)]
    exact isSupportedOnDvd_shift_aeratedShift (NeZero.ne k) (f j)
  isUnit_coeff_one_f j := by
    rw [iterate_shift_expand_eq_aeratedShift (NeZero.ne k) (hf₀ j), coeff_one_aeratedShift]
    exact hf₁ j
/-- Leading column series of `multipleRiordanOfFamily`. -/
@[simp] theorem multipleRiordanOfFamily_g (k : ℕ) [NeZero k] (g : R⟦X⟧) (f : Fin k → R⟦X⟧)
    (hg₀ : IsUnit (constantCoeff g)) (hf₀ : ∀ j : Fin k, constantCoeff (f j) = 0)
    (hf₁ : ∀ j : Fin k, IsUnit (coeff 1 (f j))) :
    (multipleRiordanOfFamily k g f hg₀ hf₀ hf₁).g = g.expand k (NeZero.ne k) := by rfl
/-- Multiplier series of `multipleRiordanOfFamily`. -/
@[simp] theorem multipleRiordanOfFamily_f (k : ℕ) [NeZero k] (g : R⟦X⟧) (f : Fin k → R⟦X⟧)
    (hg₀ : IsUnit (constantCoeff g)) (hf₀ : ∀ j : Fin k, constantCoeff (f j) = 0)
    (hf₁ : ∀ j : Fin k, IsUnit (coeff 1 (f j))) (j : Fin k) :
    (multipleRiordanOfFamily k g f hg₀ hf₀ hf₁).f j = aeratedShift k (NeZero.ne k) (f j) :=
  iterate_shift_expand_eq_aeratedShift (NeZero.ne k) (hf₀ j)

/-- Every `k`-multiple Riordan array arises uniquely via `multipleRiordanOfFamily`. -/
theorem exists_multipleRiordanOfFamily {k : ℕ} [NeZero k] (D : MultipleRiordanArray R k) :
    ∃ (g : R⟦X⟧) (f : Fin k → R⟦X⟧) (hg₀ : IsUnit (constantCoeff g))
      (hf₀ : ∀ j : Fin k, constantCoeff (f j) = 0)
      (hf₁ : ∀ j : Fin k, IsUnit (coeff 1 (f j))),
      multipleRiordanOfFamily k g f hg₀ hf₀ hf₁ = D ∧
        ∀ (g' : R⟦X⟧) (f' : Fin k → R⟦X⟧) (hg₀' : IsUnit (constantCoeff g'))
          (hf₀' : ∀ j : Fin k, constantCoeff (f' j) = 0)
          (hf₁' : ∀ j : Fin k, IsUnit (coeff 1 (f' j))),
          multipleRiordanOfFamily k g' f' hg₀' hf₀' hf₁' = D → g' = g ∧ f' = f := by
  refine ⟨D.contractG, fun j ↦ PowerSeries.X * D.contractF j,
    by rw [constantCoeff_contractG]; exact D.isUnit_constantCoeff_g, fun _ ↦ by simp, fun j ↦ by
      rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, constantCoeff_contractF]
      exact D.isUnit_coeff_one_f j,
    MultipleRiordanArray.ext D.expand_contractG (funext fun j ↦ by
      rw [multipleRiordanOfFamily_f, aeratedShift_def, shift_X_mul, D.X_mul_expand_contractF j]),
    fun g' f' _ hf₀' _ hEq ↦ ⟨?_, funext fun j ↦ ?_⟩⟩
  · have h1 := congrArg (fun E ↦ contract k E.g) hEq
    rwa [multipleRiordanOfFamily_g, contract_expand (NeZero.ne k), ← contractG_def] at h1
  · have h1 := congrArg (fun E : MultipleRiordanArray R k ↦ contract k (shift (E.f j))) hEq
    rw [multipleRiordanOfFamily_f, contract_shift_aeratedShift (NeZero.ne k),
      ← contractF_def] at h1
    have h2 := congrArg (PowerSeries.X * ·) h1
    rwa [X_mul_shift_of_constantCoeff_zero (hf₀' j)] at h2

/-- Construct `(g(X^2), f₁(X^2)/X, f₂(X^2)/X)` in `DoubleRiordanArray R`. -/
noncomputable def doubleRiordanOfPair (g f₁ f₂ : R⟦X⟧) (hg₀ : IsUnit (constantCoeff g))
    (hf₁₀ : constantCoeff f₁ = 0) (hf₁₁ : IsUnit (coeff 1 f₁))
    (hf₂₀ : constantCoeff f₂ = 0) (hf₂₁ : IsUnit (coeff 1 f₂)) : DoubleRiordanArray R :=
  multipleRiordanOfFamily 2 g ![f₁, f₂] hg₀
    (fun j ↦ by fin_cases j <;> assumption) (fun j ↦ by fin_cases j <;> assumption)
/-- Leading column series of `doubleRiordanOfPair`. -/
@[simp] theorem doubleRiordanOfPair_g (g f₁ f₂ : R⟦X⟧) (hg₀ : IsUnit (constantCoeff g))
    (hf₁₀ : constantCoeff f₁ = 0) (hf₁₁ : IsUnit (coeff 1 f₁))
    (hf₂₀ : constantCoeff f₂ = 0) (hf₂₁ : IsUnit (coeff 1 f₂)) :
    (doubleRiordanOfPair g f₁ f₂ hg₀ hf₁₀ hf₁₁ hf₂₀ hf₂₁).g = g.expand 2 (by decide) :=
  multipleRiordanOfFamily_g ..
/-- First multiplier series of `doubleRiordanOfPair`. -/
@[simp] theorem doubleRiordanOfPair_f_zero (g f₁ f₂ : R⟦X⟧) (hg₀ : IsUnit (constantCoeff g))
    (hf₁₀ : constantCoeff f₁ = 0) (hf₁₁ : IsUnit (coeff 1 f₁))
    (hf₂₀ : constantCoeff f₂ = 0) (hf₂₁ : IsUnit (coeff 1 f₂)) :
    (doubleRiordanOfPair g f₁ f₂ hg₀ hf₁₀ hf₁₁ hf₂₀ hf₂₁).f 0 =
      aeratedShift 2 (by decide) f₁ := multipleRiordanOfFamily_f 2 g ![f₁, f₂] hg₀ _ _ 0
/-- Second multiplier series of `doubleRiordanOfPair`. -/
@[simp] theorem doubleRiordanOfPair_f_one (g f₁ f₂ : R⟦X⟧) (hg₀ : IsUnit (constantCoeff g))
    (hf₁₀ : constantCoeff f₁ = 0) (hf₁₁ : IsUnit (coeff 1 f₁))
    (hf₂₀ : constantCoeff f₂ = 0) (hf₂₁ : IsUnit (coeff 1 f₂)) :
    (doubleRiordanOfPair g f₁ f₂ hg₀ hf₁₀ hf₁₁ hf₂₀ hf₂₁).f 1 =
      aeratedShift 2 (by decide) f₂ := multipleRiordanOfFamily_f 2 g ![f₁, f₂] hg₀ _ _ 1

/-- Every double Riordan array arises uniquely as `(g(X^2), f₁(X^2)/X, f₂(X^2)/X)`. -/
theorem exists_doubleRiordanOfPair (D : DoubleRiordanArray R) :
    ∃ g f₁ f₂ : R⟦X⟧, ∃ (hg₀ : IsUnit (constantCoeff g))
      (hf₁₀ : constantCoeff f₁ = 0) (hf₁₁ : IsUnit (coeff 1 f₁))
      (hf₂₀ : constantCoeff f₂ = 0) (hf₂₁ : IsUnit (coeff 1 f₂)),
      doubleRiordanOfPair g f₁ f₂ hg₀ hf₁₀ hf₁₁ hf₂₀ hf₂₁ = D ∧
        ∀ (g' f₁' f₂' : R⟦X⟧) (hg₀' : IsUnit (constantCoeff g'))
          (hf₁₀' : constantCoeff f₁' = 0) (hf₁₁' : IsUnit (coeff 1 f₁'))
          (hf₂₀' : constantCoeff f₂' = 0) (hf₂₁' : IsUnit (coeff 1 f₂')),
          doubleRiordanOfPair g' f₁' f₂' hg₀' hf₁₀' hf₁₁' hf₂₀' hf₂₁' = D →
            g' = g ∧ f₁' = f₁ ∧ f₂' = f₂ := by
  obtain ⟨g, f, hg₀, hf₀, hf₁, hEq, hUniq⟩ := exists_multipleRiordanOfFamily D
  refine ⟨g, f 0, f 1, hg₀, hf₀ 0, hf₁ 0, hf₀ 1, hf₁ 1,
    (DoubleRiordanArray.ext₂ (by simp) (by simp) (by simp)).trans hEq, ?_⟩
  intro g' f₁' f₂' hg₀' hf₁₀' hf₁₁' hf₂₀' hf₂₁' hD'
  obtain ⟨hg_eq, hf_eq⟩ := hUniq g' ![f₁', f₂'] hg₀' _ _ hD'
  exact ⟨hg_eq, congrFun hf_eq 0, congrFun hf_eq 1⟩
end Constructors

/-! ### 3. Almost Appell Subgroups -/
section AlmostAppellSubgroups

private lemma eq_of_contract_eq {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    {E₁ E₂ : MultipleRiordanArray R m}
    (hg : E₁.contractG = E₂.contractG) (hf : ∀ s : Fin m, E₁.contractF s = E₂.contractF s) :
    E₁ = E₂ :=
  MultipleRiordanArray.ext (by rw [← E₁.expand_contractG, hg, E₂.expand_contractG])
    (funext fun s ↦ by rw [← E₁.X_mul_expand_contractF s, hf s, E₂.X_mul_expand_contractF s])

private lemma contractF_eq_one_of_f_eq_X {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    {D : MultipleRiordanArray R m} {i : Fin m} (h : D.f i = PowerSeries.X) :
    D.contractF i = 1 := by
  rw [contractF_def, h, PowerSeries.shift_X, PowerSeries.contract_one (NeZero.ne m)]

/-- The `i`-th almost Appell subgroup of `MultipleRiordanArray R (k + 1)`, fixing `D.f i = X`. -/
noncomputable def almostAppellSubgroup (R : Type*) [CommRing R] (k : ℕ)
    (i : Fin (k + 1)) : Subgroup (MultipleRiordanArray R (k + 1)) where
  carrier := {D | D.f i = PowerSeries.X}
  one_mem' := one_f i
  mul_mem' {D₁ D₂} h₁ h₂ := by
    change (D₁ * D₂).f i = PowerSeries.X
    rw [mul_f, contractF_eq_one_of_f_eq_X h₂, subst_one, mul_one, h₁]
  inv_mem' {D} h := by
    change (D⁻¹).f i = PowerSeries.X
    have hmul := congrArg (fun E : MultipleRiordanArray R (k + 1) ↦ E.f i) (inv_mul_cancel D)
    rwa [one_f, mul_f, contractF_eq_one_of_f_eq_X h, subst_one, mul_one] at hmul
/-- Membership characterization for `almostAppellSubgroup`. -/
@[simp, grind =] theorem mem_almostAppellSubgroup {R : Type*} [CommRing R] {k : ℕ}
    {i : Fin (k + 1)} {D : MultipleRiordanArray R (k + 1)} :
    D ∈ almostAppellSubgroup R k i ↔ D.f i = PowerSeries.X := Iff.rfl

/-- Parametric family characterization of `almostAppellSubgroup R k i`. -/
theorem mem_almostAppellSubgroup_iff {R : Type*} [CommRing R] {k : ℕ}
    {i : Fin (k + 1)} {D : MultipleRiordanArray R (k + 1)} :
    D ∈ almostAppellSubgroup R k i ↔
      ∃ (g : R⟦X⟧) (f : Fin k → R⟦X⟧), IsUnit (constantCoeff g) ∧
        (∀ j : Fin k, constantCoeff (f j) = 0) ∧ (∀ j : Fin k, IsUnit (coeff 1 (f j))) ∧
        D.g = g.expand (k + 1) (Nat.succ_ne_zero k) ∧
        D.f = insertXFin i (fun j ↦ aeratedShift (k + 1) (Nat.succ_ne_zero k) (f j)) := by
  constructor
  · intro hmem; rw [mem_almostAppellSubgroup] at hmem
    refine ⟨D.contractG, fun j ↦ PowerSeries.X * D.contractF (i.succAbove j),
      by rw [constantCoeff_contractG]; exact D.isUnit_constantCoeff_g, fun _ ↦ by simp, fun j ↦ by
        rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, constantCoeff_contractF]
        exact D.isUnit_coeff_one_f (i.succAbove j),
      D.expand_contractG.symm, funext ?_⟩
    rw [Fin.forall_iff_succAbove i]; refine ⟨by rw [insertXFin_apply_same, hmem], fun j ↦ ?_⟩
    rw [insertXFin_apply_succAbove, aeratedShift_def, shift_X_mul,
      D.X_mul_expand_contractF (i.succAbove j)]
  · rintro ⟨_, _, _, _, _, _, hf⟩; rw [mem_almostAppellSubgroup, hf, insertXFin_apply_same]

/-- The `i`-th almost Appell subgroup of `Combinatorics.TripleRiordanArray R` (`i : Fin 3`). -/
noncomputable def tripleAlmostAppellSubgroup (R : Type*) [CommRing R] (i : Fin 3) :
    Subgroup (TripleRiordanArray R) := almostAppellSubgroup R 2 i
/-- Membership characterization for `tripleAlmostAppellSubgroup`. -/
@[simp, grind =] theorem mem_tripleAlmostAppellSubgroup {R : Type*} [CommRing R] {i : Fin 3}
    {D : TripleRiordanArray R} : D ∈ tripleAlmostAppellSubgroup R i ↔ D.f i = PowerSeries.X :=
  Iff.rfl
/-- The type-1 almost Appell subgroup of `TripleRiordanArray R`, fixing `f 0 = X`. -/
noncomputable def type1TripleAlmostAppellSubgroup (R : Type*) [CommRing R] :
    Subgroup (TripleRiordanArray R) := tripleAlmostAppellSubgroup R 0
/-- Membership characterization for `type1TripleAlmostAppellSubgroup`. -/
@[simp, grind =] theorem mem_type1TripleAlmostAppellSubgroup {R : Type*} [CommRing R]
    {D : TripleRiordanArray R} : D ∈ type1TripleAlmostAppellSubgroup R ↔ D.f 0 = PowerSeries.X :=
  Iff.rfl
/-- The type-2 almost Appell subgroup of `TripleRiordanArray R`, fixing `f 1 = X`. -/
noncomputable def type2TripleAlmostAppellSubgroup (R : Type*) [CommRing R] :
    Subgroup (TripleRiordanArray R) := tripleAlmostAppellSubgroup R 1
/-- Membership characterization for `type2TripleAlmostAppellSubgroup`. -/
@[simp, grind =] theorem mem_type2TripleAlmostAppellSubgroup {R : Type*} [CommRing R]
    {D : TripleRiordanArray R} : D ∈ type2TripleAlmostAppellSubgroup R ↔ D.f 1 = PowerSeries.X :=
  Iff.rfl
/-- The type-3 almost Appell subgroup of `TripleRiordanArray R`, fixing `f 2 = X`. -/
noncomputable def type3TripleAlmostAppellSubgroup (R : Type*) [CommRing R] :
    Subgroup (TripleRiordanArray R) := tripleAlmostAppellSubgroup R 2
/-- Membership characterization for `type3TripleAlmostAppellSubgroup`. -/
@[simp, grind =] theorem mem_type3TripleAlmostAppellSubgroup {R : Type*} [CommRing R]
    {D : TripleRiordanArray R} : D ∈ type3TripleAlmostAppellSubgroup R ↔ D.f 2 = PowerSeries.X :=
  Iff.rfl

/-- Explicit set characterization of `type1TripleAlmostAppellSubgroup R`. -/
theorem mem_type1TripleAlmostAppellSubgroup_iff {R : Type*} [CommRing R]
    {D : TripleRiordanArray R} : D ∈ type1TripleAlmostAppellSubgroup R ↔
      ∃ g f₁ f₂ : R⟦X⟧, IsUnit (constantCoeff g) ∧ constantCoeff f₁ = 0 ∧
        IsUnit (coeff 1 f₁) ∧ constantCoeff f₂ = 0 ∧ IsUnit (coeff 1 f₂) ∧
        D.g = g.expand 3 (by decide) ∧ D.f 0 = PowerSeries.X ∧
        D.f 1 = aeratedShift 3 (by decide) f₁ ∧ D.f 2 = aeratedShift 3 (by decide) f₂ := by
  change D ∈ almostAppellSubgroup R 2 0 ↔ _; rw [mem_almostAppellSubgroup_iff]; constructor
  · rintro ⟨g, f, hg₀, hf₀, hf₁, hDg, hDf⟩
    exact ⟨g, f 0, f 1, hg₀, hf₀ 0, hf₁ 0, hf₀ 1, hf₁ 1, hDg, by rw [hDf, insertXFin_apply_same],
      by simpa using (congrFun hDf 1).trans (insertXFin_apply_succAbove (0 : Fin 3) _ 0),
      by simpa using (congrFun hDf 2).trans (insertXFin_apply_succAbove (0 : Fin 3) _ 1)⟩
  · rintro ⟨g, f₁, f₂, hg₀, hf₁₀, hf₁₁, hf₂₀, hf₂₁, hDg, h0, h1, h2⟩
    refine ⟨g, ![f₁, f₂], hg₀, fun j ↦ by fin_cases j <;> assumption,
      fun j ↦ by fin_cases j <;> assumption, hDg, funext fun s ↦ ?_⟩
    fin_cases s
    · simp [h0]
    · simpa [h1] using (insertXFin_apply_succAbove (0 : Fin 3)
        (fun j : Fin 2 ↦ aeratedShift 3 (by decide) (![f₁, f₂] j)) 0).symm
    · simpa [h2] using (insertXFin_apply_succAbove (0 : Fin 3)
        (fun j : Fin 2 ↦ aeratedShift 3 (by decide) (![f₁, f₂] j)) 1).symm
end AlmostAppellSubgroups

/-! ### 4. Generalized Monomorphism and Monomorphism Theorem II -/
section Monomorphisms
variable {R : Type*} [CommRing R]

private noncomputable def chiKFun (k : ℕ) [NeZero k] (i : Fin (k + 1))
    (D : MultipleRiordanArray R k) : MultipleRiordanArray R (k + 1) where
  g := liftSuccG k D.g
  f := insertXFin i (fun j ↦ liftSuccF k (D.f j))
  isUnit_constantCoeff_g := by rw [constantCoeff_liftSuccG]; exact D.isUnit_constantCoeff_g
  isSupportedOnDvd_g := isSupportedOnDvd_liftSuccG k D.g
  constantCoeff_f := Fin.forall_iff_succAbove (P := fun s ↦
    constantCoeff (insertXFin i (fun j ↦ liftSuccF k (D.f j)) s) = 0) i |>.mpr
    ⟨by simp, fun _ ↦ by simp⟩
  isSupportedOnDvd_shift_f := Fin.forall_iff_succAbove (P := fun s ↦
    IsSupportedOnDvd (k + 1) (shift (insertXFin i (fun j ↦ liftSuccF k (D.f j)) s))) i |>.mpr
    ⟨by simp [PowerSeries.shift_X], fun j ↦ by
      rw [insertXFin_apply_succAbove]; exact isSupportedOnDvd_shift_liftSuccF k (D.f j)⟩
  isUnit_coeff_one_f := Fin.forall_iff_succAbove (P := fun s ↦
    IsUnit (coeff 1 (insertXFin i (fun j ↦ liftSuccF k (D.f j)) s))) i |>.mpr
    ⟨by simp, fun j ↦ by simp [D.isUnit_coeff_one_f j]⟩

private lemma chiKFun_contractG (k : ℕ) [NeZero k] (i : Fin (k + 1))
    (D : MultipleRiordanArray R k) : (chiKFun k i D).contractG = D.contractG := by
  rw [contractG_def]; exact (contract_succ_liftSuccG k D.g).trans D.contractG_def.symm

private lemma chiKFun_contractF_same (k : ℕ) [NeZero k] (i : Fin (k + 1))
    (D : MultipleRiordanArray R k) : (chiKFun k i D).contractF i = 1 := by
  have hf : (chiKFun k i D).f = insertXFin i (fun j ↦ liftSuccF k (D.f j)) := rfl
  rw [contractF_def, hf, insertXFin_apply_same, PowerSeries.shift_X,
    PowerSeries.contract_one (Nat.succ_ne_zero k)]

private lemma chiKFun_contractF_succAbove (k : ℕ) [NeZero k] (i : Fin (k + 1))
    (D : MultipleRiordanArray R k) (j : Fin k) :
    (chiKFun k i D).contractF (i.succAbove j) = D.contractF j := by
  have hf : (chiKFun k i D).f = insertXFin i (fun r ↦ liftSuccF k (D.f r)) := rfl
  rw [contractF_def, hf, insertXFin_apply_succAbove, contract_shift_liftSuccF, ← contractF_def]

private lemma chiKFun_contractProdF (k : ℕ) [NeZero k] (i : Fin (k + 1))
    (D : MultipleRiordanArray R k) : (chiKFun k i D).contractProdF = D.contractProdF := by
  rw [contractProdF_def, contractProdF_def, Fin.prod_univ_succAbove _ i,
    chiKFun_contractF_same, one_mul]
  exact congrArg (PowerSeries.X * ·)
    (Finset.prod_congr rfl fun j _ ↦ chiKFun_contractF_succAbove k i D j)

/-- The `i`-th generalized monomorphism `MultipleRiordanArray R k →*`
`MultipleRiordanArray R (k + 1)` (`k ≥ 1`), placing `PowerSeries.X` in slot `i : Fin (k + 1)`. -/
noncomputable def chiK (k : ℕ) [NeZero k] (i : Fin (k + 1)) :
    MultipleRiordanArray R k →* MultipleRiordanArray R (k + 1) where
  toFun := chiKFun k i
  map_one' := MultipleRiordanArray.ext (by
      change liftSuccG k (1 : MultipleRiordanArray R k).g = _
      rw [one_g, one_g, liftSuccG_one (NeZero.ne k)]) (funext <|
    Fin.forall_iff_succAbove (P := fun s ↦
        (chiKFun k i (1 : MultipleRiordanArray R k)).f s =
          (1 : MultipleRiordanArray R (k + 1)).f s) i |>.mpr
      ⟨by simp [chiKFun], fun j ↦ by
        change insertXFin i (fun r ↦ liftSuccF k ((1 : MultipleRiordanArray R k).f r))
          (i.succAbove j) = _
        rw [insertXFin_apply_succAbove, one_f, one_f, liftSuccF_X (NeZero.ne k)]⟩)
  map_mul' D₁ D₂ := eq_of_contract_eq
    (by rw [chiKFun_contractG, contractG_mul, contractG_mul, chiKFun_contractG,
      chiKFun_contractG, chiKFun_contractProdF])
    (Fin.forall_iff_succAbove i |>.mpr
      ⟨by rw [chiKFun_contractF_same, contractF_mul, chiKFun_contractF_same,
          chiKFun_contractF_same, subst_one, mul_one],
        fun j ↦ by rw [chiKFun_contractF_succAbove, contractF_mul, contractF_mul,
          chiKFun_contractF_succAbove, chiKFun_contractF_succAbove, chiKFun_contractProdF]⟩)
/-- Leading column series of `chiK k i D`. -/
@[simp] theorem chiK_g (k : ℕ) [NeZero k] (i : Fin (k + 1)) (D : MultipleRiordanArray R k) :
    (chiK k i D).g = liftSuccG k D.g := by rfl
/-- Multiplier family of `chiK k i D`. -/
@[simp] theorem chiK_f (k : ℕ) [NeZero k] (i : Fin (k + 1)) (D : MultipleRiordanArray R k) :
    (chiK k i D).f = insertXFin i (fun j ↦ liftSuccF k (D.f j)) := by rfl
/-- At the inserted slot `i`, `(chiK k i D).f i = PowerSeries.X`. -/
theorem chiK_f_same (k : ℕ) [NeZero k] (i : Fin (k + 1)) (D : MultipleRiordanArray R k) :
    (chiK k i D).f i = PowerSeries.X := by simp
/-- Away from slot `i`, `(chiK k i D).f (i.succAbove j) = liftSuccF k (D.f j)`. -/
theorem chiK_f_succAbove (k : ℕ) [NeZero k] (i : Fin (k + 1)) (D : MultipleRiordanArray R k)
    (j : Fin k) : (chiK k i D).f (i.succAbove j) = liftSuccF k (D.f j) := by simp
/-- Contraction of `(chiK k i D).g` equals `D.contractG`. -/
theorem chiK_contractG (k : ℕ) [NeZero k] (i : Fin (k + 1)) (D : MultipleRiordanArray R k) :
    (chiK k i D).contractG = D.contractG := chiKFun_contractG k i D
/-- Contraction of `(chiK k i D).prodF` equals `D.contractProdF`. -/
theorem chiK_contractProdF (k : ℕ) [NeZero k] (i : Fin (k + 1)) (D : MultipleRiordanArray R k) :
    (chiK k i D).contractProdF = D.contractProdF := chiKFun_contractProdF k i D

/-- Explicit action of `chiK k i` on `(g(X^k), f₀(X^k)/X^(k-1), ..., f_{k-1}(X^k)/X^(k-1))`. -/
theorem chiK_apply (k : ℕ) [NeZero k] (i : Fin (k + 1)) (g : R⟦X⟧) (f : Fin k → R⟦X⟧)
    (hg₀ : IsUnit (constantCoeff g)) (hf₀ : ∀ j : Fin k, constantCoeff (f j) = 0)
    (hf₁ : ∀ j : Fin k, IsUnit (coeff 1 (f j))) :
    (chiK k i (multipleRiordanOfFamily k g f hg₀ hf₀ hf₁)).g =
        g.expand (k + 1) (Nat.succ_ne_zero k) ∧
      (chiK k i (multipleRiordanOfFamily k g f hg₀ hf₀ hf₁)).f =
        insertXFin i (fun j ↦ aeratedShift (k + 1) (Nat.succ_ne_zero k) (f j)) :=
  ⟨by rw [chiK_g, multipleRiordanOfFamily_g, liftSuccG_expand (NeZero.ne k)],
    by rw [chiK_f]; congr 1; funext j; rw [multipleRiordanOfFamily_f, liftSuccF_aeratedShift]⟩

/-- `chiK k i` is an injective group homomorphism. -/
theorem chiK_injective (k : ℕ) [NeZero k] (i : Fin (k + 1)) :
    Function.Injective (chiK k i (R := R)) := fun D₁ D₂ h ↦ eq_of_contract_eq
  (by rw [← chiK_contractG k i D₁, ← chiK_contractG k i D₂]; exact congrArg contractG h)
  fun j ↦ by
    rw [← chiKFun_contractF_succAbove k i D₁ j, ← chiKFun_contractF_succAbove k i D₂ j]
    exact congrArg (fun E : MultipleRiordanArray R (k + 1) ↦ E.contractF (i.succAbove j)) h

/-- The image of `chiK k i` is precisely `almostAppellSubgroup R k i`. -/
theorem chiK_range_eq_almostAppellSubgroup (k : ℕ) [NeZero k] (i : Fin (k + 1)) :
    (chiK k i (R := R)).range = almostAppellSubgroup R k i := by
  ext E; constructor
  · rintro ⟨D, rfl⟩; rw [mem_almostAppellSubgroup, chiK_f_same]
  · intro hE; rw [mem_almostAppellSubgroup] at hE
    refine ⟨multipleRiordanOfFamily k E.contractG
      (fun j ↦ PowerSeries.X * E.contractF (i.succAbove j))
      (by rw [constantCoeff_contractG]; exact E.isUnit_constantCoeff_g) (fun _ ↦ by simp)
      (fun j ↦ by
        rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, constantCoeff_contractF]
        exact E.isUnit_coeff_one_f (i.succAbove j)),
      MultipleRiordanArray.ext
        (by rw [chiK_g, multipleRiordanOfFamily_g, liftSuccG_expand (NeZero.ne k),
          E.expand_contractG])
        (funext <| Fin.forall_iff_succAbove i |>.mpr ⟨by rw [chiK_f_same, hE], fun j ↦ by
          rw [chiK_f_succAbove, multipleRiordanOfFamily_f, liftSuccF_aeratedShift (NeZero.ne k),
            aeratedShift_def, shift_X_mul, E.X_mul_expand_contractF (i.succAbove j)]⟩)⟩

/-- Multiplicative group isomorphism `MultipleRiordanArray R k ≃* almostAppellSubgroup R k i`. -/
noncomputable def multipleRiordanEquivAlmostAppell (k : ℕ) [NeZero k] (i : Fin (k + 1)) :
    MultipleRiordanArray R k ≃* almostAppellSubgroup R k i :=
  MulEquiv.ofBijective
    ((chiK k i).codRestrict (almostAppellSubgroup R k i) fun D ↦ by
      rw [mem_almostAppellSubgroup, chiK_f_same])
    ⟨fun _ _ h ↦ chiK_injective k i (congrArg Subtype.val h), fun ⟨E, hE⟩ ↦ by
      obtain ⟨D, hD⟩ : E ∈ (chiK k i (R := R)).range := by
        rwa [chiK_range_eq_almostAppellSubgroup]
      exact ⟨D, Subtype.ext hD⟩⟩
/-- Forward coercion of `multipleRiordanEquivAlmostAppell`. -/
@[simp] theorem multipleRiordanEquivAlmostAppell_apply (k : ℕ) [NeZero k] (i : Fin (k + 1))
    (D : MultipleRiordanArray R k) :
    ((multipleRiordanEquivAlmostAppell k i D : almostAppellSubgroup R k i) :
      MultipleRiordanArray R (k + 1)) = chiK k i D := by rfl
/-- Inverse evaluation of `multipleRiordanEquivAlmostAppell` under `chiK k i`. -/
@[simp] theorem chiK_multipleRiordanEquivAlmostAppell_symm (k : ℕ) [NeZero k] (i : Fin (k + 1))
    (E : almostAppellSubgroup R k i) :
    chiK k i ((multipleRiordanEquivAlmostAppell k i).symm E) = E.1 :=
  congrArg Subtype.val ((multipleRiordanEquivAlmostAppell k i).apply_symm_apply E)

/-- Over any nontrivial commutative ring `R`, the `k + 1` almost Appell subgroups are pairwise
distinct. -/
theorem almostAppellSubgroup_pairwise_distinct [Nontrivial R] (k : ℕ) [NeZero k] :
    Pairwise fun i j : Fin (k + 1) ↦
      almostAppellSubgroup R k i ≠ almostAppellSubgroup R k j := by
  intro i j hij hEq
  let f₀ : R⟦X⟧ := PowerSeries.X + PowerSeries.X ^ 2
  let E := multipleRiordanOfFamily k (1 : R⟦X⟧) (fun _ ↦ f₀) (by simp)
    (fun _ ↦ by simp [f₀]) (fun _ ↦ by simp [f₀, coeff_X_pow])
  have hmem : chiK k i E ∈ almostAppellSubgroup R k j :=
    hEq ▸ mem_almostAppellSubgroup.mpr (chiK_f_same k i E)
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hf := mem_almostAppellSubgroup.mp hmem
  have hEf : E.f r = aeratedShift k (NeZero.ne k) f₀ := multipleRiordanOfFamily_f ..
  rw [chiK_f_succAbove, hEf, liftSuccF_aeratedShift (NeZero.ne k)] at hf
  have h1 := congrArg (fun p ↦ coeff 1 (contract (k + 1) (shift p))) hf
  simp [f₀, PowerSeries.contract_one (Nat.succ_ne_zero k)] at h1

/-- Over any nontrivial commutative ring `R`, the `k + 1` ranges `(chiK k i).range` are
pairwise distinct. -/
theorem chiK_range_pairwise_distinct [Nontrivial R] (k : ℕ) [NeZero k] :
    Pairwise fun i j : Fin (k + 1) ↦
      (chiK k i (R := R)).range ≠ (chiK k j (R := R)).range := by
  intro i j hij; rw [chiK_range_eq_almostAppellSubgroup, chiK_range_eq_almostAppellSubgroup]
  exact almostAppellSubgroup_pairwise_distinct k hij

/-- Generalized Monomorphism Theorem: `MultipleRiordanArray R (k + 1)` contains at least
`k + 1` distinct subgroups each isomorphic to `MultipleRiordanArray R k`. -/
theorem generalized_monomorphism [Nontrivial R] (k : ℕ) [NeZero k] :
    ∃ S : Finset (Subgroup (MultipleRiordanArray R (k + 1))),
      S.card = k + 1 ∧ ∀ H ∈ S, Nonempty (MultipleRiordanArray R k ≃* H) := by
  classical
  refine ⟨Finset.univ.image (almostAppellSubgroup R k), ?_, fun H hH ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ fun i j h ↦ ?_, Finset.card_fin]
    by_contra hij; exact almostAppellSubgroup_pairwise_distinct (R := R) k hij h
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH; exact ⟨multipleRiordanEquivAlmostAppell k i⟩

/-- The `i`-th monomorphism `DoubleRiordanArray R →* TripleRiordanArray R` (`i : Fin 3`). -/
noncomputable def chiAt (i : Fin 3) : DoubleRiordanArray R →* TripleRiordanArray R := chiK 2 i
/-- Unfolding formula for `chiAt`. -/
theorem chiAt_def (i : Fin 3) : chiAt (R := R) i = chiK 2 i := by rfl
/-- Leading column series of `chiAt i D`. -/
@[simp] theorem chiAt_g (i : Fin 3) (D : DoubleRiordanArray R) :
    (chiAt i D).g = liftSuccG 2 D.g := by rfl
/-- Multiplier family of `chiAt i D`. -/
@[simp] theorem chiAt_f (i : Fin 3) (D : DoubleRiordanArray R) :
    (chiAt i D).f = insertXFin i (fun j ↦ liftSuccF 2 (D.f j)) := by rfl
/-- The canonical type-1 monomorphism `DoubleRiordanArray R →* TripleRiordanArray R`. -/
noncomputable def chi : DoubleRiordanArray R →* TripleRiordanArray R := chiAt 0
/-- Unfolding formula for `chi`. -/
theorem chi_def : (chi : DoubleRiordanArray R →* TripleRiordanArray R) = chiAt 0 := by rfl
/-- Specialization compatibility: `chiK 2 0 = chi`. -/
theorem chiK_two_zero_eq_chi :
    (chiK 2 0 : DoubleRiordanArray R →* TripleRiordanArray R) = chi := by rw [chi_def, chiAt_def]
/-- Leading column series of `chi D`. -/
@[simp] theorem chi_g (D : DoubleRiordanArray R) : (chi D).g = liftSuccG 2 D.g := by rfl
/-- First multiplier series `(chi D).f 0 = PowerSeries.X`. -/
@[simp] theorem chi_f_zero (D : DoubleRiordanArray R) : (chi D).f 0 = PowerSeries.X := by
  rw [chi_def, chiAt_f, insertXFin_apply_same]
/-- Second multiplier series `(chi D).f 1 = liftSuccF 2 (D.f 0)`. -/
@[simp] theorem chi_f_one (D : DoubleRiordanArray R) : (chi D).f 1 = liftSuccF 2 (D.f 0) :=
  (congrFun (chiAt_f (0 : Fin 3) D) 1).trans (insertXFin_apply_succAbove (0 : Fin 3) _ 0)
/-- Third multiplier series `(chi D).f 2 = liftSuccF 2 (D.f 1)`. -/
@[simp] theorem chi_f_two (D : DoubleRiordanArray R) : (chi D).f 2 = liftSuccF 2 (D.f 1) :=
  (congrFun (chiAt_f (0 : Fin 3) D) 2).trans (insertXFin_apply_succAbove (0 : Fin 3) _ 1)

/-- Explicit Monomorphism II formula: `chi` sends `(g(X^2), f₁(X^2)/X, f₂(X^2)/X)` to
`(g(X^3), X, f₁(X^3)/X^2, f₂(X^3)/X^2)`. -/
theorem chi_apply (g f₁ f₂ : R⟦X⟧) (hg₀ : IsUnit (constantCoeff g))
    (hf₁₀ : constantCoeff f₁ = 0) (hf₁₁ : IsUnit (coeff 1 f₁))
    (hf₂₀ : constantCoeff f₂ = 0) (hf₂₁ : IsUnit (coeff 1 f₂)) :
    (chi (doubleRiordanOfPair g f₁ f₂ hg₀ hf₁₀ hf₁₁ hf₂₀ hf₂₁)).g = g.expand 3 (by decide) ∧
      (chi (doubleRiordanOfPair g f₁ f₂ hg₀ hf₁₀ hf₁₁ hf₂₀ hf₂₁)).f 0 = PowerSeries.X ∧
      (chi (doubleRiordanOfPair g f₁ f₂ hg₀ hf₁₀ hf₁₁ hf₂₀ hf₂₁)).f 1 =
        aeratedShift 3 (by decide) f₁ ∧
      (chi (doubleRiordanOfPair g f₁ f₂ hg₀ hf₁₀ hf₁₁ hf₂₀ hf₂₁)).f 2 =
        aeratedShift 3 (by decide) f₂ :=
  ⟨by rw [chi_g, doubleRiordanOfPair_g, liftSuccG_expand (by decide)], chi_f_zero _,
    by rw [chi_f_one, doubleRiordanOfPair_f_zero, liftSuccF_aeratedShift (by decide)],
    by rw [chi_f_two, doubleRiordanOfPair_f_one, liftSuccF_aeratedShift (by decide)]⟩

/-- `chiAt i` is injective for every `i : Fin 3`. -/
theorem chiAt_injective (i : Fin 3) : Function.Injective (chiAt (R := R) i) := chiK_injective 2 i
/-- `chi` is injective. -/
theorem chi_injective : Function.Injective (chi (R := R)) := chiAt_injective 0
/-- The range of `chiAt i` equals `tripleAlmostAppellSubgroup R i`. -/
theorem chiAt_range_eq_tripleAlmostAppellSubgroup (i : Fin 3) :
    (chiAt (R := R) i).range = tripleAlmostAppellSubgroup R i :=
  chiK_range_eq_almostAppellSubgroup 2 i
/-- Group isomorphism `DoubleRiordanArray R ≃* tripleAlmostAppellSubgroup R i` (`i : Fin 3`). -/
noncomputable def doubleRiordanEquivTripleAlmostAppell (i : Fin 3) :
    DoubleRiordanArray R ≃* tripleAlmostAppellSubgroup R i := multipleRiordanEquivAlmostAppell 2 i
/-- Forward coercion of `doubleRiordanEquivTripleAlmostAppell`. -/
@[simp] theorem doubleRiordanEquivTripleAlmostAppell_apply (i : Fin 3)
    (D : DoubleRiordanArray R) :
    ((doubleRiordanEquivTripleAlmostAppell i D : tripleAlmostAppellSubgroup R i) :
      TripleRiordanArray R) = chiAt i D := by rfl
/-- Over any nontrivial commutative ring `R`, the three almost Appell subgroups of
`TripleRiordanArray R` are pairwise distinct. -/
theorem tripleAlmostAppellSubgroup_pairwise_distinct [Nontrivial R] :
    Pairwise fun i j : Fin 3 ↦ tripleAlmostAppellSubgroup R i ≠ tripleAlmostAppellSubgroup R j :=
  almostAppellSubgroup_pairwise_distinct 2
end Monomorphisms

/-! ### 5. Formal-Root Identity Correspondence -/
section RootCorrespondence
variable {R : Type*} [CommRing R]

/-- The multiplier product `(chiK k i D).prodF` lifts `D.prodF` from `X^k` to `X^(k + 1)`. -/
theorem chiK_prodF_eq_liftSuccG (k : ℕ) [NeZero k] (i : Fin (k + 1))
    (D : MultipleRiordanArray R k) : (chiK k i D).prodF = liftSuccG k D.prodF := by
  rw [← (chiK k i D).expand_contractProdF, chiK_contractProdF, ← D.contract_prodF, liftSuccG_def]

/-- Root-identity correspondence: lifting `j ^ k = D.prodF` via `X^k ↦ X^(k + 1)` yields
`h ^ (k + 1) = D.contractProdF.expand (k + 1) _`. -/
theorem chiK_root_pow_eq (k : ℕ) [NeZero k] (i : Fin (k + 1)) (D : MultipleRiordanArray R k)
    {j h : R⟦X⟧} (hjk : j ^ k = D.prodF) (hhk : h ^ (k + 1) = (chiK k i D).prodF) :
    h ^ (k + 1) = liftSuccG k (j ^ k) ∧
      h ^ (k + 1) = D.contractProdF.expand (k + 1) (Nat.succ_ne_zero k) :=
  ⟨by rw [hhk, hjk, chiK_prodF_eq_liftSuccG],
    by rw [hhk, ← (chiK k i D).expand_contractProdF, chiK_contractProdF]⟩

/-- Root-substitution product correspondence for `chiK k i`. -/
theorem chiK_root_mul_identities (k : ℕ) [NeZero k] (i : Fin (k + 1))
    (D₁ D₂ : MultipleRiordanArray R k) {j h : R⟦X⟧}
    (hj₀ : constantCoeff j = 0) (hjk : j ^ k = D₁.prodF)
    (hh₀ : constantCoeff h = 0) (hhk : h ^ (k + 1) = (chiK k i D₁).prodF) :
    ((chiK k i D₁ * chiK k i D₂).g = (chiK k i D₁).g * (chiK k i D₂).g.subst h) ∧
      ((chiK k i D₂).g.subst h = liftSuccG k (D₂.g.subst j)) ∧
      (h * (chiK k i D₁ * chiK k i D₂).f i = h * PowerSeries.X) ∧
      ∀ r : Fin k,
        let Fr : R⟦X⟧ := PowerSeries.X * D₂.contractF r
        h ^ (k + 1) * (chiK k i D₁ * chiK k i D₂).f (i.succAbove r) =
            (chiK k i D₁).f (i.succAbove r) * Fr.subst (h ^ (k + 1)) ∧
          j ^ k * (D₁ * D₂).f r = D₁.f r * Fr.subst (j ^ k) ∧
          Fr.subst (h ^ (k + 1)) = liftSuccG k (Fr.subst (j ^ k)) := by
  have hsj : HasSubst j := .of_constantCoeff_zero' hj₀
  have hsh : HasSubst h := .of_constantCoeff_zero' hh₀
  have hpow_exp : h ^ (k + 1) = D₁.contractProdF.expand (k + 1) (Nat.succ_ne_zero k) :=
    (chiK_root_pow_eq k i D₁ hjk hhk).2
  have hjk_exp : j ^ k = D₁.contractProdF.expand k (NeZero.ne k) := by
    rw [hjk, D₁.expand_contractProdF]
  have hlift_subst (S : R⟦X⟧) : S.subst (h ^ (k + 1)) = liftSuccG k (S.subst (j ^ k)) := by
    have hexp (m : ℕ) (hm : m ≠ 0) : PowerSeries.expand m hm (S.subst D₁.contractProdF) =
        S.subst (PowerSeries.expand m hm D₁.contractProdF) :=
      PowerSeries.expand_subst m hm D₁.hasSubst_contractProdF S
    rw [hpow_exp, hjk_exp, ← hexp (k + 1) (Nat.succ_ne_zero k), ← hexp k (NeZero.ne k),
      liftSuccG_def, contract_expand (NeZero.ne k)]
  refine ⟨mul_g_of_pow_eq (chiK k i D₁) (chiK k i D₂) hh₀ hhk, ?_, by rw [← map_mul, chiK_f_same],
    fun r ↦ ?_⟩
  · have hDg_j : D₂.g.subst j = D₂.contractG.subst (j ^ k) := by
      conv_lhs => rw [← D₂.expand_contractG]
      exact subst_expand_eq_subst_pow (NeZero.ne k) D₂.contractG hsj
    rw [chiK_g, liftSuccG_def, ← D₂.contractG_def,
      subst_expand_eq_subst_pow (Nat.succ_ne_zero k) D₂.contractG hsh, hDg_j, hlift_subst]
  · let Fr : R⟦X⟧ := PowerSeries.X * D₂.contractF r
    have hsub_pow {m : ℕ} (hm : m ≠ 0) {u F : R⟦X⟧} (hu : HasSubst u)
        (hF : PowerSeries.X ^ (m - 1) * F = Fr.expand m hm) :
        u ^ (m - 1) * F.subst u = Fr.subst (u ^ m) := by
      have hsub := congrArg (subst u) hF
      rwa [subst_mul hu, subst_pow hu, subst_X hu, subst_expand_eq_subst_pow hm Fr hu] at hsub
    have hcFr : constantCoeff Fr = 0 := by simp [Fr]
    have hFr_h : h ^ k * ((chiK k i D₂).f (i.succAbove r)).subst h = Fr.subst (h ^ (k + 1)) := by
      refine hsub_pow (Nat.succ_ne_zero k) hsh ?_
      rw [Nat.succ_sub_one, chiK_f_succAbove, liftSuccF_def, ← D₂.contractF_def r]
      simpa [Fr, Nat.succ_sub_one, aeratedShift_def, shift_X_mul] using
        X_pow_sub_one_mul_aeratedShift (Nat.succ_ne_zero k) hcFr
    have hFr_j : j ^ (k - 1) * (D₂.f r).subst j = Fr.subst (j ^ k) := by
      refine hsub_pow (NeZero.ne k) hsj ?_
      rw [show D₂.f r = aeratedShift k (NeZero.ne k) Fr by
        dsimp [Fr]; rw [aeratedShift_def, shift_X_mul, D₂.X_mul_expand_contractF r]]
      exact X_pow_sub_one_mul_aeratedShift (NeZero.ne k) hcFr
    have hh := h_mul_mul_f_of_pow_eq (chiK k i D₁) (chiK k i D₂) (i.succAbove r) hh₀ hhk
    have hj := h_mul_mul_f_of_pow_eq D₁ D₂ r hj₀ hjk
    refine ⟨?_, ?_, hlift_subst Fr⟩
    · rw [show h ^ (k + 1) * (chiK k i D₁ * chiK k i D₂).f (i.succAbove r) =
          h ^ k * (h * (chiK k i D₁ * chiK k i D₂).f (i.succAbove r)) by ring, hh,
        mul_left_comm, hFr_h]
    · rw [show j ^ k * (D₁ * D₂).f r = j ^ (k - 1) * (j * (D₁ * D₂).f r) by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (NeZero.pos k)],
        hj, mul_left_comm, hFr_j]

/-- Constructive formal roots `j` and `h` matching `chiK_root_pow_eq` when `k, k + 1` are
invertible and `∏ r, [X¹](D.f r)` admits a `k`-th root `c` and `(k + 1)`-th root `d`. -/
theorem exists_chiK_roots_prodF (k : ℕ) [NeZero k] [Invertible (k : R)]
    [Invertible ((k + 1 : ℕ) : R)] (i : Fin (k + 1)) (D : MultipleRiordanArray R k)
    {c d : R} (hc : c ^ k = ∏ r : Fin k, coeff 1 (D.f r))
    (hd : d ^ (k + 1) = ∏ r : Fin k, coeff 1 (D.f r)) :
    ∃ j h : R⟦X⟧,
      constantCoeff j = 0 ∧ coeff 1 j = c ∧ j ^ k = D.prodF ∧
      constantCoeff h = 0 ∧ coeff 1 h = d ∧ h ^ (k + 1) = (chiK k i D).prodF ∧
      h ^ (k + 1) = liftSuccG k (j ^ k) := by
  obtain ⟨j, hj₀, hj₁, hjk⟩ := D.exists_root_prodF hc
  have hd' : d ^ (k + 1) = ∏ s : Fin (k + 1), coeff 1 ((chiK k i D).f s) := by
    rw [Fin.prod_univ_succAbove _ i, chiK_f_same, coeff_X,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, hd]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [chiK_f_succAbove, coeff_one_liftSuccF]
  obtain ⟨h, hh₀, hh₁, hhk⟩ := (chiK k i D).exists_root_prodF hd'
  exact ⟨j, h, hj₀, hj₁, hjk, hh₀, hh₁, hhk, (chiK_root_pow_eq k i D hjk hhk).1⟩
end RootCorrespondence

/-! ### 6. Non-Vacuity and Separation Witnesses over `ℤ` and `ℚ` -/
section Witnesses

private lemma aeratedShift_C_add_C {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) (a b : R) :
    aeratedShift m hm (PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2) =
      PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ (m + 1) := by
  rw [show PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 =
      PowerSeries.X * (PowerSeries.C a + PowerSeries.C b * PowerSeries.X) by ring,
    aeratedShift_def, shift_X_mul, map_add, PowerSeries.expand_C, map_mul,
    PowerSeries.expand_C, expand_X]; ring

private noncomputable def ratFamily3 : Fin 3 → ℚ⟦X⟧ :=
  ![PowerSeries.C 2 * PowerSeries.X + PowerSeries.C 1 * PowerSeries.X ^ 2,
    PowerSeries.C (1 / 2) * PowerSeries.X + PowerSeries.C 0 * PowerSeries.X ^ 2,
    PowerSeries.C 1 * PowerSeries.X + PowerSeries.C 3 * PowerSeries.X ^ 2]

private lemma ratFamily3_const (r : Fin 3) : constantCoeff (ratFamily3 r) = 0 := by
  fin_cases r <;> simp [ratFamily3]

private lemma ratFamily3_unit (r : Fin 3) : IsUnit (coeff 1 (ratFamily3 r)) := by
  fin_cases r <;> simp [ratFamily3, coeff_X_pow]

private lemma aeratedShift_ratFamily3 {m : ℕ} (hm : m ≠ 0) :
    aeratedShift m hm (ratFamily3 0) = 2 * PowerSeries.X + PowerSeries.X ^ (m + 1) ∧
    aeratedShift m hm (ratFamily3 1) = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ∧
    aeratedShift m hm (ratFamily3 2) = PowerSeries.X + 3 * PowerSeries.X ^ (m + 1) :=
  ⟨by simpa [ratFamily3, map_ofNat] using aeratedShift_C_add_C hm (2 : ℚ) 1,
   by simpa [ratFamily3] using aeratedShift_C_add_C hm (1 / 2 : ℚ) 0,
   by simpa [ratFamily3, map_ofNat] using aeratedShift_C_add_C hm (1 : ℚ) 3⟩

/-- Non-vacuity and separation witness over `ℤ` for Monomorphism II and the three almost Appell
subgroups of `TripleRiordanArray ℤ`. -/
theorem tripleAlmostAppell_int_witness :
    ∃ D : DoubleRiordanArray ℤ, D.f 0 ≠ D.f 1 ∧
      (chi D).g = 1 + 2 * PowerSeries.X ^ 3 ∧ (chi D).f 0 = PowerSeries.X ∧
      (chi D).f 1 = PowerSeries.X + PowerSeries.X ^ 4 ∧
      (chi D).f 2 = PowerSeries.X - PowerSeries.X ^ 4 ∧
      chi D ∈ type1TripleAlmostAppellSubgroup ℤ ∧ chi D ∉ type2TripleAlmostAppellSubgroup ℤ ∧
      chi D ∉ type3TripleAlmostAppellSubgroup ℤ ∧ chiAt 1 D ∈ type2TripleAlmostAppellSubgroup ℤ ∧
      chiAt 1 D ∉ type1TripleAlmostAppellSubgroup ℤ ∧
      chiAt 2 D ∈ type3TripleAlmostAppellSubgroup ℤ ∧
      chiAt 2 D ∉ type1TripleAlmostAppellSubgroup ℤ := by
  let f₁ : ℤ⟦X⟧ := PowerSeries.C 1 * PowerSeries.X + PowerSeries.C 1 * PowerSeries.X ^ 2
  let f₂ : ℤ⟦X⟧ := PowerSeries.C 1 * PowerSeries.X + PowerSeries.C (-1) * PowerSeries.X ^ 2
  let D := doubleRiordanOfPair (1 + 2 * PowerSeries.X) f₁ f₂ (by simp) (by simp [f₁])
    (by simp [f₁, coeff_X_pow]) (by simp [f₂]) (by simp [f₂, coeff_X_pow])
  have hchi := chi_apply (1 + 2 * PowerSeries.X) f₁ f₂ (by simp) (by simp [f₁])
    (by simp [f₁, coeff_X_pow]) (by simp [f₂]) (by simp [f₂, coeff_X_pow])
  have ha (m : ℕ) (hm : m ≠ 0) : aeratedShift m hm f₁ = PowerSeries.X + PowerSeries.X ^ (m + 1) ∧
      aeratedShift m hm f₂ = PowerSeries.X - PowerSeries.X ^ (m + 1) :=
    ⟨by simpa [f₁] using aeratedShift_C_add_C hm (1 : ℤ) 1,
     by simpa [f₂, sub_eq_add_neg] using aeratedShift_C_add_C hm (1 : ℤ) (-1)⟩
  have hchi_other (i : Fin 3) (hi : i ≠ 0) :
      (chiAt i D).f 0 = PowerSeries.X + PowerSeries.X ^ 4 := by
    have hs : i.succAbove 0 = 0 := by fin_cases i <;> [exact absurd rfl hi; rfl; rfl]
    have h0 := hs ▸ chiK_f_succAbove 2 i D 0
    change (chiAt i D).f 0 = liftSuccF 2 (D.f 0) at h0
    rw [h0, doubleRiordanOfPair_f_zero, liftSuccF_aeratedShift (by decide : 2 ≠ 0),
      (ha 3 (by decide)).1]
  have hc4_ne {s : ℤ⟦X⟧} (hs : s = PowerSeries.X + PowerSeries.X ^ 4 ∨
      s = PowerSeries.X - PowerSeries.X ^ 4) : s ≠ PowerSeries.X := fun h ↦ by
    have hc := congrArg (coeff 4) h
    rcases hs with rfl | rfl <;> simp [coeff_X, coeff_X_pow] at hc
  refine ⟨D, fun h ↦ ?_, by rw [hchi.1]; simp [map_ofNat, expand_X], hchi.2.1,
    hchi.2.2.1.trans (ha 3 (by decide)).1, hchi.2.2.2.trans (ha 3 (by decide)).2,
    by rw [mem_type1TripleAlmostAppellSubgroup, hchi.2.1],
    fun hm ↦ hc4_ne (Or.inl (hchi.2.2.1.trans (ha 3 (by decide)).1)) hm,
    fun hm ↦ hc4_ne (Or.inr (hchi.2.2.2.trans (ha 3 (by decide)).2)) hm,
    by rw [mem_type2TripleAlmostAppellSubgroup, chiAt_f, insertXFin_apply_same],
    fun hm ↦ hc4_ne (Or.inl (hchi_other 1 (by decide))) hm,
    by rw [mem_type3TripleAlmostAppellSubgroup, chiAt_f, insertXFin_apply_same],
    fun hm ↦ hc4_ne (Or.inl (hchi_other 2 (by decide))) hm⟩
  have hc := congrArg (coeff 3) h
  simp only [D, doubleRiordanOfPair_f_zero, doubleRiordanOfPair_f_one, (ha 2 (by decide)).1,
    (ha 2 (by decide)).2] at hc
  simp [coeff_X, coeff_X_pow] at hc

/-- Separation witness over `ℤ`: a triple Riordan array outside all three almost Appell
subgroups (and hence outside `(chiAt i).range` for all `i : Fin 3`). -/
theorem tripleRiordan_not_almostAppell_int :
    ∃ T : TripleRiordanArray ℤ,
      ∀ i : Fin 3, T ∉ tripleAlmostAppellSubgroup ℤ i ∧ T ∉ (chiAt (R := ℤ) i).range := by
  let f₀ : ℤ⟦X⟧ := PowerSeries.X + PowerSeries.X ^ 2
  let T : TripleRiordanArray ℤ := multipleRiordanOfFamily 3 (1 : ℤ⟦X⟧) (fun _ ↦ f₀)
    (by simp) (fun _ ↦ by simp [f₀]) (fun _ ↦ by simp [f₀, coeff_X_pow])
  refine ⟨T, fun i ↦ ?_⟩
  have hnot : T ∉ tripleAlmostAppellSubgroup ℤ i := fun hm ↦ by
    have hTf : T.f i = aeratedShift 3 (by decide) f₀ := multipleRiordanOfFamily_f ..
    rw [mem_tripleAlmostAppellSubgroup, hTf] at hm
    have h1 := congrArg (fun p ↦ coeff 1 (contract 3 (shift p))) hm
    simp [f₀, PowerSeries.contract_one (by decide : 3 ≠ 0)] at h1
  exact ⟨hnot, fun hr ↦ hnot (by rwa [← chiAt_range_eq_tripleAlmostAppellSubgroup i])⟩

/-- Non-abelianness witness in the image of `chi` over `ℤ`. -/
theorem chi_nonabelian_int_witness :
    ∃ D₁ D₂ : DoubleRiordanArray ℤ, chi D₁ * chi D₂ ≠ chi D₂ * chi D₁ := by
  obtain ⟨D₁, D₂, hne⟩ := Combinatorics.exists_doubleRiordan_mul_ne_mul_int
  exact ⟨D₁, D₂, fun h ↦ hne (chi_injective (by simpa [map_mul] using h))⟩

/-- Concrete `k = 3 → 4` witness over `ℚ` for `chiK` and pairwise distinctness of
`almostAppellSubgroup ℚ 3 i`. -/
theorem multipleRiordan_chiK_rat_witness :
    ∃ D : MultipleRiordanArray ℚ 3, D.f 0 ≠ D.f 1 ∧ D.f 1 ≠ D.f 2 ∧
      (∀ i : Fin 4, chiK 3 i D ∈ almostAppellSubgroup ℚ 3 i ∧
        ∀ j : Fin 4, j ≠ i → chiK 3 i D ∉ almostAppellSubgroup ℚ 3 j) ∧
      (chiK 3 1 D).g = 1 + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 4 ∧
      (chiK 3 1 D).f 0 = 2 * PowerSeries.X + PowerSeries.X ^ 5 ∧
      (chiK 3 1 D).f 1 = PowerSeries.X ∧
      (chiK 3 1 D).f 2 = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ∧
      (chiK 3 1 D).f 3 = PowerSeries.X + 3 * PowerSeries.X ^ 5 := by
  let g : ℚ⟦X⟧ := 1 + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X
  let D := multipleRiordanOfFamily 3 g ratFamily3 (by simp [g]) ratFamily3_const ratFamily3_unit
  obtain ⟨ha0, ha1, ha2⟩ := aeratedShift_ratFamily3 (by decide : 4 ≠ 0)
  have hchi := fun i : Fin 4 ↦ chiK_apply 3 i g ratFamily3 (by simp [g]) ratFamily3_const
    ratFamily3_unit
  refine ⟨D, fun h ↦ ?_, fun h ↦ ?_, fun i ↦ ⟨?_, fun j hji hm ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hc := congrArg (coeff 1) h; simp [D, ratFamily3, coeff_X_pow] at hc; norm_num at hc
  · have hc := congrArg (coeff 1) h; simp [D, ratFamily3, coeff_X_pow] at hc
  · rw [mem_almostAppellSubgroup, chiK_f_same]
  · rw [mem_almostAppellSubgroup] at hm
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji
    have hDf : D.f r = aeratedShift 3 (by decide) (ratFamily3 r) := multipleRiordanOfFamily_f ..
    rw [chiK_f_succAbove, hDf, liftSuccF_aeratedShift (by decide)] at hm
    fin_cases r
    · have hc := congrArg (coeff 1) (ha0.symm.trans hm); simp [coeff_X, coeff_X_pow] at hc
    · have hc := congrArg (coeff 1) (ha1.symm.trans hm); simp [coeff_X] at hc
    · have hc := congrArg (coeff 5) (ha2.symm.trans hm); simp [coeff_X, coeff_X_pow] at hc
  · rw [(hchi 1).1]; simp [g, PowerSeries.expand_C, expand_X]
  · have h0 := congrFun (hchi 1).2 ((1 : Fin 4).succAbove 0)
    rwa [insertXFin_apply_succAbove, ha0] at h0
  · have h1 := congrFun (hchi 1).2 1; rwa [insertXFin_apply_same] at h1
  · have h2 := congrFun (hchi 1).2 ((1 : Fin 4).succAbove 1)
    rwa [insertXFin_apply_succAbove, ha1] at h2
  · have h3 := congrFun (hchi 1).2 ((1 : Fin 4).succAbove 2)
    rwa [insertXFin_apply_succAbove, ha2] at h3

/-- Constructive formal-root witness over `ℚ` for `chiK 3 0`. -/
theorem chiK_roots_rat_witness :
    ∃ (D : MultipleRiordanArray ℚ 3) (j h : ℚ⟦X⟧),
      constantCoeff j = 0 ∧ coeff 1 j = 1 ∧ j ^ 3 = D.prodF ∧ j ≠ PowerSeries.X ∧
      constantCoeff h = 0 ∧ coeff 1 h = 1 ∧ h ^ 4 = (chiK 3 0 D).prodF ∧
      h ≠ PowerSeries.X ∧ h ^ 4 = liftSuccG 3 (j ^ 3) := by
  let D := multipleRiordanOfFamily 3 (1 : ℚ⟦X⟧) ratFamily3 (by simp) ratFamily3_const
    ratFamily3_unit
  obtain ⟨ha0, ha1, ha2⟩ := aeratedShift_ratFamily3 (by decide : 3 ≠ 0)
  have hDf (r : Fin 3) : D.f r = aeratedShift 3 (by decide) (ratFamily3 r) :=
    multipleRiordanOfFamily_f ..
  have hprod1 : (∏ r : Fin 3, coeff 1 (D.f r)) = 1 := by
    rw [Fin.prod_univ_three, hDf 0, hDf 1, hDf 2, ha0, ha1, ha2]; simp [coeff_X_pow]
  let _ : Invertible ((3 : ℕ) : ℚ) := ⟨3⁻¹, by norm_num, by norm_num⟩
  let _ : Invertible (((3 + 1 : ℕ) : ℚ)) := ⟨4⁻¹, by norm_num, by norm_num⟩
  obtain ⟨j, h, hj₀, hj₁, hjk, hh₀, hh₁, hhk, hlift⟩ :=
    exists_chiK_roots_prodF 3 0 D (c := 1) (d := 1)
      (by rw [one_pow, hprod1]) (by rw [one_pow, hprod1])
  have hc6 : coeff 6 D.prodF ≠ 0 := by
    rw [prodF_def, Fin.prod_univ_three, hDf 0, hDf 1, hDf 2, ha0, ha1, ha2]
    have h2 : (PowerSeries.C (1 / 2 : ℚ) : ℚ⟦X⟧) * 2 = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    have h7 : (PowerSeries.C (1 / 2 : ℚ) : ℚ⟦X⟧) * 7 = PowerSeries.C (7 / 2 : ℚ) := by
      rw [← map_ofNat PowerSeries.C 7, ← map_mul]; norm_num
    have h3 : (PowerSeries.C (1 / 2 : ℚ) : ℚ⟦X⟧) * 3 = PowerSeries.C (3 / 2 : ℚ) := by
      rw [← map_ofNat PowerSeries.C 3, ← map_mul]; norm_num
    have hmul : (2 * PowerSeries.X + PowerSeries.X ^ 4) *
        (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) * (PowerSeries.X + 3 * PowerSeries.X ^ 4) =
        PowerSeries.X ^ 3 + PowerSeries.C (7 / 2 : ℚ) * PowerSeries.X ^ 6 +
          PowerSeries.C (3 / 2 : ℚ) * PowerSeries.X ^ 9 := by
      linear_combination (PowerSeries.X ^ 3) * h2 + (PowerSeries.X ^ 6) * h7 +
        (PowerSeries.X ^ 9) * h3
    rw [hmul]; simp [coeff_X_pow]
  have hj_ne : j ≠ PowerSeries.X := fun hjX ↦
    hc6 (by rw [← hjk, hjX]; simp [coeff_X_pow])
  have hh_ne : h ≠ PowerSeries.X := fun hhX ↦ hc6 <| by
    have h8 := congrArg (coeff 8) (hlift.symm.trans (congrArg (· ^ 4) hhX))
    rw [hjk, liftSuccG_def, show (8 : ℕ) = 4 * 2 from rfl, coeff_expand_mul,
      coeff_contract] at h8
    simpa [coeff_X_pow] using h8
  exact ⟨D, j, h, hj₀, hj₁, hjk, hj_ne, hh₀, hh₁, hhk, hh_ne, hlift⟩
end Witnesses

end Papers.arxiv_2410_10709
