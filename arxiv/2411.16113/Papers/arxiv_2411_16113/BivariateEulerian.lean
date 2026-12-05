module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "Counting up-up-or-down-down
   permutations", arXiv:2411.16113, https://arxiv.org/abs/2411.16113. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2411_16113.Basic
public import Papers.arxiv_2411_16113.SeidelArrays

import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Bivariate Eulerian Polynomials for Zero-Ending Centered Permutations

This module formalizes the second combinatorial example in Section 3 of Ira M. Gessel,
"Counting up-up-or-down-down permutations" (`arXiv:2411.16113`), using standard Lean axioms:

- `centeredZeroEndingPerms m n`: permutations of `{-m, …, 0, …, n}` ending with `0`, with
  descent statistic `centeredDescents` and bivariate Eulerian polynomials `bivariateEulerianPoly`.
- Specialization to classical Eulerian polynomials `Equiv.Perm.eulerianPoly` when `n = 0` or
  `m = 0` (`bivariateEulerianPoly_zero_right`, `bivariateEulerianPoly_zero_left`).
- Worpitzky-style binomial identity `worpitzky_bivariate` and its power series identity
  `invOneSubPow_mul_bivariateEulerianPolySeries` via `PowerSeries.invOneSubPow`.
- Bivariate exponential generating series `bivariateEulerianEGF` satisfying
  `(1 - T e^{x+y}) F(x, y; T) = e^x` (`bivariateEulerianEGF_mul_denom`), unit inverse form
  `bivariateEulerianEGF_eq_mul_inv`, and scalar/field specializations
  `bivariateEulerianEGF_eval_mul_denom` and `bivariateEulerianEGF_eval_field`.

## Main declarations

* `centeredZeroEndingPerms`, `centeredDescents`, `bivariateEulerianPoly`: zero-ending centered
  permutations of `{-m, …, n}`, their descent statistic, and polynomials $A_{m,n}(t)$.
* `bivariateEulerianPoly_zero_right`, `bivariateEulerianPoly_zero_left`: specialization of
  $A_{m,0}(t)$ and $A_{0,n}(t)$ ($n \ge 1$) to `Equiv.Perm.eulerianPoly`.
* `worpitzky_bivariate`, `invOneSubPow_mul_bivariateEulerianPolySeries`: Worpitzky identity
  $(r + 1)^m r^n = \sum_a \binom{r + m + n - \mathrm{des}(a)}{m + n}$ and generating identity
  $(1 - T)^{-(m+n+1)} A_{m,n}(T) = \sum_{r \ge 0} (r + 1)^m r^n T^r$.
* `bivariateEulerianEGF`, `bivariateEulerianEGF_mul_denom`, `isUnit_one_sub_X_mul_formalExp`,
  `bivariateEulerianEGF_eq_mul_inv`: bivariate exponential generating identity
  $(1 - T e^{x+y}) \sum_{m,n \ge 0} \frac{A_{m,n}(T)}{(1-T)^{m+n+1}} \frac{x^m}{m!}
  \frac{y^n}{n!} = e^x$.
* `bivariateEulerianEGF_eval_mul_denom`, `isUnit_one_sub_smul_formalExp`,
  `bivariateEulerianEGF_eval_field`, `bivariateEulerianEGF_eval_field_eq_div`: scalar
  specialization at invertible `1 - t` in any commutative `ℚ`-algebra and `t ≠ 1` over a field.

## Source correspondence

* `up-up-or-down-down.tex`:
  * Section 3 (`L311-L312`, `L320-L324`): `centeredZeroEndingPerms`, `centeredDescents`,
    `bivariateEulerianPoly`, `bivariateEulerianPoly_zero_right`, `bivariateEulerianPoly_zero_left`,
    `bivariateEulerianEGF`, `bivariateEulerianEGF_mul_denom`,
    `bivariateEulerianEGF_eval_mul_denom`, `bivariateEulerianEGF_eval_field`,
    `bivariateEulerianEGF_eval_field_eq_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_16113

open scoped Nat

/-! ### Zero-ending centered permutations and bivariate Eulerian polynomials -/

section BivariateEulerianPoly

/-- The finset of permutations of `{-m, …, 0, …, n}` whose final entry equals `0`. -/
def centeredZeroEndingPerms (m n : ℕ) :
    Finset (Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n) :=
  Finset.univ.filter fun a ↦ (a (Fin.last (m + n)) : ℤ) = 0

/-- Definitional formula for `centeredZeroEndingPerms`. -/
theorem centeredZeroEndingPerms_def (m n : ℕ) :
    centeredZeroEndingPerms m n =
      Finset.univ.filter fun a : Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n ↦
        (a (Fin.last (m + n)) : ℤ) = 0 := by
  rfl

/-- Membership characterization for `centeredZeroEndingPerms`. -/
@[simp]
theorem mem_centeredZeroEndingPerms_iff {m n : ℕ}
    (a : Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n) :
    a ∈ centeredZeroEndingPerms m n ↔ (a (Fin.last (m + n)) : ℤ) = 0 := by
  simp [centeredZeroEndingPerms_def]

/-- Number of descents of a permutation `a : Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n`. -/
def centeredDescents {m n : ℕ} (a : Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n) : ℕ :=
  (Finset.univ.filter fun j : Fin (m + n) ↦ (a j.succ : ℤ) < (a j.castSucc : ℤ)).card

/-- Definitional formula for `centeredDescents`. -/
theorem centeredDescents_def {m n : ℕ}
    (a : Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n) :
    centeredDescents a =
      (Finset.univ.filter fun j : Fin (m + n) ↦ (a j.succ : ℤ) < (a j.castSucc : ℤ)).card := by
  rfl

/-- Every permutation in `Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n` has at most `m + n`
descents. -/
theorem centeredDescents_le {m n : ℕ}
    (a : Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n) :
    centeredDescents a ≤ m + n := by
  rw [centeredDescents_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + n))

/-- The bivariate Eulerian polynomial $A_{m,n}(t)$ counting zero-ending permutations of
`{-m, …, n}` by their descent count. -/
def bivariateEulerianPoly {R : Type*} [CommSemiring R] (m n : ℕ) (t : R) : R :=
  ∑ a ∈ centeredZeroEndingPerms m n, t ^ centeredDescents a

/-- Definitional expansion of `bivariateEulerianPoly`. -/
theorem bivariateEulerianPoly_def {R : Type*} [CommSemiring R] (m n : ℕ) (t : R) :
    bivariateEulerianPoly m n t =
      ∑ a ∈ centeredZeroEndingPerms m n, t ^ centeredDescents a := by
  rfl

/-- Ring homomorphisms commute with evaluating `bivariateEulerianPoly`. -/
theorem map_bivariateEulerianPoly {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (m n : ℕ) (t : R) :
    f (bivariateEulerianPoly m n t) = bivariateEulerianPoly m n (f t) := by
  simp [bivariateEulerianPoly_def, map_sum, map_pow]

private lemma centeredSplitOrderIso_symm_zero (m n : ℕ)
    (x : Finset.Icc (-(m : ℤ)) n) :
    (centeredSplitOrderIso m n).symm x = ⟨m, by omega⟩ ↔ (x : ℤ) = 0 := by
  have hx := Finset.mem_Icc.mp x.2
  simp [Fin.ext_iff]
  omega

private def zeroEndingFinPerms (m n : ℕ) : Finset (Equiv.Perm (Fin (m + n + 1))) :=
  Finset.univ.filter fun σ ↦ σ (Fin.last (m + n)) = ⟨m, by omega⟩

private lemma centeredDescents_eq_descentCount {m n : ℕ}
    (a : Fin (m + n + 1) ≃ Finset.Icc (-(m : ℤ)) n) :
    centeredDescents a =
      Equiv.Perm.descentCount (a.trans (centeredSplitOrderIso m n).toEquiv.symm) := by
  rw [centeredDescents_def, Equiv.Perm.descentCount_succ_eq_card_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (centeredSplitOrderIso m n).symm.lt_iff_lt.symm

private lemma bivariateEulerianPoly_eq_sum_zeroEndingFinPerms {R : Type*} [CommSemiring R]
    (m n : ℕ) (t : R) :
    bivariateEulerianPoly m n t =
      ∑ σ ∈ zeroEndingFinPerms m n, t ^ σ.descentCount := by
  rw [bivariateEulerianPoly_def]
  refine Finset.sum_bij (fun a _ ↦ a.trans (centeredSplitOrderIso m n).toEquiv.symm) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [zeroEndingFinPerms, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
    exact (centeredSplitOrderIso_symm_zero m n _).mpr ((mem_centeredZeroEndingPerms_iff a).mp ha)
  · intro a₁ _ a₂ _ heq
    exact Equiv.ext fun i ↦ (centeredSplitOrderIso m n).toEquiv.symm.injective
      (by simpa [Equiv.trans_apply] using Equiv.congr_fun heq i)
  · intro σ hσ
    simp only [zeroEndingFinPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨σ.trans (centeredSplitOrderIso m n).toEquiv, ?_, ?_⟩
    · rw [mem_centeredZeroEndingPerms_iff]
      simp [Equiv.trans_apply, hσ]
    · ext i
      simp [Equiv.trans_apply]
  · intro a _
    rw [centeredDescents_eq_descentCount]

private def liftLastPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun k ↦ (τ k).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun k ↦ (τ.symm k).castSucc)
  left_inv i := by refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp

private lemma liftLastPerm_descentCount {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    (liftLastPerm τ).descentCount = τ.descentCount := by
  rcases m with _ | k
  · simp
  · rw [Equiv.Perm.descentCount_succ_eq_card_filter, Equiv.Perm.descentCount_succ_eq_card_filter]
    have hset :
        (Finset.univ.filter fun j : Fin (k + 1) ↦
            liftLastPerm τ j.succ < liftLastPerm τ j.castSucc) =
          (Finset.univ.filter fun i : Fin k ↦ τ i.succ < τ i.castSucc).map Fin.castSuccEmb := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_castSuccEmb, Fin.castSucc_ne_last, and_false, exists_false, iff_false]
        change ¬ liftLastPerm τ (Fin.last (k + 1)) < liftLastPerm τ (Fin.last k).castSucc
        simp only [liftLastPerm, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact not_lt_of_gt (Fin.castSucc_lt_last _)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
        rw [← Fin.castSucc_succ]
        simp only [liftLastPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc,
          Fin.castSucc_lt_castSucc_iff]
    rw [hset, Finset.card_map]

/-- At `n = 0`, `bivariateEulerianPoly m 0 t` reduces to the classical Eulerian polynomial
`Equiv.Perm.eulerianPoly t 1 m`. -/
theorem bivariateEulerianPoly_zero_right {R : Type*} [CommSemiring R] (m : ℕ) (t : R) :
    bivariateEulerianPoly m 0 t = Equiv.Perm.eulerianPoly t 1 m := by
  rw [bivariateEulerianPoly_eq_sum_zeroEndingFinPerms, Equiv.Perm.eulerianPoly_def]
  symm
  refine Finset.sum_bij (fun τ _ ↦ liftLastPerm τ) ?_ ?_ ?_ ?_
  · intro τ _
    simp only [zeroEndingFinPerms, Finset.mem_filter, Finset.mem_univ, true_and,
      liftLastPerm, Equiv.coe_fn_mk]
    ext
    simp
  · intro τ₁ _ τ₂ _ h
    ext i
    have hi := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ i.castSucc) h
    have hi' : (τ₁ i).castSucc = (τ₂ i).castSucc := by simpa [liftLastPerm] using hi
    exact congrArg Fin.val (Fin.castSucc_inj.mp hi')
  · intro σ hσ
    simp only [zeroEndingFinPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hlast : σ (Fin.last m) = Fin.last m := hσ
    have hlt : ∀ i : Fin m, (σ i.castSucc).val < m := by
      intro i
      have hne : σ i.castSucc ≠ Fin.last m := by
        intro heq
        exact Fin.castSucc_ne_last i (σ.injective (heq.trans hlast.symm))
      have hlt_m := (σ i.castSucc).isLt
      have hne_val : (σ i.castSucc).val ≠ m := fun hv ↦ hne (Fin.ext (by simp [hv]))
      omega
    have hlt_inv : ∀ i : Fin m, (σ.symm i.castSucc).val < m := by
      intro i
      have hne : σ.symm i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 := congrArg σ heq
        rw [σ.apply_symm_apply, hlast] at h1
        exact Fin.castSucc_ne_last i h1
      have hlt_m := (σ.symm i.castSucc).isLt
      have hne_val : (σ.symm i.castSucc).val ≠ m := fun hv ↦ hne (Fin.ext (by simp [hv]))
      omega
    let τ : Equiv.Perm (Fin m) :=
      { toFun := fun i ↦ ⟨(σ i.castSucc).val, hlt i⟩
        invFun := fun i ↦ ⟨(σ.symm i.castSucc).val, hlt_inv i⟩
        left_inv := fun i ↦ Fin.ext <| by
          change (σ.symm (⟨(σ i.castSucc).val, hlt i⟩ : Fin m).castSucc).val = i.val
          have h1 : (⟨(σ i.castSucc).val, hlt i⟩ : Fin m).castSucc = σ i.castSucc := Fin.ext rfl
          rw [h1, σ.symm_apply_apply]
          rfl
        right_inv := fun i ↦ Fin.ext <| by
          change (σ (⟨(σ.symm i.castSucc).val, hlt_inv i⟩ : Fin m).castSucc).val = i.val
          have h1 : (⟨(σ.symm i.castSucc).val, hlt_inv i⟩ : Fin m).castSucc =
              σ.symm i.castSucc := Fin.ext rfl
          rw [h1, σ.apply_symm_apply]
          rfl }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [liftLastPerm, hlast]
    · simp [liftLastPerm, τ]
  · intro τ _
    rw [liftLastPerm_descentCount]
    simp

private def liftZeroPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases 0 (fun k ↦ (τ k).succ)
  invFun := Fin.cases (Fin.last n) (fun k ↦ (τ.symm k).castSucc)
  left_inv i := by refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  right_inv i := by refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp

private lemma liftZeroPerm_descentCount {n : ℕ} (hn : 1 ≤ n) (τ : Equiv.Perm (Fin n)) :
    (liftZeroPerm τ).descentCount = τ.descentCount + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Equiv.Perm.descentCount_succ_eq_card_filter, Equiv.Perm.descentCount_succ_eq_card_filter]
  have hset :
      (Finset.univ.filter fun j : Fin (k + 1) ↦ liftZeroPerm τ j.succ < liftZeroPerm τ j.castSucc) =
        insert (Fin.last k)
          ((Finset.univ.filter fun i : Fin k ↦ τ i.succ < τ i.castSucc).map Fin.castSuccEmb) := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or,
        iff_true]
      change liftZeroPerm τ (Fin.last (k + 1)) < liftZeroPerm τ (Fin.last k).castSucc
      simp [liftZeroPerm, Fin.succ_pos]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_ne_last, false_or, Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj,
        exists_eq_right]
      rw [← Fin.castSucc_succ]
      simp only [liftZeroPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.succ_lt_succ_iff]
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_map]

/-- At `m = 0` and `1 ≤ n`, `bivariateEulerianPoly 0 n t` equals
`t * Equiv.Perm.eulerianPoly t 1 n`. -/
theorem bivariateEulerianPoly_zero_left {R : Type*} [CommSemiring R] {n : ℕ} (hn : 1 ≤ n)
    (t : R) :
    bivariateEulerianPoly 0 n t = t * Equiv.Perm.eulerianPoly t 1 n := by
  rw [bivariateEulerianPoly_eq_sum_zeroEndingFinPerms, Equiv.Perm.eulerianPoly_def, Finset.mul_sum]
  symm
  let e : Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (0 + n + 1)) :=
    Equiv.permCongr (Fin.castOrderIso (by omega)).toEquiv
  have he_val : ∀ (τ : Equiv.Perm (Fin (n + 1))) (x : Fin (0 + n + 1)),
      (e τ x).val = (τ ⟨x.val, by omega⟩).val := fun _ _ ↦ rfl
  refine Finset.sum_bij (fun τ _ ↦ e (liftZeroPerm τ)) ?_ ?_ ?_ ?_
  · intro τ _
    simp only [zeroEndingFinPerms, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Fin.ext
    rw [he_val]
    have harg : (⟨(Fin.last (0 + n)).val, by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp)
    rw [harg]
    simp [liftZeroPerm]
  · intro τ₁ _ τ₂ _ h
    ext i
    have hi := congrArg Fin.val
      (congrArg (fun σ : Equiv.Perm (Fin (0 + n + 1)) ↦ σ ⟨i.val, by omega⟩) h)
    rw [he_val, he_val] at hi
    have hl : ∀ τ : Equiv.Perm (Fin n),
        (liftZeroPerm τ ⟨i.val, by omega⟩).val = (τ i).val + 1 := fun τ ↦ by
      change (liftZeroPerm τ i.castSucc).val = _
      simp [liftZeroPerm]
    rw [hl τ₁, hl τ₂] at hi
    omega
  · intro σ hσ
    simp only [zeroEndingFinPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let σ' : Equiv.Perm (Fin (n + 1)) := e.symm σ
    have hlast' : σ' (Fin.last n) = 0 := by
      ext
      have h1 := congrArg Fin.val hσ
      simpa [σ', e, Fin.last] using h1
    have hpos : ∀ i : Fin n, 0 < (σ' i.castSucc).val := by
      intro i
      have hne : σ' i.castSucc ≠ 0 := by
        intro heq
        exact Fin.castSucc_ne_last i (σ'.injective (heq.trans hlast'.symm))
      exact Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0))
    have hlt_inv : ∀ i : Fin n, (σ'.symm i.succ).val < n := by
      intro i
      have hne : σ'.symm i.succ ≠ Fin.last n := by
        intro heq
        have h1 := congrArg σ' heq
        rw [σ'.apply_symm_apply, hlast'] at h1
        exact Fin.succ_ne_zero i h1
      have hlt_n := (σ'.symm i.succ).isLt
      have hne_val : (σ'.symm i.succ).val ≠ n := fun hv ↦ hne (Fin.ext (by simp [hv]))
      omega
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ ⟨(σ' i.castSucc).val - 1, by
          have := (σ' i.castSucc).isLt; omega⟩
        invFun := fun i ↦ ⟨(σ'.symm i.succ).val, hlt_inv i⟩
        left_inv := fun i ↦ Fin.ext <| by
          change (σ'.symm (⟨(σ' i.castSucc).val - 1, _⟩ : Fin n).succ).val = i.val
          have hpi := hpos i
          have h1 : (⟨(σ' i.castSucc).val - 1, by
              have := (σ' i.castSucc).isLt; omega⟩ : Fin n).succ = σ' i.castSucc := by
            ext; simp; omega
          rw [h1, σ'.symm_apply_apply]
          rfl
        right_inv := fun i ↦ Fin.ext <| by
          change (σ' (⟨(σ'.symm i.succ).val, hlt_inv i⟩ : Fin n).castSucc).val - 1 = i.val
          have h1 : (⟨(σ'.symm i.succ).val, hlt_inv i⟩ : Fin n).castSucc =
              σ'.symm i.succ := Fin.ext rfl
          rw [h1, σ'.apply_symm_apply]
          simp }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    change liftZeroPerm τ = σ'
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [liftZeroPerm, hlast']
    · have hpk := hpos k
      simp [liftZeroPerm, τ]
      omega
  · intro τ _
    have hdes : (e (liftZeroPerm τ)).descentCount = (liftZeroPerm τ).descentCount := by
      rw [Equiv.Perm.descentCount_succ_eq_card_filter, Equiv.Perm.descentCount_succ_eq_card_filter]
      refine Finset.card_bij (fun j _ ↦ ⟨j.val, by omega⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [Fin.lt_def, he_val, he_val] at hj
        exact hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.lt_def, he_val, he_val]
        exact hj
    rw [hdes, liftZeroPerm_descentCount hn, pow_succ', one_pow, mul_one]

/-- Concrete small value $A_{0,0}(t) = 1$. -/
@[simp]
theorem bivariateEulerianPoly_zero_zero {R : Type*} [CommSemiring R] (t : R) :
    bivariateEulerianPoly 0 0 t = 1 := by
  rw [bivariateEulerianPoly_zero_right, Equiv.Perm.eulerianPoly_zero]

/-- Concrete small value $A_{1,0}(t) = 1$. -/
@[simp]
theorem bivariateEulerianPoly_one_zero {R : Type*} [CommSemiring R] (t : R) :
    bivariateEulerianPoly 1 0 t = 1 := by
  rw [bivariateEulerianPoly_zero_right, Equiv.Perm.eulerianPoly_one]

/-- Concrete small value $A_{0,1}(t) = t$. -/
@[simp]
theorem bivariateEulerianPoly_zero_one {R : Type*} [CommSemiring R] (t : R) :
    bivariateEulerianPoly 0 1 t = t := by
  rw [bivariateEulerianPoly_zero_left (le_refl 1), Equiv.Perm.eulerianPoly_one, mul_one]

/-- Concrete small value $A_{1,1}(t) = 2 t$. -/
theorem bivariateEulerianPoly_one_one {R : Type*} [CommSemiring R] (t : R) :
    bivariateEulerianPoly 1 1 t = 2 * t := by
  rw [bivariateEulerianPoly_eq_sum_zeroEndingFinPerms]
  let σ₁ : Equiv.Perm (Fin (1 + 1 + 1)) := Equiv.swap 1 2
  let σ₂ : Equiv.Perm (Fin (1 + 1 + 1)) := Equiv.swap 0 2 * Equiv.swap 1 2
  have hs1 : σ₁ 0 = 0 ∧ σ₁ 1 = 2 ∧ σ₁ 2 = 1 := by decide
  have hs2 : σ₂ 0 = 2 ∧ σ₂ 1 = 0 ∧ σ₂ 2 = 1 := by decide
  have hset : zeroEndingFinPerms 1 1 = {σ₁, σ₂} := by
    ext σ
    simp only [zeroEndingFinPerms, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h2
      have h2' : σ 2 = 1 := by simpa [Fin.last] using h2
      have h0ne : σ 0 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
      have h1ne : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
      rw [h2'] at h0ne h1ne
      have h0_cases : (σ 0).val = 0 ∨ (σ 0).val = 1 ∨ (σ 0).val = 2 := by
        have := (σ 0).isLt; omega
      have h1_cases : (σ 1).val = 0 ∨ (σ 1).val = 1 ∨ (σ 1).val = 2 := by
        have := (σ 1).isLt; omega
      have h01 : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      rcases h0_cases with h0 | h0 | h0
      · left
        ext i
        rcases h1_cases with h1 | h1 | h1
        · exact absurd (Fin.ext (h0.trans h1.symm)) h01
        · exact absurd (Fin.ext h1) h1ne
        · fin_cases i <;> simp [hs1, h0, h1, Fin.val_eq_of_eq h2']
      · exact absurd (Fin.ext h0) h0ne
      · right
        ext i
        rcases h1_cases with h1 | h1 | h1
        · fin_cases i <;> simp [hs2, h0, h1, Fin.val_eq_of_eq h2']
        · exact absurd (Fin.ext h1) h1ne
        · exact absurd (Fin.ext (h0.trans h1.symm)) h01
    · rintro (rfl | rfl)
      · dsimp [σ₁]; decide
      · dsimp [σ₂]; decide
  have hne : σ₁ ≠ σ₂ := fun h ↦ by
    have := congrArg (fun τ ↦ τ 0) h
    revert this; decide
  have hd1 : σ₁.descentCount = 1 := by
    rw [Equiv.Perm.descentCount_succ_eq_card_filter]
    decide
  have hd2 : σ₂.descentCount = 1 := by
    rw [Equiv.Perm.descentCount_succ_eq_card_filter]
    decide
  rw [hset, Finset.sum_pair hne, hd1, hd2, pow_one, two_mul]

end BivariateEulerianPoly

/-! ### Worpitzky-style identity and power series expansion -/

section Worpitzky

private lemma card_monotone_fin : ∀ N M : ℕ,
    (Finset.univ.filter fun g : Fin N → Fin (M + 1) ↦ Monotone g).card = (M + N).choose N
  | 0, M => by
    have huniq : (Finset.univ.filter fun g : Fin 0 → Fin (M + 1) ↦ Monotone g) = Finset.univ := by
      ext g
      simp [Monotone]
    rw [huniq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      pow_zero, Nat.add_zero, Nat.choose_zero_right]
  | N + 1, 0 => by
    have huniq : (Finset.univ.filter fun g : Fin (N + 1) → Fin 1 ↦ Monotone g) = Finset.univ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro a b _
      exact le_of_eq (Subsingleton.elim _ _)
    rw [huniq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    simp
  | N + 1, M + 1 => by
    let S := Finset.univ.filter fun g : Fin (N + 1) → Fin (M + 2) ↦ Monotone g
    let S₁ := S.filter fun g ↦ g (Fin.last N) = Fin.last (M + 1)
    let S₂ := S.filter fun g ↦ g (Fin.last N) ≠ Fin.last (M + 1)
    have hpart : S.card = S₁.card + S₂.card := by
      simpa [S₁, S₂] using (Finset.card_filter_add_card_filter_not (s := S)
        (fun g : Fin (N + 1) → Fin (M + 2) ↦ g (Fin.last N) = Fin.last (M + 1))).symm
    have h1 : S₁.card =
        (Finset.univ.filter fun g : Fin N → Fin (M + 2) ↦ Monotone g).card := by
      refine Finset.card_bij (fun g _ i ↦ g i.castSucc) ?_ ?_ ?_
      · intro g hg
        have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ hm (by simpa using hab)⟩
      · intro g₁ hg₁ g₂ hg₂ heq
        have hl₁ := (Finset.mem_filter.mp hg₁).2
        have hl₂ := (Finset.mem_filter.mp hg₂).2
        ext i
        refine Fin.lastCases (by simp [hl₁, hl₂]) (fun k ↦ ?_) i
        exact congrArg Fin.val (congrFun heq k)
      · intro g hg
        have hm := (Finset.mem_filter.mp hg).2
        refine ⟨Fin.lastCases (Fin.last (M + 1)) g, ?_, by ext i; simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ ?_⟩,
          by simp⟩
        refine Fin.lastCases (fun hab ↦ ?_) (fun a' hab ↦ ?_) a hab
        · have hb : b = Fin.last N := le_antisymm (Fin.le_last _) hab
          subst hb
          exact le_rfl
        · refine Fin.lastCases (fun hab' ↦ ?_) (fun b' hab' ↦ ?_) b hab
          · simp [Fin.le_last]
          · simp only [Fin.lastCases_castSucc]
            exact hm (by simpa using hab')
    have h2 : S₂.card =
        (Finset.univ.filter fun g : Fin (N + 1) → Fin (M + 1) ↦ Monotone g).card := by
      refine Finset.card_bij
          (fun g hg i ↦ ⟨(g i).val, by
            have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
            have hne := (Finset.mem_filter.mp hg).2
            have hle : g i ≤ g (Fin.last N) := hm (Fin.le_last i)
            have hlt : g (Fin.last N) < Fin.last (M + 1) :=
              lt_of_le_of_ne (Fin.le_last _) hne
            exact Nat.lt_of_le_of_lt hle hlt⟩) ?_ ?_ ?_
      · intro g hg
        have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ hm hab⟩
      · intro g₁ _ g₂ _ heq
        funext i
        exact Fin.ext (congrArg (Fin.val : Fin (M + 1) → ℕ) (congrFun heq i))
      · intro g hg
        have hm := (Finset.mem_filter.mp hg).2
        refine ⟨fun i ↦ (g i).castSucc, ?_, by ext i; rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ ?_⟩,
          ?_⟩
        · exact hm hab
        · exact (Fin.castSucc_lt_last (g (Fin.last N))).ne
    have hpas : (M + 1 + (N + 1)).choose (N + 1) =
        (M + 1 + N).choose N + (M + (N + 1)).choose (N + 1) := by
      rw [show M + 1 + (N + 1) = (M + 1 + N) + 1 by omega, Nat.choose_succ_succ,
        show M + (N + 1) = M + 1 + N by omega]
    rw [hpart, h1, h2, card_monotone_fin N (M + 1), card_monotone_fin (N + 1) M, hpas]

private def worpitzkyLhsSet (m n r : ℕ) : Finset (Fin (m + n + 1) → Fin (r + 1)) :=
  Finset.univ.filter fun f ↦
    f ⟨m, by omega⟩ = Fin.last r ∧ ∀ k : Fin (m + n + 1), ⟨m, by omega⟩ < k → f k < Fin.last r

private lemma card_worpitzkyLhsSet (m n r : ℕ) :
    (worpitzkyLhsSet m n r).card = (r + 1) ^ m * r ^ n := by
  have hbij : (worpitzkyLhsSet m n r).card =
      (Finset.univ : Finset ((Fin m → Fin (r + 1)) × (Fin n → Fin r))).card := by
    refine Finset.card_bij
        (fun f hf ↦ (fun i : Fin m ↦ f ⟨i.val, by omega⟩,
          fun j : Fin n ↦ ⟨(f ⟨m + 1 + j.val, by omega⟩).val, by
            have hlt := (Finset.mem_filter.mp hf).2.2 ⟨m + 1 + j.val, by omega⟩ (by
              rw [Fin.lt_def]; dsimp; omega)
            exact hlt⟩))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro f₁ hf₁ f₂ hf₂ heq
      have hm1 := (Finset.mem_filter.mp hf₁).2.1
      have hm2 := (Finset.mem_filter.mp hf₂).2.1
      ext k
      rcases lt_trichotomy k.val m with hlt | heq_m | hgt
      · exact congrArg Fin.val (congrFun (congrArg Prod.fst heq) ⟨k.val, hlt⟩)
      · have hk : k = ⟨m, by omega⟩ := Fin.ext heq_m
        rw [hk, hm1, hm2]
      · have hk : k = ⟨m + 1 + (k.val - m - 1), by omega⟩ := by ext; simp; omega
        have hj := congrArg Fin.val
          (congrFun (congrArg Prod.snd heq) ⟨k.val - m - 1, by omega⟩)
        simpa [← hk] using hj
    · intro ⟨g, h⟩ _
      let f : Fin (m + n + 1) → Fin (r + 1) := fun k ↦
        if hk : k.val < m then g ⟨k.val, hk⟩
        else if hkm : k.val = m then Fin.last r
        else (h ⟨k.val - m - 1, by omega⟩).castSucc
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [f]
      · intro k hk
        have hkm : m < k.val := hk
        simp [f, Nat.not_lt_of_gt hkm, hkm.ne', Fin.castSucc_lt_last]
      · refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ Fin.ext ?_)
        · simp [f, i.isLt]
        · simp only [f, show ¬ m + 1 + i.val < m by omega, ↓reduceDIte,
            show m + 1 + i.val ≠ m by omega, Fin.val_castSucc]
          exact congrArg (fun k : Fin n ↦ (h k).val) (Fin.ext (by simp; omega))
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

private def monotoneDescentMaps {m n : ℕ} (σ : Equiv.Perm (Fin (m + n + 1))) (r : ℕ) :
    Finset (Fin (m + n + 1) → Fin (r + 1)) :=
  Finset.univ.filter fun c ↦
    Monotone c ∧ c (Fin.last (m + n)) = Fin.last r ∧
      ∀ j : Fin (m + n), σ j.succ < σ j.castSucc → c j.castSucc < c j.succ

private def prefixDescents {m n : ℕ} (σ : Equiv.Perm (Fin (m + n + 1)))
    (i : Fin (m + n + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin (m + n) ↦ j.val < i.val ∧ σ j.succ < σ j.castSucc).card

private lemma prefixDescents_zero {m n : ℕ} (σ : Equiv.Perm (Fin (m + n + 1))) :
    prefixDescents σ 0 = 0 := by
  simp [prefixDescents]

private lemma prefixDescents_last {m n : ℕ} (σ : Equiv.Perm (Fin (m + n + 1))) :
    prefixDescents σ (Fin.last (m + n)) = σ.descentCount := by
  rw [prefixDescents, Equiv.Perm.descentCount_succ_eq_card_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
  exact and_iff_right j.isLt

private lemma prefixDescents_succ {m n : ℕ} (σ : Equiv.Perm (Fin (m + n + 1)))
    (j : Fin (m + n)) :
    prefixDescents σ j.succ =
      prefixDescents σ j.castSucc + (if σ j.succ < σ j.castSucc then 1 else 0) := by
  rw [prefixDescents, prefixDescents]
  by_cases hdes : σ j.succ < σ j.castSucc
  · have hset :
        (Finset.univ.filter fun k : Fin (m + n) ↦ k.val < j.succ.val ∧ σ k.succ < σ k.castSucc) =
          insert j
            (Finset.univ.filter fun k : Fin (m + n) ↦
              k.val < j.castSucc.val ∧ σ k.succ < σ k.castSucc) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
        Fin.val_castSucc]
      constructor
      · rintro ⟨hk, hkd⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact Or.inr ⟨hlt, hkd⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hk, hkd⟩)
        · exact ⟨Nat.lt_succ_self _, hdes⟩
        · exact ⟨Nat.lt_succ_of_lt hk, hkd⟩
    rw [hset, Finset.card_insert_of_notMem (by simp), ite_eq_left hdes]
  · have hset :
        (Finset.univ.filter fun k : Fin (m + n) ↦ k.val < j.succ.val ∧ σ k.succ < σ k.castSucc) =
          (Finset.univ.filter fun k : Fin (m + n) ↦
            k.val < j.castSucc.val ∧ σ k.succ < σ k.castSucc) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
      constructor
      · rintro ⟨hk, hkd⟩
        refine ⟨?_, hkd⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact hlt
        · exact absurd (Fin.ext heq ▸ hkd) hdes
      · rintro ⟨hk, hkd⟩
        exact ⟨Nat.lt_succ_of_lt hk, hkd⟩
    rw [hset, ite_eq_right hdes, add_zero]

private lemma prefixDescents_mono {m n : ℕ} (σ : Equiv.Perm (Fin (m + n + 1))) :
    Monotone (prefixDescents σ) := by
  intro a b hab
  rw [prefixDescents, prefixDescents]
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨Nat.lt_of_lt_of_le hk.1 hab, hk.2⟩

private lemma prefixDescents_le_val {m n r : ℕ} {σ : Equiv.Perm (Fin (m + n + 1))}
    {c : Fin (m + n + 1) → Fin (r + 1)} (hc : c ∈ monotoneDescentMaps σ r)
    (i : Fin (m + n + 1)) :
    prefixDescents σ i ≤ (c i).val ∧
      ∀ k : Fin (m + n + 1), i ≤ k →
        (c i).val - prefixDescents σ i ≤ (c k).val - prefixDescents σ k := by
  obtain ⟨hmono, _, hdes⟩ := (Finset.mem_filter.mp hc).2
  have hstep : ∀ j : Fin (m + n),
      prefixDescents σ j.castSucc ≤ (c j.castSucc).val →
        prefixDescents σ j.succ ≤ (c j.succ).val ∧
          (c j.castSucc).val - prefixDescents σ j.castSucc ≤
            (c j.succ).val - prefixDescents σ j.succ := by
    intro j hle
    rw [prefixDescents_succ]
    by_cases hj : σ j.succ < σ j.castSucc
    · have hc_lt : (c j.castSucc).val < (c j.succ).val := hdes j hj
      rw [ite_eq_left hj]
      omega
    · have hc_le : (c j.castSucc).val ≤ (c j.succ).val := hmono j.castSucc_le_succ
      rw [ite_eq_right hj, add_zero]
      omega
  have h1 : ∀ t : ℕ, ∀ ht : t < m + n + 1, prefixDescents σ ⟨t, ht⟩ ≤ (c ⟨t, ht⟩).val := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [show (⟨0, ht⟩ : Fin (m + n + 1)) = 0 from rfl, prefixDescents_zero]
      omega
    | succ t ih =>
      intro ht
      exact (hstep ⟨t, by omega⟩ (ih (by omega))).1
  refine ⟨h1 i.val i.isLt, fun k hik ↦ ?_⟩
  have hdiff : ∀ d : ℕ, ∀ hlt : i.val + d < m + n + 1,
      (c i).val - prefixDescents σ i ≤
        (c ⟨i.val + d, hlt⟩).val - prefixDescents σ ⟨i.val + d, hlt⟩ := by
    intro d
    induction d with
    | zero => intro hlt; rfl
    | succ d ih =>
      intro hlt
      have hprev := ih (by omega)
      have hst := (hstep ⟨i.val + d, by omega⟩ (h1 (i.val + d) (by omega))).2
      exact hprev.trans hst
  have hk_eq : k = ⟨i.val + (k.val - i.val), by omega⟩ := by ext; simp; omega
  rw [hk_eq]
  exact hdiff (k.val - i.val) (by omega)

private lemma card_monotoneDescentMaps {m n r : ℕ} (σ : Equiv.Perm (Fin (m + n + 1))) :
    (monotoneDescentMaps σ r).card = (r + m + n - σ.descentCount).choose (m + n) := by
  by_cases hdr : σ.descentCount ≤ r
  · let M := r - σ.descentCount
    have hbij : (monotoneDescentMaps σ r).card =
        (Finset.univ.filter fun g : Fin (m + n) → Fin (M + 1) ↦ Monotone g).card := by
      refine Finset.card_bij
          (fun c hc j ↦ ⟨(c j.castSucc).val - prefixDescents σ j.castSucc, by
            have hle := (prefixDescents_le_val hc j.castSucc).2 (Fin.last (m + n)) (Fin.le_last _)
            have hlast := (Finset.mem_filter.mp hc).2.2.1
            rw [hlast, prefixDescents_last] at hle
            change (c j.castSucc).val - prefixDescents σ j.castSucc < M + 1
            omega⟩) ?_ ?_ ?_
      · intro c hc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ ?_⟩
        have hb : a.castSucc ≤ b.castSucc := by simpa using hab
        exact (prefixDescents_le_val hc a.castSucc).2 b.castSucc hb
      · intro c₁ hc₁ c₂ hc₂ heq
        have hl₁ := (Finset.mem_filter.mp hc₁).2.2.1
        have hl₂ := (Finset.mem_filter.mp hc₂).2.2.1
        ext i
        refine Fin.lastCases (by simp [hl₁, hl₂]) (fun j ↦ ?_) i
        have hj := congrArg Fin.val (congrFun heq j)
        have hle₁ := (prefixDescents_le_val hc₁ j.castSucc).1
        have hle₂ := (prefixDescents_le_val hc₂ j.castSucc).1
        dsimp at hj
        omega
      · intro g hg
        have hm := (Finset.mem_filter.mp hg).2
        have hbound : ∀ j : Fin (m + n), (g j).val + prefixDescents σ j.castSucc < r + 1 := by
          intro j
          have h1 : (g j).val ≤ M := Nat.lt_succ_iff.mp (g j).isLt
          have h2 : prefixDescents σ j.castSucc ≤ σ.descentCount := by
            rw [← prefixDescents_last σ]
            exact prefixDescents_mono σ (Fin.le_last _)
          omega
        let c : Fin (m + n + 1) → Fin (r + 1) :=
          Fin.lastCases (Fin.last r) (fun j ↦ ⟨(g j).val + prefixDescents σ j.castSucc, hbound j⟩)
        refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [c], ?_⟩, ?_⟩
        · have hadj : ∀ j : Fin (m + n), c j.castSucc ≤ c j.succ := by
            intro j
            rcases eq_or_ne j.succ (Fin.last (m + n)) with hlast | hne
            · rw [hlast]
              simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.le_def, Fin.val_last]
              exact Nat.le_of_lt_succ (hbound j)
            · let k : Fin (m + n) := ⟨j.succ.val, Fin.val_lt_last hne⟩
              have hk : j.succ = k.castSucc := Fin.ext rfl
              have hj_lt : j ≤ k := by rw [Fin.le_def]; simp [k]
              have hg_le : (g j).val ≤ (g k).val := hm hj_lt
              have hp_le : prefixDescents σ j.castSucc ≤ prefixDescents σ k.castSucc :=
                prefixDescents_mono σ (by simpa using hj_lt)
              rw [hk]
              change (c j.castSucc).val ≤ (c k.castSucc).val
              simp only [c, Fin.lastCases_castSucc]
              omega
          intro a b hab
          have hstep : ∀ d : ℕ, ∀ hlt : a.val + d < m + n + 1, c a ≤ c ⟨a.val + d, hlt⟩ := by
            intro d
            induction d with
            | zero => intro hlt; rfl
            | succ d ih =>
              intro hlt
              exact (ih (by omega)).trans (hadj ⟨a.val + d, by omega⟩)
          have hb_eq : b = ⟨a.val + (b.val - a.val), by omega⟩ := by ext; simp; omega
          rw [hb_eq]
          exact hstep (b.val - a.val) (by omega)
        · intro j hj
          have hlast_le : prefixDescents σ j.succ ≤ σ.descentCount := by
            rw [← prefixDescents_last σ]
            exact prefixDescents_mono σ (Fin.le_last _)
          have hps := prefixDescents_succ σ j
          rw [ite_eq_left hj] at hps
          rcases eq_or_ne j.succ (Fin.last (m + n)) with hlast | hne
          · rw [hlast]
            simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.lt_def, Fin.val_last]
            have h1 : (g j).val ≤ M := Nat.lt_succ_iff.mp (g j).isLt
            omega
          · let k : Fin (m + n) := ⟨j.succ.val, Fin.val_lt_last hne⟩
            have hk : j.succ = k.castSucc := Fin.ext rfl
            have hp_eq : prefixDescents σ k.castSucc = prefixDescents σ j.succ := by rw [← hk]
            have hj_le : j ≤ k := by rw [Fin.le_def]; simp [k]
            have hg_le : (g j).val ≤ (g k).val := hm hj_le
            rw [hk]
            simp only [c, Fin.lastCases_castSucc, Fin.lt_def]
            omega
        · ext j
          simp [c]
    rw [hbij, card_monotone_fin (m + n) M]
    have heq : M + (m + n) = r + m + n - σ.descentCount := by omega
    rw [heq]
  · have hempty : monotoneDescentMaps σ r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have hle := (prefixDescents_le_val hc (Fin.last (m + n))).1
      have hlast := (Finset.mem_filter.mp hc).2.2.1
      rw [prefixDescents_last, hlast, Fin.val_last] at hle
      exact hdr hle
    have hdes_le : σ.descentCount ≤ m + n := by
      simpa using σ.descentCount_le_pred
    have hlt : r + m + n - σ.descentCount < m + n := by omega
    rw [hempty, Finset.card_empty, Nat.choose_eq_zero_of_lt hlt]

private lemma isStable_of_monotone_descents {m n r : ℕ}
    {σ : Equiv.Perm (Fin (m + n + 1))} {c : Fin (m + n + 1) → Fin (r + 1)}
    (hmono : Monotone c)
    (hdes : ∀ j : Fin (m + n), σ j.succ < σ j.castSucc → c j.castSucc < c j.succ) :
    IsStable (c ∘ ⇑σ⁻¹) σ := by
  intro i j hij hceq
  have hceq' : c i = c j := by simpa using hceq
  have hadj : ∀ k : Fin (m + n), i ≤ k.castSucc → k.succ ≤ j → σ k.castSucc ≤ σ k.succ := by
    intro k hik hkj
    have hle1 : c i ≤ c k.castSucc := hmono hik
    have hle2 : c k.castSucc ≤ c k.succ := hmono k.castSucc_le_succ
    have hle3 : c k.succ ≤ c j := hmono hkj
    have heq : c k.castSucc = c k.succ := le_antisymm hle2 (hle3.trans (hceq'.symm.trans_le hle1))
    by_contra hnot
    exact (hdes k (lt_of_not_ge hnot)).ne heq
  have hstep : ∀ d : ℕ, ∀ hlt : i.val + d < m + n + 1,
      (⟨i.val + d, hlt⟩ : Fin (m + n + 1)) ≤ j → σ i ≤ σ ⟨i.val + d, hlt⟩ := by
    intro d
    induction d with
    | zero => intro hlt _; rfl
    | succ d ih =>
      intro hlt hle
      have hle' : (⟨i.val + d, by omega⟩ : Fin (m + n + 1)) ≤ j :=
        le_trans (by rw [Fin.le_def]; dsimp; omega) hle
      exact (ih (by omega) hle').trans
        (hadj ⟨i.val + d, by omega⟩ (by rw [Fin.le_def]; simp) hle)
  have hj_eq : j = ⟨i.val + (j.val - i.val), by omega⟩ := by ext; simp; omega
  rw [hj_eq]
  exact hstep (j.val - i.val) (by omega) (by rw [← hj_eq])

/-- **Bivariate Worpitzky identity** for zero-ending centered permutations of `{-m, …, n}`:
$(r + 1)^m r^n = \sum_{a} \binom{r + m + n - \mathrm{des}(a)}{m + n}$. -/
theorem worpitzky_bivariate (m n r : ℕ) :
    (r + 1) ^ m * r ^ n =
      ∑ a ∈ centeredZeroEndingPerms m n,
        (r + m + n - centeredDescents a).choose (m + n) := by
  have hsum :
      ∑ a ∈ centeredZeroEndingPerms m n, (r + m + n - centeredDescents a).choose (m + n) =
        ∑ σ ∈ zeroEndingFinPerms m n, (r + m + n - σ.descentCount).choose (m + n) := by
    refine Finset.sum_bij (fun a _ ↦ a.trans (centeredSplitOrderIso m n).toEquiv.symm) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [zeroEndingFinPerms, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.trans_apply]
      exact (centeredSplitOrderIso_symm_zero m n _).mpr ((mem_centeredZeroEndingPerms_iff a).mp ha)
    · intro a₁ _ a₂ _ heq
      exact Equiv.ext fun i ↦ (centeredSplitOrderIso m n).toEquiv.symm.injective
        (by simpa [Equiv.trans_apply] using Equiv.congr_fun heq i)
    · intro σ hσ
      simp only [zeroEndingFinPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨σ.trans (centeredSplitOrderIso m n).toEquiv, ?_, ?_⟩
      · rw [mem_centeredZeroEndingPerms_iff]
        simp [Equiv.trans_apply, hσ]
      · ext i
        simp [Equiv.trans_apply]
    · intro a _
      rw [centeredDescents_eq_descentCount]
  rw [hsum, ← card_worpitzkyLhsSet m n r]
  have hcards : ∀ σ ∈ zeroEndingFinPerms m n,
      (r + m + n - σ.descentCount).choose (m + n) = (monotoneDescentMaps σ r).card :=
    fun σ _ ↦ (card_monotoneDescentMaps σ).symm
  rw [Finset.sum_congr rfl hcards, ← Finset.card_sigma]
  refine Finset.card_bij (fun f _ ↦ ⟨Tuple.sort f, f ∘ ⇑(Tuple.sort f)⟩) ?_ ?_ ?_
  · intro f hf
    have hf0 := (Finset.mem_filter.mp hf).2.1
    have hfpos := (Finset.mem_filter.mp hf).2.2
    have hmono : Monotone (f ∘ ⇑(Tuple.sort f)) := Tuple.monotone_sort f
    have hstab : IsStable f (Tuple.sort f) := Tuple.isStable_sort f
    let m0 : Fin (m + n + 1) := ⟨m, by omega⟩
    have hlast : Tuple.sort f (Fin.last (m + n)) = m0 := by
      let i0 := (Tuple.sort f).symm m0
      have hi0 : i0 ≤ Fin.last (m + n) := Fin.le_last i0
      have hfm : f m0 = Fin.last r := hf0
      have hf_le : f (Tuple.sort f i0) ≤ f (Tuple.sort f (Fin.last (m + n))) := hmono hi0
      have hsort_i0 : Tuple.sort f i0 = m0 := (Tuple.sort f).apply_symm_apply m0
      rw [hsort_i0, hfm] at hf_le
      have hf_last : f (Tuple.sort f (Fin.last (m + n))) = Fin.last r :=
        le_antisymm (Fin.le_last _) hf_le
      have hle_m0 : m0 ≤ Tuple.sort f (Fin.last (m + n)) := by
        simpa [hsort_i0] using hstab hi0 (by rw [hsort_i0, hfm, hf_last])
      by_contra hne
      have hgt : m0 < Tuple.sort f (Fin.last (m + n)) := lt_of_le_of_ne hle_m0 (Ne.symm hne)
      exact (hfpos _ hgt).ne hf_last
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono, ?_, ?_⟩
      · simp only [Function.comp_apply, hlast]; exact hf0
      · intro j hj
        have hle := hmono j.castSucc_le_succ
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hst := hstab j.castSucc_le_succ heq
        exact not_lt_of_ge hst hj
  · intro f₁ _ f₂ _ heq
    have hs : Tuple.sort f₁ = Tuple.sort f₂ := (Sigma.ext_iff.mp heq).1
    have hc : f₁ ∘ ⇑(Tuple.sort f₁) = f₂ ∘ ⇑(Tuple.sort f₂) := eq_of_heq (Sigma.ext_iff.mp heq).2
    ext k
    have h1 := congrArg Fin.val (congrFun hc ((Tuple.sort f₁).symm k))
    simpa [hs] using h1
  · rintro ⟨σ, c⟩ hmem
    obtain ⟨hσ, hc⟩ := Finset.mem_sigma.mp hmem
    have hlast := (Finset.mem_filter.mp hσ).2
    obtain ⟨hmono, hclast, hdes⟩ := (Finset.mem_filter.mp hc).2
    let f : Fin (m + n + 1) → Fin (r + 1) := c ∘ ⇑σ⁻¹
    have hstab : IsStable f σ := isStable_of_monotone_descents hmono hdes
    have hsort : σ = Tuple.sort f := by
      refine Tuple.eq_sort_iff.mpr ⟨?_, hstab⟩
      have hcomp : f ∘ ⇑σ = c := by ext i; simp [f]
      simpa [hcomp] using hmono
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · simp only [f, Function.comp_apply, ← hlast]
      simpa using hclast
    · intro k hk
      refine lt_of_le_of_ne (Fin.le_last _) fun heq ↦ ?_
      let i := σ⁻¹ k
      have hsi : σ i = k := σ.apply_symm_apply k
      have hceq : f (σ i) = f (σ (Fin.last (m + n))) := by
        rw [hsi, heq]
        dsimp [f]
        have hself : σ.symm (σ (Fin.last (m + n))) = Fin.last (m + n) :=
          σ.symm_apply_apply (Fin.last (m + n))
        change c (Fin.last (m + n)) = Fin.last r at hclast
        rw [hself, hclast]
      have hle := hstab (Fin.le_last i) hceq
      rw [hsi, hlast] at hle
      exact not_lt_of_ge hle hk
    · refine Sigma.ext hsort.symm (heq_of_eq ?_)
      rw [← hsort]
      ext i
      simp [f]

/-- Power series form of the bivariate Worpitzky identity via `PowerSeries.invOneSubPow`:
$(1 - T)^{-(m + n + 1)} A_{m,n}(T) = \sum_{r = 0}^\infty (r + 1)^m r^n T^r$. -/
theorem invOneSubPow_mul_bivariateEulerianPolySeries (R : Type*) [CommRing R] (m n : ℕ) :
    (PowerSeries.invOneSubPow R (m + n + 1)).val *
        bivariateEulerianPoly m n (PowerSeries.X : PowerSeries R) =
      PowerSeries.mk fun r ↦ ((r + 1 : ℕ) : R) ^ m * (r : R) ^ n := by
  ext r
  rw [PowerSeries.coeff_mk, bivariateEulerianPoly_def, Finset.mul_sum, map_sum,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  have hterm : ∀ a ∈ centeredZeroEndingPerms m n,
      PowerSeries.coeff r
          ((PowerSeries.mk fun k ↦ ((m + n + k).choose (m + n) : R)) *
            (PowerSeries.X : PowerSeries R) ^ centeredDescents a) =
        ((r + m + n - centeredDescents a).choose (m + n) : R) := by
    intro a _
    rw [PowerSeries.coeff_mul_X_pow']
    have hle := centeredDescents_le a
    split_ifs with hdr
    · rw [PowerSeries.coeff_mk]
      congr 2
      omega
    · have hlt : r + m + n - centeredDescents a < m + n := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  rw [Finset.sum_congr rfl hterm]
  have hw := congrArg (Nat.cast : ℕ → R) (worpitzky_bivariate m n r)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum] using hw.symm

end Worpitzky

/-! ### Bivariate exponential generating function for `A_{m,n}(t)` -/

section BivariateGeneratingFunction

/-- The bivariate exponential generating function
$\sum_{m, n \ge 0} \frac{A_{m,n}(T)}{(1 - T)^{m + n + 1}} \frac{x^m}{m!} \frac{y^n}{n!}$
in `MvPowerSeries (Fin 2) (PowerSeries R)`. -/
noncomputable def bivariateEulerianEGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries (Fin 2) (PowerSeries R) :=
  egf2D (fun m n ↦
    (PowerSeries.invOneSubPow R (m + n + 1)).val *
      bivariateEulerianPoly m n (PowerSeries.X : PowerSeries R))

/-- Definitional formula for `bivariateEulerianEGF`. -/
theorem bivariateEulerianEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    bivariateEulerianEGF R =
      egf2D (fun m n ↦
        (PowerSeries.invOneSubPow R (m + n + 1)).val *
          bivariateEulerianPoly m n (PowerSeries.X : PowerSeries R)) := by
  rfl

/-- Coefficient extraction for `bivariateEulerianEGF`. -/
@[simp, grind =]
theorem coeff_bivariateEulerianEGF (R : Type*) [CommRing R] [Algebra ℚ R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bivariateEulerianEGF R) =
      algebraMap ℚ (PowerSeries R) (1 / ((d 0)! * (d 1)! : ℚ)) *
        ((PowerSeries.invOneSubPow R (d 0 + d 1 + 1)).val *
          bivariateEulerianPoly (d 0) (d 1) (PowerSeries.X : PowerSeries R)) := by
  rw [bivariateEulerianEGF_def, coeff_egf2D]

private lemma coeff_formalExp_X_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.formalExp (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A)) =
      if d 1 = 0 then algebraMap ℚ A (1 / ((d 0)! : ℚ)) else 0 := by
  rw [MvPowerSeries.formalExp_def, PowerSeries.coeff_subst_single, PowerSeries.coeff_exp]
  by_cases hd1 : d 1 = 0
  · have hd : d = Finsupp.single 0 (d 0) := by
      ext s
      fin_cases s <;> simp [hd1]
    rw [ite_eq_left hd, ite_eq_left hd1]
  · have hd : d ≠ Finsupp.single 0 (d 0) := by
      intro h
      exact hd1 (by simpa using DFunLike.congr_fun h 1)
    rw [ite_eq_right hd, ite_eq_right hd1]

private lemma coeff_formalExp_X_add_X {A : Type*} [CommRing A] [Algebra ℚ A]
    (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.formalExp (MvPowerSeries.X 0 + MvPowerSeries.X 1 :
          MvPowerSeries (Fin 2) A)) =
      algebraMap ℚ A (1 / ((d 0)! * (d 1)! : ℚ)) := by
  have hcc0 : MvPowerSeries.constantCoeff (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) = 0 := by
    simp
  have hcc1 : MvPowerSeries.constantCoeff (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) A) = 0 := by
    simp
  rw [MvPowerSeries.formalExp_add hcc0 hcc1, MvPowerSeries.coeff_mul]
  have hpair : (Finsupp.single (0 : Fin 2) (d 0), Finsupp.single (1 : Fin 2) (d 1)) ∈
      Finset.antidiagonal d := by
    rw [Finset.mem_antidiagonal]
    ext s
    fin_cases s <;> simp
  rw [Finset.sum_eq_single _ (fun p hp hpne ↦ ?_) (fun h ↦ absurd hpair h)]
  · rw [MvPowerSeries.formalExp_def, PowerSeries.coeff_subst_single, PowerSeries.coeff_exp,
      MvPowerSeries.formalExp_def, PowerSeries.coeff_subst_single, PowerSeries.coeff_exp]
    simp only [Finsupp.single_eq_same, ↓reduceIte, ← map_mul]
    congr 1
    ring
  · rw [Finset.mem_antidiagonal] at hp
    rw [MvPowerSeries.formalExp_def, PowerSeries.coeff_subst_single,
      MvPowerSeries.formalExp_def, PowerSeries.coeff_subst_single]
    split_ifs with h1 h2
    · exfalso
      apply hpne
      have hp1 : p.1 0 = d 0 := by
        have := DFunLike.congr_fun hp 0
        rw [Finsupp.add_apply, h2, Finsupp.single_eq_of_ne (by decide), add_zero] at this
        exact this
      have hp2 : p.2 1 = d 1 := by
        have := DFunLike.congr_fun hp 1
        rw [Finsupp.add_apply, h1, Finsupp.single_eq_of_ne (by decide), zero_add] at this
        exact this
      exact Prod.ext (by rw [h1, hp1]) (by rw [h2, hp2])
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

private lemma coeff_formalExp_add_mul_egf2D {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : ℕ → ℕ → A) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.formalExp (MvPowerSeries.X 0 + MvPowerSeries.X 1 :
            MvPowerSeries (Fin 2) A) * egf2D a) =
      algebraMap ℚ A (1 / ((d 0)! * (d 1)! : ℚ)) *
        ∑ i ∈ Finset.range (d 0 + 1), ∑ j ∈ Finset.range (d 1 + 1),
          ((d 0).choose i : A) * ((d 1).choose j : A) * a i j := by
  rw [MvPowerSeries.coeff_mul, ← Finset.sum_product']
  have hbij :
      (∑ p ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff p.1
              (MvPowerSeries.formalExp (MvPowerSeries.X 0 + MvPowerSeries.X 1 :
                MvPowerSeries (Fin 2) A)) *
            MvPowerSeries.coeff p.2 (egf2D a)) =
        ∑ ij ∈ Finset.range (d 0 + 1) ×ˢ Finset.range (d 1 + 1),
          algebraMap ℚ A (1 / ((d 0)! * (d 1)! : ℚ)) *
            (((d 0).choose ij.1 : A) * ((d 1).choose ij.2 : A) * a ij.1 ij.2) := by
    refine (Finset.sum_bij
        (fun ij _ ↦ (Finsupp.single 0 (d 0 - ij.1) + Finsupp.single 1 (d 1 - ij.2),
          Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2))
        ?_ ?_ ?_ ?_).symm
    · intro ⟨i, j⟩ hij
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
      rw [Finset.mem_antidiagonal]
      ext s
      fin_cases s <;> simp <;> omega
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      have h2 := congrArg Prod.snd heq
      have h0 := DFunLike.congr_fun h2 0
      have h1 := DFunLike.congr_fun h2 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
      exact Prod.ext h0 h1
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      have hp0 : p.1 0 + p.2 0 = d 0 := by simpa using DFunLike.congr_fun hp 0
      have hp1 : p.1 1 + p.2 1 = d 1 := by simpa using DFunLike.congr_fun hp 1
      refine ⟨(p.2 0, p.2 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, ?_⟩
      ext s <;> fin_cases s <;> simp <;> omega
    · intro ⟨i, j⟩ hij
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
      have hi : i ≤ d 0 := Nat.lt_succ_iff.mp hij.1
      have hj : j ≤ d 1 := Nat.lt_succ_iff.mp hij.2
      rw [coeff_formalExp_X_add_X, coeff_egf2D]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
      have hq : (1 / (((d 0 - i)! * (d 1 - j)! : ℕ) : ℚ)) * (1 / ((i ! * j ! : ℕ) : ℚ)) =
          (1 / (((d 0)! * (d 1)! : ℕ) : ℚ)) * (((d 0).choose i : ℚ) * ((d 1).choose j : ℚ)) := by
        have hch0 := Nat.choose_mul_factorial_mul_factorial hi
        have hch1 := Nat.choose_mul_factorial_mul_factorial hj
        have hq0 : ((d 0).choose i : ℚ) * (i ! : ℚ) * ((d 0 - i)! : ℚ) = ((d 0)! : ℚ) := by
          exact_mod_cast hch0
        have hq1 : ((d 1).choose j : ℚ) * (j ! : ℚ) * ((d 1 - j)! : ℚ) = ((d 1)! : ℚ) := by
          exact_mod_cast hch1
        have hnz0 : ((d 0 - i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnz1 : ((d 1 - j)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnz2 : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnz3 : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnz4 : ((d 0)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnz5 : ((d 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        field_simp
        nlinarith [hq0, hq1]
      have hq' : (1 / ((d 0 - i)! * (d 1 - j)! : ℚ)) * (1 / (i ! * j ! : ℚ)) =
          (1 / ((d 0)! * (d 1)! : ℚ)) * (((d 0).choose i : ℚ) * ((d 1).choose j : ℚ)) := by
        simpa [Nat.cast_mul] using hq
      symm
      calc
        algebraMap ℚ A (1 / ((d 0 - i)! * (d 1 - j)! : ℚ)) *
            (algebraMap ℚ A (1 / (i ! * j ! : ℚ)) * a i j)
          = algebraMap ℚ A ((1 / ((d 0 - i)! * (d 1 - j)! : ℚ)) * (1 / (i ! * j ! : ℚ))) *
              a i j := by rw [map_mul, mul_assoc]
        _ = algebraMap ℚ A ((1 / ((d 0)! * (d 1)! : ℚ)) *
              (((d 0).choose i : ℚ) * ((d 1).choose j : ℚ))) * a i j := by rw [hq']
        _ = algebraMap ℚ A (1 / ((d 0)! * (d 1)! : ℚ)) *
              (((d 0).choose i : A) * ((d 1).choose j : A) * a i j) := by
            simp only [map_mul, map_natCast, mul_assoc]
  rw [hbij, ← Finset.mul_sum]

/-- **Bivariate exponential generating function identity** for $A_{m,n}(T)$:
$(1 - T e^{x+y}) \sum_{m, n \ge 0} \frac{A_{m,n}(T)}{(1-T)^{m+n+1}} \frac{x^m}{m!} \frac{y^n}{n!} =
e^x$. -/
theorem bivariateEulerianEGF_mul_denom (R : Type*) [CommRing R] [Algebra ℚ R] :
    (1 - (PowerSeries.X : PowerSeries R) •
        MvPowerSeries.formalExp
          (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (PowerSeries R))) *
      bivariateEulerianEGF R =
    MvPowerSeries.formalExp (MvPowerSeries.X 0) := by
  ext d r
  rw [sub_mul, one_mul, map_sub, smul_mul_assoc, MvPowerSeries.coeff_smul,
    bivariateEulerianEGF_def, coeff_egf2D, coeff_formalExp_add_mul_egf2D, coeff_formalExp_X_zero]
  have inv_eq : ∀ m n : ℕ,
      (PowerSeries.invOneSubPow R (m + n + 1)).val *
          bivariateEulerianPoly m n (PowerSeries.X : PowerSeries R) =
        PowerSeries.mk fun k ↦ ((k + 1 : ℕ) : R) ^ m * (k : R) ^ n :=
    invOneSubPow_mul_bivariateEulerianPolySeries R
  simp_rw [inv_eq]
  have hcast : ∀ q : ℚ, algebraMap ℚ (PowerSeries R) q = PowerSeries.C (algebraMap ℚ R q) :=
    fun q ↦ by rw [IsScalarTower.algebraMap_apply ℚ R (PowerSeries R), PowerSeries.algebraMap_eq]
  simp_rw [hcast]
  rw [map_sub]
  rcases r with _ | k
  · rw [PowerSeries.coeff_zero_X_mul, sub_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_mk]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_pow, one_mul]
    split_ifs with hd1
    · simp [hd1]
    · rw [zero_pow hd1, mul_zero]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_zero]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, map_sum]
    have hRHS : PowerSeries.coeff (k + 1)
        (if d 1 = 0 then PowerSeries.C (algebraMap ℚ R (1 / ((d 0)! : ℚ))) else 0) = 0 := by
      split_ifs
      · rw [PowerSeries.coeff_C]; simp
      · simp
    rw [hRHS]
    have hsum :
        (∑ i ∈ Finset.range (d 0 + 1),
          PowerSeries.coeff k
            (∑ j ∈ Finset.range (d 1 + 1),
              ((d 0).choose i : PowerSeries R) * ((d 1).choose j : PowerSeries R) *
                PowerSeries.mk fun s ↦ ((s + 1 : ℕ) : R) ^ i * (s : R) ^ j)) =
          ((k + 2 : ℕ) : R) ^ (d 0) * ((k + 1 : ℕ) : R) ^ (d 1) := by
      simp_rw [map_sum, mul_assoc, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_mk]
      have hprod :
          (∑ i ∈ Finset.range (d 0 + 1), ∑ j ∈ Finset.range (d 1 + 1),
            ((d 0).choose i : R) * (((d 1).choose j : R) *
              (((k + 1 : ℕ) : R) ^ i * (k : R) ^ j))) =
            (∑ i ∈ Finset.range (d 0 + 1), ((d 0).choose i : R) * ((k + 1 : ℕ) : R) ^ i) *
              (∑ j ∈ Finset.range (d 1 + 1), ((d 1).choose j : R) * (k : R) ^ j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hbin1 :
          (∑ i ∈ Finset.range (d 0 + 1), ((d 0).choose i : R) * ((k + 1 : ℕ) : R) ^ i) =
            ((k + 2 : ℕ) : R) ^ (d 0) := by
        have h := add_pow ((k + 1 : ℕ) : R) 1 (d 0)
        rw [show ((k + 1 : ℕ) : R) + 1 = ((k + 2 : ℕ) : R) by push_cast; ring] at h
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h.symm
        rw [one_pow, mul_one, mul_comm]
      have hbin2 :
          (∑ j ∈ Finset.range (d 1 + 1), ((d 1).choose j : R) * (k : R) ^ j) =
            ((k + 1 : ℕ) : R) ^ (d 1) := by
        have h := add_pow (k : R) 1 (d 1)
        rw [show (k : R) + 1 = ((k + 1 : ℕ) : R) by push_cast; ring] at h
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h.symm
        rw [one_pow, mul_one, mul_comm]
      simpa only [mul_assoc] using hprod.trans (by rw [hbin1, hbin2])
    rw [hsum, show (k + 1 + 1 : ℕ) = k + 2 by omega, sub_self]

/-- The denominator `1 - PowerSeries.X • formalExp (X 0 + X 1)` is a unit in
`MvPowerSeries (Fin 2) (PowerSeries R)`. -/
theorem isUnit_one_sub_X_mul_formalExp (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsUnit (1 - (PowerSeries.X : PowerSeries R) •
      MvPowerSeries.formalExp
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (PowerSeries R))) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, MvPowerSeries.constantCoeff_smul,
    MvPowerSeries.constantCoeff_formalExp (by simp), smul_eq_mul, mul_one,
    PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- Unit-inverse form of the bivariate generating function identity. -/
theorem bivariateEulerianEGF_eq_mul_inv (R : Type*) [CommRing R] [Algebra ℚ R] :
    bivariateEulerianEGF R =
      MvPowerSeries.formalExp (MvPowerSeries.X 0) *
        (↑((isUnit_one_sub_X_mul_formalExp R).unit⁻¹) :
          MvPowerSeries (Fin 2) (PowerSeries R)) := by
  have hu := isUnit_one_sub_X_mul_formalExp R
  calc
    bivariateEulerianEGF R
      = ((hu.unit : MvPowerSeries (Fin 2) (PowerSeries R)) *
          (↑(hu.unit⁻¹) : MvPowerSeries (Fin 2) (PowerSeries R))) * bivariateEulerianEGF R := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    _ = (↑(hu.unit⁻¹) : MvPowerSeries (Fin 2) (PowerSeries R)) *
          ((hu.unit : MvPowerSeries (Fin 2) (PowerSeries R)) * bivariateEulerianEGF R) := by
          ring
    _ = (↑(hu.unit⁻¹) : MvPowerSeries (Fin 2) (PowerSeries R)) *
          MvPowerSeries.formalExp (MvPowerSeries.X 0) := by
          simpa [IsUnit.unit_spec] using congrArg
            ((↑(hu.unit⁻¹) : MvPowerSeries (Fin 2) (PowerSeries R)) * ·)
            (bivariateEulerianEGF_mul_denom R)
    _ = MvPowerSeries.formalExp (MvPowerSeries.X 0) *
          (↑(hu.unit⁻¹) : MvPowerSeries (Fin 2) (PowerSeries R)) := mul_comm _ _

/-- Evaluated scalar bivariate exponential generating function identity for any `t : R` such that
`1 - t` is a unit `u : Rˣ`. -/
theorem bivariateEulerianEGF_eval_mul_denom {R : Type*} [CommRing R] [Algebra ℚ R]
    (t : R) (u : Rˣ) (hu : (u : R) = 1 - t) :
    (1 - t • MvPowerSeries.formalExp
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) *
      egf2D (fun m n ↦ (↑u⁻¹ : R) ^ (m + n + 1) * bivariateEulerianPoly m n t) =
    MvPowerSeries.formalExp (MvPowerSeries.X 0) := by
  ext d
  let m := d 0
  let n := d 1
  have hps := congrArg (fun f ↦ (1 - PowerSeries.X : PowerSeries R) ^ (m + n + 1) *
      MvPowerSeries.coeff d f) (bivariateEulerianEGF_mul_denom R)
  rw [sub_mul, one_mul, map_sub, smul_mul_assoc, MvPowerSeries.coeff_smul,
    bivariateEulerianEGF_def, coeff_egf2D, coeff_formalExp_add_mul_egf2D,
    coeff_formalExp_X_zero] at hps
  have hinv_top : (1 - PowerSeries.X : PowerSeries R) ^ (m + n + 1) *
      (PowerSeries.invOneSubPow R (m + n + 1)).val = 1 := by
    rw [mul_comm, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow R (m + n + 1)).val_inv
  have hinv_sub : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (n + 1),
      (1 - PowerSeries.X : PowerSeries R) ^ (m + n + 1) *
        (PowerSeries.invOneSubPow R (i + j + 1)).val =
      (1 - PowerSeries.X : PowerSeries R) ^ (m + n - (i + j)) := by
    intro i hi j hj
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : m + n + 1 = (m + n - (i + j)) + (i + j + 1) := by omega
    rw [hexp]
    exact PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow R
      (m + n - (i + j)) (i + j + 1)
  let cR := algebraMap ℚ R (1 / (m.factorial * n.factorial : ℚ))
  let P_lhs : Polynomial R :=
    Polynomial.C cR * bivariateEulerianPoly m n (Polynomial.X : Polynomial R) -
      Polynomial.X * (Polynomial.C cR *
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          ((m.choose i : Polynomial R) * (n.choose j : Polynomial R) *
            ((1 - Polynomial.X) ^ (m + n - (i + j)) *
              bivariateEulerianPoly i j (Polynomial.X : Polynomial R))))
  let P_rhs : Polynomial R :=
    if n = 0 then
      (1 - Polynomial.X) ^ (m + 1) * Polynomial.C (algebraMap ℚ R (1 / (m.factorial : ℚ)))
    else 0
  have hcoe_poly : ∀ i j : ℕ,
      ((bivariateEulerianPoly i j (Polynomial.X : Polynomial R) : Polynomial R) : PowerSeries R) =
        bivariateEulerianPoly i j (PowerSeries.X : PowerSeries R) := by
    intro i j
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_bivariateEulerianPoly,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hcast : ∀ q : ℚ, algebraMap ℚ (PowerSeries R) q = PowerSeries.C (algebraMap ℚ R q) :=
    fun q ↦ by rw [IsScalarTower.algebraMap_apply ℚ R (PowerSeries R), PowerSeries.algebraMap_eq]
  have hLHS_coe :
      (P_lhs : PowerSeries R) =
        (1 - PowerSeries.X : PowerSeries R) ^ (m + n + 1) *
          (algebraMap ℚ (PowerSeries R) (1 / (m.factorial * n.factorial : ℚ)) *
              ((PowerSeries.invOneSubPow R (m + n + 1)).val *
                bivariateEulerianPoly m n (PowerSeries.X : PowerSeries R)) -
            PowerSeries.X *
              (algebraMap ℚ (PowerSeries R) (1 / (m.factorial * n.factorial : ℚ)) *
                ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
                  ((m.choose i : PowerSeries R) * (n.choose j : PowerSeries R) *
                    ((PowerSeries.invOneSubPow R (i + j + 1)).val *
                      bivariateEulerianPoly i j (PowerSeries.X : PowerSeries R))))) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    dsimp only [P_lhs]
    simp only [map_sub, map_mul, map_sum, map_pow, map_one, map_natCast,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X,
      hcoe_poly, hcast]
    rw [mul_sub, mul_left_comm ((1 - PowerSeries.X) ^ (m + n + 1)) (PowerSeries.C cR),
      ← mul_assoc ((1 - PowerSeries.X) ^ (m + n + 1)), hinv_top, one_mul,
      mul_left_comm ((1 - PowerSeries.X) ^ (m + n + 1)) PowerSeries.X,
      mul_left_comm ((1 - PowerSeries.X) ^ (m + n + 1)) (PowerSeries.C cR)]
    congr 3
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mul_left_comm ((1 - PowerSeries.X) ^ (m + n + 1))
      ((m.choose i : PowerSeries R) * (n.choose j : PowerSeries R)),
      ← mul_assoc ((1 - PowerSeries.X) ^ (m + n + 1)), hinv_sub i hi j hj]
  have hRHS_coe :
      (P_rhs : PowerSeries R) =
        (1 - PowerSeries.X : PowerSeries R) ^ (m + n + 1) *
          if n = 0 then algebraMap ℚ (PowerSeries R) (1 / (m.factorial : ℚ)) else 0 := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    dsimp only [P_rhs]
    split_ifs with hn
    · simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, Polynomial.coe_C, hcast]
      rw [hn, add_zero]
    · simp
  have hpoly : P_lhs = P_rhs :=
    Polynomial.coe_injective R (hLHS_coe.trans (hps.trans hRHS_coe.symm))
  have heval := congrArg (fun p : Polynomial R ↦ (↑u⁻¹ : R) ^ (m + n + 1) * p.eval t) hpoly
  have heval_poly : ∀ i j : ℕ,
      (bivariateEulerianPoly i j (Polynomial.X : Polynomial R)).eval t =
        bivariateEulerianPoly i j t := by
    intro i j
    change (Polynomial.evalRingHom t) (bivariateEulerianPoly i j Polynomial.X) = _
    rw [map_bivariateEulerianPoly]
    simp
  have h1t : (1 - Polynomial.X : Polynomial R).eval t = (u : R) := by
    simp [hu]
  have hpow_cancel : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (n + 1),
      (↑u⁻¹ : R) ^ (m + n + 1) * (u : R) ^ (m + n - (i + j)) = (↑u⁻¹ : R) ^ (i + j + 1) := by
    intro i hi j hj
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : m + n + 1 = (m + n - (i + j)) + (i + j + 1) := by omega
    rw [hexp, pow_add, mul_right_comm _ ((↑u⁻¹ : R) ^ (i + j + 1)),
      ← mul_pow, Units.inv_mul, one_pow, one_mul]
  rw [sub_mul, one_mul, map_sub, smul_mul_assoc, MvPowerSeries.coeff_smul,
    coeff_egf2D, coeff_formalExp_add_mul_egf2D, coeff_formalExp_X_zero]
  simp only [P_lhs, P_rhs, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_natCast,
    heval_poly, h1t] at heval
  have heval_lhs :
      (↑u⁻¹ : R) ^ (m + n + 1) *
          (cR * bivariateEulerianPoly m n t -
            t * (cR * ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
              ((m.choose i : R) * (n.choose j : R) *
                ((u : R) ^ (m + n - (i + j)) * bivariateEulerianPoly i j t)))) =
        algebraMap ℚ R (1 / (m.factorial * n.factorial : ℚ)) *
            ((↑u⁻¹ : R) ^ (m + n + 1) * bivariateEulerianPoly m n t) -
          t * (algebraMap ℚ R (1 / (m.factorial * n.factorial : ℚ)) *
            ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
              ((m.choose i : R) * (n.choose j : R) *
                ((↑u⁻¹ : R) ^ (i + j + 1) * bivariateEulerianPoly i j t))) := by
    dsimp only [cR]
    rw [mul_sub, mul_left_comm ((↑u⁻¹ : R) ^ (m + n + 1))
        (algebraMap ℚ R (1 / (m.factorial * n.factorial : ℚ))),
      mul_left_comm ((↑u⁻¹ : R) ^ (m + n + 1)) t,
      mul_left_comm ((↑u⁻¹ : R) ^ (m + n + 1))
        (algebraMap ℚ R (1 / (m.factorial * n.factorial : ℚ)))]
    congr 3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mul_left_comm ((↑u⁻¹ : R) ^ (m + n + 1)) ((m.choose i : R) * (n.choose j : R)),
      ← mul_assoc ((↑u⁻¹ : R) ^ (m + n + 1)), hpow_cancel i hi j hj]
  have heval_rhs :
      (↑u⁻¹ : R) ^ (m + n + 1) *
          (if n = 0 then (1 - Polynomial.X : Polynomial R) ^ (m + 1) *
            Polynomial.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) else 0).eval t =
        if n = 0 then algebraMap ℚ R (1 / (m.factorial : ℚ)) else 0 := by
    split_ifs with hn
    · rw [Polynomial.eval_mul, Polynomial.eval_pow, h1t, Polynomial.eval_C,
        hn, add_zero, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    · simp
  change _ = if d 1 = 0 then algebraMap ℚ R (1 / ((d 0)! : ℚ)) else 0
  simpa only [m, n] using heval_lhs.symm.trans (heval.trans heval_rhs)

/-- Field specialization of `bivariateEulerianEGF_eval_mul_denom` for `t ≠ 1`:
$(1 - t e^{x + y}) \sum_{m, n \ge 0} \frac{A_{m,n}(t)}{(1-t)^{m+n+1}} \frac{x^m}{m!} \frac{y^n}{n!}
= e^x$. -/
theorem bivariateEulerianEGF_eval_field {K : Type*} [Field K] [Algebra ℚ K]
    {t : K} (ht : t ≠ 1) :
    (1 - t • MvPowerSeries.formalExp
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)) *
      egf2D (fun m n ↦ bivariateEulerianPoly m n t / (1 - t) ^ (m + n + 1)) =
    MvPowerSeries.formalExp (MvPowerSeries.X 0) := by
  have hne : (1 - t : K) ≠ 0 := sub_ne_zero.mpr ht.symm
  let u : Kˣ := Units.mk0 (1 - t) hne
  have h := bivariateEulerianEGF_eval_mul_denom t u rfl
  have heq :
      (fun m n ↦ (↑u⁻¹ : K) ^ (m + n + 1) * bivariateEulerianPoly m n t) =
        fun m n ↦ bivariateEulerianPoly m n t / (1 - t) ^ (m + n + 1) := by
    funext m n
    simp [u, div_eq_mul_inv, inv_pow, mul_comm]
  rwa [heq] at h

/-- The denominator `1 - t • formalExp (X 0 + X 1)` is a unit in `MvPowerSeries (Fin 2) R`
whenever `1 - t` is a unit in `R`. -/
theorem isUnit_one_sub_smul_formalExp {R : Type*} [CommRing R] [Algebra ℚ R] {t : R}
    (ht : IsUnit (1 - t)) :
    IsUnit (1 - t • MvPowerSeries.formalExp
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one,
    MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_formalExp (by simp),
    smul_eq_mul, mul_one]
  exact ht

/-- Field-inverse form of Example 2 (`L323`) for `t ≠ 1`:
$\sum_{m, n \ge 0} \frac{A_{m,n}(t)}{(1-t)^{m+n+1}} \frac{x^m}{m!} \frac{y^n}{n!}
= \frac{e^x}{1 - t e^{x + y}}$. -/
theorem bivariateEulerianEGF_eval_field_eq_div {K : Type*} [Field K] [Algebra ℚ K]
    {t : K} (ht : t ≠ 1) :
    egf2D (fun m n ↦ bivariateEulerianPoly m n t / (1 - t) ^ (m + n + 1)) =
      MvPowerSeries.formalExp (MvPowerSeries.X 0) *
        (1 - t • MvPowerSeries.formalExp
          (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K))⁻¹ := by
  have hden : MvPowerSeries.constantCoeff
      (1 - t • MvPowerSeries.formalExp
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)) ≠ 0 := by
    rw [map_sub, map_one, MvPowerSeries.constantCoeff_smul,
      MvPowerSeries.constantCoeff_formalExp (by simp), smul_eq_mul, mul_one]
    exact sub_ne_zero.mpr ht.symm
  refine (MvPowerSeries.eq_mul_inv_iff_mul_eq hden).mpr ?_
  rw [mul_comm]
  exact bivariateEulerianEGF_eval_field ht

end BivariateGeneratingFunction

end Papers.arxiv_2411_16113
