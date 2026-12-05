module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Swap and Adjacent Divided Difference Operators on `MvPolynomial`

Defines `MvPolynomial.swapDividedDiff` and `MvPolynomial.adjDividedDiff` together with their
characterizing identities, Leibniz rules, total-degree bound, nilpotency, and distant commutation
relations over any commutative ring `R`.
-/

public section

namespace MvPolynomial

open TauCeti.BraidGroup

section SwapDividedDiff

variable {σ R : Type*} [CommRing R]

/-- For distinct variables `a ≠ b`, `X a - X b` is left-regular in `MvPolynomial σ R` over any
commutative ring `R`. -/
theorem isLeftRegular_X_sub_X {a b : σ} (hab : a ≠ b) :
    IsLeftRegular ((X a : MvPolynomial σ R) - X b) := by
  classical
  intro p q hpq
  dsimp only at hpq
  have hsub : ((X a : MvPolynomial σ R) - X b) * (p - q) = 0 := by
    rw [mul_sub, hpq, sub_self]
  let e : σ ≃ Option {x : σ // x ≠ a} :=
    { toFun := fun x ↦ if hx : x = a then none else some ⟨x, hx⟩
      invFun := fun o ↦ o.elim a Subtype.val
      left_inv := fun x ↦ by
        by_cases hx : x = a <;> simp [hx]
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some y => simp [y.2] }
  let φ : MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {x : σ // x ≠ a} R) :=
    (renameEquiv R e).trans (optionEquivLeft R {x : σ // x ≠ a})
  have hφa : φ (X a) = Polynomial.X := by
    simp [φ, e]
  have hφb : φ (X b) = Polynomial.C (X ⟨b, hab.symm⟩) := by
    simp [φ, e, hab.symm]
  have h0 : φ (((X a : MvPolynomial σ R) - X b) * (p - q)) = 0 := by
    rw [hsub, map_zero]
  rw [map_mul, map_sub, hφa, hφb] at h0
  have hmonic : (Polynomial.X - Polynomial.C (X ⟨b, hab.symm⟩) :
      Polynomial (MvPolynomial {x : σ // x ≠ a} R)).Monic :=
    Polynomial.monic_X_sub_C _
  have hpq0 : φ (p - q) = 0 := hmonic.isRegular.left (by simpa using h0)
  have hpq' : p - q = 0 := φ.injective (by rw [hpq0, map_zero])
  exact sub_eq_zero.mp hpq'

private noncomputable def monomialDivDiff (a b : σ) (d : σ →₀ ℕ) : MvPolynomial σ R :=
  let d₀ := (d.erase a).erase b
  let k := d a
  let l := d b
  if l ≤ k then
    monomial d₀ (1 : R) * (X a ^ l * X b ^ l) *
      ∑ j ∈ Finset.range (k - l), X a ^ j * X b ^ (k - l - 1 - j)
  else
    -(monomial d₀ (1 : R) * (X a ^ k * X b ^ k) *
      ∑ j ∈ Finset.range (l - k), X a ^ j * X b ^ (l - k - 1 - j))

private lemma monomial_eq_erase_mul {a b : σ} (hab : a ≠ b) (d : σ →₀ ℕ) :
    (monomial d (1 : R) : MvPolynomial σ R) =
      monomial ((d.erase a).erase b) 1 * (X a ^ d a * X b ^ d b) := by
  classical
  have hd : ((d.erase a).erase b) + (Finsupp.single a (d a) + Finsupp.single b (d b)) = d := by
    ext x
    by_cases hxa : x = a
    · subst hxa
      simp [Finsupp.erase_ne hab, Finsupp.erase_same, Finsupp.single_eq_of_ne hab]
    · by_cases hxb : x = b
      · subst hxb
        simp [Finsupp.erase_same, Finsupp.single_eq_of_ne (Ne.symm hab)]
      · simp [Finsupp.erase_ne hxa, Finsupp.erase_ne hxb,
          Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_of_ne hxb]
  conv_lhs => rw [← hd]
  simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma rename_swap_monomial_erase [DecidableEq σ] {a b : σ} (hab : a ≠ b) (d : σ →₀ ℕ) :
    rename (Equiv.swap a b) (monomial ((d.erase a).erase b) (1 : R)) =
      monomial ((d.erase a).erase b) (1 : R) := by
  rw [rename_monomial]
  refine congrArg (fun m ↦ (monomial m (1 : R) : MvPolynomial σ R)) ?_
  ext x
  rw [Finsupp.mapDomain_equiv_apply]
  have hsym : (Equiv.swap a b).symm = Equiv.swap a b := Equiv.symm_swap a b
  rw [hsym]
  by_cases hxa : x = a
  · subst hxa
    simp [Finsupp.erase_same, Finsupp.erase_ne hab]
  · by_cases hxb : x = b
    · subst hxb
      simp [Finsupp.erase_same, Finsupp.erase_ne hab]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma mul_monomialDivDiff [DecidableEq σ] {a b : σ} (hab : a ≠ b) (d : σ →₀ ℕ) :
    ((X a : MvPolynomial σ R) - X b) * monomialDivDiff a b d =
      monomial d 1 - rename (Equiv.swap a b) (monomial d 1) := by
  have hmon := monomial_eq_erase_mul (R := R) hab d
  have hren : rename (Equiv.swap a b) (monomial d (1 : R)) =
      monomial ((d.erase a).erase b) 1 * (X b ^ d a * X a ^ d b) := by
    rw [hmon, map_mul, map_mul, map_pow, map_pow, rename_X, rename_X,
      Equiv.swap_apply_left, Equiv.swap_apply_right, rename_swap_monomial_erase hab]
  rw [hren, hmon]
  unfold monomialDivDiff
  dsimp only
  split_ifs with hlk
  · have hgeom := (Commute.all (X a : MvPolynomial σ R) (X b)).mul_geom_sum₂ (d a - d b)
    have hpow : (X a : MvPolynomial σ R) ^ d b * X a ^ (d a - d b) = X a ^ d a := by
      rw [← pow_add, Nat.add_sub_of_le hlk]
    have hpow' : (X b : MvPolynomial σ R) ^ d b * X b ^ (d a - d b) = X b ^ d a := by
      rw [← pow_add, Nat.add_sub_of_le hlk]
    calc
      ((X a : MvPolynomial σ R) - X b) *
          (monomial ((d.erase a).erase b) 1 * (X a ^ d b * X b ^ d b) *
            ∑ j ∈ Finset.range (d a - d b), X a ^ j * X b ^ (d a - d b - 1 - j))
        = monomial ((d.erase a).erase b) 1 * (X a ^ d b * X b ^ d b) *
            ((X a - X b) *
              ∑ j ∈ Finset.range (d a - d b), X a ^ j * X b ^ (d a - d b - 1 - j)) := by ring
      _ = monomial ((d.erase a).erase b) 1 * (X a ^ d b * X b ^ d b) *
            (X a ^ (d a - d b) - X b ^ (d a - d b)) := by
            rw [← hgeom, mul_comm (X a - X b)]
      _ = monomial ((d.erase a).erase b) 1 * (X a ^ d a * X b ^ d b) -
            monomial ((d.erase a).erase b) 1 * (X b ^ d a * X a ^ d b) := by
            linear_combination
              monomial ((d.erase a).erase b) 1 * X b ^ d b * hpow -
              monomial ((d.erase a).erase b) 1 * X a ^ d b * hpow'
  · have hkl : d a ≤ d b := Nat.le_of_not_ge hlk
    have hgeom := (Commute.all (X a : MvPolynomial σ R) (X b)).mul_geom_sum₂ (d b - d a)
    have hpow : (X a : MvPolynomial σ R) ^ d a * X a ^ (d b - d a) = X a ^ d b := by
      rw [← pow_add, Nat.add_sub_of_le hkl]
    have hpow' : (X b : MvPolynomial σ R) ^ d a * X b ^ (d b - d a) = X b ^ d b := by
      rw [← pow_add, Nat.add_sub_of_le hkl]
    calc
      ((X a : MvPolynomial σ R) - X b) *
          (-(monomial ((d.erase a).erase b) 1 * (X a ^ d a * X b ^ d a) *
            ∑ j ∈ Finset.range (d b - d a), X a ^ j * X b ^ (d b - d a - 1 - j)))
        = -(monomial ((d.erase a).erase b) 1 * (X a ^ d a * X b ^ d a) *
            ((X a - X b) *
              ∑ j ∈ Finset.range (d b - d a), X a ^ j * X b ^ (d b - d a - 1 - j))) := by ring
      _ = -(monomial ((d.erase a).erase b) 1 * (X a ^ d a * X b ^ d a) *
            (X a ^ (d b - d a) - X b ^ (d b - d a))) := by
            rw [← hgeom, mul_comm (X a - X b)]
      _ = monomial ((d.erase a).erase b) 1 * (X a ^ d a * X b ^ d b) -
            monomial ((d.erase a).erase b) 1 * (X b ^ d a * X a ^ d b) := by
            linear_combination
              monomial ((d.erase a).erase b) 1 * X a ^ d a * hpow' -
              monomial ((d.erase a).erase b) 1 * X b ^ d a * hpow

private lemma totalDegree_X_pow_le (x : σ) (k : ℕ) :
    ((X x : MvPolynomial σ R) ^ k).totalDegree ≤ k := by
  rw [X_pow_eq_monomial]
  exact (totalDegree_monomial_le (Finsupp.single x k) (1 : R)).trans (by simp)

private lemma totalDegree_monomialDivDiff_le {a b : σ} (hab : a ≠ b) (d : σ →₀ ℕ) :
    (monomialDivDiff (R := R) a b d).totalDegree ≤ d.sum (fun _ n ↦ n) - 1 := by
  classical
  have hsum : ((d.erase a).erase b).sum (fun _ n ↦ n) + d a + d b = d.sum (fun _ n ↦ n) := by
    have hd : ((d.erase a).erase b) + (Finsupp.single a (d a) + Finsupp.single b (d b)) = d := by
      ext x
      by_cases hxa : x = a
      · subst hxa
        simp [Finsupp.erase_ne hab, Finsupp.erase_same, Finsupp.single_eq_of_ne hab]
      · by_cases hxb : x = b
        · subst hxb
          simp [Finsupp.erase_same, Finsupp.single_eq_of_ne (Ne.symm hab)]
        · simp [Finsupp.erase_ne hxa, Finsupp.erase_ne hxb,
            Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_of_ne hxb]
    have h1 := congrArg (fun f : σ →₀ ℕ ↦ f.sum (fun _ n ↦ n)) hd
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at h1
    omega
  have hterm : ∀ (m l : ℕ), (monomial ((d.erase a).erase b) (1 : R) * (X a ^ l * X b ^ l) *
      ∑ j ∈ Finset.range m, X a ^ j * X b ^ (m - 1 - j)).totalDegree ≤
        ((d.erase a).erase b).sum (fun _ n ↦ n) + (l + l) + (m - 1) := by
    intro m l
    cases m with
    | zero => simp
    | succ m' =>
      calc
        _ ≤ (monomial ((d.erase a).erase b) (1 : R) * (X a ^ l * X b ^ l)).totalDegree +
            (∑ j ∈ Finset.range (m' + 1),
              (X a : MvPolynomial σ R) ^ j * X b ^ (m' - j)).totalDegree :=
          totalDegree_mul _ _
        _ ≤ (((d.erase a).erase b).sum (fun _ n ↦ n) + (l + l)) + m' := by
          refine Nat.add_le_add ?_ ?_
          · calc
              _ ≤ (monomial ((d.erase a).erase b) (1 : R)).totalDegree +
                  ((X a : MvPolynomial σ R) ^ l * X b ^ l).totalDegree := totalDegree_mul _ _
              _ ≤ ((d.erase a).erase b).sum (fun _ n ↦ n) +
                  (((X a : MvPolynomial σ R) ^ l).totalDegree +
                    ((X b : MvPolynomial σ R) ^ l).totalDegree) :=
                Nat.add_le_add (totalDegree_monomial_le _ _) (totalDegree_mul _ _)
              _ ≤ ((d.erase a).erase b).sum (fun _ n ↦ n) + (l + l) := by
                have hXa := totalDegree_X_pow_le (R := R) a l
                have hXb := totalDegree_X_pow_le (R := R) b l
                omega
          · refine totalDegree_finsetSum_le fun j hj ↦ ?_
            have hj' : j ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hXa := totalDegree_X_pow_le (R := R) a j
            have hXb := totalDegree_X_pow_le (R := R) b (m' - j)
            exact (totalDegree_mul _ _).trans (by omega)
        _ = _ := by simp
  unfold monomialDivDiff
  dsimp only
  split_ifs with hlk
  · by_cases heq : d a = d b
    · simp [heq]
    · have hlt : d b < d a := lt_of_le_of_ne hlk (Ne.symm heq)
      exact (hterm (d a - d b) (d b)).trans (by omega)
  · rw [totalDegree_neg]
    have hlt : d a < d b := lt_of_not_ge hlk
    exact (hterm (d b - d a) (d a)).trans (by omega)

/-- The divided difference operator `p ↦ (p - rename (Equiv.swap a b) p) / (X a - X b)` on
`MvPolynomial σ R` for distinct variables `a ≠ b`. -/
noncomputable def swapDividedDiff {a b : σ} (_hab : a ≠ b) :
    Module.End R (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, C (p.coeff d) * monomialDivDiff a b d
  map_add' p q := by
    classical
    have hp : ∑ d ∈ p.support, C (p.coeff d) * monomialDivDiff a b d =
        ∑ d ∈ p.support ∪ q.support, C (p.coeff d) * monomialDivDiff a b d := by
      refine Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ ?_
      rw [notMem_support_iff.mp hd, map_zero, zero_mul]
    have hq : ∑ d ∈ q.support, C (q.coeff d) * monomialDivDiff a b d =
        ∑ d ∈ p.support ∪ q.support, C (q.coeff d) * monomialDivDiff a b d := by
      refine Finset.sum_subset Finset.subset_union_right fun d _ hd ↦ ?_
      rw [notMem_support_iff.mp hd, map_zero, zero_mul]
    have hpq : ∑ d ∈ (p + q).support, C ((p + q).coeff d) * monomialDivDiff a b d =
        ∑ d ∈ p.support ∪ q.support, C ((p + q).coeff d) * monomialDivDiff a b d := by
      refine Finset.sum_subset (support_add) fun d _ hd ↦ ?_
      rw [notMem_support_iff.mp hd, map_zero, zero_mul]
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show (p + q).coeff d = p.coeff d + q.coeff d from Finsupp.add_apply .., map_add, add_mul]
  map_smul' r p := by
    classical
    have hsub : (r • p).support ⊆ p.support := by
      intro d hd
      rw [mem_support_iff] at hd ⊢
      intro h0
      apply hd
      rw [coeff_smul, h0, smul_zero]
    rw [RingHom.id_apply, Finset.smul_sum]
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [coeff_smul, smul_eq_mul, map_mul, smul_eq_C_mul, mul_assoc]
    · intro d _ hd
      rw [notMem_support_iff.mp hd, map_zero, zero_mul]

private lemma swapDividedDiff_apply_eq {a b : σ} (hab : a ≠ b) (p : MvPolynomial σ R) :
    swapDividedDiff hab p = ∑ d ∈ p.support, C (p.coeff d) * monomialDivDiff a b d :=
  (rfl)

/-- Defining identity `(X a - X b) * swapDividedDiff hab p = p - rename (Equiv.swap a b) p`. -/
theorem mul_swapDividedDiff [DecidableEq σ] {a b : σ} (hab : a ≠ b) (p : MvPolynomial σ R) :
    ((X a : MvPolynomial σ R) - X b) * swapDividedDiff hab p =
      p - rename (Equiv.swap a b) p := by
  rw [swapDividedDiff_apply_eq, Finset.mul_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h1 : (monomial d (p.coeff d) : MvPolynomial σ R) = C (p.coeff d) * monomial d 1 := by
    rw [C_mul_monomial, mul_one]
  rw [h1, map_mul, rename_C, ← mul_sub, ← mul_monomialDivDiff hab d]
  ring

/-- Uniqueness characterization of `swapDividedDiff`. -/
theorem swapDividedDiff_eq_iff [DecidableEq σ] {a b : σ} (hab : a ≠ b) {p q : MvPolynomial σ R} :
    swapDividedDiff hab p = q ↔
      ((X a : MvPolynomial σ R) - X b) * q = p - rename (Equiv.swap a b) p := by
  constructor
  · rintro rfl; exact mul_swapDividedDiff hab p
  · intro h
    exact isLeftRegular_X_sub_X hab ((mul_swapDividedDiff hab p).trans h.symm)

/-- Kernel of `swapDividedDiff`: polynomials fixed by `Equiv.swap a b`. -/
@[simp]
theorem swapDividedDiff_eq_zero_iff [DecidableEq σ] {a b : σ} (hab : a ≠ b)
    {p : MvPolynomial σ R} :
    swapDividedDiff hab p = 0 ↔ rename (Equiv.swap a b) p = p := by
  rw [swapDividedDiff_eq_iff, mul_zero, eq_comm, sub_eq_zero, eq_comm]

/-- Action of `swapDividedDiff` on a constant polynomial `C c`. -/
@[simp]
theorem swapDividedDiff_C {a b : σ} (hab : a ≠ b) (c : R) :
    swapDividedDiff hab (C c : MvPolynomial σ R) = 0 := by
  classical
  rw [swapDividedDiff_eq_zero_iff, rename_C]

/-- Action of `swapDividedDiff` on `1`. -/
@[simp]
theorem swapDividedDiff_one {a b : σ} (hab : a ≠ b) :
    swapDividedDiff hab (1 : MvPolynomial σ R) = 0 := by
  rw [← C_1, swapDividedDiff_C]

/-- Action of `swapDividedDiff` on `X a`. -/
@[simp]
theorem swapDividedDiff_X_left {a b : σ} (hab : a ≠ b) :
    swapDividedDiff hab (X a : MvPolynomial σ R) = 1 := by
  classical
  rw [swapDividedDiff_eq_iff, mul_one, rename_X, Equiv.swap_apply_left]

/-- Output of `swapDividedDiff` is invariant under `Equiv.swap a b`. -/
@[simp]
theorem rename_swap_swapDividedDiff_self [DecidableEq σ] {a b : σ} (hab : a ≠ b)
    (p : MvPolynomial σ R) :
    rename (Equiv.swap a b) (swapDividedDiff hab p) = swapDividedDiff hab p := by
  refine isLeftRegular_X_sub_X hab ?_
  have h := congrArg (rename (Equiv.swap a b)) (mul_swapDividedDiff hab p)
  have hcomp : (Equiv.swap a b ∘ Equiv.swap a b) = id := funext (Equiv.swap_apply_self a b)
  simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    rename_rename, hcomp, rename_id_apply] at h
  dsimp only
  rw [mul_swapDividedDiff]
  linear_combination -h

/-- Twisted Leibniz rule for `swapDividedDiff`. -/
theorem swapDividedDiff_mul [DecidableEq σ] {a b : σ} (hab : a ≠ b) (p q : MvPolynomial σ R) :
    swapDividedDiff hab (p * q) =
      swapDividedDiff hab p * q + rename (Equiv.swap a b) p * swapDividedDiff hab q := by
  rw [swapDividedDiff_eq_iff, mul_add, ← mul_assoc, mul_swapDividedDiff, mul_left_comm,
    mul_swapDividedDiff, map_mul]
  ring

/-- Linearity of `swapDividedDiff` over `(Equiv.swap a b)`-invariant polynomials. -/
theorem swapDividedDiff_mul_of_rename_swap_eq [DecidableEq σ] {a b : σ} (hab : a ≠ b)
    {p : MvPolynomial σ R} (hp : rename (Equiv.swap a b) p = p) (q : MvPolynomial σ R) :
    swapDividedDiff hab (p * q) = p * swapDividedDiff hab q := by
  rw [swapDividedDiff_mul, (swapDividedDiff_eq_zero_iff hab).mpr hp, zero_mul, zero_add, hp]

/-- Total-degree bound for `swapDividedDiff`. -/
theorem totalDegree_swapDividedDiff_le {a b : σ} (hab : a ≠ b) (p : MvPolynomial σ R) :
    (swapDividedDiff hab p).totalDegree ≤ p.totalDegree - 1 := by
  rw [swapDividedDiff_apply_eq]
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  have hle : d.sum (fun _ n ↦ n) ≤ p.totalDegree := le_totalDegree hd
  calc
    (C (p.coeff d) * monomialDivDiff a b d).totalDegree
      ≤ (C (p.coeff d) : MvPolynomial σ R).totalDegree +
          (monomialDivDiff (R := R) a b d).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + (d.sum (fun _ n ↦ n) - 1) :=
          Nat.add_le_add (by simp) (totalDegree_monomialDivDiff_le hab d)
    _ ≤ p.totalDegree - 1 := by omega

end SwapDividedDiff

section AdjDividedDiff

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Adjacent divided difference operator `∂_i` on `MvPolynomial (Fin n) R` swapping
`strand i` and `strandSucc i`. -/
noncomputable def adjDividedDiff (R : Type*) [CommRing R] (i : Fin (n - 1)) :
    Module.End R (MvPolynomial (Fin n) R) :=
  swapDividedDiff (strand_ne_strandSucc i)

/-- Unfolding of `adjDividedDiff` in terms of `swapDividedDiff`. -/
theorem adjDividedDiff_apply (R : Type*) [CommRing R] (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    adjDividedDiff R i f = swapDividedDiff (strand_ne_strandSucc i) f :=
  (rfl)

/-- Defining identity `(X (strand i) - X (strandSucc i)) * ∂_i f = f - s_i f`. -/
theorem mul_adjDividedDiff (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    (X (strand i) - X (strandSucc i)) * adjDividedDiff R i f =
      f - rename (transposition i) f := by
  rw [adjDividedDiff_apply, transposition_eq_swap]
  exact mul_swapDividedDiff (strand_ne_strandSucc i) f

/-- Uniqueness characterization of `adjDividedDiff`. -/
theorem adjDividedDiff_eq_iff {i : Fin (n - 1)} {p q : MvPolynomial (Fin n) R} :
    adjDividedDiff R i p = q ↔
      (X (strand i) - X (strandSucc i)) * q = p - rename (transposition i) p := by
  rw [adjDividedDiff_apply, transposition_eq_swap]
  exact swapDividedDiff_eq_iff (strand_ne_strandSucc i)

/-- Action of `adjDividedDiff` on a constant polynomial `C c`. -/
@[simp]
theorem adjDividedDiff_C (i : Fin (n - 1)) (c : R) :
    adjDividedDiff R i (C c : MvPolynomial (Fin n) R) = 0 := by
  rw [adjDividedDiff_apply, swapDividedDiff_C]

/-- Action of `adjDividedDiff` on `1`. -/
@[simp]
theorem adjDividedDiff_one (i : Fin (n - 1)) :
    adjDividedDiff R i (1 : MvPolynomial (Fin n) R) = 0 := by
  rw [adjDividedDiff_apply, swapDividedDiff_one]

/-- Nilpotency `∂_i^2 = 0`. -/
theorem adjDividedDiff_sq (i : Fin (n - 1)) :
    adjDividedDiff R i * adjDividedDiff R i = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  change adjDividedDiff R i (adjDividedDiff R i f) = 0
  rw [adjDividedDiff_apply, adjDividedDiff_apply, swapDividedDiff_eq_zero_iff,
    rename_swap_swapDividedDiff_self]

/-- Far commutation `∂_i ∂_k = ∂_k ∂_i` when `|i - k| ≥ 2`. -/
theorem adjDividedDiff_comm {i k : Fin (n - 1)}
    (hik : (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i) :
    adjDividedDiff R i * adjDividedDiff R k = adjDividedDiff R k * adjDividedDiff R i := by
  have hsi : strand i ≠ strand k ∧ strand i ≠ strandSucc k := by
    constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
      simp [val_strand, val_strandSucc] at hv <;> omega
  have hss : strandSucc i ≠ strand k ∧ strandSucc i ≠ strandSucc k := by
    constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
      simp [val_strand, val_strandSucc] at hv <;> omega
  have hcomm_perm : transposition i ∘ transposition k = transposition k ∘ transposition i := by
    ext x
    simp only [Function.comp_apply, transposition_eq_swap]
    by_cases h1 : x = strand i
    · subst h1
      simp [Equiv.swap_apply_of_ne_of_ne hsi.1 hsi.2, Equiv.swap_apply_of_ne_of_ne hss.1 hss.2]
    · by_cases h2 : x = strandSucc i
      · subst h2
        simp [Equiv.swap_apply_of_ne_of_ne hsi.1 hsi.2, Equiv.swap_apply_of_ne_of_ne hss.1 hss.2]
      · by_cases h3 : x = strand k
        · subst h3
          simp [Equiv.swap_apply_of_ne_of_ne hsi.1.symm hss.1.symm,
            Equiv.swap_apply_of_ne_of_ne hsi.2.symm hss.2.symm]
        · by_cases h4 : x = strandSucc k
          · subst h4
            simp [Equiv.swap_apply_of_ne_of_ne hsi.1.symm hss.1.symm,
              Equiv.swap_apply_of_ne_of_ne hsi.2.symm hss.2.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hren_Xi : rename (transposition k) (X (strand i) : MvPolynomial (Fin n) R) =
      X (strand i) := by
    rw [rename_X, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hsi.1 hsi.2]
  have hren_Xsi : rename (transposition k) (X (strandSucc i) : MvPolynomial (Fin n) R) =
      X (strandSucc i) := by
    rw [rename_X, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hss.1 hss.2]
  have hren_Xk : rename (transposition i) (X (strand k) : MvPolynomial (Fin n) R) =
      X (strand k) := by
    rw [rename_X, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hsi.1.symm hss.1.symm]
  have hren_Xsk : rename (transposition i) (X (strandSucc k) : MvPolynomial (Fin n) R) =
      X (strandSucc k) := by
    rw [rename_X, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hsi.2.symm hss.2.symm]
  have hren_comm : ∀ g : MvPolynomial (Fin n) R,
      rename (transposition i) (rename (transposition k) g) =
        rename (transposition k) (rename (transposition i) g) := fun g ↦ by
    rw [rename_rename, rename_rename, hcomm_perm]
  have hren_adj_k : ∀ f : MvPolynomial (Fin n) R,
      rename (transposition i) (adjDividedDiff R k f) =
        adjDividedDiff R k (rename (transposition i) f) := fun f ↦ by
    refine (adjDividedDiff_eq_iff.mpr ?_).symm
    have h := congrArg (rename (transposition i)) (mul_adjDividedDiff k f)
    simp only [map_mul, map_sub, hren_Xk, hren_Xsk] at h
    rw [h, hren_comm]
  refine LinearMap.ext fun f ↦ ?_
  change adjDividedDiff R i (adjDividedDiff R k f) = adjDividedDiff R k (adjDividedDiff R i f)
  refine adjDividedDiff_eq_iff.mpr ?_
  refine isLeftRegular_X_sub_X (strand_ne_strandSucc k) ?_
  calc
    (X (strand k) - X (strandSucc k)) *
        ((X (strand i) - X (strandSucc i)) * adjDividedDiff R k (adjDividedDiff R i f))
      = (X (strand i) - X (strandSucc i)) *
          ((X (strand k) - X (strandSucc k)) * adjDividedDiff R k (adjDividedDiff R i f)) := by
            ring
    _ = (X (strand i) - X (strandSucc i)) *
          (adjDividedDiff R i f - rename (transposition k) (adjDividedDiff R i f)) := by
          rw [mul_adjDividedDiff]
    _ = (f - rename (transposition i) f) -
          rename (transposition k) (f - rename (transposition i) f) := by
          rw [mul_sub, mul_adjDividedDiff]
          congr 1
          have h := congrArg (rename (transposition k)) (mul_adjDividedDiff i f)
          simp only [map_mul, map_sub, hren_Xi, hren_Xsi] at h
          exact h.trans (map_sub _ _ _).symm
    _ = (f - rename (transposition k) f) -
          rename (transposition i) (f - rename (transposition k) f) := by
          simp only [map_sub, hren_comm]
          ring
    _ = (X (strand k) - X (strandSucc k)) *
          (adjDividedDiff R k f - rename (transposition i) (adjDividedDiff R k f)) := by
          rw [mul_sub, mul_adjDividedDiff, hren_adj_k, mul_adjDividedDiff]
          simp only [map_sub, hren_comm]

end AdjDividedDiff

end MvPolynomial
