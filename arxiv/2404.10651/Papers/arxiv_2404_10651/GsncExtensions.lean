module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Omid Hasanzadeh, Arash
   Javan, Ahmad Moussavi, "Rings whose Non-Invertible Elements are Strongly Nil-Clean",
   arXiv:2404.10651, https://arxiv.org/abs/2404.10651. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Papers.arxiv_2404_10651.GsncStructure

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Extensions, Non-Examples, and Equal-Diagonal Upper Triangular Rings

This module formalizes Example 4.26 and Example 4.27 of
Peter Danchev, Omid Hasanzadeh, Arash Javan, and Ahmad Moussavi, *Rings whose Non-Invertible
Elements are Strongly Nil-Clean* (`arXiv:2404.10651v1`), together with shared subring and
ring-isomorphism invariance lemmas for GSNC rings.

## Main declarations

- `Papers.arxiv_2404_10651.isGSNC_of_ringEquiv`,
  `Papers.arxiv_2404_10651.isGSNC_iff_of_surjective_nil_ker`,
  `Papers.arxiv_2404_10651.isGSNC_equalDiagMatrixSubring_iff`: invariance of `IsGSNC` under
  ring isomorphisms, surjective homomorphisms with nil kernel, and equal-diagonal upper
  triangular matrix subrings.
- `Papers.arxiv_2404_10651.not_isGSNC_powerSeries`,
  `Papers.arxiv_2404_10651.not_isGSNC_polynomial`: Example 4.26, showing
  that neither $R[[x]]$ nor $R[x]$ is GSNC for any nontrivial ring $R$.
- `Papers.arxiv_2404_10651.EqualDiagUpperTriangularSubring`,
  `Papers.arxiv_2404_10651.isGSNC_constDiagUpperTriangularSubring_iff`,
  `Papers.arxiv_2404_10651.trivial_isGSNC_constDiagUpperTriangularSubring_zero`: Example 4.27,
  showing that $\mathrm{S}_n(R)$ (`Matrix.constDiagUpperTriangularSubring n R`) is GSNC if and
  only if $R$ is GSNC for $n \ge 1$ (`[NeZero n]`), while $\mathrm{S}_0(R)$ is trivially GSNC
  even when $R = \mathrm{M}_3(\mathbb{Z}_2)$ is not.

## Source correspondence

- Section 4, Example 4.26 (`\label{exa3.25}`, `main.tex:904–916`):
  - Part (i): `not_isGSNC_powerSeries`.
  - Part (ii): `not_isGSNC_polynomial`.
- Section 4, Example 4.27 (`\label{exa3.26}`, `main.tex:918–934`):
  - `isGSNC_constDiagUpperTriangularSubring_iff` ($n \ge 1$) and
    `trivial_isGSNC_constDiagUpperTriangularSubring_zero` ($n = 0$).

## Formalization notes

Under Lean's convention $0 \in \mathbb{N}$, Example 4.27 takes `[NeZero n]`,
since the $0 \times 0$ matrix ring $\mathrm{S}_0(R)$ is the zero ring and hence trivially GSNC
for every ring $R$; see `Papers/arxiv_2404_10651/README.md`.
-/

public section

namespace Papers.arxiv_2404_10651

universe u v

section SharedHelpers

/-- Invariance of `IsGSNC` along a ring isomorphism. -/
theorem isGSNC_of_ringEquiv {R : Type u} {S : Type v} [Ring R] [Ring S] (e : R ≃+* S)
    (hR : IsGSNC R) : IsGSNC S := by
  intro y hy
  obtain ⟨idR, q, hid, ⟨k, hk⟩, hcomm, heq⟩ :=
    hR (e.symm y) fun hu ↦ hy (by simpa using hu.map e.toRingHom)
  exact ⟨e idR, e q, by rw [IsIdempotentElem, ← map_mul, hid.eq],
    ⟨k, by rw [← map_pow, hk, map_zero]⟩,
    by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hcomm.eq],
    by rw [← map_add, ← heq, e.apply_symm_apply]⟩

/-- A surjective ring homomorphism with nil kernel preserves and reflects `IsGSNC`. -/
theorem isGSNC_iff_of_surjective_nil_ker {R : Type u} {S : Type v} [Ring R] [Ring S]
    (f : R →+* S) (hsurj : Function.Surjective f) (hker : ∀ x : R, f x = 0 → IsNilpotent x) :
    IsGSNC R ↔ IsGSNC S := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {x | f x = 0} (map_zero f)
    (fun ha hb ↦ by change f (_ + _) = 0; rw [map_add, ha, hb, add_zero])
    (fun ha ↦ by change f (-_) = 0; rw [map_neg, ha, neg_zero])
    (fun ha ↦ by change f (_ * _) = 0; rw [map_mul, ha, mul_zero])
    (fun ha ↦ by change f (_ * _) = 0; rw [map_mul, ha, zero_mul])
  have hmem : ∀ x : R, x ∈ I ↔ f x = 0 := fun x ↦ by change x - 0 ∈ {x | f x = 0} ↔ _; simp
  let e : (R ⧸ I.asIdeal) ≃+* S := RingEquiv.ofBijective
    (Ideal.Quotient.lift I.asIdeal f fun x hx ↦ (hmem x).mp (TwoSidedIdeal.mem_asIdeal.mp hx))
    ⟨fun x y hxy ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr
        ((hmem (a - b)).mpr (by rw [map_sub]; exact sub_eq_zero.mpr hxy)))),
    fun y ↦ by obtain ⟨a, rfl⟩ := hsurj y; exact ⟨Ideal.Quotient.mk I.asIdeal a, rfl⟩⟩
  exact (isGSNC_iff_quotient_nil_ideal I fun x hx ↦ hker x ((hmem x).mp hx)).trans
    ⟨isGSNC_of_ringEquiv e, isGSNC_of_ringEquiv e.symm⟩

/-- Any strictly upper-triangular $n \times n$ matrix $M$ satisfies $M^n = 0$. -/
lemma matrix_pow_eq_zero_of_strictly_upper {n : ℕ} {R : Type u} [Ring R]
    (M : Matrix (Fin n) (Fin n) R) (hM : ∀ i j : Fin n, j ≤ i → M i j = 0) : M ^ n = 0 := by
  have hstep : ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (M ^ k) i j = 0 := by
    intro k; induction k with
    | zero => intro i j hij; rw [pow_zero, Matrix.one_apply_ne (fun h ↦ by subst h; omega)]
    | succ k ih =>
      intro i j hij; rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases h1 : l.val < i.val + k
      · rw [ih i l h1, zero_mul]
      · rw [hM l j (Fin.le_def.mpr (by omega)), mul_zero]
  ext i j; exact hstep n i j (by omega)

/-- A principal ideal generated by a central element is two-sided. -/
theorem ideal_span_singleton_isTwoSided {S : Type*} [Ring S] {x : S}
    (hx : ∀ y : S, Commute x y) : (Ideal.span {x}).IsTwoSided where
  mul_mem_of_left {a b} ha := by
    rw [Submodule.mem_span_singleton] at ha ⊢; obtain ⟨c, rfl⟩ := ha
    exact ⟨c * b, by simp only [smul_eq_mul, mul_assoc, (hx b).eq]⟩

/-- Any subring $S \subseteq \mathrm{M}_N(R)$ ($N \ge 1$) of upper-triangular matrices with equal
diagonal entries that contains all scalar matrices $r \cdot I_N$ is GSNC iff $R$ is GSNC. -/
theorem isGSNC_equalDiagMatrixSubring_iff {R : Type u} [Ring R] {N : ℕ} (hN : 1 ≤ N)
    (S : Subring (Matrix (Fin N) (Fin N) R))
    (hup : ∀ A ∈ S, ∀ i j : Fin N, j < i → A i j = 0)
    (hdiag : ∀ A ∈ S, ∀ i j : Fin N, A i i = A j j)
    (hscal : ∀ r : R, r • (1 : Matrix (Fin N) (Fin N) R) ∈ S) :
    IsGSNC R ↔ IsGSNC S := by
  let i0 : Fin N := ⟨0, by omega⟩
  let π : S →+* R :=
    { toFun := fun A ↦ A.1 i0 i0, map_one' := by simp [i0], map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl,
      map_mul' := fun A B ↦ by
        change (A.1 * B.1) i0 i0 = A.1 i0 i0 * B.1 i0 i0; simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single i0]
        · intro k _ hk0; have : i0 < k := Fin.lt_def.mpr (by
            have := Fin.val_ne_of_ne hk0; dsimp [i0] at *; omega)
          rw [hup B.1 B.2 k i0 this, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i0)) }
  refine (isGSNC_iff_of_surjective_nil_ker π
    (fun r ↦ ⟨⟨r • 1, hscal r⟩, by
      change (r • (1 : Matrix (Fin N) (Fin N) R)) i0 i0 = r; simp [i0]⟩)
    (fun A hA0 ↦ ⟨N, Subtype.ext ?_⟩)).symm
  rw [Subring.coe_pow, ZeroMemClass.coe_zero]
  refine matrix_pow_eq_zero_of_strictly_upper A.1 fun i j hji ↦ ?_
  rcases lt_or_eq_of_le hji with hlt | hij
  · exact hup A.1 A.2 i j hlt
  · rw [hij, hdiag A.1 A.2 i i0]; exact hA0

end SharedHelpers

/-! ### Non-examples (`exa3.25`) and equal-diagonal upper triangular matrices (`exa3.26`) -/

section PowerSeriesPolynomialAndEqualDiag

/-- **Example 4.26(i)**: For any nontrivial ring $R$, $R[[x]]$ is not GSNC. -/
theorem not_isGSNC_powerSeries {R : Type u} [Ring R] [Nontrivial R] :
    ¬ IsGSNC (PowerSeries R) := by
  intro hPS
  have hXJ : (PowerSeries.X : PowerSeries R) ∈ Ring.jacobson (PowerSeries R) := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]; intro f
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [isUnit_one]
  obtain ⟨k, hk⟩ := hPS.jacobson_nil _ hXJ
  have hcoeff : ((PowerSeries.X : PowerSeries R) ^ k).coeff k = 1 := by
    simp [PowerSeries.coeff_X_pow]
  rw [hk, map_zero] at hcoeff; exact zero_ne_one hcoeff

/-- **Example 4.26(ii)**: For any nontrivial ring $R$, $R[x]$ is not GSNC. -/
theorem not_isGSNC_polynomial {R : Type u} [Ring R] [Nontrivial R] :
    ¬ IsGSNC (Polynomial R) := by
  intro hP
  have hX_nu : ¬ IsUnit (Polynomial.X : Polynomial R) := by
    rintro ⟨u, hu⟩; have hc := congrArg (fun p : Polynomial R ↦ p.coeff 0) (hu ▸ u.val_inv)
    simp at hc
  obtain ⟨k, hk⟩ := isGSNC_iff_sub_sq_isNilpotent.mp hP Polynomial.X hX_nu
  have hfac : (Polynomial.X : Polynomial R) - Polynomial.X ^ 2 =
      Polynomial.X * (1 - Polynomial.X) := by noncomm_ring
  rw [hfac, ((Commute.one_right _).sub_right (Commute.refl _)).mul_pow] at hk
  have hc0 : ∀ m : ℕ, ((1 - (Polynomial.X : Polynomial R)) ^ m).coeff 0 = 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Polynomial.mul_coeff_zero, ih]; simp
  have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff k) hk
  have h0 := Polynomial.coeff_X_pow_mul ((1 - (Polynomial.X : Polynomial R)) ^ k) k 0
  rw [zero_add, hc0 k] at h0; rw [h0, Polynomial.coeff_zero] at hcoeff; exact one_ne_zero hcoeff

/-- The subring $\mathrm{S}_n(R) \subseteq \mathrm{T}_n(R)$ of upper triangular matrices with equal
diagonal entries, realized via `Matrix.constDiagUpperTriangularSubring`. -/
abbrev EqualDiagUpperTriangularSubring (R : Type u) [Ring R] (n : ℕ) :=
  Matrix.constDiagUpperTriangularSubring n R

/-- **Example 4.27**: For $n \ge 1$ (`[NeZero n]`), $\mathrm{S}_n(R)$ is GSNC
if and only if $R$ is GSNC. -/
theorem isGSNC_constDiagUpperTriangularSubring_iff (R : Type u) [Ring R] (n : ℕ) [NeZero n] :
    IsGSNC (Matrix.constDiagUpperTriangularSubring n R) ↔ IsGSNC R :=
  (isGSNC_equalDiagMatrixSubring_iff (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
    (Matrix.constDiagUpperTriangularSubring n R)
    (fun _ hA i j hij ↦ (Matrix.mem_constDiagUpperTriangularSubring.mp hA).1 hij)
    (fun _ hA ↦ (Matrix.mem_constDiagUpperTriangularSubring.mp hA).2)
    (fun _ ↦ Matrix.mem_constDiagUpperTriangularSubring.mpr
      ⟨fun i j hij ↦ by
         by_cases h : i = j
         · subst h; exact (lt_irrefl _ hij).elim
         · simp [h],
       fun _ _ ↦ by simp⟩)).symm

/-- For $n = 0$, $\mathrm{S}_0(R)$ is the zero ring and is therefore trivially GSNC even when $R$
is not GSNC (e.g., $R = \mathrm{M}_3(\mathbb{Z}_2)$). -/
theorem trivial_isGSNC_constDiagUpperTriangularSubring_zero :
    IsGSNC (Matrix.constDiagUpperTriangularSubring 0 (Matrix (Fin 3) (Fin 3) (ZMod 2))) ∧
      ¬ IsGSNC (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
  ⟨fun A hA ↦ False.elim (hA (by
    have h1 : A = 1 := Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i); rw [h1]; exact isUnit_one)),
   not_isGSNC_matrix_three⟩

end PowerSeriesPolynomialAndEqualDiag

end Papers.arxiv_2404_10651
