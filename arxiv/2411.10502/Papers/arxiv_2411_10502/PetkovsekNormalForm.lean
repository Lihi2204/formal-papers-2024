module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Defs

/-!
# Search-Sum Recurrence Predicate, Quadratic Family, and Petkovšek Normal Form

Defines the inhomogeneous third-order search-sum recurrence predicate `IsSearchSumRecurrence`,
verifies that the one-parameter quadratic family `quadraticRecSeq aStar` solves the recurrence
and is hypergeometric over any characteristic-zero field, and proves the existence of Petkovšek
normal form `exists_petkovsekNormalForm` for arbitrary nonzero rational functions over a field.

## Main declarations

- `IsSearchSumRecurrence`, `isSearchSumRecurrence_def`, `isSearchSumRecurrence_iff`,
  `isSearchSumRecurrence_iff_shifted`: search-sum recurrence predicate and shifted equivalence.
- `quadraticRecSeq`, `quadraticRecSeq_def`, `quadraticRecSeq_apply`,
  `isSearchSumRecurrence_quadraticRecSeq`, `isHypergeometric_quadraticRecSeq`: sufficiency of the
  quadratic solution family.
- `exists_petkovsekNormalForm`: Petkovšek normal form decomposition over an arbitrary field `K`.

## Source correspondence

Formalizes the recurrence setup, Proposition 3.2 sufficiency, and Petkovšek normal form reduction
used in Proposition 3.7 of Ben Andrews, *Strategies in a misère two-player tree search game*
(`arXiv:2411.10502`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_10502

open PaperLib
open scoped Polynomial RatFunc
open Polynomial (X C)

/-! ### 1. Search-sum recurrence predicate and shifted equivalence -/

section Recurrence

variable {K : Type*} [Field K]

/-- A sequence `x : ℕ → K` satisfies the search-sum recurrence if from some index `N ≥ 3`
onwards, `x n = x (n - 1) + (2 / (n - 2)) * x (n - 3) + 2`. -/
def IsSearchSumRecurrence (x : ℕ → K) : Prop :=
  ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → x n = x (n - 1) + (2 / ((n : K) - 2)) * x (n - 3) + 2

/-- Definitional formula for `IsSearchSumRecurrence`. -/
theorem isSearchSumRecurrence_def (x : ℕ → K) :
    IsSearchSumRecurrence x =
      (∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        x n = x (n - 1) + (2 / ((n : K) - 2)) * x (n - 3) + 2) := rfl

/-- Equivalence characterization of `IsSearchSumRecurrence`. -/
@[simp, grind =]
theorem isSearchSumRecurrence_iff (x : ℕ → K) :
    IsSearchSumRecurrence x ↔
      ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        x n = x (n - 1) + (2 / ((n : K) - 2)) * x (n - 3) + 2 := Iff.rfl

/-- Equivalence between `IsSearchSumRecurrence` and its forward-shifted form
`x (n + 3) = x (n + 2) + (2 / (n + 1)) * x n + 2` for all sufficiently large `n`. -/
theorem isSearchSumRecurrence_iff_shifted (x : ℕ → K) :
    IsSearchSumRecurrence x ↔
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        x (n + 3) = x (n + 2) + (2 / ((n : K) + 1)) * x n + 2 := by
  constructor
  · rintro ⟨N, _, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN (n + 3) (by omega)
    have hcast : (((n + 3 : ℕ) : K) - 2) = (n : K) + 1 := by rw [Nat.cast_add, Nat.cast_ofNat]; ring
    rwa [hcast] at h
  · rintro ⟨N, hN⟩
    refine ⟨N + 3, by omega, fun n hn ↦ ?_⟩
    have h := hN (n - 3) (by omega)
    have hcast : (((n - 3 : ℕ) : K) + 1) = (n : K) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; ring
    rwa [show n - 3 + 2 = n - 1 by omega, show n - 3 + 3 = n by omega, hcast] at h

end Recurrence

/-! ### 2. Sufficiency of the quadratic family -/

section Sufficiency

/-- The one-parameter family of quadratic sequences
`n ↦ aStar * n ^ 2 + (7 * aStar - 2) * n + (6 * aStar - 2)`. -/
def quadraticRecSeq {K : Type*} [Field K] (aStar : K) (n : ℕ) : K :=
  aStar * (n : K) ^ 2 + (7 * aStar - 2) * (n : K) + (6 * aStar - 2)

/-- Definitional formula for `quadraticRecSeq`. -/
theorem quadraticRecSeq_def {K : Type*} [Field K] (aStar : K) (n : ℕ) :
    quadraticRecSeq aStar n =
      aStar * (n : K) ^ 2 + (7 * aStar - 2) * (n : K) + (6 * aStar - 2) := rfl

/-- Evaluation lemma for `quadraticRecSeq`. -/
@[simp, grind =]
theorem quadraticRecSeq_apply {K : Type*} [Field K] (aStar : K) (n : ℕ) :
    quadraticRecSeq aStar n =
      aStar * (n : K) ^ 2 + (7 * aStar - 2) * (n : K) + (6 * aStar - 2) := rfl

/-- Over any characteristic-zero field `K`, every member `quadraticRecSeq aStar` of the quadratic
family satisfies the search-sum recurrence. -/
theorem isSearchSumRecurrence_quadraticRecSeq {K : Type*} [Field K] [CharZero K] (aStar : K) :
    IsSearchSumRecurrence (quadraticRecSeq aStar) := by
  rw [isSearchSumRecurrence_iff_shifted]
  refine ⟨0, fun n _ ↦ ?_⟩
  have hn1 : (n : K) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero (R := K) |>.mpr (Nat.succ_ne_zero n)
  simp only [quadraticRecSeq_apply, Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

/-- Over any characteristic-zero field `K`, every member `quadraticRecSeq aStar` of the quadratic
family is a hypergeometric sequence. -/
theorem isHypergeometric_quadraticRecSeq {K : Type*} [Field K] [CharZero K] (aStar : K) :
    Seq.IsHypergeometric (quadraticRecSeq aStar) := by
  let Q : K[X] := C aStar * X ^ 2 + C (7 * aStar - 2) * X + C (6 * aStar - 2)
  have hQ_eval : ∀ m : ℕ, Q.eval (m : K) = quadraticRecSeq aStar m := fun m ↦ by
    simp only [Q, quadraticRecSeq_apply, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have hc2 : Q.coeff 2 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc1 : Q.coeff 1 = 0 := by rw [h0, Polynomial.coeff_zero]
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1
    norm_num at hc2 hc1
    rw [hc2, mul_zero, zero_sub] at hc1
    exact neg_ne_zero.mpr (two_ne_zero (α := K)) hc1
  obtain ⟨M, hM⟩ := ((Polynomial.finite_setOfPred_isRoot hQ_ne).preimage
    Nat.cast_injective.injOn).bddAbove
  have hQ_nz : ∀ n : ℕ, M + 1 ≤ n → Q.eval (n : K) ≠ 0 := fun n hn hroot ↦
    absurd (hM hroot) (Nat.not_le_of_gt (by omega))
  let P : K[X] := Q.comp (X + 1)
  refine ⟨M + 1, algebraMap K[X] K⟮X⟯ P / algebraMap K[X] K⟮X⟯ Q, ?_⟩
  refine Seq.hasRationalRatioFrom_of_rec (fun n hn ↦ ?_) hQ_nz (fun n hn ↦ ?_)
  · rw [← hQ_eval n]; exact hQ_nz n hn
  · rw [← hQ_eval (n + 1), ← hQ_eval n, mul_comm (P.eval (n : K))]
    congr 1
    simp only [P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Nat.cast_add, Nat.cast_one]

end Sufficiency

/-! ### 3. Petkovšek normal form for nonzero rational functions -/

section PetkovsekNormalForm

private lemma monic_comp_X_add_C {K : Type*} [Field K] {p : K[X]} (hp : p.Monic) (c : K) :
    (p.comp (X + C c)).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff_comp (by simp),
    Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  exact hp

private lemma comp_X_add_sub_cancel {K : Type*} [CommRing K] (p : K[X]) (c : K) :
    (p.comp (X + C c)).comp (X - C c) = p := by
  rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    sub_add_cancel, Polynomial.comp_X]

private lemma comp_X_sub_add_cancel {K : Type*} [CommRing K] (p : K[X]) (c : K) :
    (p.comp (X - C c)).comp (X + C c) = p := by
  rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    add_sub_cancel_right, Polynomial.comp_X]

/-- Quotient of monic polynomials when the divisor divides the dividend. -/
lemma monic_div_of_monic_dvd {K : Type*} [Field K] {f g : K[X]}
    (hf : f.Monic) (hg : g.Monic) (hgf : g ∣ f) : (f / g).Monic ∧ g * (f / g) = f := by
  have hmul : g * (f / g) = f := EuclideanDomain.mul_div_cancel' hg.ne_zero hgf
  have hqm : (f / g).Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hmul
    rwa [Polynomial.leadingCoeff_mul, hg.leadingCoeff, one_mul, hf.leadingCoeff] at hlc
  exact ⟨hqm, hmul⟩

private lemma cancel_monic_gcd {K : Type*} [Field K] {f h : K[X]}
    (hf : f.Monic) (hh : h.Monic) (hnc : ¬ IsCoprime f h) :
    ∃ g f' h' : K[X], g.Monic ∧ f'.Monic ∧ h'.Monic ∧ 0 < g.natDegree ∧
      f = g * f' ∧ h = g * h' := by
  classical
  let d : K[X] := EuclideanDomain.gcd f h
  have hd0 : d ≠ 0 := fun h0 ↦ hf.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f h))
  have hdu : ¬ IsUnit d := fun hu ↦ hnc (EuclideanDomain.gcd_isUnit_iff.mp hu)
  have hdlc : d.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hd0
  let g : K[X] := d * C d.leadingCoeff⁻¹
  have hg : g.Monic := Polynomial.monic_mul_leadingCoeff_inv hd0
  have hd_eq : g * C d.leadingCoeff = d := by
    simp only [g, mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hdlc, Polynomial.C_1, mul_one]
  have hgu : ¬ IsUnit g := fun hu ↦
    hdu (hd_eq ▸ hu.mul (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hdlc)))
  have hgdeg : 0 < g.natDegree := by
    by_contra h0
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    exact hgu (hc ▸ Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (fun hc0 ↦ hg.ne_zero (by rw [← hc, hc0, Polynomial.C_0]))))
  obtain ⟨hf', hmul_f⟩ := monic_div_of_monic_dvd hf hg
    (dvd_trans ⟨C d.leadingCoeff, hd_eq.symm⟩ (EuclideanDomain.gcd_dvd_left f h))
  obtain ⟨hh', hmul_h⟩ := monic_div_of_monic_dvd hh hg
    (dvd_trans ⟨C d.leadingCoeff, hd_eq.symm⟩ (EuclideanDomain.gcd_dvd_right f h))
  exact ⟨g, f / g, h / g, hg, hf', hh', hgdeg, hmul_f.symm, hmul_h.symm⟩

private lemma prod_comp_X_sub_C_telescope {K : Type*} [Field K] (g : K[X]) (j : ℕ) :
    g * (∏ i ∈ Finset.range j, g.comp (X - C (i : K))).comp (X - 1) =
      (∏ i ∈ Finset.range j, g.comp (X - C (i : K))) * g.comp (X - C (j : K)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Polynomial.mul_comp]
    have hshift : (g.comp (X - C (j : K))).comp (X - 1) = g.comp (X - C ((j + 1 : ℕ) : K)) := by
      rw [Polynomial.comp_assoc]
      congr 1
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
        Nat.cast_one, map_add, Polynomial.C_1]
      ring
    rw [hshift, ← mul_assoc, ih, mul_assoc]

private lemma ratFunc_div_eq {K : Type*} [Field K] {n₀ d₀ n₁ d₁ : K[X]}
    (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (heq : n₀ * d₁ = n₁ * d₀) :
    algebraMap K[X] K⟮X⟯ n₀ / algebraMap K[X] K⟮X⟯ d₀ =
      algebraMap K[X] K⟮X⟯ n₁ / algebraMap K[X] K⟮X⟯ d₁ := by
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hd₀) (RatFunc.algebraMap_ne_zero hd₁),
    ← map_mul, ← map_mul, heq]

private lemma petkovsek_reduce {K : Type*} [Field K] :
    ∀ M N : ℕ, ∀ A B Cpoly : K[X], A.Monic → B.Monic → Cpoly.Monic →
      A.natDegree + B.natDegree ≤ M → Cpoly.natDegree ≤ N →
      ∃ A' B' C' : K[X], A'.Monic ∧ B'.Monic ∧ C'.Monic ∧
        Polynomial.IsShiftCoprime A' B' ∧ IsCoprime A' C' ∧ IsCoprime B' (C'.comp (X + 1)) ∧
        algebraMap K[X] K⟮X⟯ (Cpoly.comp (X + 1) * A) / algebraMap K[X] K⟮X⟯ (Cpoly * B) =
          algebraMap K[X] K⟮X⟯ (C'.comp (X + 1) * A') / algebraMap K[X] K⟮X⟯ (C' * B') := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ihM =>
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ihN =>
      intro A B Cpoly hA hB hC hdegAB hdegC
      by_cases hAB : Polynomial.IsShiftCoprime A B
      · by_cases hAC : IsCoprime A Cpoly
        · by_cases hBC : IsCoprime B (Cpoly.comp (X + 1))
          · exact ⟨A, B, Cpoly, hA, hB, hC, hAB, hAC, hBC, rfl⟩
          · obtain ⟨g, B', D, hg, hB', hD, hg_deg, rfl, hCs⟩ :=
              cancel_monic_gcd hB (by simpa using monic_comp_X_add_C hC 1) hBC
            have hgSub : (g.comp (X - 1)).Monic := by
              simpa [sub_eq_add_neg] using monic_comp_X_add_C hg (-1)
            let C₁ : K[X] := D.comp (X - 1)
            have hC₁ : C₁.Monic := by simpa [C₁, sub_eq_add_neg] using monic_comp_X_add_C hD (-1)
            have hC_eq : Cpoly = g.comp (X - 1) * C₁ := by
              have h1 := congrArg (fun f : K[X] ↦ f.comp (X - 1)) hCs
              have hback : (Cpoly.comp (X + 1)).comp (X - 1) = Cpoly := by
                simpa [Polynomial.C_1] using comp_X_add_sub_cancel Cpoly (1 : K)
              simpa [C₁, Polynomial.mul_comp, hback] using h1
            have hgSub_deg : (g.comp (X - 1)).natDegree = g.natDegree := by
              rw [Polynomial.natDegree_comp, ← Polynomial.C_1,
                Polynomial.natDegree_X_sub_C, mul_one]
            have hdegC₁ : C₁.natDegree < N := by
              have h1 : Cpoly.natDegree = (g.comp (X - 1)).natDegree + C₁.natDegree := by
                conv_lhs => rw [hC_eq]; exact Polynomial.natDegree_mul hgSub.ne_zero hC₁.ne_zero
              omega
            let B₁ : K[X] := g.comp (X - 1) * B'
            have hB₁ : B₁.Monic := hgSub.mul hB'
            have hdegB₁ : B₁.natDegree = (g * B').natDegree := by
              rw [Polynomial.natDegree_mul hgSub.ne_zero hB'.ne_zero, hgSub_deg,
                Polynomial.natDegree_mul hg.ne_zero hB'.ne_zero]
            obtain ⟨A', B'', C', hA', hB'', hC', hAB', hAC', hBC', heq⟩ :=
              ihN C₁.natDegree hdegC₁ A B₁ C₁ hA hB₁ hC₁ (hdegB₁ ▸ hdegAB) le_rfl
            refine ⟨A', B'', C', hA', hB'', hC', hAB', hAC', hBC', Eq.trans ?_ heq⟩
            have hC₁_sh : C₁.comp (X + 1) = D := by
              simpa [C₁, Polynomial.C_1] using comp_X_sub_add_cancel D (1 : K)
            refine ratFunc_div_eq (mul_ne_zero hC.ne_zero (hg.mul hB').ne_zero)
              (mul_ne_zero hC₁.ne_zero hB₁.ne_zero) ?_
            calc (Cpoly.comp (X + 1) * A) * (C₁ * B₁)
                = (g * D * A) * (C₁ * (g.comp (X - 1) * B')) := by rw [hCs]
              _ = (C₁.comp (X + 1) * A) * (Cpoly * (g * B')) := by rw [hC₁_sh, hC_eq]; ring
        · obtain ⟨g, A', C₁, hg, hA', hC₁, hg_deg, rfl, rfl⟩ := cancel_monic_gcd hA hC hAC
          have hgSh : (g.comp (X + 1)).Monic := by simpa using monic_comp_X_add_C hg 1
          let A₁ : K[X] := g.comp (X + 1) * A'
          have hA₁ : A₁.Monic := hgSh.mul hA'
          have hdegA₁ : A₁.natDegree = (g * A').natDegree := by
            rw [Polynomial.natDegree_mul hgSh.ne_zero hA'.ne_zero, Polynomial.natDegree_comp,
              ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one,
              Polynomial.natDegree_mul hg.ne_zero hA'.ne_zero]
          have hdegC₁ : C₁.natDegree < N := by
            have h1 := Polynomial.natDegree_mul hg.ne_zero hC₁.ne_zero; omega
          obtain ⟨A'', B', C', hA'', hB', hC', hAB', hAC', hBC', heq⟩ :=
            ihN C₁.natDegree hdegC₁ A₁ B C₁ hA₁ hB hC₁ (hdegA₁ ▸ hdegAB) le_rfl
          refine ⟨A'', B', C', hA'', hB', hC', hAB', hAC', hBC', Eq.trans ?_ heq⟩
          refine ratFunc_div_eq (mul_ne_zero (hg.mul hC₁).ne_zero hB.ne_zero)
            (mul_ne_zero hC₁.ne_zero hB.ne_zero) ?_
          simp only [A₁, Polynomial.mul_comp]
          ring
      · rw [Polynomial.isShiftCoprime_iff] at hAB
        push Not at hAB
        obtain ⟨j, hj⟩ := hAB
        obtain ⟨g, A₁, E, hg, hA₁, hE, hg_deg, rfl, hBs⟩ :=
          cancel_monic_gcd hA (monic_comp_X_add_C hB (j : K)) hj
        have hgSub : (g.comp (X - C (j : K))).Monic := by
          simpa [sub_eq_add_neg] using monic_comp_X_add_C hg (-j : K)
        let B₁ : K[X] := E.comp (X - C (j : K))
        have hB₁ : B₁.Monic := by simpa [B₁, sub_eq_add_neg] using monic_comp_X_add_C hE (-j : K)
        have hB_eq : B = g.comp (X - C (j : K)) * B₁ := by
          have h1 := congrArg (fun f : K[X] ↦ f.comp (X - C (j : K))) hBs
          rw [comp_X_add_sub_cancel, Polynomial.mul_comp] at h1
          exact h1
        have hdegAB₁ : A₁.natDegree + B₁.natDegree < M := by
          have h1 := Polynomial.natDegree_mul hg.ne_zero hA₁.ne_zero
          have h2 : B.natDegree = (g.comp (X - C (j : K))).natDegree + B₁.natDegree := by
            conv_lhs => rw [hB_eq]; exact Polynomial.natDegree_mul hgSub.ne_zero hB₁.ne_zero
          have h3 : (g.comp (X - C (j : K))).natDegree = g.natDegree := by
            rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
          omega
        let P : K[X] := ∏ i ∈ Finset.range j, g.comp (X - C (i : K))
        have hP : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ by
          simpa [sub_eq_add_neg] using monic_comp_X_add_C hg (-i : K)
        let C₁ : K[X] := Cpoly * P.comp (X - 1)
        have hC₁ : C₁.Monic := hC.mul (by simpa [sub_eq_add_neg] using monic_comp_X_add_C hP (-1))
        obtain ⟨A', B', C', hA', hB', hC', hAB', hAC', hBC', heq⟩ :=
          ihM (A₁.natDegree + B₁.natDegree) hdegAB₁ C₁.natDegree A₁ B₁ C₁ hA₁ hB₁ hC₁ le_rfl le_rfl
        refine ⟨A', B', C', hA', hB', hC', hAB', hAC', hBC', Eq.trans ?_ heq⟩
        have hC₁_shift : C₁.comp (X + 1) = Cpoly.comp (X + 1) * P := by
          have hP_sh : (P.comp (X - 1)).comp (X + 1) = P := by
            simpa [Polynomial.C_1] using comp_X_sub_add_cancel P (1 : K)
          simp [C₁, Polynomial.mul_comp, hP_sh]
        refine ratFunc_div_eq (mul_ne_zero hC.ne_zero hB.ne_zero)
          (mul_ne_zero hC₁.ne_zero hB₁.ne_zero) ?_
        calc (Cpoly.comp (X + 1) * (g * A₁)) * (C₁ * B₁)
            = (Cpoly.comp (X + 1) * A₁ * Cpoly * B₁) * (g * P.comp (X - 1)) := by
                simp only [C₁]; ring
          _ = (Cpoly.comp (X + 1) * A₁ * Cpoly * B₁) * (P * g.comp (X - C (j : K))) := by
                rw [prod_comp_X_sub_C_telescope g j]
          _ = (C₁.comp (X + 1) * A₁) * (Cpoly * B) := by rw [hC₁_shift, hB_eq]; ring

/-- Every nonzero rational function `z : K(X)` over a field `K` admits a Petkovšek normal form
`z = C u * (C(X + 1) * A) / (C * B)` with `u ≠ 0`, monic polynomials `A, B, C : K[X]`,
`IsShiftCoprime A B`, `IsCoprime A C`, and `IsCoprime B (C(X + 1))`. -/
theorem exists_petkovsekNormalForm {K : Type*} [Field K] {z : K⟮X⟯} (hz : z ≠ 0) :
    ∃ u : K, ∃ A B Cpoly : K[X],
      u ≠ 0 ∧ A.Monic ∧ B.Monic ∧ Cpoly.Monic ∧
      Polynomial.IsShiftCoprime A B ∧ IsCoprime A Cpoly ∧
      IsCoprime B (Cpoly.comp (X + 1)) ∧
      z = RatFunc.C u *
        (algebraMap K[X] K⟮X⟯ (Cpoly.comp (X + 1) * A) / algebraMap K[X] K⟮X⟯ (Cpoly * B)) := by
  have hnum_ne : z.num ≠ 0 := fun h0 ↦ hz (by rw [← z.num_div_denom, h0, map_zero, zero_div])
  have hden_ne : z.denom ≠ 0 := z.denom_ne_zero
  let u₁ : K := z.num.leadingCoeff
  let u₂ : K := z.denom.leadingCoeff
  have hu₁ : u₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hnum_ne
  have hu₂ : u₂ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hden_ne
  let A₀ : K[X] := z.num * C u₁⁻¹
  let B₀ : K[X] := z.denom * C u₂⁻¹
  obtain ⟨A, B, Cpoly, hA, hB, hC, hAB, hAC, hBC, heq⟩ :=
    petkovsek_reduce (A₀.natDegree + B₀.natDegree) (1 : K[X]).natDegree A₀ B₀ 1
      (Polynomial.monic_mul_leadingCoeff_inv hnum_ne)
      (Polynomial.monic_mul_leadingCoeff_inv hden_ne) Polynomial.monic_one le_rfl le_rfl
  refine ⟨u₁ / u₂, A, B, Cpoly, div_ne_zero hu₁ hu₂, hA, hB, hC, hAB, hAC, hBC, ?_⟩
  rw [Polynomial.one_comp, one_mul, one_mul] at heq
  rw [← z.num_div_denom, ← heq, ← RatFunc.algebraMap_C (u₁ / u₂), mul_div_assoc', ← map_mul]
  refine ratFunc_div_eq hden_ne (Polynomial.monic_mul_leadingCoeff_inv hden_ne).ne_zero ?_
  simp only [A₀, B₀]
  rw [mul_comm z.num (C u₁⁻¹), ← mul_assoc (C (u₁ / u₂)), ← Polynomial.C_mul,
    show u₁ / u₂ * u₁⁻¹ = u₂⁻¹ by field_simp]
  ring

end PetkovsekNormalForm

end Papers.arxiv_2411_10502
