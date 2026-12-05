module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, Tomás Recio, M. Pilar Vélez,
   "Showing Proofs, Assessing Difficulty with GeoGebra Discovery", arXiv:2401.11900,
   https://arxiv.org/abs/2401.11900, DOI: https://doi.org/10.4204/EPTCS.398.8. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Papers.arxiv_2401_11900.Defs

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz

/-!
# General Theory of Syzygy Proofs, Rabinowitsch Refutation, and Complexity Bounds

This module proves the general algebraic theorems underlying the `ShowProof` command and the
syzygy-degree difficulty measure from Zoltán Kovács, Tomás Recio, and M. Pilar Vélez,
*Showing Proofs, Assessing Difficulty with GeoGebra Discovery* (`arXiv:2401.11900`, Sections 1–3,
`main.tex:85-158`):

* syzygy characterizations of formal truth and geometric truth (`main.tex:112`),
* formal truth implies geometric truth (`main.tex:87-88, 105`),
* the Rabinowitsch equivalence: geometric truth holds iff a power of the thesis belongs to the
  hypothesis ideal, i.e., `T ∈ (Ideal.span (Set.range H)).radical` (`main.tex:88, 105`),
* Hilbert's Nullstellensatz equivalence over an algebraically closed field: geometric truth holds
  iff `T` vanishes on the common zero locus of `H` (`main.tex:105`),
* insertion of an elimination-ideal non-degeneracy condition `g · s - 1` yielding an explicit
  refutation of `1` (`main.tex:102`),
* Rabinowitsch degree-shift upper and sharp lower bounds (`directComplexity = 1` implies
  `refutationComplexity = 2` under natural hypotheses),
* four-point degree-`0` and parallelogram degree-`2` obstructions,
* monotonicity of minimum syzygy complexity under variable specialization and invariance under
  hypothesis permutation (`main.tex:217, 302, 310`).

## Main results

* `Papers.arxiv_2401_11900.isFormallyTrue_iff_exists_syzygy`,
  `Papers.arxiv_2401_11900.isGeometricallyTrue_iff_exists_syzygy`: `(1, -h)` syzygy
  characterizations of formal and geometric truth.
* `Papers.arxiv_2401_11900.isGeometricallyTrue_iff_mem_radical`: Rabinowitsch trick over any
  commutative ring.
* `Papers.arxiv_2401_11900.isGeometricallyTrue_iff_vanishesOnZeroLocus`: Nullstellensatz
  equivalence over any algebraically closed field.
* `Papers.arxiv_2401_11900.elimination_nondegeneracy_isGeometricallyTrue`: adding `g · s - 1`
  for an elimination generator `g` makes the augmented statement geometrically true.
* `Papers.arxiv_2401_11900.refutationComplexity_eq_two_of_direct_one`: sharp Rabinowitsch
  degree-shift theorem.
* `Papers.arxiv_2401_11900.not_hasDirectSyzygyOfDegree_zero_of_four_points`,
  `Papers.arxiv_2401_11900.two_le_totalDegree_of_parallelogram`: evaluation obstructions.
* `Papers.arxiv_2401_11900.directComplexity_aeval_le`,
  `Papers.arxiv_2401_11900.directComplexity_comp_equiv`: specialization monotonicity and
  permutation invariance.
-/

public section

namespace Papers.arxiv_2401_11900

section SyzygyCharacterizations

private lemma mem_ideal_span_range_iff {R : Type*} [CommRing R] {m : ℕ}
    (G : Fin m → R) (f : R) :
    f ∈ Ideal.span (Set.range G) ↔ ∃ h : Fin m → R, f = ∑ i, h i * G i := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, by simpa [smul_eq_mul] using hh.symm⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, by simpa [smul_eq_mul] using hh.symm⟩

private lemma optionEquivLeft_refutation_exists {σ k : Type*} [CommRing k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k}
    {h : Fin (m + 1) → MvPolynomial (Option σ) k}
    (h1 : (1 : MvPolynomial (Option σ) k) = ∑ j, h j * negatedThesisSystem H T j) :
    ∃ (P : Fin m → Polynomial (MvPolynomial σ k)) (Q : Polynomial (MvPolynomial σ k)),
      (∀ i, P i = MvPolynomial.optionEquivLeft k σ (h i.castSucc)) ∧
      Q = MvPolynomial.optionEquivLeft k σ (h (Fin.last m)) ∧
      (1 : Polynomial (MvPolynomial σ k)) =
        (∑ i : Fin m, P i * Polynomial.C (H i)) + Q * (Polynomial.C T * Polynomial.X - 1) := by
  refine ⟨fun i ↦ MvPolynomial.optionEquivLeft k σ (h i.castSucc),
    MvPolynomial.optionEquivLeft k σ (h (Fin.last m)), fun _ ↦ rfl, rfl, ?_⟩
  rw [Fin.sum_univ_castSucc] at h1
  simp only [negatedThesisSystem_castSucc, negatedThesisSystem_last] at h1
  have happ := congrArg (MvPolynomial.optionEquivLeft k σ) h1
  simpa only [map_one, map_add, map_sum, map_mul, optionEquivLeft_embedSlack,
    optionEquivLeft_negatedThesis] using happ

/-- Formal truth `IsFormallyTrue H T` is equivalent to the existence of a polynomial tuple `h`
such that `(1, -h₁, …, -hₘ)` is a syzygy on `(T, H₁, …, Hₘ)` (Section 2, `main.tex:112`). -/
theorem isFormallyTrue_iff_exists_syzygy {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    IsFormallyTrue H T ↔
      ∃ h : Fin m → MvPolynomial σ k, IsSyzygy (Fin.cons T H) (Fin.cons 1 (-h)) := by
  rw [isFormallyTrue_iff_mem_span, mem_ideal_span_range_iff]
  exact exists_congr fun h ↦ (isSyzygy_cons_one_neg_iff T H h).symm

/-- Geometric truth `IsGeometricallyTrue H T` is equivalent to the existence of a polynomial tuple
`h` such that `(1, -h₁, …, -hₘ₊₁)` is a syzygy on `(1, H₁, …, Hₘ, T · t - 1)` (Section 2,
`main.tex:112`). -/
theorem isGeometricallyTrue_iff_exists_syzygy {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    IsGeometricallyTrue H T ↔
      ∃ h : Fin (m + 1) → MvPolynomial (Option σ) k,
        IsSyzygy (Fin.cons 1 (negatedThesisSystem H T)) (Fin.cons 1 (-h)) := by
  rw [isGeometricallyTrue_iff_mem_span, mem_ideal_span_range_iff]
  exact exists_congr fun h ↦ (isSyzygy_cons_one_neg_iff 1 (negatedThesisSystem H T) h).symm

/-- A direct syzygy of degree `≤ d` (`d : ℕ`) yields a refutation syzygy of degree `≤ d + 1` via
`1 = ∑ (t · hᵢ) Hᵢ + (-1) · (T · t - 1)`. -/
theorem hasRefutationSyzygyOfDegree_add_one_of_direct {σ k : Type*} [CommRing k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k} {d : ℕ}
    (hdir : HasDirectSyzygyOfDegree H T (d : WithBot ℕ)) :
    HasRefutationSyzygyOfDegree H T ((d + 1 : ℕ) : WithBot ℕ) := by
  rw [hasDirectSyzygyOfDegree_iff] at hdir
  rw [hasRefutationSyzygyOfDegree_iff]
  rcases hdir with ⟨h, hT, hdeg⟩
  refine ⟨Fin.snoc (fun i ↦ MvPolynomial.X none * embedSlack (h i)) (-1), ?_, ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, negatedThesisSystem_castSucc,
      negatedThesisSystem_last, negatedThesis_eq]
    have hsum :
        ∑ i : Fin m, MvPolynomial.X none * embedSlack (h i) * embedSlack (H i) =
          MvPolynomial.X none * embedSlack T := by
      rw [hT, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, mul_assoc]
    rw [hsum]
    ring
  · rw [syzygyDegree_le_iff]
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last, polyDegree_neg]
      exact (polyDegree_C_le (1 : k)).trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))
    · simp only [Fin.snoc_castSucc]
      have hi : polyDegree (embedSlack (h i)) ≤ (d : WithBot ℕ) := by
        rw [polyDegree_embedSlack]
        exact syzygyDegree_le_iff.mp hdeg i
      have hX : polyDegree (MvPolynomial.X none : MvPolynomial (Option σ) k) ≤ (1 : ℕ) :=
        polyDegree_X_le none
      calc
        polyDegree (MvPolynomial.X none * embedSlack (h i))
            ≤ polyDegree (MvPolynomial.X none : MvPolynomial (Option σ) k) +
                polyDegree (embedSlack (h i)) := polyDegree_mul_le _ _
        _ ≤ (1 : WithBot ℕ) + (d : WithBot ℕ) := add_le_add hX hi
        _ = ((d + 1 : ℕ) : WithBot ℕ) := by
            rw [Nat.cast_add, Nat.cast_one, add_comm]

/-- A formally true statement is always geometrically true (Sections 1–2, `main.tex:87-88, 105`). -/
theorem isFormallyTrue_imp_isGeometricallyTrue {σ k : Type*} [CommRing k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k}
    (hform : IsFormallyTrue H T) : IsGeometricallyTrue H T := by
  rw [← exists_hasDirectSyzygyOfDegree_iff] at hform
  rcases hform with ⟨d, hd⟩
  rw [← exists_hasRefutationSyzygyOfDegree_iff]
  exact ⟨d + 1, hasRefutationSyzygyOfDegree_add_one_of_direct hd⟩

end SyzygyCharacterizations

section RabinowitschAndNullstellensatz

private lemma finset_sum_coeff_poly {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simpa only [← Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R n) f s

private lemma eval_clear_denom_mul_sub_one {R : Type*} [CommRing R] (T : R) (Q : Polynomial R)
    (N : ℕ) (hN : Q.natDegree < N) :
    ∑ j ∈ Finset.range (N + 1), (Q * (Polynomial.C T * Polynomial.X - 1)).coeff j * T ^ (N - j) =
      0 := by
  have hsplit :
      Q * (Polynomial.C T * Polynomial.X - 1) = Q * Polynomial.C T * Polynomial.X - Q := by
    ring
  rw [hsplit]
  simp only [Polynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]
  have h1 :
      ∑ j ∈ Finset.range (N + 1), (Q * Polynomial.C T * Polynomial.X).coeff j * T ^ (N - j) =
        ∑ i ∈ Finset.range N, Q.coeff i * T ^ (N - i) := by
    rw [Finset.sum_range_succ']
    simp only [Polynomial.coeff_mul_X_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, mul_assoc]
    have hexp : N - i = N - (i + 1) + 1 := by omega
    rw [hexp, pow_succ']
  have h2 :
      ∑ j ∈ Finset.range (N + 1), Q.coeff j * T ^ (N - j) =
        ∑ i ∈ Finset.range N, Q.coeff i * T ^ (N - i) := by
    rw [Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul, add_zero]
  rw [h1, h2, sub_self]

/-- **Rabinowitsch Trick** (Sections 1–2, `main.tex:88, 105`): over any commutative ring `k`, a
statement `H ⇒ T` is geometrically true (`1 ∈ ⟨H, T · t - 1⟩`) if and only if some power `T ^ r`
belongs to the hypothesis ideal `⟨H₁, …, Hₘ⟩`, i.e., `T ∈ (Ideal.span (Set.range H)).radical`. -/
theorem isGeometricallyTrue_iff_mem_radical {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    IsGeometricallyTrue H T ↔ T ∈ (Ideal.span (Set.range H)).radical := by
  constructor
  · intro hgeo
    rw [isGeometricallyTrue_iff_mem_span, mem_ideal_span_range_iff] at hgeo
    rcases hgeo with ⟨h, h1⟩
    rcases optionEquivLeft_refutation_exists h1 with ⟨P, Q, -, -, he1⟩
    let N : ℕ := Q.natDegree + 1
    have hN : Q.natDegree < N := Nat.lt_succ_self _
    have hcoeff : ∀ j,
        ((1 : Polynomial (MvPolynomial σ k))).coeff j =
          (∑ i : Fin m, (P i).coeff j * H i) +
            (Q * (Polynomial.C T * Polynomial.X - 1)).coeff j := by
      intro j
      have hc := congrArg (fun f : Polynomial (MvPolynomial σ k) ↦ f.coeff j) he1
      simpa [Polynomial.coeff_add, finset_sum_coeff_poly, Polynomial.coeff_mul_C] using hc
    have hTN :
        T ^ N = ∑ i : Fin m, (∑ j ∈ Finset.range (N + 1), (P i).coeff j * T ^ (N - j)) * H i := by
      have hLHS :
          ∑ j ∈ Finset.range (N + 1),
              ((1 : Polynomial (MvPolynomial σ k))).coeff j * T ^ (N - j) = T ^ N := by
        rw [Finset.sum_range_succ']
        have hzero :
            ∑ i ∈ Finset.range N,
                ((1 : Polynomial (MvPolynomial σ k))).coeff (i + 1) * T ^ (N - (i + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp [Polynomial.coeff_one]
        simp [hzero]
      rw [← hLHS]
      calc
        ∑ j ∈ Finset.range (N + 1),
            ((1 : Polynomial (MvPolynomial σ k))).coeff j * T ^ (N - j)
            = ∑ j ∈ Finset.range (N + 1),
                ((∑ i : Fin m, (P i).coeff j * H i) * T ^ (N - j) +
                  (Q * (Polynomial.C T * Polynomial.X - 1)).coeff j * T ^ (N - j)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcoeff j, add_mul]
        _ = (∑ j ∈ Finset.range (N + 1), (∑ i : Fin m, (P i).coeff j * H i) * T ^ (N - j)) +
              (∑ j ∈ Finset.range (N + 1),
                (Q * (Polynomial.C T * Polynomial.X - 1)).coeff j * T ^ (N - j)) := by
              rw [Finset.sum_add_distrib]
        _ = ∑ j ∈ Finset.range (N + 1), (∑ i : Fin m, (P i).coeff j * H i) * T ^ (N - j) := by
              rw [eval_clear_denom_mul_sub_one T Q N hN, add_zero]
        _ = ∑ i : Fin m, (∑ j ∈ Finset.range (N + 1), (P i).coeff j * T ^ (N - j)) * H i := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
    refine ⟨N, ?_⟩
    rw [mem_ideal_span_range_iff]
    exact ⟨fun i ↦ ∑ j ∈ Finset.range (N + 1), (P i).coeff j * T ^ (N - j), hTN⟩
  · rintro ⟨r, hr⟩
    rw [mem_ideal_span_range_iff] at hr
    rcases hr with ⟨c, hc⟩
    let I : Ideal (MvPolynomial (Option σ) k) := Ideal.span (Set.range (negatedThesisSystem H T))
    have hHmem : ∀ i : Fin m, embedSlack (H i) ∈ I := fun i ↦
      Ideal.subset_span ⟨i.castSucc, by simp⟩
    have hnegmem : negatedThesis T ∈ I := Ideal.subset_span ⟨Fin.last m, by simp⟩
    have hTr : embedSlack (T ^ r) ∈ I := by
      rw [hc, map_sum]
      refine I.sum_mem fun i _ ↦ ?_
      rw [map_mul]
      exact I.mul_mem_left _ (hHmem i)
    have hpow : (embedSlack T * MvPolynomial.X none) ^ r ∈ I := by
      rw [mul_pow, ← map_pow]
      exact I.mul_mem_right _ hTr
    have hgeom :
        (1 : MvPolynomial (Option σ) k) - (embedSlack T * MvPolynomial.X none) ^ r ∈ I := by
      have hfac :
          (1 : MvPolynomial (Option σ) k) - (embedSlack T * MvPolynomial.X none) ^ r =
            (-(∑ j ∈ Finset.range r, (embedSlack T * MvPolynomial.X none) ^ j)) *
              negatedThesis T := by
        rw [negatedThesis_eq, neg_mul, ← mul_neg, neg_sub]
        exact (geom_sum_mul_neg (embedSlack T * MvPolynomial.X none) r).symm
      rw [hfac]
      exact I.mul_mem_left _ hnegmem
    rw [isGeometricallyTrue_iff_mem_span]
    have h1 := I.add_mem hgeom hpow
    simpa using h1

/-- Soundness of geometric truth over any reduced commutative ring `k`: if `H ⇒ T` is geometrically
true, then `T` vanishes at every common zero of `H` over `k`. -/
theorem isGeometricallyTrue_imp_vanishesOnZeroLocus {σ k : Type*} [CommRing k] [IsReduced k]
    {m : ℕ} {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k}
    (hgeo : IsGeometricallyTrue H T) : VanishesOnZeroLocus H T := by
  rw [isGeometricallyTrue_iff_mem_radical] at hgeo
  rcases hgeo with ⟨r, hr⟩
  rw [mem_ideal_span_range_iff] at hr
  rcases hr with ⟨c, hc⟩
  rw [vanishesOnZeroLocus_iff]
  intro x hx
  have hev : (MvPolynomial.eval x T) ^ r = 0 := by
    rw [← map_pow, hc, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul, hx i, mul_zero]
  exact IsReduced.eq_zero _ ⟨r, hev⟩

/-- Soundness of formal truth over any commutative ring `k`: if `H ⇒ T` is formally true, then `T`
vanishes at every common zero of `H` over `k`. -/
theorem isFormallyTrue_imp_vanishesOnZeroLocus {σ k : Type*} [CommRing k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k}
    (hform : IsFormallyTrue H T) : VanishesOnZeroLocus H T := by
  rw [isFormallyTrue_iff_mem_span, mem_ideal_span_range_iff] at hform
  rcases hform with ⟨c, hc⟩
  rw [vanishesOnZeroLocus_iff]
  intro x hx
  rw [hc, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_mul, hx i, mul_zero]

/-- **Nullstellensatz Characterization of Geometric Truth** (Section 2, `main.tex:105`): over an
algebraically closed field `k` (such as `ℂ`) in finitely many variables, `H ⇒ T` is geometrically
true if and only if `T` vanishes at every point `x : σ → k` satisfying `H₁(x) = … = Hₘ(x) = 0`. -/
theorem isGeometricallyTrue_iff_vanishesOnZeroLocus {σ : Type*} (k : Type*) [Field k]
    [IsAlgClosed k] [Finite σ] {m : ℕ} (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) :
    IsGeometricallyTrue H T ↔ VanishesOnZeroLocus H T := by
  have hnull :
      MvPolynomial.vanishingIdeal (k := k) (MvPolynomial.zeroLocus k (Ideal.span (Set.range H))) =
        (Ideal.span (Set.range H)).radical :=
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (Ideal.span (Set.range H))
  rw [isGeometricallyTrue_iff_mem_radical, ← hnull, MvPolynomial.mem_vanishingIdeal_iff,
    vanishesOnZeroLocus_iff]
  constructor
  · intro h x hx
    have hxmem : x ∈ MvPolynomial.zeroLocus k (Ideal.span (Set.range H)) := by
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro p hp
      rw [mem_ideal_span_range_iff] at hp
      rcases hp with ⟨c, rfl⟩
      simp only [map_sum, map_mul, MvPolynomial.aeval_eq_eval]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hx i, mul_zero]
    simpa [MvPolynomial.aeval_eq_eval] using h x hxmem
  · intro h x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    have hxH : ∀ i, MvPolynomial.eval x (H i) = 0 := fun i ↦ by
      simpa [MvPolynomial.aeval_eq_eval] using hx (H i) (Ideal.subset_span ⟨i, rfl⟩)
    simpa [MvPolynomial.aeval_eq_eval] using h x hxH

/-- **Non-Degeneracy Condition Insertion** (Section 2, `main.tex:102`): if a polynomial `g` lies in
the elimination ideal `⟨H₁, …, Hₘ, T · t - 1⟩ ∩ k[x]`, then adjoining the Rabinowitsch
non-degeneracy hypothesis `g · s - 1` to `H` yields an ideal with `T · t - 1` containing `1`
(explicitly via `1 = s · g - (g · s - 1)`), so the augmented statement is geometrically true. -/
theorem elimination_nondegeneracy_isGeometricallyTrue {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T g : MvPolynomial σ k)
    (hg : embedSlack g ∈ Ideal.span (Set.range (negatedThesisSystem H T))) :
    IsGeometricallyTrue (Fin.snoc (fun i ↦ embedSlack (H i)) (negatedThesis g)) (embedSlack T) := by
  rw [mem_ideal_span_range_iff] at hg
  rcases hg with ⟨c, hc⟩
  rw [Fin.sum_univ_castSucc] at hc
  simp only [negatedThesisSystem_castSucc, negatedThesisSystem_last, negatedThesis_eq] at hc
  let φ : MvPolynomial (Option σ) k →ₐ[k] MvPolynomial (Option (Option σ)) k :=
    MvPolynomial.rename (Option.map Option.some)
  have hφ_embed : ∀ p : MvPolynomial σ k, φ (embedSlack p) = embedSlack (embedSlack p) :=
    rename_optionMap_embedSlack
  have hφ_X : φ (MvPolynomial.X none) = MvPolynomial.X none := by simp [φ]
  let I : Ideal (MvPolynomial (Option (Option σ)) k) :=
    Ideal.span (Set.range
      (negatedThesisSystem (Fin.snoc (fun i ↦ embedSlack (H i)) (negatedThesis g))
        (embedSlack T)))
  have hH_mem : ∀ i : Fin m, embedSlack (embedSlack (H i)) ∈ I := fun i ↦
    Ideal.subset_span ⟨i.castSucc.castSucc, by simp⟩
  have hng_mem : embedSlack (negatedThesis g) ∈ I :=
    Ideal.subset_span ⟨(Fin.last m).castSucc, by simp⟩
  have hnT_mem : negatedThesis (embedSlack T) ∈ I :=
    Ideal.subset_span ⟨Fin.last (m + 1), by simp⟩
  have hg_mem : embedSlack (embedSlack g) ∈ I := by
    have happ := congrArg φ hc
    rw [hφ_embed, map_add, map_sum, map_mul] at happ
    rw [happ]
    refine I.add_mem (I.sum_mem fun i _ ↦ ?_) ?_
    · rw [map_mul, hφ_embed]
      exact I.mul_mem_left _ (hH_mem i)
    · have hsub : φ (embedSlack T * MvPolynomial.X none - 1) = negatedThesis (embedSlack T) := by
        rw [negatedThesis_eq, map_sub, map_mul, map_one, hφ_embed, hφ_X]
      rw [hsub]
      exact I.mul_mem_left _ hnT_mem
  rw [isGeometricallyTrue_iff_mem_span]
  have heq :
      (1 : MvPolynomial (Option (Option σ)) k) =
        MvPolynomial.X (some none) * embedSlack (embedSlack g) -
          embedSlack (negatedThesis g) := by
    rw [negatedThesis_eq, map_sub, map_mul, map_one, embedSlack_X]
    ring
  rw [heq]
  exact I.sub_mem (I.mul_mem_left _ hg_mem) hng_mem

/-- Geometric interpretation of an elimination-ideal non-degeneracy polynomial `g` (Section 2,
`main.tex:102`): over any field `k`, if `embedSlack g ∈ ⟨H, T · t - 1⟩`, then `T` vanishes at
every common zero of `H` at which the non-degeneracy condition `g ≠ 0` holds. -/
theorem eval_eq_zero_of_elimination_nondegeneracy {σ k : Type*} [Field k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T g : MvPolynomial σ k}
    (hg : embedSlack g ∈ Ideal.span (Set.range (negatedThesisSystem H T)))
    {x : σ → k} (hxH : ∀ i, MvPolynomial.eval x (H i) = 0)
    (hxg : MvPolynomial.eval x g ≠ 0) : MvPolynomial.eval x T = 0 := by
  by_contra hT
  rw [mem_ideal_span_range_iff] at hg
  rcases hg with ⟨c, hc⟩
  rw [Fin.sum_univ_castSucc] at hc
  simp only [negatedThesisSystem_castSucc, negatedThesisSystem_last, negatedThesis_eq] at hc
  let y : Option σ → k := Option.elim' (MvPolynomial.eval x T)⁻¹ x
  have hev_embed : ∀ p : MvPolynomial σ k, MvPolynomial.eval y (embedSlack p) =
      MvPolynomial.eval x p := fun p ↦ by
    rw [eval_embedSlack]
    rfl
  have happ := congrArg (MvPolynomial.eval y) hc
  rw [hev_embed, map_add, map_sum, map_mul, map_sub, map_mul, map_one, hev_embed] at happ
  have hsum0 : ∑ i : Fin m, MvPolynomial.eval y (c i.castSucc * embedSlack (H i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul, hev_embed, hxH i, mul_zero]
  have hXt : MvPolynomial.eval y (MvPolynomial.X none : MvPolynomial (Option σ) k) =
      (MvPolynomial.eval x T)⁻¹ := by
    simp [y]
  rw [hsum0, zero_add, hXt, mul_inv_cancel₀ hT, sub_self, mul_zero] at happ
  exact hxg happ

end RabinowitschAndNullstellensatz

section ComplexityBounds

private lemma totalDegree_finset_sum_le {ι σ k : Type*} [CommSemiring k] (s : Finset ι)
    (f : ι → MvPolynomial σ k) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private lemma totalDegree_finset_prod_le {ι σ k : Type*} [CommSemiring k] (s : Finset ι)
    (f : ι → MvPolynomial σ k) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Over an integral domain `k`, the total degree of a product of nonzero multivariate polynomials
equals the sum of their total degrees. -/
theorem totalDegree_mul_of_isDomain {σ k : Type*} [CommRing k] [IsDomain k]
    {p q : MvPolynomial σ k} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  refine le_antisymm (MvPolynomial.totalDegree_mul p q) ?_
  let d₁ := p.totalDegree
  let d₂ := q.totalDegree
  let p₁ := MvPolynomial.homogeneousComponent d₁ p
  let q₂ := MvPolynomial.homogeneousComponent d₂ q
  have hdeg_eq : ∀ s : σ →₀ ℕ, s.degree = s.sum fun _ e ↦ e := fun _ ↦ rfl
  have hp₁_ne : p₁ ≠ 0 := by
    have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    rcases Finset.exists_mem_eq_sup p.support hsup (fun s ↦ s.sum fun _ e ↦ e) with ⟨s, hs, hdeg⟩
    intro hzero
    have hc := congrArg (fun f : MvPolynomial σ k ↦ f.coeff s) hzero
    have hsd : s.degree = d₁ := hdeg.symm
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hsd,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc
  have hq₂_ne : q₂ ≠ 0 := by
    have hsup : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
    rcases Finset.exists_mem_eq_sup q.support hsup (fun s ↦ s.sum fun _ e ↦ e) with ⟨s, hs, hdeg⟩
    intro hzero
    have hc := congrArg (fun f : MvPolynomial σ k ↦ f.coeff s) hzero
    have hsd : s.degree = d₂ := hdeg.symm
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hsd,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc
  have hprod_ne : p₁ * q₂ ≠ 0 := mul_ne_zero hp₁_ne hq₂_ne
  rcases MvPolynomial.support_nonempty.mpr hprod_ne with ⟨m, hm⟩
  have hhom : (p₁ * q₂).IsHomogeneous (d₁ + d₂) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous d₁ p).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous d₂ q)
  have hmdeg : m.degree = d₁ + d₂ := by
    have hne : (p₁ * q₂).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [Finsupp.degree_eq_weight_one]
    exact hhom hne
  have hcoeff_eq : (p * q).coeff m = (p₁ * q₂).coeff m := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    have hsum_ab : ab.1.degree + ab.2.degree = d₁ + d₂ := by
      rw [← map_add Finsupp.degree ab.1 ab.2, hab, hmdeg]
    by_cases ha : p.coeff ab.1 = 0
    · simp [ha]
    · by_cases hb : q.coeff ab.2 = 0
      · simp [hb]
      · have hle1 : ab.1.degree ≤ d₁ :=
          MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ha)
        have hle2 : ab.2.degree ≤ d₂ :=
          MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hb)
        have heq1 : ab.1.degree = d₁ := by omega
        have heq2 : ab.2.degree = d₂ := by omega
        simp [heq1, heq2]
  have hm_pq : m ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]
    exact MvPolynomial.mem_support_iff.mp hm
  rw [← hmdeg]
  exact MvPolynomial.le_totalDegree hm_pq

private lemma mapDomain_some_apply {σ : Type*} (v : σ →₀ ℕ) (i : σ) :
    v.mapDomain Option.some (some i) = v i := by
  classical
  induction v using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
    by_cases h : a = i
    · subst h; simp
    · have hne : (some a : Option σ) ≠ some i := fun heq ↦ h (Option.some.inj heq)
      rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm hne)]

private lemma coeff_optionEquivLeft_eq {σ k : Type*} [CommRing k]
    (f : MvPolynomial (Option σ) k) (j : ℕ) (s : σ →₀ ℕ) :
    ((MvPolynomial.optionEquivLeft k σ f).coeff j).coeff s =
      f.coeff (Finsupp.single none j + s.mapDomain Option.some) := by
  classical
  have hnone_notMem : (none : Option σ) ∉ Set.range Option.some := by simp
  induction f using MvPolynomial.induction_on' generalizing j s with
  | monomial m a =>
    have hmon :
        MvPolynomial.optionEquivLeft k σ (MvPolynomial.monomial m a) =
          Polynomial.C (MvPolynomial.monomial (m.comapDomain Option.some
            (Option.some_injective σ).injOn) a) * Polynomial.X ^ m none := by
      have hm : m = Finsupp.single none (m none) +
          (m.comapDomain Option.some (Option.some_injective σ).injOn).mapDomain Option.some := by
        ext x
        cases x with
        | none =>
          simp [Finsupp.mapDomain_of_notMem_range _ _ hnone_notMem]
        | some i =>
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Option.some_ne_none i), zero_add,
            mapDomain_some_apply, Finsupp.comapDomain_apply]
      conv_lhs => rw [hm]
      have hmul :
          MvPolynomial.monomial (Finsupp.single (none : Option σ) (m none) +
            (m.comapDomain Option.some (Option.some_injective σ).injOn).mapDomain Option.some) a =
            MvPolynomial.monomial (Finsupp.single (none : Option σ) (m none)) (1 : k) *
              MvPolynomial.monomial ((m.comapDomain Option.some
                (Option.some_injective σ).injOn).mapDomain Option.some) a := by
        rw [MvPolynomial.monomial_mul_monomial, one_mul]
      have h1 :
          MvPolynomial.monomial (Finsupp.single (none : Option σ) (m none)) (1 : k) =
            (MvPolynomial.X none : MvPolynomial (Option σ) k) ^ m none := by
        rw [MvPolynomial.X_pow_eq_monomial]
      have h2 :
          MvPolynomial.monomial ((m.comapDomain Option.some
            (Option.some_injective σ).injOn).mapDomain Option.some) a =
            embedSlack (MvPolynomial.monomial (m.comapDomain Option.some
              (Option.some_injective σ).injOn) a) :=
        (embedSlack_monomial _ a).symm
      rw [hmul, h1, h2, map_mul, map_pow, MvPolynomial.optionEquivLeft_X_none,
        optionEquivLeft_embedSlack, mul_comm]
    rw [hmon, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjm
    · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : m.comapDomain Option.some (Option.some_injective σ).injOn = s ↔
          m = Finsupp.single none j + s.mapDomain Option.some := by
        constructor
        · intro hs
          ext x
          cases x with
          | none =>
            simp [hjm, Finsupp.mapDomain_of_notMem_range _ _ hnone_notMem]
          | some i =>
            have hsi := congrArg (fun g : σ →₀ ℕ ↦ g i) hs
            simp only [Finsupp.comapDomain_apply] at hsi
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Option.some_ne_none i), zero_add,
              mapDomain_some_apply, hsi]
        · intro hm
          ext i
          have hmi := congrArg (fun g : Option σ →₀ ℕ ↦ g (some i)) hm
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Option.some_ne_none i), zero_add,
            mapDomain_some_apply] at hmi
          simpa [Finsupp.comapDomain_apply] using hmi
      by_cases hs : m.comapDomain Option.some (Option.some_injective σ).injOn = s
      · rw [ite_eq_left hs, ite_eq_left (hiff.mp hs)]
      · rw [ite_eq_right hs, ite_eq_right (mt hiff.mpr hs)]
    · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial]
      have hne : m ≠ Finsupp.single none j + s.mapDomain Option.some := by
        intro hmeq
        have h0 := congrArg (fun g : Option σ →₀ ℕ ↦ g none) hmeq
        rw [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.mapDomain_of_notMem_range _ _ hnone_notMem, add_zero] at h0
        exact hjm h0.symm
      rw [ite_eq_right hne]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

private lemma optionEquivLeft_coeff_of_totalDegree_le {σ k : Type*} [CommRing k]
    {f : MvPolynomial (Option σ) k} {n : ℕ} (hf : f.totalDegree ≤ n) (j : ℕ) :
    ((MvPolynomial.optionEquivLeft k σ f).coeff j).totalDegree + j ≤ n ∨
      (MvPolynomial.optionEquivLeft k σ f).coeff j = 0 := by
  by_cases h0 : (MvPolynomial.optionEquivLeft k σ f).coeff j = 0
  · exact Or.inr h0
  · left
    have hsup : ((MvPolynomial.optionEquivLeft k σ f).coeff j).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr h0
    rcases Finset.exists_mem_eq_sup
        ((MvPolynomial.optionEquivLeft k σ f).coeff j).support hsup
        (fun s ↦ s.sum fun _ e ↦ e) with ⟨s, hs, hdeg⟩
    let m : Option σ →₀ ℕ := Finsupp.single none j + s.mapDomain Option.some
    have hcm : f.coeff m = ((MvPolynomial.optionEquivLeft k σ f).coeff j).coeff s :=
      (coeff_optionEquivLeft_eq f j s).symm
    have hm_mem : m ∈ f.support := by
      rw [MvPolynomial.mem_support_iff, hcm]
      exact MvPolynomial.mem_support_iff.mp hs
    have hm_deg : (m.sum fun _ e ↦ e) = (s.sum fun _ e ↦ e) + j := by
      have h1 : (m.sum fun _ e ↦ e) =
          ((Finsupp.single (none : Option σ) j).sum fun _ e ↦ e) +
            ((s.mapDomain Option.some).sum fun _ e ↦ e) :=
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      have h2 : ((Finsupp.single (none : Option σ) j).sum fun _ e ↦ e) = j := by
        simp [Finsupp.sum_single_index]
      have h3 : ((s.mapDomain Option.some).sum fun _ e ↦ e) = s.sum fun _ e ↦ e :=
        Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      omega
    have hle : (m.sum fun _ e ↦ e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm_mem
    have htd : ((MvPolynomial.optionEquivLeft k σ f).coeff j).totalDegree =
        s.sum fun _ e ↦ e := hdeg
    omega

/-- Over an integral domain `k`, if `T ≠ 0` and the hypotheses `H` have a common zero, then `H ⇒ T`
admits no degree-`0` (constant-multiplier) refutation syzygy. -/
theorem not_hasRefutationSyzygyOfDegree_zero {σ k : Type*} [CommRing k] [IsDomain k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k}
    (hT : T ≠ 0) (ha : ∃ a : σ → k, ∀ i, MvPolynomial.eval a (H i) = 0) :
    ¬ HasRefutationSyzygyOfDegree H T (0 : ℕ) := by
  rw [hasRefutationSyzygyOfDegree_iff]
  rintro ⟨h, h1, hdeg⟩
  rw [syzygyDegree_le_coe_iff] at hdeg
  rcases optionEquivLeft_refutation_exists h1 with ⟨P, Q, hPeq, hQeq, he1⟩
  have hP1 : ∀ i, (P i).coeff 1 = 0 := by
    intro i
    rw [hPeq i]
    rcases optionEquivLeft_coeff_of_totalDegree_le (hdeg i.castSucc) 1 with hlt | h0
    · omega
    · exact h0
  have hQ1 : Q.coeff 1 = 0 := by
    rw [hQeq]
    rcases optionEquivLeft_coeff_of_totalDegree_le (hdeg (Fin.last m)) 1 with hlt | h0
    · omega
    · exact h0
  have hc1 := congrArg (fun f : Polynomial (MvPolynomial σ k) ↦ f.coeff 1) he1
  simp only [Polynomial.coeff_one, one_ne_zero, ↓reduceIte, Polynomial.coeff_add,
    finset_sum_coeff_poly, Polynomial.coeff_mul_C, hP1, zero_mul, Finset.sum_const_zero,
    zero_add] at hc1
  have hQmul1 : (Q * (Polynomial.C T * Polynomial.X - 1)).coeff 1 = Q.coeff 0 * T := by
    have hsp : Q * (Polynomial.C T * Polynomial.X - 1) = Q * Polynomial.C T * Polynomial.X - Q := by
      ring
    rw [hsp, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hQ1, sub_zero]
  rw [hQmul1] at hc1
  have hQ0 : Q.coeff 0 = 0 := (mul_eq_zero.mp hc1.symm).resolve_right hT
  have hc0 := congrArg (fun f : Polynomial (MvPolynomial σ k) ↦ f.coeff 0) he1
  simp only [Polynomial.coeff_one, ↓reduceIte, Polynomial.coeff_add, finset_sum_coeff_poly,
    Polynomial.coeff_mul_C] at hc0
  have hQmul0 : (Q * (Polynomial.C T * Polynomial.X - 1)).coeff 0 = 0 := by
    have hsp : Q * (Polynomial.C T * Polynomial.X - 1) = Q * Polynomial.C T * Polynomial.X - Q := by
      ring
    rw [hsp, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, hQ0, sub_zero]
  rw [hQmul0, add_zero] at hc0
  rcases ha with ⟨a, haH⟩
  have hev := congrArg (MvPolynomial.eval a) hc0
  simp only [map_one, map_sum, map_mul, haH, mul_zero, Finset.sum_const_zero] at hev
  exact one_ne_zero hev

/-- **Rabinowitsch Degree-Shift Lower Bound**: over an integral domain `k`, if `T ≠ 0`, every
hypothesis satisfies `(H i).totalDegree ≤ T.totalDegree`, the hypotheses have a common zero, and
`H ⇒ T` admits no degree-`0` direct syzygy, then `H ⇒ T` admits no degree-`1` refutation syzygy
(so `refutationComplexity H T ≥ 2`). -/
theorem not_hasRefutationSyzygyOfDegree_one_of_not_direct_zero {σ k : Type*} [CommRing k]
    [IsDomain k] {m : ℕ} {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k}
    (hT : T ≠ 0) (hdegH : ∀ i, (H i).totalDegree ≤ T.totalDegree)
    (ha : ∃ a : σ → k, ∀ i, MvPolynomial.eval a (H i) = 0)
    (hnd0 : ¬ HasDirectSyzygyOfDegree H T (0 : ℕ)) :
    ¬ HasRefutationSyzygyOfDegree H T (1 : ℕ) := by
  rw [hasRefutationSyzygyOfDegree_iff]
  rintro ⟨h, h1, hdeg⟩
  rw [syzygyDegree_le_coe_iff] at hdeg
  rcases optionEquivLeft_refutation_exists h1 with ⟨P, Q, hPeq, hQeq, he1⟩
  have hP2 : ∀ i, (P i).coeff 2 = 0 := by
    intro i
    rw [hPeq i]
    rcases optionEquivLeft_coeff_of_totalDegree_le (hdeg i.castSucc) 2 with hlt | h0
    · omega
    · exact h0
  have hQ2 : Q.coeff 2 = 0 := by
    rw [hQeq]
    rcases optionEquivLeft_coeff_of_totalDegree_le (hdeg (Fin.last m)) 2 with hlt | h0
    · omega
    · exact h0
  have hP1_deg : ∀ i, ((P i).coeff 1).totalDegree = 0 := by
    intro i
    rw [hPeq i]
    rcases optionEquivLeft_coeff_of_totalDegree_le (hdeg i.castSucc) 1 with hlt | h0
    · omega
    · simp [h0]
  have hsp : Q * (Polynomial.C T * Polynomial.X - 1) = Q * Polynomial.C T * Polynomial.X - Q := by
    ring
  -- Step 1: Coefficient of `t²` gives `Q.coeff 1 = 0`.
  have hQ1 : Q.coeff 1 = 0 := by
    have hc2 := congrArg (fun f : Polynomial (MvPolynomial σ k) ↦ f.coeff 2) he1
    simp only [Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte, Polynomial.coeff_add,
      finset_sum_coeff_poly, Polynomial.coeff_mul_C, hP2, zero_mul, Finset.sum_const_zero,
      zero_add] at hc2
    rw [hsp, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hQ2,
      sub_zero] at hc2
    exact (mul_eq_zero.mp hc2.symm).resolve_right hT
  -- Step 2: Coefficient of `t⁰` at `a` gives `eval a (Q.coeff 0) = -1` and `Q.coeff 0 ≠ 0`.
  rcases ha with ⟨a, haH⟩
  have hQ0_eval : MvPolynomial.eval a (Q.coeff 0) = -1 := by
    have hc0 := congrArg (fun f : Polynomial (MvPolynomial σ k) ↦ f.coeff 0) he1
    simp only [Polynomial.coeff_one, ↓reduceIte, Polynomial.coeff_add, finset_sum_coeff_poly,
      Polynomial.coeff_mul_C] at hc0
    rw [hsp, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, zero_sub] at hc0
    have hev := congrArg (MvPolynomial.eval a) hc0
    simp only [map_one, map_add, map_sum, map_mul, haH, mul_zero, Finset.sum_const_zero,
      zero_add, map_neg] at hev
    exact neg_eq_iff_eq_neg.mp hev.symm
  have hQ0_ne : Q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hQ0_eval
    exact neg_ne_zero.mpr (one_ne_zero (α := k)) hQ0_eval.symm
  -- Step 3: Coefficient of `t¹` gives `Q.coeff 0 * T = - ∑ i, (P i).coeff 1 * H i`.
  have hQT : Q.coeff 0 * T = - ∑ i : Fin m, (P i).coeff 1 * H i := by
    have hc1 := congrArg (fun f : Polynomial (MvPolynomial σ k) ↦ f.coeff 1) he1
    simp only [Polynomial.coeff_one, one_ne_zero, ↓reduceIte, Polynomial.coeff_add,
      finset_sum_coeff_poly, Polynomial.coeff_mul_C] at hc1
    rw [hsp, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hQ1,
      sub_zero] at hc1
    exact eq_neg_of_add_eq_zero_right hc1.symm
  -- Step 4: Degree comparison forces `(Q.coeff 0).totalDegree = 0`, hence `Q.coeff 0 = -1`.
  have hQ0_deg : (Q.coeff 0).totalDegree = 0 := by
    have hmul : (Q.coeff 0 * T).totalDegree = (Q.coeff 0).totalDegree + T.totalDegree :=
      totalDegree_mul_of_isDomain hQ0_ne hT
    have hrhs : (- ∑ i : Fin m, (P i).coeff 1 * H i).totalDegree ≤ T.totalDegree := by
      rw [MvPolynomial.totalDegree_neg]
      refine (totalDegree_finset_sum_le Finset.univ _).trans ?_
      rw [Finset.sup_le_iff]
      intro i _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [hP1_deg i, zero_add]
      exact hdegH i
    rw [hQT] at hmul
    omega
  have hQ0_eq : Q.coeff 0 = -1 := by
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ0_deg
    have hc : (Q.coeff 0).coeff 0 = -1 := by
      have := congrArg (MvPolynomial.eval a) hC
      simpa [hQ0_eval] using this.symm
    rw [hC, hc, map_neg, map_one]
  -- Step 5: Thus `T = ∑ i, (P i).coeff 1 * H i` is a degree-0 direct syzygy, contradicting `hnd0`.
  apply hnd0
  rw [hasDirectSyzygyOfDegree_iff]
  refine ⟨fun i ↦ (P i).coeff 1, ?_, ?_⟩
  · rw [hQ0_eq, neg_one_mul] at hQT
    exact neg_injective hQT
  · rw [syzygyDegree_le_coe_iff]
    intro i
    exact (hP1_deg i).le

/-- **Exact Refutation Complexity from Direct Complexity 1**: over an integral domain `k`, if
`directComplexity H T = 1`, every hypothesis has `totalDegree ≤ T.totalDegree`, and `H` has a
common zero, then `refutationComplexity H T = 2`. -/
theorem refutationComplexity_eq_two_of_direct_one {σ k : Type*} [CommRing k] [IsDomain k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k}
    (hdir : directComplexity H T = ((1 : ℕ) : WithBot ℕ))
    (hdegH : ∀ i, (H i).totalDegree ≤ T.totalDegree)
    (ha : ∃ a : σ → k, ∀ i, MvPolynomial.eval a (H i) = 0) :
    refutationComplexity H T = ((2 : ℕ) : WithBot ℕ) := by
  rcases (directComplexity_eq_coe_iff H T 1).mp hdir with ⟨hT, h1, hnd⟩
  rw [refutationComplexity_eq_coe_iff]
  refine ⟨hasRefutationSyzygyOfDegree_add_one_of_direct h1, fun d hd ↦ ?_⟩
  have hnd0 : ¬ HasDirectSyzygyOfDegree H T (0 : ℕ) := hnd 0 Nat.zero_lt_one
  have hnot1 : ¬ HasRefutationSyzygyOfDegree H T (1 : ℕ) :=
    not_hasRefutationSyzygyOfDegree_one_of_not_direct_zero hT hdegH ha hnd0
  intro href
  exact hnot1 (href.mono (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hd)))

/-- **Four-Point Degree-0 Obstruction**: if four evaluation points yield zero alternating sum on
every hypothesis `H i` but a nonzero alternating sum on `T`, then `T` is not a constant-coefficient
linear combination of `H` (i.e., `¬ HasDirectSyzygyOfDegree H T 0`). -/
theorem not_hasDirectSyzygyOfDegree_zero_of_four_points {σ k : Type*} [CommRing k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k}
    (p00 p10 p01 p11 : σ → k)
    (hH : ∀ i, MvPolynomial.eval p11 (H i) - MvPolynomial.eval p10 (H i) -
        MvPolynomial.eval p01 (H i) + MvPolynomial.eval p00 (H i) = 0)
    (hT : MvPolynomial.eval p11 T - MvPolynomial.eval p10 T -
        MvPolynomial.eval p01 T + MvPolynomial.eval p00 T ≠ 0) :
    ¬ HasDirectSyzygyOfDegree H T (0 : ℕ) := by
  rw [hasDirectSyzygyOfDegree_iff]
  rintro ⟨h, hTeq, hdeg⟩
  have hconst : ∀ i, h i = MvPolynomial.C ((h i).coeff 0) := fun i ↦
    eq_C_coeff_zero_of_polyDegree_le_zero (syzygyDegree_le_iff.mp hdeg i)
  have hev : ∀ p, MvPolynomial.eval p T = ∑ i, (h i).coeff 0 * MvPolynomial.eval p (H i) := by
    intro p
    rw [hTeq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]
    conv_lhs => rw [hconst i]
    rw [MvPolynomial.eval_C]
  apply hT
  rw [hev p11, hev p10, hev p01, hev p00]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  calc
    (h i).coeff 0 * MvPolynomial.eval p11 (H i) - (h i).coeff 0 * MvPolynomial.eval p10 (H i) -
        (h i).coeff 0 * MvPolynomial.eval p01 (H i) +
        (h i).coeff 0 * MvPolynomial.eval p00 (H i)
        = (h i).coeff 0 * (MvPolynomial.eval p11 (H i) - MvPolynomial.eval p10 (H i) -
            MvPolynomial.eval p01 (H i) + MvPolynomial.eval p00 (H i)) := by ring
    _ = 0 := by rw [hH i, mul_zero]

/-- **Parallelogram Degree-2 Criterion**: any polynomial of `totalDegree ≤ 1` has vanishing second
difference across any parallelogram `p11 + p00 = p10 + p01`; hence a nonzero second difference
forces `2 ≤ f.totalDegree` (and `f ≠ 0`). -/
theorem two_le_totalDegree_of_parallelogram {σ k : Type*} [CommRing k]
    {f : MvPolynomial σ k} (p00 p10 p01 p11 : σ → k)
    (hpar : ∀ j, p11 j + p00 j = p10 j + p01 j)
    (hne : MvPolynomial.eval p11 f - MvPolynomial.eval p10 f -
        MvPolynomial.eval p01 f + MvPolynomial.eval p00 f ≠ 0) :
    2 ≤ f.totalDegree := by
  classical
  by_contra hlt
  have hle1 : f.totalDegree ≤ 1 := by omega
  apply hne
  have hasum : ∀ p, MvPolynomial.eval p f =
      ∑ s ∈ f.support, f.coeff s * ∏ j ∈ s.support, p j ^ s j := fun p ↦
    MvPolynomial.eval_eq p f
  rw [hasum p11, hasum p10, hasum p01, hasum p00]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hsdeg : (s.sum fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hs).trans hle1
  have hterm :
      (∏ j ∈ s.support, p11 j ^ s j) - (∏ j ∈ s.support, p10 j ^ s j) -
        (∏ j ∈ s.support, p01 j ^ s j) + (∏ j ∈ s.support, p00 j ^ s j) = 0 := by
    by_cases hemp : s.support = ∅
    · simp [hemp]
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨j₀, hj₀⟩
      have hj0_pos : 1 ≤ s j₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₀)
      have hsingle : s.support = {j₀} ∧ s j₀ = 1 := by
        have hsum_ge : s j₀ ≤ s.sum fun _ e ↦ e :=
          Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hj₀
        have hsj0 : s j₀ = 1 := by omega
        refine ⟨Finset.Subset.antisymm (fun j hj ↦ ?_) (Finset.singleton_subset_iff.mpr hj₀), hsj0⟩
        rw [Finset.mem_singleton]
        by_contra hne_j
        have hj_pos : 1 ≤ s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have hpair : s j + s j₀ ≤ s.sum fun _ e ↦ e := by
          have hsub : ({j, j₀} : Finset σ) ⊆ s.support := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ s x)
            (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair hne_j] at hle
          exact hle
        omega
      rcases hsingle with ⟨hsup, hval⟩
      rw [hsup]
      simp only [Finset.prod_singleton, hval, pow_one]
      have hp := hpar j₀
      calc
        p11 j₀ - p10 j₀ - p01 j₀ + p00 j₀ = (p11 j₀ + p00 j₀) - (p10 j₀ + p01 j₀) := by ring
        _ = 0 := sub_eq_zero.mpr hp
  calc
    f.coeff s * (∏ j ∈ s.support, p11 j ^ s j) - f.coeff s * (∏ j ∈ s.support, p10 j ^ s j) -
        f.coeff s * (∏ j ∈ s.support, p01 j ^ s j) + f.coeff s * (∏ j ∈ s.support, p00 j ^ s j)
        = f.coeff s * ((∏ j ∈ s.support, p11 j ^ s j) - (∏ j ∈ s.support, p10 j ^ s j) -
            (∏ j ∈ s.support, p01 j ^ s j) + (∏ j ∈ s.support, p00 j ^ s j)) := by ring
    _ = 0 := by rw [hterm, mul_zero]

end ComplexityBounds

section SpecializationAndInvariance

/-- A variable-specialization algebra homomorphism `MvPolynomial σ k →ₐ[k] MvPolynomial τ k`
mapping each variable `X i` either to a constant `C c` or to a variable `X j` never increases
`totalDegree`. -/
theorem totalDegree_aeval_le_of_degree_le_one {σ τ k : Type*} [CommRing k]
    (v : σ → MvPolynomial τ k) (hv : ∀ i, (v i).totalDegree ≤ 1) (p : MvPolynomial σ k) :
    (MvPolynomial.aeval v p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (totalDegree_finset_sum_le p.support _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le s.support _).trans ?_
  calc
    ∑ i ∈ s.support, (v i ^ s i).totalDegree
        ≤ ∑ i ∈ s.support, s i * (v i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * 1 :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (s i) (hv i)
    _ = s.sum fun _ e ↦ e := by simp [Finsupp.sum]
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs

/-- Any degree-`≤ 1` substitution (in particular, numerical specialization of free coordinates to
constants, Section 3.2, `main.tex:217` and Section 4, `main.tex:310`) preserves
`HasDirectSyzygyOfDegree`. -/
theorem hasDirectSyzygyOfDegree_aeval {σ τ k : Type*} [CommRing k] {m : ℕ}
    {H : Fin m → MvPolynomial σ k} {T : MvPolynomial σ k} {d : WithBot ℕ}
    (v : σ → MvPolynomial τ k) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (hdir : HasDirectSyzygyOfDegree H T d) :
    HasDirectSyzygyOfDegree (fun i ↦ MvPolynomial.aeval v (H i)) (MvPolynomial.aeval v T) d := by
  rw [hasDirectSyzygyOfDegree_iff] at hdir ⊢
  rcases hdir with ⟨h, hT, hdeg⟩
  refine ⟨fun i ↦ MvPolynomial.aeval v (h i), ?_, ?_⟩
  · rw [hT, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _
  · rw [syzygyDegree_le_iff]
    intro i
    have hi : polyDegree (h i) ≤ d := syzygyDegree_le_iff.mp hdeg i
    cases d with
    | bot =>
      have h0 : h i = 0 := polyDegree_eq_bot_iff.mp (le_bot_iff.mp hi)
      simp [h0]
    | coe n =>
      change polyDegree (h i) ≤ (n : WithBot ℕ) at hi
      change polyDegree (MvPolynomial.aeval v (h i)) ≤ (n : WithBot ℕ)
      rw [polyDegree_le_coe_iff] at hi ⊢
      exact (totalDegree_aeval_le_of_degree_le_one v hv (h i)).trans hi

/-- Minimum direct complexity never increases under numerical specialization of free variables
(addressing Section 3.2, `main.tex:217` and Section 4, `main.tex:310`). -/
theorem directComplexity_aeval_le {σ τ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k)
    (v : σ → MvPolynomial τ k) (hv : ∀ i, (v i).totalDegree ≤ 1) :
    directComplexity (fun i ↦ MvPolynomial.aeval v (H i)) (MvPolynomial.aeval v T) ≤
      directComplexity H T :=
  directComplexity_le_of_imp fun _ h ↦ hasDirectSyzygyOfDegree_aeval v hv h

/-- Permuting the hypothesis tuple preserves `HasDirectSyzygyOfDegree`. -/
theorem hasDirectSyzygyOfDegree_comp_equiv {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) (e : Fin m ≃ Fin m) (d : WithBot ℕ) :
    HasDirectSyzygyOfDegree (H ∘ e) T d ↔ HasDirectSyzygyOfDegree H T d := by
  rw [hasDirectSyzygyOfDegree_iff, hasDirectSyzygyOfDegree_iff]
  constructor
  · rintro ⟨h, hT, hdeg⟩
    refine ⟨h ∘ e.symm, ?_, ?_⟩
    · rw [hT]
      simpa [Function.comp_def] using Equiv.sum_comp e fun i ↦ h (e.symm i) * H i
    · rw [syzygyDegree_le_iff] at hdeg ⊢
      intro i
      exact hdeg (e.symm i)
  · rintro ⟨h, hT, hdeg⟩
    refine ⟨h ∘ e, ?_, ?_⟩
    · rw [hT]
      exact (Equiv.sum_comp e fun i ↦ h i * H i).symm
    · rw [syzygyDegree_le_iff] at hdeg ⊢
      intro i
      exact hdeg (e i)

/-- Permuting the hypothesis tuple preserves `directComplexity`. -/
theorem directComplexity_comp_equiv {σ k : Type*} [CommRing k] {m : ℕ}
    (H : Fin m → MvPolynomial σ k) (T : MvPolynomial σ k) (e : Fin m ≃ Fin m) :
    directComplexity (H ∘ e) T = directComplexity H T :=
  le_antisymm
    (directComplexity_le_of_imp fun d h ↦ (hasDirectSyzygyOfDegree_comp_equiv H T e d).mpr h)
    (directComplexity_le_of_imp fun d h ↦ (hasDirectSyzygyOfDegree_comp_equiv H T e d).mp h)

end SpecializationAndInvariance

end Papers.arxiv_2401_11900
