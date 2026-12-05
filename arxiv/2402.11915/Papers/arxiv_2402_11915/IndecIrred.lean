module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2402_11915.Luroth

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Indecomposability vs. Irreducibility of `f - t` Over Alg. Closed Fields (`arXiv:2402.11915` §2)

This module proves the algebraically closed case of Lemma 2.5 (`lem:indec2irred`,
`main.tex:253-256`) in arbitrary characteristic.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 4. Equivalence of Indecomposability and Irreducibility of `f - t` (`lem:indec2irred`) -/

private lemma exists_pderiv_ne_zero_or_isDecomposable {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {f : MvPolynomial (Fin n) K} (hf : 1 ≤ f.totalDegree) :
    (∃ k : Fin n, MvPolynomial.pderiv k f ≠ 0) ∨ IsDecomposable f := by
  classical
  by_cases hder : ∃ k : Fin n, MvPolynomial.pderiv k f ≠ 0
  · exact Or.inl hder
  · right
    push Not at hder
    -- All partial derivatives vanish; in char 0 this forces `totalDegree f = 0`, contradiction.
    -- In char `p > 0`, every exponent is divisible by `p` and every coeff has a `p`-th root in `K`.
    obtain ⟨p, hp⟩ := CharP.exists K
    have hp_pos : p ≠ 0 := by
      intro hp0
      subst hp0
      have : CharZero K := CharP.charP_to_charZero K
      -- Pick a monomial `m ∈ f.support` with `m k ≠ 0`, then `pderiv k f` has nonzero coeff.
      have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
      have hne_deg : ∃ m ∈ f.support, ∃ k : Fin n, m k ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : f.totalDegree = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le fun m hm ↦ ?_
          have hsum : m.sum (fun _ e ↦ e) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ hall m hm k
          omega
        omega
      rcases hne_deg with ⟨m, hm, k, hmk⟩
      have hc := congr_arg (fun q : MvPolynomial (Fin n) K ↦ q.coeff (m - Finsupp.single k 1))
        (hder k)
      rw [AddMonoidAlgebra.coeff_zero] at hc
      have hpderiv_c : (MvPolynomial.pderiv k f).coeff (m - Finsupp.single k 1) =
          f.coeff m * (m k : K) := by
        conv_lhs => rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m]
        · simp [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
        · intro s _ hsm
          rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
          by_cases hsk : s k = 0
          · simp [hsk]
          · refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hsm ?_)
            ext j
            have hj := congr_arg (fun t : Fin n →₀ ℕ ↦ t j) heq
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
            by_cases hjk : k = j
            · subst hjk; simp only [ite_true] at hj; omega
            · simpa [hjk] using hj
        · intro h; exact absurd hm h
      rw [hpderiv_c] at hc
      have hmk_K : (m k : K) ≠ 0 := Nat.cast_ne_zero.mpr hmk
      exact MvPolynomial.mem_support_iff.mp hm ((mul_eq_zero.mp hc).resolve_right hmk_K)
    have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp_pos
    have hdiv : ∀ m ∈ f.support, ∀ k : Fin n, p ∣ m k := by
      intro m hm k
      have hc := congr_arg (fun q : MvPolynomial (Fin n) K ↦ q.coeff (m - Finsupp.single k 1))
        (hder k)
      rw [AddMonoidAlgebra.coeff_zero] at hc
      by_cases hmk : m k = 0
      · simp [hmk]
      · have hpderiv_c : (MvPolynomial.pderiv k f).coeff (m - Finsupp.single k 1) =
            f.coeff m * (m k : K) := by
          conv_lhs => rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single m]
          · simp [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
          · intro s _ hsm
            rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
            by_cases hsk : s k = 0
            · simp [hsk]
            · refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hsm ?_)
              ext j
              have hj := congr_arg (fun t : Fin n →₀ ℕ ↦ t j) heq
              simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
              by_cases hjk : k = j
              · subst hjk; simp only [ite_true] at hj; omega
              · simpa [hjk] using hj
          · intro h; exact absurd hm h
        rw [hpderiv_c] at hc
        have hmk0 : (m k : K) = 0 :=
          (mul_eq_zero.mp hc).resolve_left (MvPolynomial.mem_support_iff.mp hm)
        exact (CharP.cast_eq_zero_iff K p (m k)).mp hmk0
    -- Every `c : K` has a `p`-th root `r : K` since `K` is algebraically closed.
    have hroot : ∀ c : K, ∃ r : K, r ^ p = c := fun c ↦ by
      have hdeg : (Polynomial.X ^ p - Polynomial.C c : Polynomial K).degree ≠ 0 := by
        have h1 : (Polynomial.X ^ p - Polynomial.C c : Polynomial K).natDegree = p := by
          rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
        have hne : (Polynomial.X ^ p - Polynomial.C c : Polynomial K) ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at h1; exact hp_pos h1.symm
        rw [Polynomial.degree_eq_natDegree hne, h1]
        exact_mod_cast hp_pos
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
      refine ⟨r, ?_⟩
      exact sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)
    choose proot hproot using hroot
    let h : MvPolynomial (Fin n) K := ∑ m ∈ f.support,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k : Fin n ↦ m k / p)
        (proot (f.coeff m))
    refine ⟨h, Polynomial.X ^ p, by rw [Polynomial.natDegree_X_pow]; exact hp_prime.two_le, ?_⟩
    rw [Polynomial.aeval_X_pow]
    have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP (MvPolynomial (Fin n) K) p :=
      charP_of_injective_ringHom (MvPolynomial.C_injective (Fin n) K) p
    rw [show h ^ p = ∑ m ∈ f.support,
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k : Fin n ↦ m k / p)
          (proot (f.coeff m))) ^ p from by
      dsimp [h]
      exact map_sum (frobenius (MvPolynomial (Fin n) K) p) _ _]
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.monomial_pow, hproot (f.coeff m)]
    refine congr_arg (fun e ↦ MvPolynomial.monomial e (f.coeff m)) ?_
    ext k
    symm
    change p * (m k / p) = m k
    exact Nat.mul_div_cancel' (hdiv m hm k)

private lemma pderiv_aeval_polynomial {σ R : Type*} [CommRing R] (k : σ)
    (f : MvPolynomial σ R) (P : Polynomial R) :
    MvPolynomial.pderiv k (Polynomial.aeval f P) =
      Polynomial.aeval f P.derivative * MvPolynomial.pderiv k f := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    simp only [map_add, add_mul, h₁, h₂]
  | monomial d c =>
    simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Polynomial.derivative_monomial,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow]
    rcases d with _ | d
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [map_mul, map_add, map_one, map_natCast]
      ring

private lemma poly_eq_pow_of_derivative_eq_zero {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    [CharP K p] (hp : p.Prime) {A : Polynomial K} (hA : A.derivative = 0) :
    ∃ A₀ : Polynomial K, A = A₀ ^ p := by
  classical
  have hroot : ∀ c : K, ∃ r : K, r ^ p = c := fun c ↦ by
    have hdeg : (Polynomial.X ^ p - Polynomial.C c : Polynomial K).degree ≠ 0 := by
      have h1 : (Polynomial.X ^ p - Polynomial.C c : Polynomial K).natDegree = p := by
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
      have hne : (Polynomial.X ^ p - Polynomial.C c : Polynomial K) ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at h1; exact hp.ne_zero h1.symm
      rw [Polynomial.degree_eq_natDegree hne, h1]
      exact_mod_cast hp.ne_zero
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)⟩
  choose proot hproot using hroot
  have hdiv : ∀ i ∈ A.support, p ∣ i := by
    intro i hi
    rcases i with _ | i
    · exact dvd_zero p
    · have hc := congr_arg (fun q : Polynomial K ↦ q.coeff i) hA
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
      have hne : A.coeff (i + 1) ≠ 0 := Polynomial.mem_support_iff.mp hi
      have h0 : ((i + 1 : ℕ) : K) = 0 := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (mul_eq_zero.mp hc).resolve_left hne
      exact (CharP.cast_eq_zero_iff K p (i + 1)).mp h0
  let A₀ : Polynomial K := ∑ i ∈ A.support, Polynomial.monomial (i / p) (proot (A.coeff i))
  refine ⟨A₀, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Polynomial K) p := charP_of_injective_ringHom Polynomial.C_injective p
  rw [show A₀ ^ p = ∑ i ∈ A.support, (Polynomial.monomial (i / p) (proot (A.coeff i))) ^ p from
    map_sum (frobenius (Polynomial K) p) _ _]
  conv_lhs => rw [A.as_sum_support]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.monomial_pow, hproot (A.coeff i), Nat.div_mul_cancel (hdiv i hi)]

/-- In char `p > 0`, if `∂_{x_k} f ≠ 0`, then `p`-th powers of `K(f)`-linearly independent elements
of `L = Frac(K[x])` remain `K(f)`-linearly independent. -/
private lemma linearIndependent_pow_prime_of_pderiv_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] (hp : p.Prime) {n : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : 1 ≤ f.totalDegree) {k : Fin n} (hder : MvPolynomial.pderiv k f ≠ 0) :
    ∀ (m : ℕ) (a : Fin m → FractionRing (MvPolynomial (Fin n) K)),
      LinearIndependent (IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f}) a →
      LinearIndependent (IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f})
        (fun i ↦ a i ^ p) := by
  classical
  let R := MvPolynomial (Fin n) K
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  let Kf := IntermediateField.adjoin K {ι f}
  have : Fact p.Prime := ⟨hp⟩
  have : CharP R p := charP_of_injective_ringHom (MvPolynomial.C_injective (Fin n) K) p
  have : CharP L p := charP_of_injective_ringHom (IsFractionRing.injective R L) p
  -- Strong induction on the number of elements `m`.
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a ha
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hnot
    push Not at hnot
    -- Find the support `s = {i | g i ≠ 0}` and work on minimal support!
    by_cases hall : ∀ i : Fin m, g i ≠ 0
    · rcases m with _ | m'
      · rcases hnot with ⟨i, _⟩; exact Fin.elim0 i
      -- Divide by `g 0 ≠ 0` so `a 0 ^ p + ∑_{j : Fin m'} c_j * a (j.succ) ^ p = 0`.
      have hg0 : g 0 ≠ 0 := hall 0
      let r : Fin m' → Kf := fun j ↦ g j.succ / g 0
      have hrel : a 0 ^ p + ∑ j : Fin m', (r j).1 * a j.succ ^ p = 0 := by
        rw [Fin.sum_univ_succ] at hg
        have h1 : (g 0).1 * (a 0 ^ p + ∑ j : Fin m', (r j).1 * a j.succ ^ p) = 0 := by
          rw [mul_add, Finset.mul_sum]
          convert hg using 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hg0' : (g 0).1 ≠ 0 := fun h ↦ hg0 (Subtype.ext h)
          change (g 0).1 * ((g j.succ).1 / (g 0).1 * a j.succ ^ p) = (g j.succ).1 * a j.succ ^ p
          field_simp [hg0']
        exact (mul_eq_zero.mp h1).resolve_left (fun h ↦ hg0 (Subtype.ext h))
      -- Write each `a i = u_i / d` with common denominator `d ∈ R \ {0}`, and each `r j = P_j(f) /
      -- Q_j(f)`.
      have hfrac_a : ∀ i : Fin (m' + 1), ∃ num den : R, den ≠ 0 ∧ a i = ι num / ι den := fun i ↦ by
        obtain ⟨num, den, hden, hdiv⟩ := IsFractionRing.div_surjective (A := R) (a i)
        exact ⟨num, den, nonZeroDivisors.ne_zero hden, hdiv.symm⟩
      choose num den hden_ne ha_div using hfrac_a
      let d : R := ∏ i : Fin (m' + 1), den i
      have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden_ne i
      have hdL : ι d ≠ 0 := fun h ↦ hd_ne (IsFractionRing.injective R L (by simpa [ι] using h))
      let u : Fin (m' + 1) → R := fun i ↦ num i * ∏ j ∈ Finset.univ.erase i, den j
      have ha_u : ∀ i, a i = ι (u i) / ι d := fun i ↦ by
        have hdiL : ι (den i) ≠ 0 :=
          fun h ↦ hden_ne i (IsFractionRing.injective R L (by simpa [ι] using h))
        have hdsplit : d = den i * ∏ j ∈ Finset.univ.erase i, den j :=
          (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
        have hprodL : ι (∏ j ∈ Finset.univ.erase i, den j) ≠ 0 := fun h ↦
          Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hden_ne j)
            (IsFractionRing.injective R L (by simpa [ι] using h))
        rw [ha_div i, hdsplit, map_mul, map_mul]
        field_simp [hdiL, hprodL]
      have hfrac_r : ∀ j : Fin m', ∃ P Q : Polynomial K, Q ≠ 0 ∧
          (r j).1 = Polynomial.aeval (ι f) P / Polynomial.aeval (ι f) Q := fun j ↦ by
        have hmem := (r j).2
        rw [IntermediateField.mem_adjoin_simple_iff] at hmem
        rcases hmem with ⟨P, Q, hPQ⟩
        by_cases hQ0 : Q = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          rw [hQ0, map_zero, div_zero] at hPQ; simp [hPQ]
        · exact ⟨P, Q, hQ0, hPQ⟩
      choose P Q hQ_ne hr_div using hfrac_r
      let Qall : Polynomial K := ∏ j : Fin m', Q j
      have hQall_ne : Qall ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hQ_ne j
      let S : Fin m' → Polynomial K := fun j ↦ P j * ∏ l ∈ Finset.univ.erase j, Q l
      have hQall_f_ne : Polynomial.aeval (ι f) Qall ≠ 0 := by
        have haev : ι (Polynomial.aeval f Qall) = Polynomial.aeval (ι f) Qall :=
          (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) f Qall).symm
        rw [← haev]
        exact fun h ↦ aeval_ne_zero_of_one_le_totalDegree hf hQall_ne
          (IsFractionRing.injective R L (by simpa [ι] using h))
      -- Polynomial identity in `R`: `Qall(f) * u_0^p + ∑ S_j(f) * u_{j+1}^p = 0`.
      have hpoly_eq : Polynomial.aeval f Qall * u 0 ^ p +
          ∑ j : Fin m', Polynomial.aeval f (S j) * u j.succ ^ p = 0 := by
        apply IsFractionRing.injective R L
        rw [map_zero, map_add, map_mul, map_pow, map_sum]
        have h1 : ∀ w : Polynomial K, ι (Polynomial.aeval f w) = Polynomial.aeval (ι f) w :=
          fun w ↦ (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) f w).symm
        have hu_eq : ∀ i, ι (u i) ^ p = (ι d) ^ p * a i ^ p := fun i ↦ by
          rw [ha_u i, div_pow]; field_simp [hdL]
        rw [h1, hu_eq 0]
        have hsum_eq : (∑ j : Fin m', ι (Polynomial.aeval f (S j) * u j.succ ^ p)) =
            Polynomial.aeval (ι f) Qall * (ι d) ^ p *
              ∑ j : Fin m', (r j).1 * a j.succ ^ p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, map_pow, h1, hu_eq j.succ, hr_div j]
          have hQj_ne : Polynomial.aeval (ι f) (Q j) ≠ 0 := by
            rw [← h1]
            exact fun h ↦ aeval_ne_zero_of_one_le_totalDegree hf (hQ_ne j)
              (IsFractionRing.injective R L (by simpa [ι] using h))
          have hQsplit : Qall = Q j * ∏ l ∈ Finset.univ.erase j, Q l :=
            (Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ j)).symm
          dsimp [S]
          rw [hQsplit, map_mul, map_mul]
          field_simp [hQj_ne]
        rw [hsum_eq]
        calc Polynomial.aeval (ι f) Qall * ((ι d) ^ p * a 0 ^ p) +
              Polynomial.aeval (ι f) Qall * (ι d) ^ p * ∑ j : Fin m', (r j).1 * a j.succ ^ p
            = Polynomial.aeval (ι f) Qall * (ι d) ^ p *
                (a 0 ^ p + ∑ j : Fin m', (r j).1 * a j.succ ^ p) := by ring
          _ = 0 := by rw [hrel, mul_zero]
      -- Apply `pderiv k` (kills `u_i ^ p` in char `p`), cancel `pderiv k f ≠ 0`!
      have hder_eq : Polynomial.aeval f Qall.derivative * u 0 ^ p +
          ∑ j : Fin m', Polynomial.aeval f (S j).derivative * u j.succ ^ p = 0 := by
        have hdp := congr_arg (MvPolynomial.pderiv k) hpoly_eq
        rw [map_zero, map_add, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
          pderiv_aeval_polynomial] at hdp
        have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
        have hup0 : ∀ i, MvPolynomial.pderiv k (u i ^ p) = 0 := fun i ↦ by
          rw [MvPolynomial.pderiv_pow, hp0, zero_mul, zero_mul]
        have hsum_d : (∑ j : Fin m',
          MvPolynomial.pderiv k (Polynomial.aeval f (S j) * u j.succ ^ p)) =
            (∑ j : Fin m', Polynomial.aeval f (S j).derivative * u j.succ ^ p) *
              MvPolynomial.pderiv k f := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [MvPolynomial.pderiv_mul, hup0, mul_zero, add_zero, pderiv_aeval_polynomial]
          ring
        rw [hsum_d, hp0, zero_mul, zero_mul, mul_zero, add_zero] at hdp
        have hfac : (Polynomial.aeval f Qall.derivative * u 0 ^ p +
            ∑ j : Fin m', Polynomial.aeval f (S j).derivative * u j.succ ^ p) *
            MvPolynomial.pderiv k f = 0 := by
          linear_combination hdp
        exact (mul_eq_zero.mp hfac).resolve_right hder
      -- Subtract `Qall'(f) / Qall(f)` times `hrel` to eliminate `a 0 ^ p`!
      let coeff_j : Fin m' → Kf := fun j ↦
        ⟨(Polynomial.aeval (ι f) ((S j).derivative * Qall - S j * Qall.derivative)) /
          (Polynomial.aeval (ι f) Qall) ^ 2, by
          rw [IntermediateField.mem_adjoin_simple_iff]
          exact ⟨(S j).derivative * Qall - S j * Qall.derivative, Qall ^ 2, by rw [map_pow]⟩⟩
      have hrel_tail : ∑ j : Fin m', (coeff_j j).1 * a j.succ ^ p = 0 := by
        have h1 : ∀ w : Polynomial K, ι (Polynomial.aeval f w) = Polynomial.aeval (ι f) w :=
          fun w ↦ (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) f w).symm
        have hpolyL : Polynomial.aeval (ι f) Qall * a 0 ^ p +
            ∑ j : Fin m', Polynomial.aeval (ι f) (S j) * a j.succ ^ p = 0 := by
          have := congr_arg ι hpoly_eq
          rw [map_zero, map_add, map_mul, map_pow, map_sum] at this
          have hmul : (ι d) ^ p * (Polynomial.aeval (ι f) Qall * a 0 ^ p +
              ∑ j : Fin m', Polynomial.aeval (ι f) (S j) * a j.succ ^ p) = 0 := by
            rw [mul_add, Finset.mul_sum]
            convert this using 2
            · rw [h1, ha_u 0, div_pow]; field_simp [hdL]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_mul ι, map_pow ι, h1, ha_u j.succ, div_pow]; field_simp [hdL]
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero p hdL)
        have hderL : Polynomial.aeval (ι f) Qall.derivative * a 0 ^ p +
            ∑ j : Fin m', Polynomial.aeval (ι f) (S j).derivative * a j.succ ^ p = 0 := by
          have := congr_arg ι hder_eq
          rw [map_zero, map_add, map_mul, map_pow, map_sum] at this
          have hmul : (ι d) ^ p * (Polynomial.aeval (ι f) Qall.derivative * a 0 ^ p +
              ∑ j : Fin m', Polynomial.aeval (ι f) (S j).derivative * a j.succ ^ p) = 0 := by
            rw [mul_add, Finset.mul_sum]
            convert this using 2
            · rw [h1, ha_u 0, div_pow]; field_simp [hdL]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_mul ι, map_pow ι, h1, ha_u j.succ, div_pow]; field_simp [hdL]
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero p hdL)
        have hcomb : (Polynomial.aeval (ι f) Qall) ^ 2 *
            ∑ j : Fin m', (coeff_j j).1 * a j.succ ^ p =
            Polynomial.aeval (ι f) Qall *
              (Polynomial.aeval (ι f) Qall.derivative * a 0 ^ p +
                ∑ j : Fin m', Polynomial.aeval (ι f) (S j).derivative * a j.succ ^ p) -
            Polynomial.aeval (ι f) Qall.derivative *
              (Polynomial.aeval (ι f) Qall * a 0 ^ p +
                ∑ j : Fin m', Polynomial.aeval (ι f) (S j) * a j.succ ^ p) := by
          rw [Finset.mul_sum, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          have hsub : ∀ x₁ y₁ x₂ y₂ : L, (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) :=
            fun _ _ _ _ ↦ by ring
          have hcancel : Polynomial.aeval (ι f) Qall *
              (Polynomial.aeval (ι f) Qall.derivative * a 0 ^ p) -
              Polynomial.aeval (ι f) Qall.derivative *
                (Polynomial.aeval (ι f) Qall * a 0 ^ p) = 0 := by
            ring
          rw [hsub, hcancel, zero_add, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [coeff_j]
          rw [map_sub (Polynomial.aeval (R := K) (ι f)), map_mul (Polynomial.aeval (R := K) (ι f)),
            map_mul (Polynomial.aeval (R := K) (ι f))]
          field_simp [hQall_f_ne]
        rw [hderL, hpolyL, mul_zero, mul_zero, sub_self] at hcomb
        exact (mul_eq_zero.mp hcomb).resolve_left (pow_ne_zero 2 hQall_f_ne)
      -- By IH on `m' < m' + 1`, `coeff_j j = 0` for all `j`!
      have ha_tail : LinearIndependent Kf (fun j : Fin m' ↦ a j.succ) :=
        ha.comp Fin.succ (Fin.succ_injective m')
      have hli_tail := ih m' (Nat.lt_succ_self m') (fun j ↦ a j.succ) ha_tail
      have hcoeff0 : ∀ j : Fin m', coeff_j j = 0 :=
        (Fintype.linearIndependent_iff.mp hli_tail) coeff_j hrel_tail
      -- Hence `(S j)' * Qall = (S j) * Qall'`, so each `r j = s_j ^ p` for some `s_j ∈ Kf`!
      have hr_pow : ∀ j : Fin m', ∃ s : Kf, s ^ p = r j := fun j ↦ by
        have hc0 : (coeff_j j).1 = 0 := congr_arg Subtype.val (hcoeff0 j)
        dsimp [coeff_j] at hc0
        have hnum0 : (S j).derivative * Qall - S j * Qall.derivative = 0 := by
          have h1 : Polynomial.aeval (ι f) ((S j).derivative * Qall - S j * Qall.derivative) = 0 :=
            (div_eq_zero_iff.mp hc0).resolve_right (pow_ne_zero 2 hQall_f_ne)
          apply aeval_injective_of_one_le_totalDegree hf
          rw [map_zero]
          exact IsFractionRing.injective R L (by
            rw [map_zero]
            change (IsScalarTower.toAlgHom K R L) _ = 0
            rw [← Polynomial.aeval_algHom_apply]
            exact h1)
        -- Reduce `S j / Qall` to coprime `A_j / B_j`.
        obtain ⟨Aj, Bj, hcopj, hBj_ne, hcrossj⟩ := isCoprime_div_gcd_poly (P₀ := S j) hQall_ne
        have hBj_der_eq : Aj.derivative * Bj = Aj * Bj.derivative := by
          have hd_cross := congr_arg Polynomial.derivative hcrossj
          simp only [Polynomial.derivative_mul] at hd_cross
          have h1 : (Aj.derivative * Bj - Aj * Bj.derivative) * Qall ^ 2 =
              ((S j).derivative * Qall - S j * Qall.derivative) * Bj ^ 2 := by
            linear_combination (Bj * Qall) * hd_cross -
              (Bj.derivative * Qall + Qall.derivative * Bj) * hcrossj
          rw [hnum0, zero_mul] at h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hQall_ne))
        have hBj_der0 : Bj.derivative = 0 := by
          by_cases hdeg0 : Bj.natDegree = 0
          · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
          · have hdvd : Bj ∣ Aj * Bj.derivative := ⟨Aj.derivative, by rw [← hBj_der_eq]; ring⟩
            have hdvd' : Bj ∣ Bj.derivative := hcopj.symm.dvd_of_dvd_mul_left hdvd
            by_contra hne
            have hle := Polynomial.natDegree_le_of_dvd hdvd' hne
            have hlt := Polynomial.natDegree_derivative_lt hdeg0
            omega
        have hAj_der0 : Aj.derivative = 0 := by
          rw [hBj_der0, mul_zero] at hBj_der_eq
          exact (mul_eq_zero.mp hBj_der_eq).resolve_right hBj_ne
        obtain ⟨A₀, hA₀⟩ := poly_eq_pow_of_derivative_eq_zero hp hAj_der0
        obtain ⟨B₀, hB₀⟩ := poly_eq_pow_of_derivative_eq_zero hp hBj_der0
        have hB₀_ne : B₀ ≠ 0 := fun h0 ↦ hBj_ne (by rw [hB₀, h0, zero_pow hp.ne_zero])
        refine ⟨⟨Polynomial.aeval (ι f) A₀ / Polynomial.aeval (ι f) B₀,
          (IntermediateField.mem_adjoin_simple_iff _ _).mpr ⟨A₀, B₀, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        change (Polynomial.aeval (ι f) A₀ / Polynomial.aeval (ι f) B₀) ^ p = (r j).1
        rw [div_pow, ← map_pow, ← map_pow, ← hA₀, ← hB₀]
        have hBj_f_ne : Polynomial.aeval (ι f) Bj ≠ 0 := by
          have haev : ι (Polynomial.aeval f Bj) = Polynomial.aeval (ι f) Bj :=
            (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) f Bj).symm
          rw [← haev]
          exact fun h ↦ aeval_ne_zero_of_one_le_totalDegree hf hBj_ne
            (IsFractionRing.injective R L (by simpa [ι] using h))
        have hr_S : (r j).1 = Polynomial.aeval (ι f) (S j) / Polynomial.aeval (ι f) Qall := by
          have hQj_ne : Polynomial.aeval (ι f) (Q j) ≠ 0 := by
            have haev : ι (Polynomial.aeval f (Q j)) = Polynomial.aeval (ι f) (Q j) :=
              (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) f (Q j)).symm
            rw [← haev]
            exact fun h ↦ aeval_ne_zero_of_one_le_totalDegree hf (hQ_ne j)
              (IsFractionRing.injective R L (by simpa [ι] using h))
          have hQsplit : Qall = Q j * ∏ l ∈ Finset.univ.erase j, Q l :=
            (Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ j)).symm
          have hQerase_ne : Polynomial.aeval (ι f) (∏ l ∈ Finset.univ.erase j, Q l) ≠ 0 := by
            intro h0
            apply hQall_f_ne
            rw [hQsplit, map_mul, h0, mul_zero]
          rw [hr_div j, hQsplit, map_mul, map_mul]
          field_simp [hQj_ne, hQall_f_ne, hQerase_ne]
        rw [hr_S, div_eq_div_iff hBj_f_ne hQall_f_ne, ← map_mul, ← map_mul, hcrossj, mul_comm]
      choose s hs using hr_pow
      -- Then `(a 0 + ∑ s_j * a_{j+1}) ^ p = 0`, contradicting `ha : LinearIndependent Kf a`!
      have hlin0 : a 0 + ∑ j : Fin m', (s j).1 * a j.succ = 0 := by
        apply eq_zero_of_pow_eq_zero (n := p)
        have hfrob : (a 0 + ∑ j : Fin m', (s j).1 * a j.succ) ^ p =
            a 0 ^ p + ∑ j : Fin m', (s j).1 ^ p * a j.succ ^ p := by
          change frobenius L p (a 0 + ∑ j : Fin m', (s j).1 * a j.succ) = _
          rw [map_add, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul]; rfl
        rw [hfrob]
        convert hrel using 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hs j]; rfl
      let coeff_a : Fin (m' + 1) → Kf := Fin.cons 1 s
      have hsum_a : ∑ i : Fin (m' + 1), coeff_a i • a i = 0 := by
        rw [Fin.sum_univ_succ]
        change (1 : L) * a 0 + ∑ j : Fin m', (s j).1 * a j.succ = 0
        rw [one_mul]
        exact hlin0
      have h0 := (Fintype.linearIndependent_iff.mp ha) coeff_a hsum_a 0
      simp [coeff_a] at h0
    · -- Some `g i₀ = 0`: restrict to the remaining `m - 1` indices and apply IH!
      push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      rcases m with _ | m'
      · exact Fin.elim0 i₀
      have ha' : LinearIndependent Kf (a ∘ i₀.succAbove) :=
        ha.comp i₀.succAbove (Fin.succAbove_right_injective)
      have hli' := ih m' (Nat.lt_succ_self m') (a ∘ i₀.succAbove) ha'
      have hsum' : ∑ j : Fin m', g (i₀.succAbove j) • (a (i₀.succAbove j)) ^ p = 0 := by
        rw [Fin.sum_univ_succAbove _ i₀, hi₀, zero_smul, zero_add] at hg
        exact hg
      have hall0 := (Fintype.linearIndependent_iff.mp hli') (g ∘ i₀.succAbove) hsum'
      rcases hnot with ⟨i, hi⟩
      by_cases hii₀ : i = i₀
      · exact hi (hii₀ ▸ hi₀)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hii₀
        exact hi (hall0 j)

/-- Lifting Galois automorphisms across a linearly disjoint compositum `M = L₁(F₂)` in `Lbar`. -/
private lemma exists_galois_lift_of_trivial_inter
    {F₁ Lbar : Type*} [Field F₁] [Field Lbar] [Algebra F₁ Lbar]
    (L₁ F₂ : IntermediateField F₁ Lbar) [FiniteDimensional F₁ F₂] [IsGalois F₁ F₂]
    {q : Polynomial F₁} (hq_sep : q.Separable) (hq_sf : q.IsSplittingField F₁ F₂)
    (hL₁_inf : ∀ z ∈ L₁, IsAlgebraic F₁ z → z ∈ (⊥ : IntermediateField F₁ Lbar)) :
    let M : IntermediateField L₁ Lbar := IntermediateField.adjoin L₁ (F₂ : Set Lbar)
    ∀ σ : F₂ ≃ₐ[F₁] F₂, ∃ τ : M ≃ₐ[L₁] M,
      ∀ x : F₂, (τ ⟨x.1, IntermediateField.subset_adjoin L₁ _ x.2⟩).1 = (σ x).1 := by
  classical
  intro M
  have hF₂_le_M : (F₂ : Set Lbar) ⊆ (M : Set Lbar) := IntermediateField.subset_adjoin L₁ _
  let _ : Algebra F₂ M :=
    (RingHom.codRestrict (algebraMap F₂ Lbar) M.toSubring fun x ↦ hF₂_le_M x.2).toAlgebra
  have : IsScalarTower F₁ F₂ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let q₁ : Polynomial L₁ := q.map (algebraMap F₁ L₁)
  have hq₁_sep : q₁.Separable := hq_sep.map
  have hq₁_sf : q₁.IsSplittingField L₁ M := by
    refine ⟨?_, ?_⟩
    · have hmap : q₁.map (algebraMap L₁ M) =
          (q.map (algebraMap F₁ F₂)).map (algebraMap F₂ M) := by
        rw [Polynomial.map_map, Polynomial.map_map]; rfl
      rw [hmap]
      exact hq_sf.splits.map (algebraMap F₂ M)
    · rw [eq_top_iff]
      intro x _
      have hF₂_sub : ∀ z : F₂, algebraMap F₂ M z ∈ Algebra.adjoin L₁ (q₁.rootSet M) := by
        intro z
        have hz_ad : z ∈ Algebra.adjoin F₁ (q.rootSet F₂) := by
          rw [hq_sf.adjoin_rootSet]; trivial
        refine Algebra.adjoin_induction (fun r hr ↦ ?_) (fun c ↦ ?_)
          (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
          (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hz_ad
        · refine Algebra.subset_adjoin ?_
          rw [Polynomial.mem_rootSet] at hr ⊢
          refine ⟨Polynomial.map_ne_zero hr.1, ?_⟩
          have hmap : Polynomial.aeval (algebraMap F₂ M r) q₁ =
              algebraMap F₂ M (Polynomial.aeval r q) := by
            dsimp [q₁]
            rw [Polynomial.aeval_map_algebraMap]
            exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F₁ F₂ M) r q
          rw [hmap, hr.2, map_zero]
        · change algebraMap L₁ M (algebraMap F₁ L₁ c) ∈ _
          exact Subalgebra.algebraMap_mem _ _
      have hx_alg : x.1 ∈ Algebra.adjoin L₁ (F₂ : Set Lbar) := by
        have hinv : ∀ w ∈ Algebra.adjoin L₁ (F₂ : Set Lbar),
            w⁻¹ ∈ Algebra.adjoin L₁ (F₂ : Set Lbar) := fun w hw ↦ by
          by_cases hw0 : w = 0
          · rw [hw0, inv_zero]; exact zero_mem _
          · have hint : IsIntegral L₁ w := Algebra.adjoin_induction
              (fun z hz ↦ ((Algebra.IsIntegral.isIntegral (R := F₁) (⟨z, hz⟩ : F₂)).map
                (IsScalarTower.toAlgHom F₁ F₂ Lbar)).tower_top)
              (fun _ ↦ isIntegral_algebraMap) (fun _ _ _ _ ha hb ↦ ha.add hb)
              (fun _ _ _ _ ha hb ↦ ha.mul hb) hw
            set mp := minpoly L₁ w
            have hc0 : mp.coeff 0 ≠ 0 := fun h0 ↦ by
              obtain ⟨u, hu⟩ := Polynomial.irreducible_X.associated_of_dvd
                (minpoly.irreducible hint) (Polynomial.X_dvd_iff.mpr h0)
              have hrt : Polynomial.aeval w mp = 0 := minpoly.aeval L₁ w
              rw [show mp = Polynomial.X * (u : Polynomial L₁) from hu.symm, map_mul,
                Polynomial.aeval_X] at hrt
              have hu_ne : Polynomial.aeval w (u : Polynomial L₁) ≠ 0 := fun hz ↦ by
                have h1 := congr_arg (Polynomial.aeval w) u.mul_inv
                rw [map_mul, map_one, hz, zero_mul] at h1; exact one_ne_zero h1.symm
              exact hw0 ((mul_eq_zero.mp hrt).resolve_right hu_ne)
            have hev := congr_arg (Polynomial.aeval w) (Polynomial.X_mul_divX_add mp).symm
            rw [minpoly.aeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hev
            have hne : algebraMap L₁ Lbar (mp.coeff 0) ≠ 0 :=
              ((algebraMap L₁ Lbar).injective.ne_iff' (map_zero _)).mpr hc0
            have hwinv : w⁻¹ =
                -(algebraMap L₁ Lbar (mp.coeff 0))⁻¹ * Polynomial.aeval w mp.divX := by
              apply mul_left_cancel₀ hw0
              rw [mul_inv_cancel₀ hw0, mul_left_comm, eq_neg_of_add_eq_zero_left hev.symm]
              rw [neg_mul_neg, inv_mul_cancel₀ hne]
            rw [hwinv, ← map_inv₀, ← map_neg]
            refine mul_mem (Subalgebra.algebraMap_mem _ _) ?_
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
            exact sum_mem fun i _ ↦ mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hw i)
        have h1 : M.toSubalgebra = Algebra.adjoin L₁ (F₂ : Set Lbar) :=
          IntermediateField.adjoin_eq_algebra_adjoin L₁ (F₂ : Set Lbar) hinv
        exact h1 ▸ (show x.1 ∈ M.toSubalgebra from x.2)
      have hval : ∀ w (hw : w ∈ Algebra.adjoin L₁ (F₂ : Set Lbar)),
          (⟨w, (Algebra.adjoin_le (fun z hz ↦ hF₂_le_M hz) :
            Algebra.adjoin L₁ (F₂ : Set Lbar) ≤ M.toSubalgebra) hw⟩ : M) ∈
            Algebra.adjoin L₁ (q₁.rootSet M) := fun w hw ↦
        Algebra.adjoin_induction
          (p := fun w hw ↦ (⟨w, (Algebra.adjoin_le (fun z hz ↦ hF₂_le_M hz) :
            Algebra.adjoin L₁ (F₂ : Set Lbar) ≤ M.toSubalgebra) hw⟩ : M) ∈
              Algebra.adjoin L₁ (q₁.rootSet M))
          (fun z hz ↦ hF₂_sub ⟨z, hz⟩) (fun c ↦ Subalgebra.algebraMap_mem _ c)
          (fun _ _ _ _ ha' hb' ↦ add_mem ha' hb') (fun _ _ _ _ ha' hb' ↦ mul_mem ha' hb') hw
      exact hval x.1 hx_alg
  have : FiniteDimensional L₁ M := Polynomial.IsSplittingField.finiteDimensional M q₁
  have : Normal L₁ M := Normal.of_isSplittingField q₁
  have : Algebra.IsSeparable L₁ M :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := L₁) (S := (F₂ : Set Lbar))).mpr
      fun z hz ↦ by
        have hz_sep : IsSeparable F₁ (⟨z, hz⟩ : F₂) :=
          IsGalois.separable (F := F₁) (E := F₂) ⟨z, hz⟩
        have hmp_dvd : minpoly L₁ z ∣ (minpoly F₁ (⟨z, hz⟩ : F₂)).map (algebraMap F₁ L₁) := by
          apply minpoly.dvd
          rw [Polynomial.aeval_map_algebraMap]
          have h1 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F₁ F₂ Lbar)
            ⟨z, hz⟩ (minpoly F₁ (⟨z, hz⟩ : F₂))
          rw [minpoly.aeval, map_zero] at h1; exact h1
        exact (Polynomial.Separable.map hz_sep).of_dvd hmp_dvd
  have : IsGalois L₁ M := ⟨⟩
  let ρ : (M ≃ₐ[L₁] M) →* (F₂ ≃ₐ[F₁] F₂) :=
    (AlgEquiv.restrictNormalHom (F := F₁) (K₁ := M) F₂).comp
      (AlgEquiv.restrictScalarsHom F₁)
  have hH_top : ρ.range = ⊤ := by
    have hfix : IntermediateField.fixedField ρ.range = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hx_M : algebraMap F₂ M x ∈
          IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[L₁] M)) := by
        intro ⟨τ, _⟩
        have h1 : ρ τ x = x := hx ⟨ρ τ, ⟨τ, rfl⟩⟩
        have h2 := AlgEquiv.restrictNormal_commutes (τ.restrictScalars F₁) F₂ x
        change τ (algebraMap F₂ M x) = algebraMap F₂ M x
        have h3 : τ (algebraMap F₂ M x) = (τ.restrictScalars F₁) (algebraMap F₂ M x) := rfl
        rw [h3, ← h2]
        exact congr_arg (algebraMap F₂ M) h1
      rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hx_M
      rcases hx_M with ⟨a, ha⟩
      have hx_L₁ : x.1 ∈ L₁ := by
        have := congr_arg Subtype.val ha
        simpa using this ▸ a.2
      have hx_alg : IsAlgebraic F₁ x.1 := by
        obtain ⟨P, hP_ne, hP_root⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F₁) x
        refine ⟨P, hP_ne, ?_⟩
        have h1 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F₁ F₂ Lbar) x P
        rw [hP_root, map_zero] at h1
        exact h1
      have hx_F₁ := hL₁_inf x.1 hx_L₁ hx_alg
      rw [IntermediateField.mem_bot] at hx_F₁ ⊢
      rcases hx_F₁ with ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩
    have hgi := IsGalois.galoisInsertionIntermediateFieldSubgroup (F := F₁) (E := F₂)
    have h1 : (IntermediateField.fixingSubgroup (IntermediateField.fixedField ρ.range)) =
        ρ.range :=
      hgi.l_u_eq ρ.range
    rw [hfix] at h1
    have hbot : IntermediateField.fixingSubgroup (⊥ : IntermediateField F₁ F₂) = ⊤ := by
      ext σ; simp
    rw [hbot] at h1
    exact h1.symm
  intro σ
  have hmem : σ ∈ ρ.range := hH_top ▸ Subgroup.mem_top σ
  rcases hmem with ⟨τ, hτ⟩
  refine ⟨τ, fun x ↦ ?_⟩
  have hcomm := AlgEquiv.restrictNormal_commutes (τ.restrictScalars F₁) F₂ x
  have hσ : (τ.restrictScalars F₁).restrictNormal F₂ x = σ x := congr_arg (fun e ↦ e x) hτ
  rw [hσ] at hcomm
  exact (congr_arg Subtype.val hcomm).symm

/-- Lift a polynomial `P ∈ S[x]` whose coefficients all lie in the image of an injective ring
homomorphism `ι : R →+* S` to a polynomial `P' ∈ R[x]` with `map ι P' = P`. -/
private lemma lift_mvPoly_of_injective
    {R S : Type*} [CommSemiring R] [CommSemiring S] (ι : R →+* S) (hι : Function.Injective ι)
    {n d : ℕ} {P : MvPolynomial (Fin n) S} (hP_ne : P ≠ 0) (hP_deg : P.totalDegree < d)
    (hP_mem : ∀ m, ∃ c : R, ι c = P.coeff m) :
    ∃ P' : MvPolynomial (Fin n) R,
      MvPolynomial.map ι P' = P ∧ P' ≠ 0 ∧ P'.totalDegree < d := by
  classical
  choose c hc using hP_mem
  let P' : MvPolynomial (Fin n) R := ∑ m ∈ P.support, MvPolynomial.monomial m (c m)
  have hmap : MvPolynomial.map ι P' = P := by
    ext m; rw [MvPolynomial.coeff_map]; dsimp [P']; rw [MvPolynomial.coeff_sum]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact hc m
      · intro s _ hsm
        rw [MvPolynomial.coeff_monomial]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hsm
      · intro h; exact absurd hm h
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      have h0 : ∑ s ∈ P.support, (MvPolynomial.monomial s (c s)).coeff m = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [MvPolynomial.coeff_monomial]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hs) hm
      rw [h0, map_zero]
  have hP'_ne : P' ≠ 0 := fun h0 ↦ hP_ne (by rw [← hmap, h0, map_zero])
  have hP'_deg : P'.totalDegree < d := by
    have hsupp : P'.support = P.support := by
      ext m; rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
      have h1 := congr_arg (fun q : MvPolynomial (Fin n) S ↦ q.coeff m) hmap
      rw [MvPolynomial.coeff_map] at h1; rw [← h1]
      exact (hι.ne_iff' (map_zero ι)).symm
    change P'.support.sup _ < d; rw [hsupp]; exact hP_deg
  exact ⟨P', hmap, hP'_ne, hP'_deg⟩

/-- Minimal-support Galois descent over an opaque Galois subextension `F₂ / F₁` inside `Lbar`. -/
private lemma exists_poly_over_base_of_galois
    {F₁ Lbar : Type*} [Field F₁] [Field Lbar] [Algebra F₁ Lbar]
    (L₁ F₂ : IntermediateField F₁ Lbar) [FiniteDimensional F₁ F₂] [IsGalois F₁ F₂]
    (hlift_gal : let M : IntermediateField L₁ Lbar := IntermediateField.adjoin L₁ (F₂ : Set Lbar)
      ∀ σ : F₂ ≃ₐ[F₁] F₂, ∃ τ : M ≃ₐ[L₁] M,
        ∀ x : F₂, (τ ⟨x.1, IntermediateField.subset_adjoin L₁ _ x.2⟩).1 = (σ x).1)
    {n d : ℕ} {y : Fin n → Lbar} (hy : ∀ i, y i ∈ L₁)
    {P₀' : MvPolynomial (Fin n) F₂} (hP₀'_ne : P₀' ≠ 0) (hP₀'_deg : P₀'.totalDegree < d)
    (hP₀'_root : MvPolynomial.eval y (MvPolynomial.map (algebraMap F₂ Lbar) P₀') = 0) :
    ∃ P₁ : MvPolynomial (Fin n) F₁,
      P₁ ≠ 0 ∧ P₁.totalDegree < d ∧
      MvPolynomial.eval y (MvPolynomial.map (algebraMap F₁ Lbar) P₁) = 0 := by
  classical
  have hex_P : ∃ k : ℕ, ∃ P : MvPolynomial (Fin n) F₂,
      P ≠ 0 ∧ P.totalDegree < d ∧
      MvPolynomial.eval y (MvPolynomial.map (algebraMap F₂ Lbar) P) = 0 ∧
      P.support.card = k :=
    ⟨P₀'.support.card, P₀', hP₀'_ne, hP₀'_deg, hP₀'_root, rfl⟩
  let k_min := Nat.find hex_P
  obtain ⟨P, hP_ne, hP_deg, hP_root, hP_card⟩ := Nat.find_spec hex_P
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hP_ne
  let c₀ : F₂ := P.coeff m₀
  have hc₀_ne : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  let Pn : MvPolynomial (Fin n) F₂ := MvPolynomial.C c₀⁻¹ * P
  have hPn_ne : Pn ≠ 0 := mul_ne_zero (MvPolynomial.C_ne_zero.mpr (inv_ne_zero hc₀_ne)) hP_ne
  have hPn_supp : Pn.support = P.support := by
    ext m
    simp [Pn, hc₀_ne]
  have hPn_deg : Pn.totalDegree < d := by
    change Pn.support.sup _ < d; rw [hPn_supp]; exact hP_deg
  have hPn_c0 : Pn.coeff m₀ = 1 := by
    simp [Pn, MvPolynomial.coeff_C_mul, c₀, inv_mul_cancel₀ hc₀_ne]
  have hPn_root : MvPolynomial.eval y (MvPolynomial.map (algebraMap F₂ Lbar) Pn) = 0 := by
    simp [Pn, hP_root]
  let M : IntermediateField L₁ Lbar := IntermediateField.adjoin L₁ (F₂ : Set Lbar)
  have hF₂_le_M : (F₂ : Set Lbar) ⊆ (M : Set Lbar) := IntermediateField.subset_adjoin L₁ _
  let _ : Algebra F₂ M :=
    (RingHom.codRestrict (algebraMap F₂ Lbar) M.toSubring fun x ↦ hF₂_le_M x.2).toAlgebra
  have hPn_fix : ∀ σ : F₂ ≃ₐ[F₁] F₂, MvPolynomial.map σ.toRingHom Pn = Pn := by
    intro σ
    obtain ⟨τ, hτ⟩ := hlift_gal σ
    have hσ_root : MvPolynomial.eval y
        (MvPolynomial.map (algebraMap F₂ Lbar) (MvPolynomial.map σ.toRingHom Pn)) = 0 := by
      let yM : Fin n → M := fun i ↦ algebraMap L₁ M ⟨y i, hy i⟩
      have hτ_yM : ∀ i, τ (yM i) = yM i := fun i ↦ τ.commutes _
      have hPn_M : MvPolynomial.eval yM (MvPolynomial.map (algebraMap F₂ M) Pn) = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, ← hPn_root, MvPolynomial.eval_map, MvPolynomial.eval_map]
        have h1 : ∀ q : MvPolynomial (Fin n) F₂,
            (MvPolynomial.eval₂ (algebraMap F₂ M) yM q).1 =
              MvPolynomial.eval₂ (algebraMap F₂ Lbar) y q := fun q ↦ by
          induction q using MvPolynomial.induction_on with
          | C c => simp; rfl
          | add a b ha hb => simp [ha, hb]
          | mul_X a j ha => simp [ha, yM]
        exact h1 Pn
      have hτ_eval := congr_arg τ hPn_M
      rw [map_zero, MvPolynomial.eval_map,
        show τ (MvPolynomial.eval₂ (algebraMap F₂ M) yM Pn) =
          τ.toRingHom (MvPolynomial.eval₂ (algebraMap F₂ M) yM Pn) from rfl,
        MvPolynomial.hom_eval₂,
        show τ.toRingHom.comp (algebraMap F₂ M) = (algebraMap F₂ M).comp σ.toRingHom from
          RingHom.ext fun x ↦ Subtype.ext (hτ x)] at hτ_eval
      have hτ_y : (fun i ↦ τ.toRingHom (yM i)) = yM := funext hτ_yM
      rw [hτ_y] at hτ_eval
      have h1 : ∀ q : MvPolynomial (Fin n) F₂,
          (MvPolynomial.eval₂ ((algebraMap F₂ M).comp σ.toRingHom) yM q).1 =
            MvPolynomial.eval y (MvPolynomial.map (algebraMap F₂ Lbar)
              (MvPolynomial.map σ.toRingHom q)) := fun q ↦ by
        rw [MvPolynomial.map_map, MvPolynomial.eval_map]
        induction q using MvPolynomial.induction_on with
        | C c => simp; rfl
        | add a b ha hb =>
          rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]; change _ + _ = _; rw [ha, hb]
        | mul_X a j ha =>
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
            MvPolynomial.eval₂_X]
          change _ * _ = _; rw [ha]; rfl
      rw [← h1 Pn, hτ_eval]; rfl
    by_contra hne
    set D := Pn - MvPolynomial.map σ.toRingHom Pn
    have hD_ne : D ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hD_sub : D.support ⊂ Pn.support := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨m₀, hPn_supp ▸ hm₀, ?_⟩
        rw [MvPolynomial.notMem_support_iff]
        dsimp only [D]
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_map, hPn_c0, map_one, sub_self]
      · intro m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_map] at hm
        rw [MvPolynomial.mem_support_iff]
        intro h0
        exact hm (by rw [h0, map_zero, sub_self])
    have hD_card : D.support.card < k_min := by
      have hlt := Finset.card_lt_card hD_sub
      rw [hPn_supp, hP_card] at hlt
      exact hlt
    have hD_deg : D.totalDegree < d :=
      (MvPolynomial.totalDegree_le_of_support_subset hD_sub.subset).trans_lt hPn_deg
    have hD_root : MvPolynomial.eval y (MvPolynomial.map (algebraMap F₂ Lbar) D) = 0 := by
      dsimp only [D]
      rw [map_sub, map_sub, hPn_root, hσ_root, sub_self]
    exact Nat.find_min hex_P hD_card ⟨D, hD_ne, hD_deg, hD_root, rfl⟩
  have hPn_in_F₁ : ∀ m, ∃ c : F₁, algebraMap F₁ F₂ c = Pn.coeff m := fun m ↦ by
    have hfix : Pn.coeff m ∈ IntermediateField.fixedField (⊤ : Subgroup (F₂ ≃ₐ[F₁] F₂)) := by
      intro ⟨σ, _⟩
      have := congr_arg (fun q : MvPolynomial (Fin n) F₂ ↦ q.coeff m) (hPn_fix σ)
      simpa [MvPolynomial.coeff_map] using this
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
    exact hfix
  obtain ⟨P₁, hP₁_map, hP₁_ne, hP₁_deg⟩ :=
    lift_mvPoly_of_injective (algebraMap F₁ F₂) (algebraMap F₁ F₂).injective
      hPn_ne hPn_deg hPn_in_F₁
  have hP₁_root : MvPolynomial.eval y (MvPolynomial.map (algebraMap F₁ Lbar) P₁) = 0 := by
    have hcomp : algebraMap F₁ Lbar = (algebraMap F₂ Lbar).comp (algebraMap F₁ F₂) := rfl
    rw [hcomp, ← MvPolynomial.map_map, hP₁_map, hPn_root]
  exact ⟨P₁, hP₁_ne, hP₁_deg, hP₁_root⟩

/-- Helper taking an opaque separable polynomial `q_split` whose roots contain all coefficients of
`P₀`, avoiding `whnf` unfolding of `q_split`. -/
private lemma exists_poly_over_base_of_splitting_poly
    {F₁ Lbar : Type*} [Field F₁] [PerfectField F₁] [Field Lbar]
    [Algebra F₁ Lbar] [IsAlgClosed Lbar]
    (L₁ : IntermediateField F₁ Lbar)
    (hL₁_inf : ∀ z ∈ L₁, IsAlgebraic F₁ z → z ∈ (⊥ : IntermediateField F₁ Lbar))
    {n d : ℕ} {y : Fin n → Lbar} (hy : ∀ i, y i ∈ L₁)
    {P₀ : MvPolynomial (Fin n) Lbar} (hP₀_ne : P₀ ≠ 0) (hP₀_deg : P₀.totalDegree < d)
    (hP₀_root : MvPolynomial.eval y P₀ = 0)
    (q_split : Polynomial F₁) (hq_sep : q_split.Separable)
    (hP₀_in : ∀ m, P₀.coeff m ∈ IntermediateField.adjoin F₁ (q_split.rootSet Lbar)) :
    ∃ P₁ : MvPolynomial (Fin n) F₁,
      P₁ ≠ 0 ∧ P₁.totalDegree < d ∧
      MvPolynomial.eval y (MvPolynomial.map (algebraMap F₁ Lbar) P₁) = 0 := by
  let F₂ : IntermediateField F₁ Lbar := IntermediateField.adjoin F₁ (q_split.rootSet Lbar)
  have hsf_F₂ : Polynomial.IsSplittingField F₁ F₂ q_split :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional F₁ F₂ := Polynomial.IsSplittingField.finiteDimensional F₂ q_split
  have : Normal F₁ F₂ := Normal.of_isSplittingField q_split
  have : Algebra.IsSeparable F₁ F₂ := ⟨fun x ↦
    PerfectField.separable_of_irreducible
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))⟩
  have : IsGalois F₁ F₂ := ⟨⟩
  obtain ⟨P₀', hmap, hP₀'_ne, hP₀'_deg⟩ :=
    lift_mvPoly_of_injective (algebraMap F₂ Lbar) (algebraMap F₂ Lbar).injective
      hP₀_ne hP₀_deg (fun m ↦ ⟨⟨P₀.coeff m, hP₀_in m⟩, rfl⟩)
  exact exists_poly_over_base_of_galois L₁ F₂
    (exists_galois_lift_of_trivial_inter L₁ F₂ hq_sep hsf_F₂ hL₁_inf)
    hy hP₀'_ne hP₀'_deg (hmap.symm ▸ hP₀_root)

/-- Galois-descent step over a perfect base field `F₁ ⊆ Lbar`: any nonzero `P₀ ∈ Lbar[x]` of
degree `< d` algebraic over `F₁` vanishing at `y ∈ L^n` descends to `F₁[x]`. -/
private lemma exists_poly_over_base_of_eval_zero_algClosed
    {F₁ L Lbar : Type*} [Field F₁] [PerfectField F₁] [Field L] [Field Lbar]
    [Algebra F₁ Lbar] [Algebra L Lbar] [IsAlgClosed Lbar]
    (hL₁_inf : ∀ z ∈ IntermediateField.adjoin F₁ (Set.range (algebraMap L Lbar)),
      IsAlgebraic F₁ z → z ∈ (⊥ : IntermediateField F₁ Lbar))
    {n d : ℕ} {y : Fin n → Lbar} (hy : ∀ i, y i ∈ Set.range (algebraMap L Lbar))
    {P₀ : MvPolynomial (Fin n) Lbar} (hP₀_ne : P₀ ≠ 0) (hP₀_deg : P₀.totalDegree < d)
    (hP₀_root : MvPolynomial.eval y P₀ = 0) (hP₀_alg : ∀ m, IsAlgebraic F₁ (P₀.coeff m)) :
    ∃ P₁ : MvPolynomial (Fin n) F₁,
      P₁ ≠ 0 ∧ P₁.totalDegree < d ∧
      MvPolynomial.eval y (MvPolynomial.map (algebraMap F₁ Lbar) P₁) = 0 := by
  classical
  let minpolys : Finset (Polynomial F₁) :=
    (P₀.support.image (fun m ↦ P₀.coeff m)).image (fun c ↦ minpoly F₁ c)
  have hmp_prop : ∀ r ∈ minpolys, r.Monic ∧ Irreducible r := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨m, _, rfl⟩
    exact ⟨minpoly.monic (hP₀_alg m).isIntegral, minpoly.irreducible (hP₀_alg m).isIntegral⟩
  let q_split : Polynomial F₁ := ∏ r ∈ minpolys, r
  have hq_sep : q_split.Separable := by
    have hprod_sep : ∀ s : Finset (Polynomial F₁),
        (∀ r ∈ s, r.Monic ∧ Irreducible r) → (∏ r ∈ s, r).Separable := fun s hs ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ⟨ham, hairr⟩ := hs a (Finset.mem_insert_self a s)
        refine (PerfectField.separable_of_irreducible hairr).mul
          (ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)) (IsCoprime.prod_right fun r hr ↦ ?_)
        have ⟨hrm, hrirr⟩ := hs r (Finset.mem_insert_of_mem hr)
        exact hairr.coprime_iff_not_dvd.mpr fun hdvd ↦ ha
          ((Polynomial.eq_of_monic_of_associated ham hrm (hairr.associated_of_dvd hrirr hdvd)) ▸ hr)
    exact hprod_sep minpolys hmp_prop
  have hP₀_in : ∀ m, P₀.coeff m ∈ IntermediateField.adjoin F₁ (q_split.rootSet Lbar) := fun m ↦ by
    by_cases hm : m ∈ P₀.support
    · apply IntermediateField.subset_adjoin
      rw [Polynomial.mem_rootSet_of_ne hq_sep.ne_zero]
      obtain ⟨w, hw⟩ : minpoly F₁ (P₀.coeff m) ∣ q_split :=
        Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hm))
      rw [hw, map_mul, minpoly.aeval, zero_mul]
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact zero_mem _
  exact exists_poly_over_base_of_splitting_poly
    (IntermediateField.adjoin F₁ (Set.range (algebraMap L Lbar))) hL₁_inf
    (fun i ↦ IntermediateField.subset_adjoin F₁ _ (hy i))
    hP₀_ne hP₀_deg hP₀_root q_split hq_sep hP₀_in

/-- The purely inseparable closure of a base field `Kf` inside an extension `Lbar` of prime
characteristic `p`: all `z ∈ Lbar` with `z ^ (p ^ e) ∈ Set.range (algebraMap Kf Lbar)`. -/
private noncomputable def purelyInsepClosure
    (Kf Lbar : Type*) [Field Kf] [Field Lbar] [Algebra Kf Lbar]
    (p : ℕ) [Fact p.Prime] [CharP Lbar p] : IntermediateField Kf Lbar where
  carrier := {z : Lbar | ∃ e : ℕ, z ^ (p ^ e) ∈ Set.range (algebraMap Kf Lbar)}
  mul_mem' := by
    rintro a b ⟨e₁, x₁, hx₁⟩ ⟨e₂, x₂, hx₂⟩
    refine ⟨e₁ + e₂, x₁ ^ (p ^ e₂) * x₂ ^ (p ^ e₁), ?_⟩
    rw [mul_pow, map_mul, map_pow, map_pow, hx₁, hx₂, ← pow_mul, ← pow_mul, pow_add,
      mul_comm (p ^ e₂) (p ^ e₁)]
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨e₁, x₁, hx₁⟩ ⟨e₂, x₂, hx₂⟩
    refine ⟨e₁ + e₂, x₁ ^ (p ^ e₂) + x₂ ^ (p ^ e₁), ?_⟩
    have hadd : (a + b) ^ (p ^ (e₁ + e₂)) = a ^ (p ^ (e₁ + e₂)) + b ^ (p ^ (e₁ + e₂)) := by
      rw [add_pow_char_pow]
    rw [hadd, map_add, map_pow, map_pow, hx₁, hx₂, ← pow_mul, ← pow_mul, pow_add,
      mul_comm (p ^ e₂) (p ^ e₁)]
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' := fun x ↦ ⟨0, x, by simp⟩
  inv_mem' := by
    rintro a ⟨e, x, hx⟩
    refine ⟨e, x⁻¹, ?_⟩
    rw [inv_pow, map_inv₀, hx]

/-- No nontrivial `K(f)`-linear relation holds among monomials of total degree `< deg f`. -/
private lemma not_exists_Kf_linear_rel_of_lt_totalDegree {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (hf : 1 ≤ f.totalDegree)
    {s : Finset (Fin n →₀ ℕ)} (hs_deg : ∀ m ∈ s, m.sum (fun _ e ↦ e) < f.totalDegree)
    (dKf : (Fin n →₀ ℕ) → IntermediateField.adjoin K
      {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f})
    {m_nz : Fin n →₀ ℕ} (hm_nz : m_nz ∈ s) (hd_nz : dKf m_nz ≠ 0)
    (hsum_Kf : ∑ m ∈ s, (dKf m).1 * (m.prod fun i e ↦
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (MvPolynomial.X i)) ^ e) = 0) : False := by
  classical
  let R := MvPolynomial (Fin n) K
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  have hfrac_d : ∀ m, ∃ A B : Polynomial K, B ≠ 0 ∧
      (dKf m).1 = Polynomial.aeval (ι f) A / Polynomial.aeval (ι f) B := fun m ↦ by
    have hmem := (dKf m).2
    rw [IntermediateField.mem_adjoin_simple_iff] at hmem
    rcases hmem with ⟨A, B, hAB⟩
    by_cases hB0 : B = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hB0, map_zero, div_zero] at hAB; simp [hAB]
    · exact ⟨A, B, hB0, hAB⟩
  choose A B hB_ne hAB using hfrac_d
  let Ball : Polynomial K := ∏ m ∈ s, B m
  let C_m : (Fin n →₀ ℕ) → Polynomial K := fun m ↦ A m * ∏ r ∈ s.erase m, B r
  have hC_nz : C_m m_nz ≠ 0 := by
    have hA_nz : A m_nz ≠ 0 := by
      intro h0
      apply hd_nz
      apply Subtype.ext
      rw [hAB m_nz, h0, map_zero, zero_div]; rfl
    exact mul_ne_zero hA_nz (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hB_ne r)
  let Q_t : Polynomial R := ∑ m ∈ s,
    (C_m m).map MvPolynomial.C * Polynomial.C (MvPolynomial.monomial m 1)
  have hQt_eval : Q_t.eval f = 0 := by
    apply IsFractionRing.injective R L
    rw [map_zero]
    have h1 : ∀ w : Polynomial K, ι (Polynomial.aeval f w) = Polynomial.aeval (ι f) w :=
      fun w ↦ (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) f w).symm
    have hev : ι (Q_t.eval f) = Polynomial.aeval (ι f) Ball *
        ∑ m ∈ s, (dKf m).1 * (m.prod fun i e ↦ (ι (MvPolynomial.X i)) ^ e) := by
      dsimp [Q_t]
      change ι (Polynomial.evalRingHom f _) = _
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      change ι (((C_m m).map MvPolynomial.C *
        Polynomial.C (MvPolynomial.monomial m 1)).eval f) = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
        show Polynomial.eval₂ MvPolynomial.C f (C_m m) = Polynomial.aeval f (C_m m) from rfl,
        map_mul, h1]
      have hmon : ι (MvPolynomial.monomial m (1 : K)) =
          m.prod fun i e ↦ (ι (MvPolynomial.X i)) ^ e := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd]
        refine Finsupp.prod_congr fun i _ ↦ map_pow _ _ _
      rw [hmon, hAB m]
      have hBm_ne : Polynomial.aeval (ι f) (B m) ≠ 0 := by
        rw [← h1]
        exact fun h ↦ aeval_ne_zero_of_one_le_totalDegree hf (hB_ne m)
          (IsFractionRing.injective R L (by simpa [ι] using h))
      have hBsplit : Ball = B m * ∏ r ∈ s.erase m, B r := (Finset.mul_prod_erase _ _ hm).symm
      dsimp [C_m]
      rw [hBsplit, map_mul, map_mul]
      field_simp [hBm_ne]
    rw [hev, hsum_Kf, mul_zero]
  have hQt_ne : Q_t ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j, (C_m m_nz).coeff j ≠ 0 := by
      by_contra h; push Not at h; exact hC_nz (by ext j; simpa using h j)
    intro h0
    have hcoeff0 : (Q_t.coeff j₀).coeff m_nz = 0 := by rw [h0, Polynomial.coeff_zero]; rfl
    have hcoeff_eq : (Q_t.coeff j₀).coeff m_nz = (C_m m_nz).coeff j₀ := by
      have hsum_c : Q_t.coeff j₀ = ∑ m ∈ s,
          ((C_m m).map MvPolynomial.C * Polynomial.C (MvPolynomial.monomial m 1)).coeff j₀ :=
        map_sum (Polynomial.lcoeff R j₀) _ _
      rw [hsum_c, MvPolynomial.coeff_sum, Finset.sum_eq_single m_nz]
      · rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      · intro m _ hne
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · intro h; exact absurd hm_nz h
    exact hj₀ (hcoeff_eq.symm.trans hcoeff0)
  have hQt_deg : ∀ j, (Q_t.coeff j).totalDegree < f.totalDegree := fun j ↦ by
    have hsum_c : Q_t.coeff j = ∑ m ∈ s, MvPolynomial.monomial m ((C_m m).coeff j) := by
      have h1 : Q_t.coeff j = ∑ m ∈ s,
          ((C_m m).map MvPolynomial.C * Polynomial.C (MvPolynomial.monomial m 1)).coeff j :=
        map_sum (Polynomial.lcoeff R j) _ _
      rw [h1]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, MvPolynomial.C_mul_monomial, mul_one]
    rw [hsum_c]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by omega : 0 < f.totalDegree)]
    intro m hm
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans_lt (hs_deg m hm)
  obtain ⟨W, hW⟩ := Polynomial.dvd_iff_isRoot.mpr hQt_eval
  have hW_ne : W ≠ 0 := fun h0 ↦ hQt_ne (by rw [hW, h0, mul_zero])
  set k_tr := W.natTrailingDegree
  have hWk_ne : W.coeff k_tr ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hW_ne
  have hQt_ktr : Q_t.coeff k_tr = -(f * W.coeff k_tr) := by
    rw [hW, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hX_ktr : (Polynomial.X * W).coeff k_tr = 0 := by
      rcases hk_tr : k_tr with _ | k'
      · simp
      · rw [Polynomial.coeff_X_mul]
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rw [hX_ktr, zero_sub]
  have hdeg_ge : f.totalDegree ≤ (Q_t.coeff k_tr).totalDegree := by
    rw [hQt_ktr, MvPolynomial.totalDegree_neg,
      MvPolynomial.totalDegree_mul_of_isDomain (fun h0 ↦ by simp [h0] at hf) hWk_ne]
    omega
  exact absurd (hQt_deg k_tr) (not_lt.mpr hdeg_ge)

/-- Over an algebraically closed field `K`, a non-constant polynomial `f ∈ K[x]` is indecomposable
if and only if `f - t ∈ AlgebraicClosure (RatFunc K) [x]` is irreducible
(`lem:indec2irred`, algebraically closed case). -/
theorem lem_indec2irred_algClosed {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (hf : 1 ≤ f.totalDegree) :
    IsIndecomposable f ↔ Irreducible (subTransc f) := by
  classical
  constructor
  · -- (⇒) `f` indecomposable implies `f - t` irreducible over `AlgebraicClosure (RatFunc K)`.
    intro hind
    by_contra hnot_irr
    have hsub_deg : (subTransc f).totalDegree = f.totalDegree := by
      have hmap_deg : (MvPolynomial.map (toRatFuncAlgClosure K) f).totalDegree = f.totalDegree := by
        have hsupp : (MvPolynomial.map (toRatFuncAlgClosure K) f).support = f.support := by
          ext m
          simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
        unfold MvPolynomial.totalDegree
        rw [hsupp]
      have hlt : (MvPolynomial.C
          (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X) :
            MvPolynomial (Fin n) (AlgebraicClosure (RatFunc K))).totalDegree <
          (MvPolynomial.map (toRatFuncAlgClosure K) f).totalDegree := by
        rw [MvPolynomial.totalDegree_C, hmap_deg]; omega
      have hsub_eq : subTransc f = MvPolynomial.map (toRatFuncAlgClosure K) f +
          -(MvPolynomial.C (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X)) :=
        sub_eq_add_neg _ _
      rw [hsub_eq, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
        (by rw [MvPolynomial.totalDegree_neg]; exact hlt), hmap_deg]
    have hsub_not_unit : ¬ IsUnit (subTransc f) := by
      intro hu
      have := (isUnit_mvPolynomial_iff.mp hu).2
      omega
    have hsub_ne : subTransc f ≠ 0 := by
      intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hsub_deg; omega
    -- Extract a nontrivial factorization `subTransc f = A * B` with `1 ≤ deg A, deg B < deg f`.
    obtain ⟨A, B, hAB, hA_nu, hB_nu⟩ :
        ∃ A B : MvPolynomial (Fin n) (AlgebraicClosure (RatFunc K)),
          subTransc f = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
      by_contra hall
      push Not at hall
      exact hnot_irr ⟨hsub_not_unit, fun A B h ↦ by
        by_contra hnu; push Not at hnu; exact hnu.2 (hall A B h hnu.1)⟩
    have hA_ne : A ≠ 0 := fun h0 ↦ hsub_ne (by rw [hAB, h0, zero_mul])
    have hB_ne : B ≠ 0 := fun h0 ↦ hsub_ne (by rw [hAB, h0, mul_zero])
    have hA_pos : 1 ≤ A.totalDegree := by
      by_contra h0; exact hA_nu (isUnit_mvPolynomial_iff.mpr ⟨hA_ne, by omega⟩)
    have hB_pos : 1 ≤ B.totalDegree := by
      by_contra h0; exact hB_nu (isUnit_mvPolynomial_iff.mpr ⟨hB_ne, by omega⟩)
    have hAB_deg : A.totalDegree + B.totalDegree = f.totalDegree := by
      rw [← hsub_deg, hAB, MvPolynomial.totalDegree_mul_of_isDomain hA_ne hB_ne]
    -- Embed `AlgebraicClosure (RatFunc K) ↪ AlgebraicClosure L` sending `t ↦ f`.
    let R := MvPolynomial (Fin n) K
    let L := FractionRing R
    let ι : R →+* L := algebraMap R L
    let Lbar := AlgebraicClosure L
    let φ_poly : Polynomial K →ₐ[K] L :=
      (IsScalarTower.toAlgHom K R L).comp (Polynomial.aeval f)
    have hφ_inj : Function.Injective φ_poly :=
      (IsFractionRing.injective R L).comp (aeval_injective_of_one_le_totalDegree hf)
    let φ : RatFunc K →ₐ[K] L := RatFunc.liftAlgHom φ_poly
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hφ_inj)
    let _ : Algebra (RatFunc K) Lbar :=
      ((algebraMap L Lbar).comp φ.toRingHom).toAlgebra
    let bar_ι : AlgebraicClosure (RatFunc K) →+* Lbar :=
      (IsAlgClosed.lift (R := RatFunc K) (S := AlgebraicClosure (RatFunc K)) (M := Lbar)).toRingHom
    have hbar_comp : bar_ι.comp (toRatFuncAlgClosure K) =
        (algebraMap L Lbar).comp (algebraMap K L) := by
      ext c
      change bar_ι (algebraMap (RatFunc K) _ (algebraMap K (RatFunc K) c)) =
        algebraMap L Lbar (algebraMap K L c)
      have hcomm : bar_ι (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))
          (algebraMap K (RatFunc K) c)) = algebraMap L Lbar (φ (algebraMap K (RatFunc K) c)) :=
        AlgHom.commutes (IsAlgClosed.lift (R := RatFunc K)
          (S := AlgebraicClosure (RatFunc K)) (M := Lbar)) (algebraMap K (RatFunc K) c)
      rw [hcomm, φ.commutes]
    have hbar_t : bar_ι (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X) =
        algebraMap L Lbar (ι f) := by
      have hcomm : bar_ι (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X) =
          algebraMap L Lbar (φ RatFunc.X) :=
        AlgHom.commutes (IsAlgClosed.lift (R := RatFunc K)
          (S := AlgebraicClosure (RatFunc K)) (M := Lbar)) (RatFunc.X : RatFunc K)
      have hφX : φ RatFunc.X = ι f := by
        have h1 : (RatFunc.X : RatFunc K) = algebraMap (Polynomial K) (RatFunc K) Polynomial.X /
            algebraMap (Polynomial K) (RatFunc K) 1 := by
          rw [map_one, div_one]; rfl
        rw [h1, RatFunc.liftAlgHom_apply_div]
        simp [φ_poly, ι]
      rw [hcomm, hφX]
    -- Evaluate at the generic point `y i = X i ∈ L ⊆ Lbar`: one of `bar_ι A`, `bar_ι B` vanishes!
    let y : Fin n → Lbar := fun i ↦ algebraMap L Lbar (ι (MvPolynomial.X i))
    have hev_sub : MvPolynomial.eval y (MvPolynomial.map bar_ι (subTransc f)) = 0 := by
      rw [subTransc_eq_map_sub_C, map_sub, MvPolynomial.map_map, hbar_comp, MvPolynomial.map_C,
        hbar_t, map_sub, MvPolynomial.eval_C]
      have hf_y : MvPolynomial.eval y
          (MvPolynomial.map ((algebraMap L Lbar).comp (algebraMap K L)) f) =
          algebraMap L Lbar (ι f) := by
        rw [MvPolynomial.eval_map]
        have h1 : ∀ p : MvPolynomial (Fin n) K,
            MvPolynomial.eval₂ ((algebraMap L Lbar).comp (algebraMap K L)) y p =
              ((algebraMap L Lbar).comp ι) p := fun p ↦ by
          induction p using MvPolynomial.induction_on with
          | C c =>
            rw [MvPolynomial.eval₂_C]
            change algebraMap L Lbar (algebraMap K L c) = algebraMap L Lbar (ι (MvPolynomial.C c))
            congr 1
          | add p q hp hq =>
            rw [MvPolynomial.eval₂_add, map_add, hp, hq]
          | mul_X p j hp =>
            rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hp]; rfl
        exact h1 f
      rw [hf_y, sub_self]
    rw [hAB, map_mul, map_mul] at hev_sub
    -- Define `F₀ = K(f) ⊆ L` embedded in `Lbar`, and its purely inseparable closure `F₁ ⊆ Lbar`.
    set Kf := IntermediateField.adjoin K {ι f}
    have hbar_alg_Kf : ∀ z : AlgebraicClosure (RatFunc K), IsAlgebraic Kf (bar_ι z) := fun z ↦ by
      have hz_alg : IsAlgebraic (RatFunc K) z := Algebra.IsAlgebraic.isAlgebraic z
      rcases hz_alg with ⟨P, hP_ne, hP_root⟩
      have hφ_in_Kf : ∀ r : RatFunc K, φ r ∈ Kf := fun r ↦ by
        rw [← RatFunc.num_div_denom r, RatFunc.liftAlgHom_apply_div,
          IntermediateField.mem_adjoin_simple_iff]
        refine ⟨r.num, r.denom, ?_⟩
        have h1 : ∀ w : Polynomial K, φ_poly w = Polynomial.aeval (ι f) w :=
          fun w ↦ (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) f w).symm
        rw [h1, h1]
      let φ' : RatFunc K →+* Kf :=
        { toFun := fun r ↦ ⟨φ r, hφ_in_Kf r⟩
          map_one' := Subtype.ext (map_one φ)
          map_mul' := fun a b ↦ Subtype.ext (map_mul φ a b)
          map_zero' := Subtype.ext (map_zero φ)
          map_add' := fun a b ↦ Subtype.ext (map_add φ a b) }
      have hφ'_inj : Function.Injective φ' :=
        fun a b h ↦ φ.toRingHom.injective (congr_arg Subtype.val h)
      refine ⟨P.map φ', (Polynomial.map_ne_zero_iff hφ'_inj).mpr hP_ne, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap Kf Lbar).comp φ' = bar_ι.comp (algebraMap (RatFunc K) _) := by
        ext r
        change algebraMap L Lbar (φ r) = bar_ι (algebraMap (RatFunc K) _ r)
        exact (AlgHom.commutes (IsAlgClosed.lift (R := RatFunc K)
          (S := AlgebraicClosure (RatFunc K)) (M := Lbar)) r).symm
      rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hP_root, map_zero]
    -- Choose `P₀ ∈ {bar_ι A, bar_ι B}` vanishing at `y`, with `P₀ ≠ 0`, `deg P₀ < deg f`, coeffs
    -- algebraic over `Kf`.
    obtain ⟨P₀, hP₀_ne, hP₀_deg, hP₀_root, hP₀_alg⟩ :
        ∃ P₀ : MvPolynomial (Fin n) Lbar,
          P₀ ≠ 0 ∧ P₀.totalDegree < f.totalDegree ∧ MvPolynomial.eval y P₀ = 0 ∧
          ∀ m, IsAlgebraic Kf (P₀.coeff m) := by
      rcases mul_eq_zero.mp hev_sub with hA0 | hB0
      · refine ⟨MvPolynomial.map bar_ι A, ?_, ?_, hA0, fun m ↦ ?_⟩
        · intro h0
          exact hA_ne (MvPolynomial.map_injective bar_ι bar_ι.injective (by simpa using h0))
        · have hle : (MvPolynomial.map bar_ι A).totalDegree ≤ A.totalDegree :=
            Finset.sup_mono (MvPolynomial.support_map_subset bar_ι A)
          omega
        · rw [MvPolynomial.coeff_map]; exact hbar_alg_Kf _
      · refine ⟨MvPolynomial.map bar_ι B, ?_, ?_, hB0, fun m ↦ ?_⟩
        · intro h0
          exact hB_ne (MvPolynomial.map_injective bar_ι bar_ι.injective (by simpa using h0))
        · have hle : (MvPolynomial.map bar_ι B).totalDegree ≤ B.totalDegree :=
            Finset.sup_mono (MvPolynomial.support_map_subset bar_ι B)
          omega
        · rw [MvPolynomial.coeff_map]; exact hbar_alg_Kf _
    -- Split by characteristic (`p = 0` vs `p.Prime`) so `F₁` has no `if` expression.
    obtain ⟨p, hp⟩ := CharP.exists K
    have : CharP Lbar p := charP_of_injective_ringHom
      ((algebraMap L Lbar).comp (algebraMap K L)).injective p
    by_cases hp0 : p = 0
    · -- Characteristic `0`: `Kf` is already perfect, so descend directly to `Kf`!
      subst hp0
      have : CharZero K := CharP.charP_to_charZero K
      have : CharZero Kf := charZero_of_injective_algebraMap (algebraMap K Kf).injective
      have hL₁_inf : ∀ z ∈ IntermediateField.adjoin Kf (Set.range (algebraMap L Lbar)),
          IsAlgebraic Kf z → z ∈ (⊥ : IntermediateField Kf Lbar) := by
        intro z hz_L₁ hz_alg
        obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz_L₁
        have hsub : ∀ w ∈ Algebra.adjoin Kf (Set.range (algebraMap L Lbar)),
            w ∈ Set.range (algebraMap L Lbar) := fun w hw ↦
          Algebra.adjoin_induction (fun _ h ↦ h) (fun c ↦ ⟨c.1, rfl⟩)
            (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩)
            (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by rw [map_mul, ha, hb]⟩) hw
        obtain ⟨a, ha⟩ := hsub r hr
        obtain ⟨b, hb⟩ := hsub s hs
        set w : L := a / b
        have hw : r / s = algebraMap L Lbar w := by rw [← ha, ← hb, ← map_div₀]
        have hw_alg_Kf : IsAlgebraic Kf w := by
          rw [hw] at hz_alg
          rcases hz_alg with ⟨Q, hQ_ne, hQ_root⟩
          refine ⟨Q, hQ_ne, (algebraMap L Lbar).injective ?_⟩
          rw [map_zero]
          change (IsScalarTower.toAlgHom Kf L Lbar) _ = 0
          rw [← Polynomial.aeval_algHom_apply]
          exact hQ_root
        have hw_mem_Kf : w ∈ Kf := by
          by_contra hnot
          exact hind.2 (isDecomposable_of_exists_algebraic_not_mem hf hw_alg_Kf hnot)
        rw [IntermediateField.mem_bot]
        exact ⟨⟨w, hw_mem_Kf⟩, hw.symm⟩
      obtain ⟨P₁, hP₁_ne, hP₁_deg, hP₁_root⟩ :=
        exists_poly_over_base_of_eval_zero_algClosed (F₁ := Kf) (L := L) hL₁_inf
          (fun i ↦ ⟨ι (MvPolynomial.X i), rfl⟩) hP₀_ne hP₀_deg hP₀_root hP₀_alg
      have hsum_Kf : ∑ m ∈ P₁.support, (P₁.coeff m).1 *
          (m.prod fun i e ↦ (ι (MvPolynomial.X i)) ^ e) = 0 := by
        apply (algebraMap L Lbar).injective
        rw [map_zero, map_sum]
        have h1 := hP₁_root
        rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_mul, map_finsuppProd]
        congr 1
        refine Finsupp.prod_congr fun i _ ↦ map_pow _ _ _
      obtain ⟨m_nz, hm_nz⟩ := MvPolynomial.support_nonempty.mpr hP₁_ne
      exact not_exists_Kf_linear_rel_of_lt_totalDegree hf
        (fun m hm ↦ (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hm).trans_lt
          hP₁_deg)
        P₁.coeff hm_nz (MvPolynomial.mem_support_iff.mp hm_nz) hsum_Kf
    · -- Prime characteristic `p > 0`: let `F₁` be the purely inseparable closure of `Kf` in `Lbar`.
      have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp0
      have : Fact p.Prime := ⟨hprime⟩
      let F₁ : IntermediateField Kf Lbar := purelyInsepClosure Kf Lbar p
      have : CharP F₁ p := charP_of_injective_ringHom
        ((algebraMap Kf F₁).comp (algebraMap K Kf)).injective p
      have : ExpChar F₁ p := ExpChar.prime hprime
      have : PerfectRing F₁ p := ⟨⟨frobenius_inj F₁ p, fun z ↦ by
        have hdeg : (Polynomial.X ^ p - Polynomial.C z.1 : Polynomial Lbar).degree ≠ 0 := by
          have h1 : (Polynomial.X ^ p - Polynomial.C z.1 : Polynomial Lbar).natDegree = p := by
            rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
          have hne : (Polynomial.X ^ p - Polynomial.C z.1 : Polynomial Lbar) ≠ 0 := by
            intro h0; rw [h0, Polynomial.natDegree_zero] at h1; exact hp0 h1.symm
          rw [Polynomial.degree_eq_natDegree hne, h1]
          exact_mod_cast hp0
        obtain ⟨w, hw⟩ := IsAlgClosed.exists_root _ hdeg
        have hwp : w ^ p = z.1 := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hw)
        have hw_mem : w ∈ F₁ := by
          rcases z.2 with ⟨e, x, hx⟩
          refine ⟨e + 1, x, ?_⟩
          rw [pow_succ', pow_mul, hwp, hx]
        exact ⟨⟨w, hw_mem⟩, Subtype.ext hwp⟩⟩⟩
      have hF₁_perf : PerfectField F₁ := PerfectRing.toPerfectField F₁ p
      have hder : ∃ k : Fin n, MvPolynomial.pderiv k f ≠ 0 :=
        (exists_pderiv_ne_zero_or_isDecomposable hf).resolve_right hind.2
      rcases hder with ⟨k, hk⟩
      have hLD_F₁ : ∀ (s : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → F₁),
          (∃ m ∈ s, c m ≠ 0) →
          (∑ m ∈ s, (c m).1 * (m.prod fun i e ↦ y i ^ e)) = 0 →
          ∃ d : (Fin n →₀ ℕ) → Kf, (∃ m ∈ s, d m ≠ 0) ∧
            (∑ m ∈ s, (d m).1 * (m.prod fun i e ↦ (ι (MvPolynomial.X i)) ^ e)) = 0 := by
        intro s c hc_ne hsum
        choose e_fn he_fn using fun m : s ↦ (c m.1).2
        let E_max : ℕ := s.attach.sup e_fn
        have hpow_Kf : ∀ m ∈ s, ∃ d : Kf, algebraMap Kf Lbar d = (c m).1 ^ (p ^ E_max) := by
          intro m hm
          obtain ⟨x, hx⟩ := he_fn ⟨m, hm⟩
          have hle : e_fn ⟨m, hm⟩ ≤ E_max := Finset.le_sup (Finset.mem_attach s ⟨m, hm⟩)
          refine ⟨x ^ (p ^ (E_max - e_fn ⟨m, hm⟩)), ?_⟩
          rw [map_pow, hx, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
        choose d hd using fun m : s ↦ hpow_Kf m.1 m.2
        have hpow_sum : ∑ m : s,
          (d m).1 * (m.1.prod fun i e ↦ (ι (MvPolynomial.X i)) ^ e) ^ (p ^ E_max) = 0 := by
          apply (algebraMap L Lbar).injective
          rw [map_zero, map_sum]
          have h0 : (∑ m ∈ s, (c m).1 * (m.prod fun i e ↦ y i ^ e)) ^ (p ^ E_max) = 0 := by
            rw [hsum, zero_pow (pow_ne_zero E_max hprime.ne_zero)]
          have hfrob : (∑ m ∈ s, (c m).1 * (m.prod fun i e ↦ y i ^ e)) ^ (p ^ E_max) =
              ∑ m ∈ s, (c m).1 ^ (p ^ E_max) * (m.prod fun i e ↦ y i ^ e) ^ (p ^ E_max) := by
            have h1 := map_sum (iterateFrobenius Lbar p E_max)
              (fun m ↦ (c m).1 * (m.prod fun i e ↦ y i ^ e)) s
            simpa only [iterateFrobenius_def, map_mul] using h1
          rw [hfrob, ← Finset.sum_coe_sort s] at h0
          rw [← h0]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_mul, ← hd m, map_pow, map_finsuppProd]
          congr 1
          congr 1
          refine Finsupp.prod_congr fun i _ ↦ ?_
          exact map_pow _ _ _
        have hnot_li : ¬ LinearIndependent Kf
            (fun m : s ↦ m.1.prod fun i e ↦ (ι (MvPolynomial.X i)) ^ e) := by
          intro hli
          have hli_pow : ∀ t : ℕ, LinearIndependent Kf
              (fun m : s ↦ (m.1.prod fun i e ↦ (ι (MvPolynomial.X i)) ^ e) ^ (p ^ t)) := by
            intro t
            induction t with
            | zero => simpa using hli
            | succ t iht =>
              have heq := (Fintype.equivFin s)
              have h1 := linearIndependent_pow_prime_of_pderiv_ne_zero hprime hf hk
                (Fintype.card s) (fun j ↦ ((heq.symm j).1.prod fun i e ↦
                  (ι (MvPolynomial.X i)) ^ e) ^ (p ^ t)) (iht.comp heq.symm heq.symm.injective)
              have h2 := h1.comp heq heq.injective
              convert h2 using 1
              ext m
              simp only [Function.comp_apply, Equiv.symm_apply_apply, pow_succ, pow_mul]
          have hd0 := (Fintype.linearIndependent_iff.mp (hli_pow E_max)) d (by
            change ∑ m : s, (d m).1 * _ = 0
            exact hpow_sum)
          rcases hc_ne with ⟨m₀, hm₀, hcm₀⟩
          have h0 := hd0 ⟨m₀, hm₀⟩
          have hc_pow0 : (c m₀).1 ^ (p ^ E_max) = 0 := by rw [← hd ⟨m₀, hm₀⟩, h0, map_zero]
          exact hcm₀ (Subtype.ext (eq_zero_of_pow_eq_zero hc_pow0))
        rw [Fintype.linearIndependent_iff] at hnot_li
        push Not at hnot_li
        rcases hnot_li with ⟨g, hg_sum, m₀, hm₀_ne⟩
        refine ⟨fun m ↦ if h : m ∈ s then g ⟨m, h⟩ else 0,
          ⟨m₀.1, m₀.2, by simpa [m₀.2] using hm₀_ne⟩, ?_⟩
        rw [← Finset.sum_coe_sort s, ← hg_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [m.2]
        rfl
      have hL₁_inf : ∀ z ∈ IntermediateField.adjoin F₁ (Set.range (algebraMap L Lbar)),
          IsAlgebraic F₁ z → z ∈ (⊥ : IntermediateField F₁ Lbar) := by
        intro z hz_L₁ hz_alg
        obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz_L₁
        have hsub : ∀ w ∈ Algebra.adjoin F₁ (Set.range (algebraMap L Lbar)),
            ∃ e : ℕ, w ^ (p ^ e) ∈ Set.range (algebraMap L Lbar) := fun w hw ↦
          Algebra.adjoin_induction
            (fun _ ⟨a, ha⟩ ↦ ⟨0, a, by simpa using ha⟩)
            (fun c ↦ let ⟨e, d, hd⟩ := c.2; ⟨e, d.1, hd⟩)
            (fun a b _ _ ⟨e₁, x₁, hx₁⟩ ⟨e₂, x₂, hx₂⟩ ↦ ⟨e₁ + e₂, x₁ ^ (p ^ e₂) + x₂ ^ (p ^ e₁), by
              rw [add_pow_char_pow, map_add,
                map_pow, map_pow, hx₁, hx₂, ← pow_mul, ← pow_mul, pow_add,
                mul_comm (p ^ e₂) (p ^ e₁)]⟩)
            (fun a b _ _ ⟨e₁, x₁, hx₁⟩ ⟨e₂, x₂, hx₂⟩ ↦ ⟨e₁ + e₂, x₁ ^ (p ^ e₂) * x₂ ^ (p ^ e₁), by
              rw [mul_pow, map_mul, map_pow, map_pow, hx₁, hx₂,
                ← pow_mul, ← pow_mul, pow_add, mul_comm (p ^ e₂) (p ^ e₁)]⟩) hw
        obtain ⟨e₁, a, ha⟩ := hsub r hr
        obtain ⟨e₂, b, hb⟩ := hsub s hs
        set e := e₁ + e₂
        set w : L := a ^ (p ^ e₂) / b ^ (p ^ e₁)
        have hw : (r / s) ^ (p ^ e) = algebraMap L Lbar w := by
          rw [div_pow, map_div₀, map_pow, map_pow, ha, hb,
            ← pow_mul, ← pow_mul, pow_add, mul_comm (p ^ e₂) (p ^ e₁)]
        have : Algebra.IsAlgebraic Kf F₁ := ⟨fun x ↦ by
          obtain ⟨e', d, hd⟩ := x.2
          have hne : (Polynomial.X ^ (p ^ e') - Polynomial.C d : Polynomial Kf) ≠ 0 := by
            intro h0
            have hdeg := congr_arg Polynomial.natDegree h0
            rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow,
              Polynomial.natDegree_zero] at hdeg
            exact pow_ne_zero e' hprime.ne_zero hdeg
          refine ⟨Polynomial.X ^ (p ^ e') - Polynomial.C d, hne, ?_⟩
          rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
          apply Subtype.ext
          exact sub_eq_zero.mpr hd.symm⟩
        have : Algebra.IsIntegral Kf F₁ := Algebra.IsAlgebraic.isIntegral
        have hz_alg_Kf : IsAlgebraic Kf (r / s) :=
          isAlgebraic_iff_isIntegral.mpr (isIntegral_trans _ hz_alg.isIntegral)
        have hw_alg_Kf : IsAlgebraic Kf w := by
          have hw_bar_alg : IsAlgebraic Kf (algebraMap L Lbar w) :=
            hw ▸ (hz_alg_Kf.isIntegral.pow (p ^ e)).isAlgebraic
          rcases hw_bar_alg with ⟨Q, hQ_ne, hQ_root⟩
          refine ⟨Q, hQ_ne, (algebraMap L Lbar).injective ?_⟩
          rw [map_zero]
          change (IsScalarTower.toAlgHom Kf L Lbar) _ = 0
          rw [← Polynomial.aeval_algHom_apply]
          exact hQ_root
        have hw_mem_Kf : w ∈ Kf := by
          by_contra hnot
          exact hind.2 (isDecomposable_of_exists_algebraic_not_mem hf hw_alg_Kf hnot)
        rw [IntermediateField.mem_bot]
        exact ⟨⟨r / s, ⟨e, ⟨w, hw_mem_Kf⟩, hw.symm⟩⟩, rfl⟩
      obtain ⟨P₁, hP₁_ne, hP₁_deg, hP₁_root⟩ :=
        exists_poly_over_base_of_eval_zero_algClosed (F₁ := F₁) (L := L) hL₁_inf
          (fun i ↦ ⟨ι (MvPolynomial.X i), rfl⟩) hP₀_ne hP₀_deg hP₀_root
          (fun m ↦ isAlgebraic_iff_isIntegral.mpr (hP₀_alg m).isIntegral.tower_top)
      have hsum_F₁ : ∑ m ∈ P₁.support, (P₁.coeff m).1 * (m.prod fun i e ↦ y i ^ e) = 0 := by
        have h1 := hP₁_root
        rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq] at h1
        exact h1
      have hP₁_ne_c : ∃ m ∈ P₁.support, P₁.coeff m ≠ 0 := by
        obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hP₁_ne
        exact ⟨m₀, hm₀, MvPolynomial.mem_support_iff.mp hm₀⟩
      obtain ⟨dKf, ⟨m_nz, hm_nz_supp, hd_nz⟩, hsum_Kf⟩ :=
        hLD_F₁ P₁.support P₁.coeff hP₁_ne_c hsum_F₁
      exact not_exists_Kf_linear_rel_of_lt_totalDegree hf
        (fun m hm ↦ (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hm).trans_lt
          hP₁_deg)
        dKf hm_nz_supp hd_nz hsum_Kf
  · -- (⇐) Contrapositive: decomposable `f = g(h)` (`deg g ≥ 2`) makes `f - t` reducible!
    intro hirr
    refine ⟨hf, ?_⟩
    rintro ⟨h, g, hg, rfl⟩
    set E := AlgebraicClosure (RatFunc K)
    set t : E := algebraMap (RatFunc K) E RatFunc.X
    let g_t : Polynomial E := g.map (toRatFuncAlgClosure K) - Polynomial.C t
    have hgt_deg : g_t.natDegree = g.natDegree := by
      dsimp [g_t]
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_map_eq_of_injective
        (toRatFuncAlgClosure K).injective]
    have hgt_ne : g_t ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hgt_deg; omega
    have hspl : g_t.Splits := IsAlgClosed.splits g_t
    have hcard : g_t.roots.card = g.natDegree := by
      rw [← hgt_deg, Polynomial.splits_iff_card_roots.mp hspl]
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < g_t.roots.card)
    have hdvd : Polynomial.X - Polynomial.C r ∣ g_t :=
      Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hgt_ne).mp hr)
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun h0 ↦ hgt_ne (by rw [hq, h0, mul_zero])
    have hq_deg : 1 ≤ q.natDegree := by
      have h1 := congr_arg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_ne,
        Polynomial.natDegree_X_sub_C, hgt_deg] at h1
      omega
    have hh_deg : 1 ≤ h.totalDegree := by
      by_contra h0
      have hdeg0 : h.totalDegree = 0 := Nat.eq_zero_of_le_zero (by omega)
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
      have : (Polynomial.aeval h g).totalDegree = 0 := by
        have haevC : Polynomial.aeval (MvPolynomial.C (σ := Fin n) (h.coeff 0)) g =
            MvPolynomial.C (σ := Fin n) (Polynomial.eval (h.coeff 0) g) := by
          rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range,
            map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [MvPolynomial.algebraMap_eq]
        rw [hdeg0, haevC, MvPolynomial.totalDegree_C]
      omega
    set hE := MvPolynomial.map (toRatFuncAlgClosure K) h
    have hhE_deg : 1 ≤ hE.totalDegree := by
      have hsupp : hE.support = h.support := by
        ext m; simp [hE, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      change 1 ≤ hE.support.sup _
      rw [hsupp]; exact hh_deg
    have hfac : subTransc (Polynomial.aeval h g) =
        (hE - MvPolynomial.C r) * Polynomial.aeval hE q := by
      have hmap_aev : MvPolynomial.map (toRatFuncAlgClosure K) (Polynomial.aeval h g) =
          Polynomial.aeval hE (g.map (toRatFuncAlgClosure K)) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
          Polynomial.hom_eval₂]
        congr 1
        ext c
        simp [MvPolynomial.algebraMap_eq]
      have hsub_eq : subTransc (Polynomial.aeval h g) = Polynomial.aeval hE g_t := by
        rw [subTransc_eq_map_sub_C]
        dsimp only [g_t]
        rw [map_sub, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, hmap_aev]
      rw [hsub_eq, hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
    rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
    · have h0 := (isUnit_mvPolynomial_iff.mp hu1).2
      have h1 : (hE - MvPolynomial.C r).totalDegree = hE.totalDegree := by
        rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
        rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; exact hhE_deg
      omega
    · have h0 := (isUnit_mvPolynomial_iff.mp hu2).2
      rw [totalDegree_aeval_polynomial hq_ne hhE_deg] at h0
      have : 0 < q.natDegree * hE.totalDegree := Nat.mul_pos hq_deg hhE_deg
      omega

end Papers.arxiv_2402_11915
