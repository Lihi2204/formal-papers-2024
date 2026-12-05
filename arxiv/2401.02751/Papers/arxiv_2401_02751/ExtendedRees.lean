module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal, "A convenient
   category to study asymptotic primes and related questions", arXiv:2401.02751,
   https://arxiv.org/abs/2401.02751, DOI: https://doi.org/10.1016/j.jpaa.2025.108071. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.ReesAlgebra.AssociatedGraded
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.RingTheory.FiniteType

/-!
# Extended Rees Algebra and Associated Graded Quotient Isomorphism

This module defines the extended Rees algebra `R[I t, t⁻¹] ⊆ R[t; t⁻¹]` of an ideal `I` in a
commutative ring `R`, proves that it is Noetherian when `R` is Noetherian, and constructs the
canonical `R`-algebra isomorphism `R[I t, t⁻¹] ⧸ (t⁻¹) ≃ₐ[R] gr_I(R)`.

## Main declarations

* `Papers.«arxiv-2401.02751».extendedReesSubalgebra`: the extended Rees algebra `R[I t, t⁻¹]`.
* `Papers.«arxiv-2401.02751».extendedReesInvT`: the element `t⁻¹ ∈ R[I t, t⁻¹]`.
* `Papers.«arxiv-2401.02751».extendedReesInvT_mem_nonZeroDivisors`: `t⁻¹` is a non-zero-divisor.
* `Papers.«arxiv-2401.02751».isNoetherianRing_extendedReesSubalgebra`: Noetherianity of
  `R[I t, t⁻¹]`.
* `Papers.«arxiv-2401.02751».quotientExtendedReesEquivAssociatedGraded`:
  `R[I t, t⁻¹] ⧸ (t⁻¹) ≃ₐ[R] I.AssociatedGraded`.

## Source correspondence

* `main.tex`:
  * Section 5 (`\label{amao}`, line 596), citing Bruns–Herzog Theorem 4.5.6.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_02751

section ExtendedRees

private lemma laurent_coeff_C_mul_T {R : Type*} [Semiring R] (r : R) (m k : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T m).coeff k = if m = k then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem laurent_coeff_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (g : ι → LaurentPolynomial R) (k : ℤ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma laurent_sum_C_mul_T {R : Type*} [Semiring R] (f : LaurentPolynomial R) :
    ∑ m ∈ f.coeff.support, LaurentPolynomial.C (f.coeff m) * LaurentPolynomial.T m = f := by
  ext k
  rw [laurent_coeff_sum]
  simp_rw [laurent_coeff_C_mul_T]
  by_cases hk : k ∈ f.coeff.support
  · rw [Finset.sum_eq_single k]
    · exact ite_eq_left rfl
    · intro m _ hmk; exact ite_eq_right hmk
    · intro hnot; exact absurd hk hnot
  · rw [Finsupp.notMem_support_iff.mp hk]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : m ≠ k := fun h ↦ hk (h ▸ hm)
    exact ite_eq_right hmk

private lemma laurent_coeff_mul_T {R : Type*} [Semiring R] (f : LaurentPolynomial R) (m k : ℤ) :
    (f * LaurentPolynomial.T m).coeff k = f.coeff (k - m) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq]
  | C_mul_T n a =>
    rw [LaurentPolynomial.mul_T_assoc, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T]
    have hiff : n + m = k ↔ n = k - m := by omega
    simp [hiff]

private lemma laurent_mem_extRees_monomial {R : Type*} [CommRing R] {I : Ideal R}
    {f : LaurentPolynomial R} (hf : ∀ n : ℕ, f.coeff (n : ℤ) ∈ I ^ n) (m : ℤ) (n : ℕ) :
    (LaurentPolynomial.C (f.coeff m) * LaurentPolynomial.T m).coeff (n : ℤ) ∈ I ^ n := by
  rw [laurent_coeff_C_mul_T]
  split_ifs with hmn
  · subst hmn; exact hf n
  · exact (I ^ n).zero_mem

private lemma laurent_mul_mem_extRees {R : Type*} [CommRing R] {I : Ideal R}
    {f g : LaurentPolynomial R}
    (hf : ∀ n : ℕ, f.coeff (n : ℤ) ∈ I ^ n) (hg : ∀ n : ℕ, g.coeff (n : ℤ) ∈ I ^ n) :
    ∀ n : ℕ, (f * g).coeff (n : ℤ) ∈ I ^ n := by
  have hmon : ∀ (r s : R) (m k : ℤ),
      (∀ n : ℕ, (LaurentPolynomial.C r * LaurentPolynomial.T m).coeff (n : ℤ) ∈ I ^ n) →
      (∀ n : ℕ, (LaurentPolynomial.C s * LaurentPolynomial.T k).coeff (n : ℤ) ∈ I ^ n) →
      ∀ n : ℕ,
        ((LaurentPolynomial.C r * LaurentPolynomial.T m) *
          (LaurentPolynomial.C s * LaurentPolynomial.T k)).coeff (n : ℤ) ∈ I ^ n := by
    intro r s m k hrm hsk n
    have hprod : (LaurentPolynomial.C r * LaurentPolynomial.T m) *
        (LaurentPolynomial.C s * LaurentPolynomial.T k) =
        LaurentPolynomial.C (r * s) * LaurentPolynomial.T (m + k) := by
      rw [map_mul, LaurentPolynomial.T_add]; ring
    rw [hprod, laurent_coeff_C_mul_T]
    split_ifs with hmk
    · rcases lt_or_ge m 0 with hm_neg | hm_nonneg
      · lift k to ℕ using (by omega : 0 ≤ k)
        have hs_mem : s ∈ I ^ k := by simpa [laurent_coeff_C_mul_T] using hsk k
        exact Ideal.mul_mem_left (I ^ n) r (Ideal.pow_le_pow_right (by omega : n ≤ k) hs_mem)
      · rcases lt_or_ge k 0 with hk_neg | hk_nonneg
        · lift m to ℕ using hm_nonneg
          have hr_mem : r ∈ I ^ m := by simpa [laurent_coeff_C_mul_T] using hrm m
          exact Ideal.mul_mem_right s (I ^ n) (Ideal.pow_le_pow_right (by omega : n ≤ m) hr_mem)
        · lift m to ℕ using hm_nonneg
          lift k to ℕ using hk_nonneg
          have hr_mem : r ∈ I ^ m := by simpa [laurent_coeff_C_mul_T] using hrm m
          have hs_mem : s ∈ I ^ k := by simpa [laurent_coeff_C_mul_T] using hsk k
          have hmn : m + k = n := by omega
          subst hmn
          rw [pow_add]
          exact Ideal.mul_mem_mul hr_mem hs_mem
    · exact (I ^ n).zero_mem
  intro n
  have hfg : f * g = ∑ m ∈ f.coeff.support, ∑ k ∈ g.coeff.support,
      (LaurentPolynomial.C (f.coeff m) * LaurentPolynomial.T m) *
        (LaurentPolynomial.C (g.coeff k) * LaurentPolynomial.T k) := by
    conv_lhs => rw [← laurent_sum_C_mul_T f, ← laurent_sum_C_mul_T g, Finset.sum_mul_sum]
  rw [hfg, laurent_coeff_sum]
  refine (I ^ n).sum_mem fun m _ ↦ ?_
  rw [laurent_coeff_sum]
  exact (I ^ n).sum_mem fun k _ ↦
    hmon _ _ m k (laurent_mem_extRees_monomial hf m) (laurent_mem_extRees_monomial hg k) n

/-- The extended Rees algebra `R[I t, t⁻¹] ⊆ R[t;t⁻¹]` of an ideal `I` of a commutative ring `R`,
consisting of Laurent polynomials whose coefficient of `T ^ (n : ℤ)` lies in `I ^ n` for all
`n : ℕ` (with unrestricted coefficients in negative degrees). -/
noncomputable def extendedReesSubalgebra {R : Type*} [CommRing R] (I : Ideal R) :
    Subalgebra R (LaurentPolynomial R) where
  carrier := { f : LaurentPolynomial R | ∀ n : ℕ, f.coeff (n : ℤ) ∈ I ^ n }
  mul_mem' hf hg := laurent_mul_mem_extRees hf hg
  one_mem' n := by
    rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply]
    split_ifs with hn
    · have hn0 : n = 0 := by omega
      subst hn0; simp
    · exact (I ^ n).zero_mem
  add_mem' {f g} hf hg n := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (I ^ n).add_mem (hf n) (hg n)
  zero_mem' n := by simp
  algebraMap_mem' r n := by
    change (LaurentPolynomial.C r).coeff (n : ℤ) ∈ I ^ n
    rw [LaurentPolynomial.C_apply]
    split_ifs with hn
    · have hn0 : n = 0 := by omega
      subst hn0; simp
    · exact (I ^ n).zero_mem

@[simp]
theorem mem_extendedReesSubalgebra_iff {R : Type*} [CommRing R] {I : Ideal R}
    {f : LaurentPolynomial R} :
    f ∈ extendedReesSubalgebra I ↔ ∀ n : ℕ, f.coeff (n : ℤ) ∈ I ^ n :=
  Iff.rfl

/-- The element `t⁻¹` in the extended Rees algebra `R[I t, t⁻¹]`. -/
noncomputable def extendedReesInvT {R : Type*} [CommRing R] (I : Ideal R) :
    extendedReesSubalgebra I :=
  ⟨LaurentPolynomial.T (-1), fun n ↦ by
    rw [LaurentPolynomial.T_apply, ite_eq_right_iff.mpr (by omega)]
    exact (I ^ n).zero_mem⟩

@[simp]
theorem coe_extendedReesInvT {R : Type*} [CommRing R] (I : Ideal R) :
    (extendedReesInvT I : LaurentPolynomial R) = LaurentPolynomial.T (-1) := by
  rfl

/-- `t⁻¹` is a non-zero-divisor in the extended Rees algebra `R[I t, t⁻¹]`. -/
theorem extendedReesInvT_mem_nonZeroDivisors {R : Type*} [CommRing R] (I : Ideal R) :
    extendedReesInvT I ∈ nonZeroDivisors (extendedReesSubalgebra I) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro e he
  apply Subtype.ext
  have he' : (e : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 0 := congr_arg Subtype.val he
  have hmul := congr_arg (· * LaurentPolynomial.T 1) he'
  simp only [LaurentPolynomial.mul_T_assoc, neg_add_cancel, LaurentPolynomial.T_zero, mul_one,
    zero_mul] at hmul
  exact hmul

/-- The extended Rees algebra `R[I t, t⁻¹]` of an ideal in a Noetherian ring is Noetherian. -/
theorem isNoetherianRing_extendedReesSubalgebra {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (extendedReesSubalgebra I) := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have hs' : Ideal.span (s : Set R) = I := hs
  let mkMon : ∀ (n : ℕ) (r : R), r ∈ I ^ n → extendedReesSubalgebra I := fun n r hr ↦
    ⟨LaurentPolynomial.C r * LaurentPolynomial.T (n : ℤ),
      (mem_extendedReesSubalgebra_iff).mpr fun m ↦ by
        rw [laurent_coeff_C_mul_T]
        split_ifs with hmn
        · have hmn' : m = n := by omega
          subst hmn'; exact hr
        · exact (I ^ m).zero_mem⟩
  let genI : Finset (extendedReesSubalgebra I) :=
    s.attach.image fun a ↦ mkMon 1 a.1 (by rw [pow_one, ← hs']; exact Ideal.subset_span a.2)
  let S_gen : Finset (extendedReesSubalgebra I) := insert (extendedReesInvT I) genI
  have hmon_pos : ∀ (n : ℕ) {r : R} (hr : r ∈ (Ideal.span (s : Set R)) ^ n),
      mkMon n r (hs' ▸ hr) ∈ Algebra.adjoin R (S_gen : Set (extendedReesSubalgebra I)) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have heq : mkMon 0 r (hs' ▸ hr) = algebraMap R (extendedReesSubalgebra I) r := by
        apply Subtype.ext
        change LaurentPolynomial.C r * LaurentPolynomial.T 0 = LaurentPolynomial.C r
        rw [LaurentPolynomial.T_zero, mul_one]
      rw [heq]
      exact Subalgebra.algebraMap_mem _ r
    | succ n ih =>
      intro r hr
      rw [pow_succ] at hr
      have hsub : ∀ x ∈ (Ideal.span (s : Set R)) ^ n * Ideal.span (s : Set R),
          ∃ hx : x ∈ I ^ (n + 1),
            mkMon (n + 1) x hx ∈ Algebra.adjoin R (S_gen : Set (extendedReesSubalgebra I)) := by
        intro x hx
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro u hu v hv
          have hu_mem := ih hu
          have hv_span : v ∈ Ideal.span (s : Set R) := hv
          clear hv
          induction hv_span using Submodule.span_induction with
          | mem a ha =>
            have haI : a ∈ I ^ 1 := by rw [pow_one, ← hs']; exact Ideal.subset_span ha
            have ha_mem : mkMon 1 a haI ∈
                Algebra.adjoin R (S_gen : Set (extendedReesSubalgebra I)) :=
              Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)))
            have hux : u * a ∈ I ^ (n + 1) := by
              rw [pow_succ]
              exact Ideal.mul_mem_mul (hs' ▸ hu) (hs' ▸ Ideal.subset_span ha)
            refine ⟨hux, ?_⟩
            have hprod : mkMon (n + 1) (u * a) hux = mkMon n u (hs' ▸ hu) * mkMon 1 a haI := by
              apply Subtype.ext
              change LaurentPolynomial.C (u * a) * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) =
                (LaurentPolynomial.C u * LaurentPolynomial.T (n : ℤ)) *
                  (LaurentPolynomial.C a * LaurentPolynomial.T 1)
              rw [map_mul, Nat.cast_add, Nat.cast_one, LaurentPolynomial.T_add]
              ring
            rw [hprod]
            exact mul_mem hu_mem ha_mem
          | zero =>
            refine ⟨by simp, ?_⟩
            have h0 : mkMon (n + 1) (u * 0) (by simp) = 0 := Subtype.ext (by simp [mkMon])
            rw [h0]; exact zero_mem _
          | add v₁ v₂ _ _ hv₁ hv₂ =>
            obtain ⟨h1, hm1⟩ := hv₁
            obtain ⟨h2, hm2⟩ := hv₂
            have h12 : u * (v₁ + v₂) ∈ I ^ (n + 1) := by
              rw [mul_add]; exact (I ^ (n + 1)).add_mem h1 h2
            refine ⟨h12, ?_⟩
            have hadd : mkMon (n + 1) (u * (v₁ + v₂)) h12 =
                mkMon (n + 1) (u * v₁) h1 + mkMon (n + 1) (u * v₂) h2 := by
              apply Subtype.ext
              change LaurentPolynomial.C (u * (v₁ + v₂)) * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) =
                LaurentPolynomial.C (u * v₁) * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) +
                  LaurentPolynomial.C (u * v₂) * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ)
              rw [mul_add, map_add, add_mul]
            rw [hadd]; exact add_mem hm1 hm2
          | smul c v _ hv =>
            obtain ⟨h1, hm1⟩ := hv
            have hc : u * (c • v) ∈ I ^ (n + 1) := by
              rw [smul_eq_mul, ← mul_assoc, mul_comm u c, mul_assoc]
              exact (I ^ (n + 1)).mul_mem_left c h1
            refine ⟨hc, ?_⟩
            have hsmul : mkMon (n + 1) (u * (c • v)) hc = c • mkMon (n + 1) (u * v) h1 := by
              apply Subtype.ext
              simp only [mkMon, Algebra.smul_def, smul_eq_mul]
              change LaurentPolynomial.C (u * (c * v)) * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) =
                LaurentPolynomial.C c *
                  (LaurentPolynomial.C (u * v) * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ))
              rw [← mul_assoc, mul_comm u c, mul_assoc, map_mul]
              ring
            rw [hsmul]
            exact Subalgebra.smul_mem _ hm1 c
        · intro u v hu hv
          obtain ⟨h1, hm1⟩ := hu
          obtain ⟨h2, hm2⟩ := hv
          have h12 : u + v ∈ I ^ (n + 1) := (I ^ (n + 1)).add_mem h1 h2
          refine ⟨h12, ?_⟩
          have hadd : mkMon (n + 1) (u + v) h12 = mkMon (n + 1) u h1 + mkMon (n + 1) v h2 := by
            apply Subtype.ext
            change LaurentPolynomial.C (u + v) * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) =
              LaurentPolynomial.C u * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) +
                LaurentPolynomial.C v * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ)
            rw [map_add, add_mul]
          rw [hadd]; exact add_mem hm1 hm2
      obtain ⟨_, hmem⟩ := hsub r hr
      exact hmem
  have hadj : Algebra.adjoin R (S_gen : Set (extendedReesSubalgebra I)) = ⊤ := by
    rw [← top_le_iff]
    intro f _
    have hf_sum : f = ∑ m ∈ f.1.coeff.support,
        (⟨LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m,
          (mem_extendedReesSubalgebra_iff).mpr (laurent_mem_extRees_monomial
            ((mem_extendedReesSubalgebra_iff).mp f.2) m)⟩ : extendedReesSubalgebra I) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (laurent_sum_C_mul_T f.1).symm
    rw [hf_sum]
    refine sum_mem fun m _ ↦ ?_
    rcases lt_or_ge m 0 with hm_neg | hm_nonneg
    · let k : ℕ := (-m).toNat
      have hmk : m = -(k : ℤ) := by omega
      have hmon_neg : (⟨LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m,
          (mem_extendedReesSubalgebra_iff).mpr (laurent_mem_extRees_monomial
            ((mem_extendedReesSubalgebra_iff).mp f.2) m)⟩ :
          extendedReesSubalgebra I) =
          algebraMap R (extendedReesSubalgebra I) (f.1.coeff m) * (extendedReesInvT I) ^ k := by
        apply Subtype.ext
        change LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m =
          LaurentPolynomial.C (f.1.coeff m) * (LaurentPolynomial.T (-1)) ^ k
        rw [LaurentPolynomial.T_pow, hmk]
        congr 2; omega
      rw [hmon_neg]
      exact mul_mem (Subalgebra.algebraMap_mem _ _)
        (pow_mem (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) k)
    · lift m to ℕ using hm_nonneg
      have hm_mem : f.1.coeff (m : ℤ) ∈ (Ideal.span (s : Set R)) ^ m := by
        rw [hs']; exact (mem_extendedReesSubalgebra_iff).mp f.2 m
      exact hmon_pos m hm_mem
  have : Algebra.FiniteType R (extendedReesSubalgebra I) := ⟨⟨S_gen, hadj⟩⟩
  exact Algebra.FiniteType.isNoetherianRing R (extendedReesSubalgebra I)

private noncomputable def extReesTerm {R : Type*} [CommRing R] (I : Ideal R)
    (f : extendedReesSubalgebra I) (m : ℤ) : I.AssociatedGraded :=
  if hm : 0 ≤ m then
    Ideal.AssociatedGraded.mk I m.toNat
      ⟨f.1.coeff m, by
        have hm' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
        rw [← hm']; exact (mem_extendedReesSubalgebra_iff).mp f.2 m.toNat⟩
  else 0

private lemma extReesTerm_of_neg {R : Type*} [CommRing R] (I : Ideal R)
    (f : extendedReesSubalgebra I) {m : ℤ} (hm : m < 0) :
    extReesTerm I f m = 0 := by
  rw [extReesTerm, dite_eq_right (not_le.mpr hm)]

private lemma extReesTerm_of_nonneg {R : Type*} [CommRing R] (I : Ideal R)
    (f : extendedReesSubalgebra I) {m : ℤ} (hm : 0 ≤ m) :
    extReesTerm I f m =
      Ideal.AssociatedGraded.mk I m.toNat
        ⟨f.1.coeff m, by
          have hm' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
          rw [← hm']; exact (mem_extendedReesSubalgebra_iff).mp f.2 m.toNat⟩ := by
  rw [extReesTerm, dite_eq_left hm]

private lemma extReesTerm_nat {R : Type*} [CommRing R] (I : Ideal R)
    (f : extendedReesSubalgebra I) (n : ℕ) :
    extReesTerm I f (n : ℤ) =
      Ideal.AssociatedGraded.mk I n ⟨f.1.coeff (n : ℤ),
        (mem_extendedReesSubalgebra_iff).mp f.2 n⟩ := by
  rw [extReesTerm_of_nonneg I f (Int.natCast_nonneg n)]
  have hn : ((n : ℤ)).toNat = n := Int.toNat_natCast n
  cases hn
  rfl

private lemma extReesTerm_eq_zero_of_coeff_zero {R : Type*} [CommRing R] (I : Ideal R)
    (f : extendedReesSubalgebra I) {m : ℤ} (h0 : f.1.coeff m = 0) :
    extReesTerm I f m = 0 := by
  by_cases hm : 0 ≤ m
  · rw [extReesTerm_of_nonneg I f hm]
    have hmem : f.1.coeff m ∈ I ^ m.toNat := by
      have hm' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
      rw [← hm']; exact (mem_extendedReesSubalgebra_iff).mp f.2 m.toNat
    have hsub : (⟨f.1.coeff m, hmem⟩ : ↥(I ^ m.toNat)) = 0 := Subtype.ext h0
    rw [hsub, map_zero]
  · exact extReesTerm_of_neg I f (not_le.mp hm)

private lemma sum_extReesTerm_eq_of_subset {R : Type*} [CommRing R] (I : Ideal R)
    (f : extendedReesSubalgebra I) {S : Finset ℤ} (hsub : f.1.coeff.support ⊆ S) :
    ∑ m ∈ S, extReesTerm I f m = ∑ m ∈ f.1.coeff.support, extReesTerm I f m := by
  symm
  refine Finset.sum_subset hsub fun m _ hm_not ↦ ?_
  exact extReesTerm_eq_zero_of_coeff_zero I f (Finsupp.notMem_support_iff.mp hm_not)

private lemma sum_extReesTerm_monomial {R : Type*} [CommRing R] (I : Ideal R)
    (r : R) (m : ℤ)
    (hr : LaurentPolynomial.C r * LaurentPolynomial.T m ∈ extendedReesSubalgebra I) :
    (∑ k ∈ (LaurentPolynomial.C r * LaurentPolynomial.T m).coeff.support,
      extReesTerm I ⟨LaurentPolynomial.C r * LaurentPolynomial.T m, hr⟩ k) =
      if hm : 0 ≤ m then
        Ideal.AssociatedGraded.mk I m.toNat
          ⟨r, by
            have hm' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
            have h := (mem_extendedReesSubalgebra_iff).mp hr m.toNat
            rwa [laurent_coeff_C_mul_T, ite_eq_left_iff.mpr (fun hne ↦ absurd hm'.symm hne)] at h⟩
      else 0 := by
  have hsub : (LaurentPolynomial.C r * LaurentPolynomial.T m).coeff.support ⊆ {m} :=
    LaurentPolynomial.support_C_mul_T r m
  rw [← sum_extReesTerm_eq_of_subset I ⟨_, hr⟩ hsub, Finset.sum_singleton]
  by_cases hm : 0 ≤ m
  · rw [extReesTerm_of_nonneg I _ hm, dite_eq_left hm]
    congr 1
    apply Subtype.ext
    simp [laurent_coeff_C_mul_T]
  · rw [extReesTerm_of_neg I _ (not_le.mp hm), dite_eq_right hm]

private noncomputable def extendedReesToAssociatedGraded {R : Type*} [CommRing R] (I : Ideal R) :
    extendedReesSubalgebra I →ₐ[R] I.AssociatedGraded where
  toFun f := ∑ m ∈ f.1.coeff.support, extReesTerm I f m
  map_one' := by
    have h1 : ((1 : extendedReesSubalgebra I) : LaurentPolynomial R) =
        LaurentPolynomial.C 1 * LaurentPolynomial.T 0 := by simp
    have hsub : ((1 : extendedReesSubalgebra I) : LaurentPolynomial R).coeff.support ⊆ {0} := by
      rw [h1]; exact LaurentPolynomial.support_C_mul_T 1 0
    rw [← sum_extReesTerm_eq_of_subset I 1 hsub, Finset.sum_singleton]
    have h0 := extReesTerm_nat I 1 0
    change extReesTerm I 1 ((0 : ℕ) : ℤ) = 1
    rw [h0]
    have hcoeff : ((1 : extendedReesSubalgebra I) : LaurentPolynomial R).coeff ((0 : ℕ) : ℤ) =
        1 := by
      rw [h1, laurent_coeff_C_mul_T]; simp
    have hsub0 : (⟨((1 : extendedReesSubalgebra I) : LaurentPolynomial R).coeff ((0 : ℕ) : ℤ),
        (mem_extendedReesSubalgebra_iff).mp (1 : extendedReesSubalgebra I).2 0⟩ : ↥(I ^ 0)) =
        ⟨1, I.mem_pow_zero 1⟩ :=
      Subtype.ext hcoeff
    rw [hsub0]
    exact Ideal.AssociatedGraded.mk_zero_one
  map_mul' f g := by
    classical
    have hmon_mul : ∀ (r s : R) (m k : ℤ)
        (hr : LaurentPolynomial.C r * LaurentPolynomial.T m ∈ extendedReesSubalgebra I)
        (hs : LaurentPolynomial.C s * LaurentPolynomial.T k ∈ extendedReesSubalgebra I),
        (∑ l ∈ ((LaurentPolynomial.C r * LaurentPolynomial.T m) *
            (LaurentPolynomial.C s * LaurentPolynomial.T k)).coeff.support,
          extReesTerm I
            ⟨(LaurentPolynomial.C r * LaurentPolynomial.T m) *
              (LaurentPolynomial.C s * LaurentPolynomial.T k),
              (extendedReesSubalgebra I).mul_mem hr hs⟩ l) =
        (∑ l ∈ (LaurentPolynomial.C r * LaurentPolynomial.T m).coeff.support,
          extReesTerm I ⟨LaurentPolynomial.C r * LaurentPolynomial.T m, hr⟩ l) *
        (∑ l ∈ (LaurentPolynomial.C s * LaurentPolynomial.T k).coeff.support,
          extReesTerm I ⟨LaurentPolynomial.C s * LaurentPolynomial.T k, hs⟩ l) := by
      intro r s m k hr hs
      have hprod : (LaurentPolynomial.C r * LaurentPolynomial.T m) *
          (LaurentPolynomial.C s * LaurentPolynomial.T k) =
          LaurentPolynomial.C (r * s) * LaurentPolynomial.T (m + k) := by
        rw [map_mul, LaurentPolynomial.T_add]; ring
      have hprod_mem : LaurentPolynomial.C (r * s) * LaurentPolynomial.T (m + k) ∈
          extendedReesSubalgebra I := by
        rw [← hprod]; exact (extendedReesSubalgebra I).mul_mem hr hs
      have h_lhs : (∑ l ∈ ((LaurentPolynomial.C r * LaurentPolynomial.T m) *
          (LaurentPolynomial.C s * LaurentPolynomial.T k)).coeff.support,
          extReesTerm I ⟨_, (extendedReesSubalgebra I).mul_mem hr hs⟩ l) =
          ∑ l ∈ (LaurentPolynomial.C (r * s) * LaurentPolynomial.T (m + k)).coeff.support,
            extReesTerm I
              ⟨LaurentPolynomial.C (r * s) * LaurentPolynomial.T (m + k), hprod_mem⟩ l := by
        congr 1
        · rw [hprod]
        · funext l
          simp only [extReesTerm, hprod]
      rw [h_lhs, sum_extReesTerm_monomial I (r * s) (m + k) hprod_mem,
        sum_extReesTerm_monomial I r m hr, sum_extReesTerm_monomial I s k hs]
      by_cases hmk : 0 ≤ m + k
      · rw [dite_eq_left hmk]
        by_cases hm : 0 ≤ m
        · rw [dite_eq_left hm]
          by_cases hk : 0 ≤ k
          · rw [dite_eq_left hk]
            lift m to ℕ using hm
            lift k to ℕ using hk
            rw [Ideal.AssociatedGraded.mk_mul_mk]
            exact Ideal.AssociatedGraded.mk_congr (by omega) _
          · rw [dite_eq_right hk, mul_zero, Ideal.AssociatedGraded.mk_eq_zero_iff]
            lift m to ℕ using hm
            have hk_neg : k < 0 := not_le.mp hk
            have hr_mem : r ∈ I ^ m := by
              simpa [laurent_coeff_C_mul_T] using (mem_extendedReesSubalgebra_iff).mp hr m
            exact Ideal.mul_mem_right s _ (Ideal.pow_le_pow_right (by omega) hr_mem)
        · rw [dite_eq_right hm, zero_mul, Ideal.AssociatedGraded.mk_eq_zero_iff]
          have hm_neg : m < 0 := not_le.mp hm
          have hk : 0 ≤ k := by omega
          lift k to ℕ using hk
          have hs_mem : s ∈ I ^ k := by
            simpa [laurent_coeff_C_mul_T] using (mem_extendedReesSubalgebra_iff).mp hs k
          exact Ideal.mul_mem_left _ r (Ideal.pow_le_pow_right (by omega) hs_mem)
      · rw [dite_eq_right hmk]
        by_cases hm : 0 ≤ m
        · have hk : ¬ 0 ≤ k := by omega
          rw [dite_eq_right hk, mul_zero]
        · rw [dite_eq_right hm, zero_mul]
    have hf_mon : ∀ m : ℤ,
        LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m ∈ extendedReesSubalgebra I :=
      fun m ↦ (mem_extendedReesSubalgebra_iff).mpr
        (laurent_mem_extRees_monomial ((mem_extendedReesSubalgebra_iff).mp f.2) m)
    have hg_mon : ∀ k : ℤ,
        LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k ∈ extendedReesSubalgebra I :=
      fun k ↦ (mem_extendedReesSubalgebra_iff).mpr
        (laurent_mem_extRees_monomial ((mem_extendedReesSubalgebra_iff).mp g.2) k)
    have hf_eq : (∑ m ∈ f.1.coeff.support, extReesTerm I f m) =
        ∑ m ∈ f.1.coeff.support,
          ∑ l ∈ (LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m).coeff.support,
            extReesTerm I
              ⟨LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m, hf_mon m⟩ l := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sum_extReesTerm_monomial I (f.1.coeff m) m (hf_mon m)]
      rfl
    have hg_eq : (∑ k ∈ g.1.coeff.support, extReesTerm I g k) =
        ∑ k ∈ g.1.coeff.support,
          ∑ l ∈ (LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k).coeff.support,
            extReesTerm I
              ⟨LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k, hg_mon k⟩ l := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_extReesTerm_monomial I (g.1.coeff k) k (hg_mon k)]
      rfl
    rw [hf_eq, hg_eq, Finset.sum_mul_sum]
    have hfg_sum : ((f * g : extendedReesSubalgebra I) : LaurentPolynomial R) =
        ∑ m ∈ f.1.coeff.support, ∑ k ∈ g.1.coeff.support,
          (LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m) *
            (LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k) := by
      change f.1 * g.1 = _
      conv_lhs => rw [← laurent_sum_C_mul_T f.1, ← laurent_sum_C_mul_T g.1, Finset.sum_mul_sum]
    let S_all : Finset ℤ :=
      ((f * g : extendedReesSubalgebra I) : LaurentPolynomial R).coeff.support ∪
        (f.1.coeff.support ×ˢ g.1.coeff.support).biUnion fun p ↦
          ((LaurentPolynomial.C (f.1.coeff p.1) * LaurentPolynomial.T p.1) *
            (LaurentPolynomial.C (g.1.coeff p.2) * LaurentPolynomial.T p.2)).coeff.support
    rw [← sum_extReesTerm_eq_of_subset I (f * g) (Finset.subset_union_left : _ ⊆ S_all)]
    have hterm_eq : ∀ l ∈ S_all,
        extReesTerm I (f * g) l =
        ∑ m ∈ f.1.coeff.support, ∑ k ∈ g.1.coeff.support,
          extReesTerm I
            ⟨(LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m) *
              (LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k),
              (extendedReesSubalgebra I).mul_mem (hf_mon m) (hg_mon k)⟩ l := by
      intro l _
      by_cases hl : 0 ≤ l
      · simp only [extReesTerm_of_nonneg I _ hl]
        have hinner : ∀ m ∈ f.1.coeff.support,
            ∑ k ∈ g.1.coeff.support,
              Ideal.AssociatedGraded.mk I l.toNat
                ⟨((LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m) *
                  (LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k)).coeff l,
                  by
                    have hl' : ((l.toNat : ℕ) : ℤ) = l := Int.toNat_of_nonneg hl
                    rw [← hl']
                    exact (mem_extendedReesSubalgebra_iff).mp
                      ((extendedReesSubalgebra I).mul_mem (hf_mon m) (hg_mon k)) l.toNat⟩ =
            Ideal.AssociatedGraded.mk I l.toNat
              (∑ k ∈ g.1.coeff.support,
                ⟨((LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m) *
                  (LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k)).coeff l,
                  by
                    have hl' : ((l.toNat : ℕ) : ℤ) = l := Int.toNat_of_nonneg hl
                    rw [← hl']
                    exact (mem_extendedReesSubalgebra_iff).mp
                      ((extendedReesSubalgebra I).mul_mem (hf_mon m) (hg_mon k)) l.toNat⟩) :=
          fun m _ ↦ (map_sum _ _ _).symm
        rw [Finset.sum_congr rfl hinner, ← map_sum]
        congr 1
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp_rw [Submodule.coe_sum]
        rw [hfg_sum, laurent_coeff_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [laurent_coeff_sum]
      · simp [extReesTerm, hl]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsub_mk : (((LaurentPolynomial.C (f.1.coeff m) * LaurentPolynomial.T m) *
        (LaurentPolynomial.C (g.1.coeff k) * LaurentPolynomial.T k)).coeff.support) ⊆ S_all := by
      intro l hl
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(m, k), Finset.mem_product.mpr ⟨hm, hk⟩, hl⟩)
    rw [sum_extReesTerm_eq_of_subset I ⟨_, (extendedReesSubalgebra I).mul_mem (hf_mon m) (hg_mon k)⟩
      hsub_mk]
    exact hmon_mul _ _ m k (hf_mon m) (hg_mon k)
  map_zero' := by simp
  map_add' f g := by
    classical
    let S : Finset ℤ := f.1.coeff.support ∪ g.1.coeff.support
    have hfg_sub :
        ((f + g : extendedReesSubalgebra I) : LaurentPolynomial R).coeff.support ⊆ S := by
      intro m hm
      rw [Finsupp.mem_support_iff] at hm
      by_cases hf0 : f.1.coeff m = 0
      · refine Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr fun hg0 ↦ hm ?_)
        change f.1.coeff m + g.1.coeff m = 0
        rw [hf0, hg0, add_zero]
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hf0)
    rw [← sum_extReesTerm_eq_of_subset I (f + g) hfg_sub,
      ← sum_extReesTerm_eq_of_subset I f Finset.subset_union_left,
      ← sum_extReesTerm_eq_of_subset I g Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : 0 ≤ m
    · simp only [extReesTerm_of_nonneg I _ hm, ← map_add]
      congr 1
    · simp [extReesTerm, hm]
  commutes' r := by
    have h1 : (algebraMap R (extendedReesSubalgebra I) r : LaurentPolynomial R) =
        LaurentPolynomial.C r * LaurentPolynomial.T 0 := by simp
    have hsub : (algebraMap R (extendedReesSubalgebra I) r : LaurentPolynomial R).coeff.support ⊆
        {0} := by
      rw [h1]; exact LaurentPolynomial.support_C_mul_T r 0
    rw [← sum_extReesTerm_eq_of_subset I (algebraMap R (extendedReesSubalgebra I) r) hsub,
      Finset.sum_singleton]
    have h0 := extReesTerm_nat I (algebraMap R (extendedReesSubalgebra I) r) 0
    change extReesTerm I (algebraMap R (extendedReesSubalgebra I) r) ((0 : ℕ) : ℤ) =
      algebraMap R I.AssociatedGraded r
    rw [h0]
    have hcoeff : (algebraMap R (extendedReesSubalgebra I) r : LaurentPolynomial R).coeff
        ((0 : ℕ) : ℤ) = r := by
      rw [h1, laurent_coeff_C_mul_T]; simp
    have hsub0 : (⟨(algebraMap R (extendedReesSubalgebra I) r : LaurentPolynomial R).coeff
          ((0 : ℕ) : ℤ),
        (mem_extendedReesSubalgebra_iff).mp (algebraMap R (extendedReesSubalgebra I) r).2 0⟩ :
        ↥(I ^ 0)) = ⟨r, I.mem_pow_zero r⟩ :=
      Subtype.ext hcoeff
    rw [hsub0]
    exact Ideal.AssociatedGraded.mk_zero ⟨r, I.mem_pow_zero r⟩

private lemma ker_extendedReesToAssociatedGraded {R : Type*} [CommRing R] (I : Ideal R) :
    RingHom.ker (extendedReesToAssociatedGraded I :
        extendedReesSubalgebra I →+* I.AssociatedGraded) =
      Ideal.span {extendedReesInvT I} := by
  ext f
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, Ideal.mem_span_singleton]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hcoeff : ∀ n : ℕ, f.1.coeff (n : ℤ) ∈ I ^ (n + 1) := by
      intro n
      have hpiece : (extendedReesToAssociatedGraded I f) n = 0 := by rw [h0]; rfl
      by_cases hn_supp : (n : ℤ) ∈ f.1.coeff.support
      · change (∑ m ∈ f.1.coeff.support, extReesTerm I f m) n = 0 at hpiece
        rw [DirectSum.sum_apply] at hpiece
        rw [Finset.sum_eq_single (n : ℤ)] at hpiece
        · rw [extReesTerm_nat, Ideal.AssociatedGraded.mk_apply, DirectSum.of_eq_same,
            Ideal.gradedPiece_mk_eq_zero_iff] at hpiece
          exact hpiece
        · intro m _ hmn
          by_cases hm : 0 ≤ m
          · rw [extReesTerm_of_nonneg I f hm, Ideal.AssociatedGraded.mk_apply]
            have hnat_ne : n ≠ m.toNat := by omega
            exact DirectSum.of_eq_of_ne _ _ _ hnat_ne
          · rw [extReesTerm_of_neg I f (not_le.mp hm)]; rfl
        · intro hnot
          exact absurd hn_supp hnot
      · have hzero : f.1.coeff (n : ℤ) = 0 := Finsupp.notMem_support_iff.mp hn_supp
        rw [hzero]; exact (I ^ (n + 1)).zero_mem
    let g : extendedReesSubalgebra I :=
      ⟨f.1 * LaurentPolynomial.T 1, (mem_extendedReesSubalgebra_iff).mpr fun n ↦ by
        rw [laurent_coeff_mul_T]
        cases n with
        | zero => simp
        | succ n =>
          have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
          rw [hsub]
          exact hcoeff n⟩
    refine ⟨g, Subtype.ext ?_⟩
    change f.1 = LaurentPolynomial.T (-1) * (f.1 * LaurentPolynomial.T 1)
    rw [LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc, add_neg_cancel,
      LaurentPolynomial.T_zero, mul_one]
  · rintro ⟨g, rfl⟩
    rw [map_mul]
    suffices hu : extendedReesToAssociatedGraded I (extendedReesInvT I) = 0 by
      rw [hu, zero_mul]
    rw [extendedReesToAssociatedGraded]
    change ∑ m ∈ (LaurentPolynomial.T (-1) : LaurentPolynomial R).coeff.support,
      extReesTerm I (extendedReesInvT I) m = 0
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finsupp.mem_support_iff, LaurentPolynomial.T_apply] at hm
    split_ifs at hm with h
    · subst h; exact extReesTerm_of_neg I _ (by omega)
    · exact absurd rfl hm

private lemma extendedReesToAssociatedGraded_surjective {R : Type*} [CommRing R] (I : Ideal R) :
    Function.Surjective (extendedReesToAssociatedGraded I) := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n q =>
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      let f : extendedReesSubalgebra I :=
        ⟨LaurentPolynomial.C x.1 * LaurentPolynomial.T (n : ℤ),
          (mem_extendedReesSubalgebra_iff).mpr fun m ↦ by
            rw [laurent_coeff_C_mul_T]
            split_ifs with hnm
            · have hnm' : m = n := by omega
              subst hnm'; exact x.2
            · exact (I ^ m).zero_mem⟩
      refine ⟨f, ?_⟩
      change ∑ m ∈ (LaurentPolynomial.C x.1 * LaurentPolynomial.T (n : ℤ)).coeff.support,
        extReesTerm I f m = DirectSum.of _ n (Submodule.Quotient.mk x)
      rw [sum_extReesTerm_monomial I x.1 (n : ℤ) f.2, dite_eq_left (Int.natCast_nonneg n)]
      exact (Ideal.AssociatedGraded.mk_congr (Int.toNat_natCast n) _).trans
        (Ideal.AssociatedGraded.mk_apply n x)
  | add x y hx hy =>
    obtain ⟨fx, rfl⟩ := hx
    obtain ⟨fy, rfl⟩ := hy
    exact ⟨fx + fy, map_add _ fx fy⟩

/-- Canonical `R`-algebra isomorphism `R[I t, t⁻¹] ⧸ (t⁻¹) ≃ₐ[R] gr_I(R)`. -/
noncomputable def quotientExtendedReesEquivAssociatedGraded {R : Type*} [CommRing R]
    (I : Ideal R) :
    (extendedReesSubalgebra I ⧸ Ideal.span {extendedReesInvT I}) ≃ₐ[R] I.AssociatedGraded :=
  (Ideal.quotientEquivAlgOfEq R (ker_extendedReesToAssociatedGraded I).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (extendedReesToAssociatedGraded_surjective I))

end ExtendedRees

end Papers.arxiv_2401_02751
