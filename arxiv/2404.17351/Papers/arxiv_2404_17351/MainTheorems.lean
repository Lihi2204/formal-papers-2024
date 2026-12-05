module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumandeep Kaur, Surender Kumar, László
   Remete, "On the index of power compositional polynomials", arXiv:2404.17351,
   https://arxiv.org/abs/2404.17351, DOI: https://doi.org/10.1016/j.ffa.2025.102642. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17351.IndexTransfer

import PaperLib.RingTheory.AdjoinRoot.Uchida
import Mathlib.Algebra.Field.ZMod

/-!
# Main Characterization Theorems on Monogenicity of Power-Compositional Polynomials

This module formalizes the main monogenicity characterization theorem, divisor/prime-power
corollaries, prime-divisor constant-term corollary, and radical-divisibility corollary of Section 1
and Section 3 of Sumandeep Kaur, Surender Kumar, and László Remete, *On the index of power
compositional polynomials* (`arXiv:2404.17351`, DOI `10.1016/j.ffa.2025.102642`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2404_17351.isMonogenic_comp_X_pow_iff`: necessary and sufficient conditions
  for `f(X ^ k)` (`k ≥ 2`) to be monogenic.
* `Papers.arxiv_2404_17351.isMonogenic_comp_X_pow_of_dvd`,
  `isMonogenic_comp_X_pow_prime_pow`: divisor inheritance and prime-power families of monogenic
  power compositions.
* `Papers.arxiv_2404_17351.dvd_eval_zero_of_dvd_intIndex_comp_X_pow`: prime divisors of the
  index of `f(X ^ k)` divide `f(0)` when `f` is monogenic and `p ∤ ind(f(X ^ p))` for `p ∣ k`.
* `Papers.arxiv_2404_17351.isMonogenic_iff_isMonogenic_comp_X_pow_of_radical_dvd`: equivalence
  of monogenicity of `f` and `f(X ^ k)` for `f(X) = X ^ d + A h(X)` when `rad(k) ∣ rad(A)`.
* `Papers.arxiv_2404_17351.eval_zero_ne_zero_of_irreducible_comp_X_pow`,
  `int_squarefree_iff_forall_prime`, `monic_X_pow_add_C_mul`, `natDegree_X_pow_add_C_mul`,
  `coeff_zero_X_pow_add_C_mul`, `squarefree_of_isMonogenic_X_pow_add_C_mul`: shared structural
  lemmas for power-compositional and perturbed-monomial polynomials.

## Source correspondence

* `main.tex` (`arXiv:2404.17351`), Sections 1 and 3:
  - Theorem `\label{sufnec}` (lines 348–355, proof lines 686–691):
    `isMonogenic_comp_X_pow_iff`;
  - Remark `\label{TH1}` (lines 358–360): `isMonogenic_comp_X_pow_of_dvd`;
  - Remark (lines 362–364): `isMonogenic_comp_X_pow_prime_pow`;
  - Corollary `\label{TH2}` (lines 387–393, proof lines 698–699):
    `dvd_eval_zero_of_dvd_intIndex_comp_X_pow`;
  - Corollary `\label{abcde}` (lines 397–399, proof lines 700–702):
    `isMonogenic_iff_isMonogenic_comp_X_pow_of_radical_dvd`.

## Formalization Notes

None in the results covered by this module.
-/

public section

namespace Papers.arxiv_2404_17351

open Polynomial
open PaperLib.Polynomial
open scoped NumberField

/-! ### 1. Characterization of monogenic power-compositional polynomials -/

section MainCharacterization

/-- If `2 ≤ k` and `f(X ^ k)` is irreducible over `ℚ`, then `f(0) ≠ 0`. -/
theorem eval_zero_ne_zero_of_irreducible_comp_X_pow {f : ℤ[X]} {k : ℕ} (hk : 2 ≤ k)
    (hirr : Irreducible ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))) : f.eval 0 ≠ 0 := by
  intro hf0
  have hdvd : (X : ℤ[X]) ∣ f := by
    simpa [sub_zero, C_0] using (dvd_iff_isRoot (a := (0 : ℤ)) (p := f)).mpr hf0
  obtain ⟨q, hq⟩ := hdvd
  have hcomp : f.comp (X ^ k) = X ^ k * q.comp (X ^ k) := by
    conv_lhs => rw [hq]
    simp only [mul_comp, X_comp]
  have hpow : (X : ℚ[X]) ^ k = X * (X ^ (k - 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  have hmap : (f.comp (X ^ k)).map (algebraMap ℤ ℚ) =
      X * (X ^ (k - 1) * (q.comp (X ^ k)).map (algebraMap ℤ ℚ)) := by
    rw [hcomp, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hpow, mul_assoc]
  rcases hirr.isUnit_or_isUnit hmap with hu1 | hu2
  · exact not_isUnit_X hu1
  · have hk1 : k - 1 ≠ 0 := by omega
    exact not_isUnit_X (isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self X hk1) _) hu2)

/-- A nonzero integer `a` is squarefree if and only if `p ^ 2 ∤ a` for every prime `p`. -/
theorem int_squarefree_iff_forall_prime {a : ℤ} (ha : a ≠ 0) :
    Squarefree a ↔ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 2 ∣ a := by
  constructor
  · intro hsq p hp hp2
    rw [pow_two] at hp2
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsq (p : ℤ) hp2)
  · intro hno d hd
    by_contra hnu
    have hd_abs_ne_one : d.natAbs ≠ 1 := fun h1 ↦ hnu (Int.isUnit_iff_natAbs_eq.mpr h1)
    have hd_ne_zero : d ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_dvd_iff] at hd
      exact ha hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd_abs_ne_one
    have hpZ : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
    exact hno p hp (dvd_trans (pow_two (p : ℤ) ▸ mul_dvd_mul hpZ hpZ) hd)

private lemma not_dvd_intIndex_comp_of_prime_factorization {f : ℤ[X]} (hf : f.Monic) {k : ℕ}
    (hk : 2 ≤ k) (hirr : Irreducible ((f.comp (X ^ k)).map (algebraMap ℤ ℚ)))
    (hmono : IsMonogenic f)
    (hpidx : ∀ (p : ℕ) (hp : p.Prime) (hpk : p ∣ k),
      ¬ p ∣ intIndex (monic_comp_X_pow hf hp.pos)
        (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr))
    {p : ℕ} (hp : p.Prime) (hpf0 : ¬ (p : ℤ) ^ 2 ∣ f.eval 0) :
    ¬ p ∣ intIndex (monic_comp_X_pow hf (by omega)) hirr := by
  have hirr_f : Irreducible (f.map (algebraMap ℤ ℚ)) := irreducible_map_rat_of_comp_X_pow hirr
  have hidx1 : intIndex hf hirr_f = 1 := (isMonogenic_iff_index_eq_one hf hirr_f).mp hmono
  by_cases hpk : p ∣ k
  · have hk0 : k ≠ 0 := by omega
    set u := k.factorization p
    set l := k / p ^ u
    have hu_pos : 0 < u := hp.dvd_iff_one_le_factorization hk0 |>.mp hpk
    have hpu_dvd : p ^ u ∣ k := Nat.ordProj_dvd k p
    have hkl : p ^ u * l = k := Nat.mul_div_cancel' hpu_dvd
    have hpl : ¬ p ∣ l := Nat.not_dvd_ordCompl hp hk0
    have hl_pos : 0 < l := by
      by_contra! hl0
      rw [Nat.le_zero.mp hl0, mul_zero] at hkl
      exact hk0 hkl.symm
    have hirr_pu : Irreducible ((f.comp (X ^ (p ^ u))).map (algebraMap ℤ ℚ)) :=
      irreducible_map_rat_comp_X_pow_of_dvd hpu_dvd hirr
    have hnot_pu : ¬ p ∣ intIndex
        (monic_comp_X_pow hf (pow_pos hp.pos u)) hirr_pu := by
      rw [← dvd_intIndex_comp_X_pow_prime_pow_iff hf hp hu_pos hirr_pu]
      exact hpidx p hp hpk
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl_pos) with hl1 | hl_gt1
    · have hkeq : p ^ u = k := by rw [← hl1] at hkl; simpa using hkl
      intro hpdvd
      have hidx_eq : intIndex (monic_comp_X_pow hf (pow_pos hp.pos u))
          hirr_pu = intIndex (monic_comp_X_pow hf (by omega)) hirr := by
        congr 1
        rw [hkeq]
      rw [hidx_eq] at hnot_pu
      exact hnot_pu hpdvd
    · have hcomp_eq : f.comp (X ^ k) = (f.comp (X ^ (p ^ u))).comp (X ^ l) := by
        rw [← hkl, mul_comm, pow_mul, ← X_pow_comp, ← comp_assoc]
      intro hpdvd
      have hirr_step : Irreducible (((f.comp (X ^ (p ^ u))).comp (X ^ l)).map (algebraMap ℤ ℚ)) :=
        hcomp_eq ▸ hirr
      have hpdvd_step : p ∣ intIndex
          (monic_comp_X_pow (monic_comp_X_pow hf (pow_pos hp.pos u)) hl_pos) hirr_step := by
        convert hpdvd using 2
        exact hcomp_eq.symm
      rw [dvd_intIndex_comp_X_pow_iff_of_not_dvd (monic_comp_X_pow hf (pow_pos hp.pos u))
        hl_gt1 hirr_step hp hpl] at hpdvd_step
      rcases hpdvd_step with h1 | h2
      · exact hnot_pu h1
      · rw [eval_zero_comp_X_pow f (pow_pos hp.pos u)] at h2
        exact hpf0 h2
  · intro hpdvd
    rw [dvd_intIndex_comp_X_pow_iff_of_not_dvd hf (by omega : 1 < k) hirr hp hpk] at hpdvd
    rcases hpdvd with h1 | h2
    · rw [hidx1] at h1
      exact hp.not_dvd_one h1
    · exact hpf0 h2

/-- Let `f : ℤ[X]` be monic and `2 ≤ k` an integer such that `f(X ^ k)` is irreducible over `ℚ`.
Then `f(X ^ k)` is monogenic if and only if:
1. `f` is monogenic;
2. `p` does not divide `intIndex (f(X ^ p))` for every prime `p ∣ k`; and
3. `f(0)` is squarefree. -/
theorem isMonogenic_comp_X_pow_iff {f : ℤ[X]} (hf : f.Monic) {k : ℕ} (hk : 2 ≤ k)
    (hirr : Irreducible ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))) :
    IsMonogenic (f.comp (X ^ k)) ↔
      IsMonogenic f ∧
        (∀ (p : ℕ) (hp : p.Prime) (hpk : p ∣ k),
          ¬ p ∣ intIndex (monic_comp_X_pow hf hp.pos)
            (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr)) ∧
        Squarefree (f.eval 0) := by
  have hk_pos : 0 < k := by omega
  have hirr_f : Irreducible (f.map (algebraMap ℤ ℚ)) := irreducible_map_rat_of_comp_X_pow hirr
  have hf0_ne : f.eval 0 ≠ 0 := eval_zero_ne_zero_of_irreducible_comp_X_pow hk hirr
  constructor
  · intro hmono_k
    have hidx_k : intIndex (monic_comp_X_pow hf hk_pos) hirr = 1 :=
      (isMonogenic_iff_index_eq_one (monic_comp_X_pow hf hk_pos) hirr).mp hmono_k
    refine ⟨?_, ?_, ?_⟩
    · rw [isMonogenic_iff_index_eq_one hf hirr_f]
      by_contra hne1
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hpk := dvd_intIndex_comp_X_pow_of_dvd_intIndex hf hk_pos hirr hp hpdvd
      rw [hidx_k] at hpk
      exact hp.not_dvd_one hpk
    · intro p hp hpk hpdvd
      obtain ⟨m, rfl⟩ := hpk
      have hm_pos : 0 < m := by
        by_contra! hm0
        rw [Nat.le_zero.mp hm0, mul_zero] at hk
        omega
      have hcomp_eq : (f.comp (X ^ p)).comp (X ^ m) = f.comp (X ^ (p * m)) := by
        rw [comp_assoc, X_pow_comp, ← pow_mul, mul_comm]
      have hirr_pm : Irreducible (((f.comp (X ^ p)).comp (X ^ m)).map (algebraMap ℤ ℚ)) :=
        hcomp_eq.symm ▸ hirr
      have hpdvd_k : p ∣ intIndex
          (monic_comp_X_pow (monic_comp_X_pow hf hp.pos) hm_pos) hirr_pm :=
        dvd_intIndex_comp_X_pow_of_dvd_intIndex (monic_comp_X_pow hf hp.pos) hm_pos hirr_pm hp
          hpdvd
      have hidx_pm : intIndex
          (monic_comp_X_pow (monic_comp_X_pow hf hp.pos) hm_pos) hirr_pm = 1 := by
        rw [← hidx_k]
        congr 1
      rw [hidx_pm] at hpdvd_k
      exact hp.not_dvd_one hpdvd_k
    · rw [int_squarefree_iff_forall_prime hf0_ne]
      intro p hp hp2
      have hpk := dvd_intIndex_comp_X_pow_of_sq_dvd_eval_zero hf (by omega : 1 < k) hirr hp hp2
      rw [hidx_k] at hpk
      exact hp.not_dvd_one hpk
  · rintro ⟨hmono, hpidx, hsqf⟩
    rw [isMonogenic_iff_index_eq_one (monic_comp_X_pow hf hk_pos) hirr]
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpf0 : ¬ (p : ℤ) ^ 2 ∣ f.eval 0 := (int_squarefree_iff_forall_prime hf0_ne).mp hsqf p hp
    exact not_dvd_intIndex_comp_of_prime_factorization hf hk hirr hmono hpidx hp hpf0 hpdvd

/-- If `f : ℤ[X]` is monic, `t ∣ k`, and `f(X ^ k)` is monogenic, then `f(X ^ t)` is also
monogenic. -/
theorem isMonogenic_comp_X_pow_of_dvd {f : ℤ[X]} (hf : f.Monic) {k t : ℕ} (htk : t ∣ k)
    (hmono : IsMonogenic (f.comp (X ^ k))) : IsMonogenic (f.comp (X ^ t)) := by
  rw [isMonogenic_def] at hmono
  obtain ⟨hmon_k, hirr_k, hidx_k⟩ := hmono
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp only [pow_zero, comp_one, Polynomial.map_C] at hirr_k
    exact not_irreducible_C _ hirr_k
  obtain ⟨m, rfl⟩ := htk
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ hk_ne (by simp [h0])
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hk_ne (by simp [h0])
  have hirr_t : Irreducible ((f.comp (X ^ t)).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_comp_X_pow_of_dvd ⟨m, rfl⟩ hirr_k
  rw [isMonogenic_iff_index_eq_one (monic_comp_X_pow hf ht_pos) hirr_t]
  by_contra hne1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hcomp_eq : (f.comp (X ^ t)).comp (X ^ m) = f.comp (X ^ (t * m)) := by
    rw [comp_assoc, X_pow_comp, ← pow_mul, mul_comm]
  have hirr_tm : Irreducible (((f.comp (X ^ t)).comp (X ^ m)).map (algebraMap ℤ ℚ)) :=
    hcomp_eq.symm ▸ hirr_k
  have hpk : p ∣ intIndex
      (monic_comp_X_pow (monic_comp_X_pow hf ht_pos) hm_pos) hirr_tm :=
    dvd_intIndex_comp_X_pow_of_dvd_intIndex (monic_comp_X_pow hf ht_pos) hm_pos hirr_tm hp hpdvd
  have hidx_eq : intIndex
      (monic_comp_X_pow (monic_comp_X_pow hf ht_pos) hm_pos) hirr_tm = 1 := by
    rw [← hidx_k]
    congr 1
  rw [hidx_eq] at hpk
  exact hp.not_dvd_one hpk

/-- If `f : ℤ[X]` is monogenic with squarefree constant term and `p` is a prime not dividing the
index of `f(X ^ p)` (whenever irreducible), then `f(X ^ (p ^ u))` is monogenic for every `u : ℕ`
for which `f(X ^ (p ^ u))` is irreducible over `ℚ`. -/
theorem isMonogenic_comp_X_pow_prime_pow {f : ℤ[X]} (hf : f.Monic) {p : ℕ} (hp : p.Prime)
    (hmono : IsMonogenic f) (hsqf : Squarefree (f.eval 0))
    (hpidx : ∀ hirr_p : Irreducible ((f.comp (X ^ p)).map (algebraMap ℤ ℚ)),
      ¬ p ∣ intIndex (monic_comp_X_pow hf hp.pos) hirr_p)
    (u : ℕ) (hirr : Irreducible ((f.comp (X ^ (p ^ u))).map (algebraMap ℤ ℚ))) :
    IsMonogenic (f.comp (X ^ (p ^ u))) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simpa using hmono
  · have h2le : 2 ≤ p ^ u := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ u := Nat.pow_le_pow_right hp.pos hu
    rw [isMonogenic_comp_X_pow_iff hf h2le hirr]
    refine ⟨hmono, fun q hq hqpu ↦ ?_, hsqf⟩
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpu)
    subst hqp
    exact hpidx _

/-- Let `f : ℤ[X]` be monic and `0 < k` an integer with `f(X ^ k)` irreducible over `ℚ`. If `f` is
monogenic and no prime `p ∣ k` divides `intIndex (f(X ^ p))`, then every prime divisor of
`intIndex (f(X ^ k))` divides `f(0)`. -/
theorem dvd_eval_zero_of_dvd_intIndex_comp_X_pow {f : ℤ[X]} (hf : f.Monic) {k : ℕ} (hk : 0 < k)
    (hirr : Irreducible ((f.comp (X ^ k)).map (algebraMap ℤ ℚ))) (hmono : IsMonogenic f)
    (hpidx : ∀ (p : ℕ) (hp : p.Prime) (hpk : p ∣ k),
      ¬ p ∣ intIndex (monic_comp_X_pow hf hp.pos)
        (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr))
    {p : ℕ} (hp : p.Prime)
    (hpdvd : p ∣ intIndex (monic_comp_X_pow hf hk) hirr) :
    (p : ℤ) ∣ f.eval 0 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk2
  · subst hk1
    have hidx1 : intIndex (monic_comp_X_pow hf zero_lt_one) hirr = 1 := by
      have hm1 : IsMonogenic (f.comp (X ^ 1)) := by simpa using hmono
      exact (isMonogenic_iff_index_eq_one _ hirr).mp hm1
    rw [hidx1] at hpdvd
    exact absurd hpdvd hp.not_dvd_one
  · by_contra hpf0
    have hpf0sq : ¬ (p : ℤ) ^ 2 ∣ f.eval 0 := fun hp2 ↦
      hpf0 (dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hp2)
    exact not_dvd_intIndex_comp_of_prime_factorization hf hk2 hirr hmono hpidx hp hpf0sq hpdvd

end MainCharacterization

/-! ### 2. Structural lemmas for perturbed monomials and radical divisibility -/

section RadicalSpecialization

private lemma degree_C_mul_le_of_deg_lt {d : ℕ} {A : ℤ} {h : ℤ[X]} (hhdeg : h.degree < d) :
    (C A * h).degree < d := by
  have h1 : (C A * h).degree ≤ (C A).degree + h.degree := degree_mul_le _ _
  have h2 : (C A).degree ≤ (0 : WithBot ℕ) := degree_C_le
  have h3 : (C A).degree + h.degree ≤ (0 : WithBot ℕ) + h.degree :=
    add_le_add_left h2 h.degree
  have h4 : (0 : WithBot ℕ) + h.degree = h.degree := zero_add _
  rw [h4] at h3
  exact (h1.trans h3).trans_lt hhdeg

/-- If `deg h < d`, then `X ^ d + C A * h` is monic. -/
theorem monic_X_pow_add_C_mul {d : ℕ} {A : ℤ} {h : ℤ[X]} (hhdeg : h.degree < d) :
    (X ^ d + C A * h).Monic :=
  monic_X_pow_add (degree_C_mul_le_of_deg_lt hhdeg)

/-- If `deg h < d`, then `(X ^ d + C A * h).natDegree = d`. -/
theorem natDegree_X_pow_add_C_mul {d : ℕ} {A : ℤ} {h : ℤ[X]} (hhdeg : h.degree < d) :
    (X ^ d + C A * h).natDegree = d := by
  have hlt : (C A * h).degree < ((X ^ d : ℤ[X]).degree) := by
    rw [degree_X_pow]
    exact degree_C_mul_le_of_deg_lt hhdeg
  rw [add_comm, natDegree_add_eq_right_of_degree_lt hlt, natDegree_X_pow]

/-- If `0 < d`, then `(X ^ d + C A * h).eval 0 = A * h.eval 0`. -/
theorem coeff_zero_X_pow_add_C_mul {d : ℕ} (hd : 0 < d) (A : ℤ) (h : ℤ[X]) :
    (X ^ d + C A * h).eval 0 = A * h.eval 0 := by
  rw [eval_add, eval_pow, eval_X, zero_pow hd.ne', zero_add, eval_mul, eval_C]

/-- If `1 < d`, `0 < k`, and `(X ^ d + C A * h)(X ^ k)` is irreducible over `ℚ`, then `A ≠ 0`. -/
theorem ne_zero_of_irreducible_X_pow_add_C_mul_comp {d : ℕ} (hd : 1 < d) {A : ℤ} {h : ℤ[X]}
    {k : ℕ} (hk : 0 < k)
    (hirr : Irreducible (((X ^ d + C A * h).comp (X ^ k)).map (algebraMap ℤ ℚ))) : A ≠ 0 := by
  rintro rfl
  simp only [C_0, zero_mul, add_zero, X_pow_comp, ← pow_mul, Polynomial.map_pow,
    Polynomial.map_X] at hirr
  have hdk : k * d ≠ 1 := by nlinarith
  exact not_irreducible_pow hdk hirr

/-- If `1 < d` and `X ^ d + C A * h` is monogenic, then `A` is squarefree. -/
theorem squarefree_of_isMonogenic_X_pow_add_C_mul {d : ℕ} (hd : 1 < d) {A : ℤ} {h : ℤ[X]}
    (hmono : IsMonogenic (X ^ d + C A * h)) : Squarefree A := by
  set f := X ^ d + C A * h
  rw [isMonogenic_def] at hmono
  obtain ⟨hf_mon, hirr_f, hidx1⟩ := hmono
  have hA_ne : A ≠ 0 := by
    have hirr1 : Irreducible ((f.comp (X ^ 1)).map (algebraMap ℤ ℚ)) := by simpa using hirr_f
    exact ne_zero_of_irreducible_X_pow_add_C_mul_comp hd zero_lt_one hirr1
  rw [int_squarefree_iff_forall_prime hA_ne]
  intro p hp hp2
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  have hpA : (p : ℤ) ∣ A := dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hp2
  have hf_mem : f ∈ Ideal.span {(p : ℤ[X]), X} ^ 2 := by
    rw [Ideal.mem_span_int_prime_monic_sq_iff monic_X]
    constructor
    · have hmodX : f %ₘ X = C (A * h.eval 0) := by
        conv_lhs => rhs; rw [show (X : ℤ[X]) = X - C 0 by simp]
        rw [modByMonic_X_sub_C_eq_C_eval, coeff_zero_X_pow_add_C_mul (by omega) A h]
      rw [hmodX]
      obtain ⟨q, hq⟩ := hp2
      refine ⟨C (q * h.eval 0), ?_⟩
      rw [hq, mul_assoc, map_mul, map_pow, map_natCast]
    · have hA_bar : π A = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr hpA
      have hf_bar : f.map π = X ^ d := by
        simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_C, hA_bar, C_0, zero_mul, add_zero]
      rw [Polynomial.map_X, hf_bar]
      exact pow_dvd_pow X hd
  have hpdvd : p ∣ intIndex hf_mon hirr_f :=
    (dvd_intIndex_iff_exists_mem_span_sq hf_mon hirr_f hp).mpr
      ⟨X, monic_X, by rw [Polynomial.map_X]; exact irreducible_X, hf_mem⟩
  rw [hidx1] at hpdvd
  exact hp.not_dvd_one hpdvd

private lemma not_dvd_intIndex_X_pow_add_C_mul_comp_of_prime_dvd {d : ℕ} (hd : 1 < d) {A : ℤ}
    {h : ℤ[X]} (hh0 : (h.eval 0).natAbs = 1) (hhdeg : h.degree < d) {m : ℕ} (hm : 0 < m)
    {p : ℕ} (hp : p.Prime) (hpA : (p : ℤ) ∣ A) (hp2A : ¬ (p : ℤ) ^ 2 ∣ A)
    (hirr : Irreducible (((X ^ d + C A * h).comp (X ^ m)).map (algebraMap ℤ ℚ))) :
    ¬ p ∣ intIndex
      (monic_comp_X_pow (monic_X_pow_add_C_mul hhdeg) hm) hirr := by
  have : Fact p.Prime := ⟨hp⟩
  set g := (X ^ d + C A * h).comp (X ^ m)
  have hg_mon : g.Monic := monic_comp_X_pow (monic_X_pow_add_C_mul hhdeg) hm
  have hg_deg : g.natDegree = d * m := by
    rw [natDegree_comp_X_pow, natDegree_X_pow_add_C_mul hhdeg]
  refine not_dvd_intIndex_of_eisenstein hg_mon hirr ?_ ?_
  · intro i hi
    rw [hg_deg] at hi
    have hg_split : g = X ^ (d * m) + C A * h.comp (X ^ m) := by
      simp only [g, add_comp, pow_comp, X_comp, mul_comp, C_comp, ← pow_mul, mul_comm d m]
    rw [hg_split, coeff_add, coeff_X_pow,
      (Ne.ite_eq_right_iff (by norm_num : (1 : ℤ) ≠ 0)).mpr hi.ne, zero_add, coeff_C_mul]
    exact dvd_mul_of_dvd_left hpA _
  · rw [coeff_zero_eq_eval_zero, eval_zero_comp_X_pow _ hm,
      coeff_zero_X_pow_add_C_mul (by omega) A h]
    have hu : IsUnit (h.eval 0) := Int.isUnit_iff_natAbs_eq.mpr hh0
    intro hp2
    exact hp2A (hu.dvd_mul_right.mp hp2)

/-- Let `f(X) = X ^ d + A h(X) ∈ ℤ[X]` with `1 < d`, `|h(0)| = 1`, and `deg h < d`, and let
`0 < k` with `f(X ^ k)` irreducible over `ℚ`. If `rad(k) ∣ rad(A)` in `ℤ`, then `f` is monogenic
if and only if `f(X ^ k)` is monogenic. -/
theorem isMonogenic_iff_isMonogenic_comp_X_pow_of_radical_dvd {d : ℕ} (hd : 1 < d) {A : ℤ}
    {h : ℤ[X]} (hh0 : (h.eval 0).natAbs = 1) (hhdeg : h.degree < d) {k : ℕ} (hk : 0 < k)
    (hirr : Irreducible (((X ^ d + C A * h).comp (X ^ k)).map (algebraMap ℤ ℚ)))
    (hrad : UniqueFactorizationMonoid.radical (k : ℤ) ∣ UniqueFactorizationMonoid.radical A) :
    IsMonogenic (X ^ d + C A * h) ↔ IsMonogenic ((X ^ d + C A * h).comp (X ^ k)) := by
  set f := X ^ d + C A * h
  have hf_mon : f.Monic := monic_X_pow_add_C_mul hhdeg
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk2
  · simp
  · rw [isMonogenic_comp_X_pow_iff hf_mon hk2 hirr]
    refine ⟨fun hmono ↦ ⟨hmono, ?_, ?_⟩, fun ⟨hmono, _, _⟩ ↦ hmono⟩
    · have hA_ne : A ≠ 0 := ne_zero_of_irreducible_X_pow_add_C_mul_comp hd hk hirr
      have hsqA : Squarefree A := squarefree_of_isMonogenic_X_pow_add_C_mul hd hmono
      intro p hp hpk
      have hpA : (p : ℤ) ∣ A := prime_dvd_of_radical_dvd_radical hk hA_ne hrad hp hpk
      have hp2A : ¬ (p : ℤ) ^ 2 ∣ A := (int_squarefree_iff_forall_prime hA_ne).mp hsqA p hp
      exact not_dvd_intIndex_X_pow_add_C_mul_comp_of_prime_dvd hd hh0 hhdeg hp.pos hp hpA hp2A
        (irreducible_map_rat_comp_X_pow_of_dvd hpk hirr)
    · have hsqA : Squarefree A := squarefree_of_isMonogenic_X_pow_add_C_mul hd hmono
      rw [coeff_zero_X_pow_add_C_mul (by omega) A h]
      exact (squarefree_mul_iff.mpr ⟨(Int.isUnit_iff_natAbs_eq.mpr hh0).isRelPrime_right,
        hsqA, (Int.isUnit_iff_natAbs_eq.mpr hh0).squarefree⟩)

end RadicalSpecialization

end Papers.arxiv_2404_17351

end
