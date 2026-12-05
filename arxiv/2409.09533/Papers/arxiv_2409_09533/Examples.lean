module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, "Towards Verified
   Polynomial Factorisation", arXiv:2409.09533, https://arxiv.org/abs/2409.09533. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09533.Certificates
public import Papers.arxiv_2409_09533.DistinctDegree
public import Papers.arxiv_2409_09533.MignotteBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Swinnerton-Dyer Obstruction, and Non-Vacuity Witnesses

This module proves the concrete examples discussed in Section 3 of James H. Davenport,
*"Towards Verified Polynomial Factorisation"* (`arXiv:2409.09533`, `main.tex:125-154`), and
provides unconditional non-degenerate intended-domain witnesses for every certificate structure
introduced in `Certificates.lean`, wired directly to `DistinctDegree.lean` and `MignotteBound.lean`.

## Main results

* `Papers.arxiv_2409_09533.X_pow_four_add_one_splits_into_quadratics_mod_prime`,
  `Papers.arxiv_2409_09533.no_simpleCert_X_pow_four_add_one`, and
  `Papers.arxiv_2409_09533.no_simplePostMusserCert_X_pow_four_add_one` — formal proof of the
  Swinnerton-Dyer observation (`main.tex:147`): `X^4 + 1` factors into two monic quadratics modulo
  every prime `p`, hence admits neither a `SimpleCert` nor a `SimplePostMusserCert`.
* `Papers.arxiv_2409_09533.preMusserCert_X_pow_four_add_one` and
  `Papers.arxiv_2409_09533.irreducible_X_pow_four_add_one` — end-to-end irreducibility proof of
  `X^4 + 1 ∈ ℤ[X]` via a `PreMusserCert` at `p = 3, n = 3` and Mignotte's bound.
* `Papers.arxiv_2409_09533.complexPostMusserCert_X_pow_four_add_one` — non-degenerate witness of
  a `ComplexPostMusserCert` (`C:Complex`, `main.tex:148-154`) on `X^4 + 1`, where Musser prime `3`
  eliminates candidate degrees `1, 3` and Hensel prime `17` eliminates degree `2`.
* `Papers.arxiv_2409_09533.simplePostMusserCert_classic_deg4` and
  `Papers.arxiv_2409_09533.irreducible_classic_deg4` — the classic `(2, 2)` and `(1, 3)`
  degree-4 `SimplePostMusserCert` example (`main.tex:145`) on `X^4 + 2X^3 - X^2 + 2X - 1`.
* `Papers.arxiv_2409_09533.simpleCert_X_sq_add_one` and
  `Papers.arxiv_2409_09533.irreducible_X_sq_add_one` — `SimpleCert` witness using the Section 4
  Bézout `powMod` irreducibility criterion (`main.tex:187-191`).
* `Papers.arxiv_2409_09533.preMusserNonMonicCert_two_X_sq_add_one` and
  `Papers.arxiv_2409_09533.irreducible_two_X_sq_add_one` — non-monic primitive irreducibility
  certificate on `2X^2 + 1` at `p = 3, n = 3`.
* `Papers.arxiv_2409_09533.factorisationCert_example` — verified `FactorisationCert` solving
  Problem 1 (`prob:fact`, `main.tex:72-74`) on `(X^2 + 1)(X^4 + 1)`.
-/

public section

namespace Papers.arxiv_2409_09533

open Polynomial UniqueFactorizationMonoid

/-! ### Private Helpers for Modular Irreducibility and Degree-2/3 Root Checks -/

private lemma irreducible_of_no_roots_deg_le_three {K : Type*} [Field K] {f : K[X]}
    (hdeg_pos : 1 ≤ f.natDegree) (hdeg_le : f.natDegree ≤ 3)
    (hroots : ∀ x : K, f.eval x ≠ 0) : Irreducible f := by
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_pos
  have hfu : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [Polynomial.irreducible_iff_lt_natDegree_lt hf0 hfu]
  intro q _ hq_deg hq_dvd
  simp only [Finset.mem_Ioc] at hq_deg
  have hq1 : q.natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
  exact hroots r (hr.dvd hq_dvd)

private lemma exists_finset_map_eq_of_le_map' {α β : Type*} (φ : α → β) :
    ∀ {s : Multiset β} {T : Finset α}, s ≤ T.val.map φ →
      ∃ S : Finset α, S ⊆ T ∧ s = S.val.map φ := by
  classical
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro T _
    exact ⟨∅, Finset.empty_subset T, by simp⟩
  | cons a s ih =>
    intro T hle
    have ha_mem : a ∈ T.val.map φ :=
      Multiset.mem_of_le hle (Multiset.mem_cons_self a s)
    obtain ⟨x, hxT, rfl⟩ := Multiset.mem_map.mp ha_mem
    have hxT' : x ∈ T := hxT
    have hT_eq : T.val = x ::ₘ (T.erase x).val := by
      simpa [Finset.erase_val] using (Multiset.cons_erase hxT).symm
    have hs_le : s ≤ (T.erase x).val.map φ := by
      rw [hT_eq, Multiset.map_cons] at hle
      exact (Multiset.cons_le_cons_iff (φ x)).mp hle
    obtain ⟨S, hSsub, hSeq⟩ := ih hs_le
    have hx_not : x ∉ S := fun hxS ↦ (Finset.mem_erase.mp (hSsub hxS)).1 rfl
    refine ⟨insert x S,
      Finset.insert_subset_iff.mpr ⟨hxT', hSsub.trans (Finset.erase_subset _ _)⟩, ?_⟩
    rw [Finset.insert_val_of_notMem hx_not, Multiset.map_cons, hSeq]

/-! ### Swinnerton-Dyer Obstruction for `X^4 + 1` (Section 3.3, `main.tex:147`) -/

private lemma exists_sq_neg_one_or_two_or_neg_two_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ a : ZMod p, a ^ 2 = -1 ∨ a ^ 2 = 2 ∨ a ^ 2 = -2 := by
  have hp : p.Prime := Fact.out
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hm1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let u1 : (ZMod p)ˣ := Units.mk0 (-1) hm1_ne
  let u2 : (ZMod p)ˣ := Units.mk0 2 h2_ne
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨k1, hk1⟩ := Subgroup.mem_zpowers_iff.mp (hg u1)
  obtain ⟨k2, hk2⟩ := Subgroup.mem_zpowers_iff.mp (hg u2)
  rcases Int.even_or_odd k1 with ⟨m, rfl⟩ | ⟨m1, rfl⟩
  · refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), Or.inl ?_⟩
    have hpow : (g ^ m) ^ 2 = u1 := by
      rw [← zpow_natCast, ← zpow_mul, show m * ((2 : ℕ) : ℤ) = m + m from by push_cast; ring, hk1]
    simpa [u1] using congrArg Units.val hpow
  · rcases Int.even_or_odd k2 with ⟨m, rfl⟩ | ⟨m2, rfl⟩
    · refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), Or.inr (Or.inl ?_)⟩
      have hpow : (g ^ m) ^ 2 = u2 := by
        rw [← zpow_natCast, ← zpow_mul,
          show m * ((2 : ℕ) : ℤ) = m + m from by push_cast; ring, hk2]
      simpa [u2] using congrArg Units.val hpow
    · refine ⟨((g ^ (m1 + m2 + 1) : (ZMod p)ˣ) : ZMod p), Or.inr (Or.inr ?_)⟩
      have hpow : (g ^ (m1 + m2 + 1)) ^ 2 = u1 * u2 := by
        rw [← zpow_natCast, ← zpow_mul, ← hk1, ← hk2, ← zpow_add]
        congr 1
        ring
      simpa [u1, u2] using congrArg Units.val hpow

/-- **Swinnerton-Dyer factorisation of `X^4 + 1` modulo every prime** (`main.tex:147`):
for every prime `p`, `X^4 + 1 ∈ (ZMod p)[X]` factors as a product of two monic quadratic
polynomials. -/
theorem X_pow_four_add_one_splits_into_quadratics_mod_prime (p : ℕ) [Fact p.Prime] :
    ∃ g h : (ZMod p)[X],
      g.Monic ∧ h.Monic ∧ g.natDegree = 2 ∧ h.natDegree = 2 ∧
        (X ^ 4 + 1 : (ZMod p)[X]) = g * h := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨X ^ 2 + 1, X ^ 2 + 1, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Polynomial.monic_X_pow 2).add_of_left (by simp)
    · exact (Polynomial.monic_X_pow 2).add_of_left (by simp)
    · compute_degree!
    · compute_degree!
    · have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
          show (2 : ZMod 2) = ((2 : ℕ) : ZMod 2) from rfl, ZMod.natCast_self, map_zero]
      calc (X ^ 4 + 1 : (ZMod 2)[X]) = X ^ 4 + 2 * X ^ 2 + 1 := by rw [h2]; ring
        _ = (X ^ 2 + 1) * (X ^ 2 + 1) := by ring
  · obtain ⟨a, ha | ha | ha⟩ := exists_sq_neg_one_or_two_or_neg_two_zmod p hp2
    · refine ⟨X ^ 2 - C a, X ^ 2 + C a, ?_, ?_, ?_, ?_, ?_⟩
      · exact (Polynomial.monic_X_pow 2).sub_of_left (Polynomial.degree_C_le.trans_lt (by simp))
      · exact (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_C_le.trans_lt (by simp))
      · compute_degree!
      · compute_degree!
      · calc (X ^ 4 + 1 : (ZMod p)[X]) = X ^ 4 - C (-1 : ZMod p) := by simp
          _ = X ^ 4 - C (a ^ 2) := by rw [ha]
          _ = (X ^ 2 - C a) * (X ^ 2 + C a) := by rw [map_pow]; ring
    · refine ⟨X ^ 2 - C a * X + 1, X ^ 2 + C a * X + 1, ?_, ?_, ?_, ?_, ?_⟩
      · have hlt : (-C a * X + 1 : (ZMod p)[X]).degree < (X ^ 2 : (ZMod p)[X]).degree := by
          have hle : (-C a * X + 1 : (ZMod p)[X]).degree ≤ 1 := by compute_degree!
          exact hle.trans_lt (by simp)
        simpa [sub_eq_add_neg, add_assoc] using (Polynomial.monic_X_pow 2).add_of_left hlt
      · have hlt : (C a * X + 1 : (ZMod p)[X]).degree < (X ^ 2 : (ZMod p)[X]).degree := by
          have hle : (C a * X + 1 : (ZMod p)[X]).degree ≤ 1 := by compute_degree!
          exact hle.trans_lt (by simp)
        simpa [add_assoc] using (Polynomial.monic_X_pow 2).add_of_left hlt
      · compute_degree!
      · compute_degree!
      · have hC2 : C (2 : ZMod p) = 2 := map_ofNat C 2
        calc (X ^ 4 + 1 : (ZMod p)[X]) = (X ^ 2 + 1) ^ 2 - C (2 : ZMod p) * X ^ 2 := by
              rw [hC2]; ring
          _ = (X ^ 2 + 1) ^ 2 - C (a ^ 2) * X ^ 2 := by rw [ha]
          _ = (X ^ 2 - C a * X + 1) * (X ^ 2 + C a * X + 1) := by rw [map_pow]; ring
    · refine ⟨X ^ 2 - C a * X - 1, X ^ 2 + C a * X - 1, ?_, ?_, ?_, ?_, ?_⟩
      · have hlt : (-C a * X - 1 : (ZMod p)[X]).degree < (X ^ 2 : (ZMod p)[X]).degree := by
          have hle : (-C a * X - 1 : (ZMod p)[X]).degree ≤ 1 := by compute_degree!
          exact hle.trans_lt (by simp)
        have heq : (X ^ 2 - C a * X - 1 : (ZMod p)[X]) = X ^ 2 + (-C a * X - 1) := by ring
        rw [heq]
        exact (Polynomial.monic_X_pow 2).add_of_left hlt
      · have hlt : (C a * X - 1 : (ZMod p)[X]).degree < (X ^ 2 : (ZMod p)[X]).degree := by
          have hle : (C a * X - 1 : (ZMod p)[X]).degree ≤ 1 := by compute_degree!
          exact hle.trans_lt (by simp)
        have heq : (X ^ 2 + C a * X - 1 : (ZMod p)[X]) = X ^ 2 + (C a * X - 1) := by ring
        rw [heq]
        exact (Polynomial.monic_X_pow 2).add_of_left hlt
      · compute_degree!
      · compute_degree!
      · have hCm2 : C (-2 : ZMod p) = -2 := by rw [map_neg, map_ofNat]
        calc (X ^ 4 + 1 : (ZMod p)[X]) = (X ^ 2 - 1) ^ 2 - C (-2 : ZMod p) * X ^ 2 := by
              rw [hCm2]; ring
          _ = (X ^ 2 - 1) ^ 2 - C (a ^ 2) * X ^ 2 := by rw [ha]
          _ = (X ^ 2 - C a * X - 1) * (X ^ 2 + C a * X - 1) := by rw [map_pow]; ring

/-- No `SimpleCert` exists for `X^4 + 1` (`main.tex:127,147`). -/
theorem no_simpleCert_X_pow_four_add_one : IsEmpty (SimpleCert (X ^ 4 + 1 : ℤ[X])) := by
  refine ⟨fun cert ↦ ?_⟩
  have : Fact cert.p.Prime := ⟨cert.hp⟩
  obtain ⟨g, h, _, _, hg_deg, hh_deg, hgh⟩ :=
    X_pow_four_add_one_splits_into_quadratics_mod_prime cert.p
  have hmap : (X ^ 4 + 1 : ℤ[X]).map (Int.castRingHom (ZMod cert.p)) = g * h := by
    simpa using hgh
  rcases cert.irreducible_mod.isUnit_or_isUnit hmap with hgu | hhu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hgu
    omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hhu
    omega

/-- No `SimplePostMusserCert` exists for `X^4 + 1` (`main.tex:147`): every prime factorisation
modulo `p` admits a subset of factors of total degree `2`, so candidate degree `d = 2` can never be
eliminated by condition S.3. -/
theorem no_simplePostMusserCert_X_pow_four_add_one :
    IsEmpty (SimplePostMusserCert (X ^ 4 + 1 : ℤ[X])) := by
  refine ⟨fun cert ↦ ?_⟩
  have hdeg4 : (X ^ 4 + 1 : ℤ[X]).natDegree = 4 := by compute_degree!
  obtain ⟨i, hi_incomp⟩ := cert.degree_incompatible 2 (by omega) (by omega)
  have : Fact (cert.primes i).Prime := ⟨cert.primes_prime i⟩
  set p := cert.primes i
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  obtain ⟨g, h, hg_monic, hh_monic, hg_deg, _, hgh⟩ :=
    X_pow_four_add_one_splits_into_quadratics_mod_prime p
  have hf_map : (X ^ 4 + 1 : ℤ[X]).map φ = g * h := by simpa [φ] using hgh
  have hprod_eq : (X ^ 4 + 1 : ℤ[X]).map φ =
      (Finset.univ.val.map fun j : Fin (cert.numFactors i) ↦ (cert.factors i j).map φ).prod := by
    rw [cert.prod_mod i, Polynomial.map_prod]
    rfl
  have hnf_f : normalizedFactors ((X ^ 4 + 1 : ℤ[X]).map φ) =
      Finset.univ.val.map fun j : Fin (cert.numFactors i) ↦
        normalize ((cert.factors i j).map φ) := by
    rw [hprod_eq, normalizedFactors_prod_eq]
    · simp [Function.comp_def]
    · intro a ha
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp ha
      exact cert.factors_irreducible i j
  have hnf_le : normalizedFactors g ≤
      Finset.univ.val.map fun j : Fin (cert.numFactors i) ↦
        normalize ((cert.factors i j).map φ) := by
    rw [← hnf_f, hf_map, normalizedFactors_mul hg_monic.ne_zero hh_monic.ne_zero]
    exact Multiset.le_add_right _ _
  obtain ⟨S, _, hSeq⟩ := exists_finset_map_eq_of_le_map'
    (fun j : Fin (cert.numFactors i) ↦ normalize ((cert.factors i j).map φ)) hnf_le
  apply hi_incomp
  rw [hasSubsetDegreeSum_iff]
  refine ⟨S, ?_⟩
  have hsum : g.natDegree = ∑ j ∈ S, ((cert.factors i j).map φ).natDegree := by
    rw [← Polynomial.sum_natDegree_normalizedFactors g, hSeq, Multiset.map_map]
    change ∑ j ∈ S, (normalize ((cert.factors i j).map φ)).natDegree = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : (cert.factors i j).map φ ≠ 0 := (cert.factors_irreducible i j).ne_zero
    have hlc_ne : ((cert.factors i j).map φ).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hne
    have hnorm_eq : normalize ((cert.factors i j).map φ) =
        (cert.factors i j).map φ * C ((cert.factors i j).map φ).leadingCoeff⁻¹ := by
      simp [normalize_apply, normUnit, hne]
    rw [hnorm_eq, Polynomial.natDegree_mul_C_eq_of_mul_ne_zero
      (mul_inv_cancel₀ hlc_ne ▸ one_ne_zero)]
  exact hsum.symm.trans hg_deg

/-! ### Mignotte Bound + Pre-Musser & Complex Post-Musser Certificates for `X^4 + 1` -/

private lemma X_pow_four_add_one_coeff_bound {g : ℤ[X]} (hg : g ∣ (X ^ 4 + 1 : ℤ[X]))
    {M : ℕ} (hM : 288 < M ^ 2) (k : ℕ) :
    2 * |g.coeff k| < (M : ℤ) := by
  have hf_monic : (X ^ 4 + 1 : ℤ[X]).Monic := (Polynomial.monic_X_pow 4).add_of_left (by simp)
  have hf_deg : (X ^ 4 + 1 : ℤ[X]).natDegree = 4 := by compute_degree!
  have hsupp_sum : ∑ j ∈ (X ^ 4 + 1 : ℤ[X]).support, ((X ^ 4 + 1 : ℤ[X]).coeff j).natAbs ^ 2 =
      2 := by
    have hsub : (X ^ 4 + 1 : ℤ[X]).support ⊆ Finset.range 5 := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hf_deg ▸ Polynomial.le_natDegree_of_mem_supp j hj))
    have hsum_eq :
        ∑ j ∈ (X ^ 4 + 1 : ℤ[X]).support, ((X ^ 4 + 1 : ℤ[X]).coeff j).natAbs ^ 2 =
          ∑ j ∈ Finset.range 5, ((X ^ 4 + 1 : ℤ[X]).coeff j).natAbs ^ 2 := by
      refine Finset.sum_subset hsub fun j _ hj ↦ ?_
      rw [Polynomial.mem_support_iff, not_not] at hj
      rw [hj]
      simp
    rw [hsum_eq]
    simp [Finset.sum_range_succ, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  refine two_mul_abs_coeff_lt_of_mignotte hf_monic.ne_zero hg ?_ k
  rw [hf_deg, hsupp_sum]
  norm_num [Nat.choose] at hM ⊢
  exact hM

private lemma eval_zmod3_quad1_ne_zero (x : ZMod 3) :
    (X ^ 2 + 2 * X - 1 : (ZMod 3)[X]).eval x ≠ 0 := by
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  fin_cases x <;> decide

private lemma eval_zmod3_quad2_ne_zero (x : ZMod 3) :
    (X ^ 2 - 2 * X - 1 : (ZMod 3)[X]).eval x ≠ 0 := by
  simp only [Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  fin_cases x <;> decide

private lemma eval_zmod2_quad_ne_zero (x : ZMod 2) :
    (X ^ 2 + X + 1 : (ZMod 2)[X]).eval x ≠ 0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  fin_cases x <;> decide

private lemma eval_zmod3_cubic_ne_zero (x : ZMod 3) :
    (X ^ 3 - X + 1 : (ZMod 3)[X]).eval x ≠ 0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  fin_cases x <;> decide

private lemma X_pow_four_add_one_mod3_factors_irr :
    Irreducible ((X ^ 2 + 5 * X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 3))) ∧
    Irreducible ((X ^ 2 - 5 * X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 3))) := by
  have h5_zmod : (5 : ZMod 3) = 2 := by decide
  have h5 : (5 : (ZMod 3)[X]) = 2 := by
    rw [show (5 : (ZMod 3)[X]) = C (5 : ZMod 3) from (map_ofNat C 5).symm,
      show (2 : (ZMod 3)[X]) = C (2 : ZMod 3) from (map_ofNat C 2).symm, h5_zmod]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · have heq : (X ^ 2 + 5 * X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) =
        (X ^ 2 + 2 * X - 1 : (ZMod 3)[X]) := by
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, h5]
    rw [heq]
    have hdeg : (X ^ 2 + 2 * X - 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    exact irreducible_of_no_roots_deg_le_three (by omega) (by omega) eval_zmod3_quad1_ne_zero
  · have heq : (X ^ 2 - 5 * X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) =
        (X ^ 2 - 2 * X - 1 : (ZMod 3)[X]) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, h5]
    rw [heq]
    have hdeg : (X ^ 2 - 2 * X - 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    exact irreducible_of_no_roots_deg_le_three (by omega) (by omega) eval_zmod3_quad2_ne_zero

private lemma monic_quad_five_pos : (X ^ 2 + 5 * X - 1 : ℤ[X]).Monic := by
  have hlt : (5 * X - 1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
    have hle : (5 * X - 1 : ℤ[X]).degree ≤ 1 := by compute_degree!
    exact hle.trans_lt (by simp)
  have heq : (X ^ 2 + 5 * X - 1 : ℤ[X]) = X ^ 2 + (5 * X - 1) := by ring
  rw [heq]
  exact (Polynomial.monic_X_pow 2).add_of_left hlt

private lemma monic_quad_five_neg : (X ^ 2 - 5 * X - 1 : ℤ[X]).Monic := by
  have hlt : (-5 * X - 1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
    have hle : (-5 * X - 1 : ℤ[X]).degree ≤ 1 := by compute_degree!
    exact hle.trans_lt (by simp)
  have heq : (X ^ 2 - 5 * X - 1 : ℤ[X]) = X ^ 2 + (-5 * X - 1) := by ring
  rw [heq]
  exact (Polynomial.monic_X_pow 2).add_of_left hlt

/-- Concrete non-degenerate `PreMusserCert` for `X^4 + 1` (`main.tex:128-136,147`) using
`p = 3`, `n = 3` (`3^3 = 27`), lifted monic factors `X^2 + 5X - 1` and `X^2 - 5X - 1`, and
Mignotte's coefficient bound (`MignotteBound.lean`). -/
noncomputable def preMusserCert_X_pow_four_add_one :
    PreMusserCert (X ^ 4 + 1 : ℤ[X]) where
  p := 3
  hp := by decide
  n := 3
  squarefree_mod := by
    have h4_zmod : (4 : ZMod 3) = 1 := by decide
    have h3_zmod : (3 : ZMod 3) = 0 := by decide
    have hmap : (X ^ 4 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = (X ^ 4 + 1 : (ZMod 3)[X]) := by
      simp
    rw [hmap]
    refine squarefree_of_bezout_derivative (lam := 1) (mu := (-X : (ZMod 3)[X])) ?_
    have hd : derivative (X ^ 4 + 1 : (ZMod 3)[X]) = 4 * X ^ 3 := by
      simp [Polynomial.derivative_pow, map_ofNat]
    have h3 : (3 : (ZMod 3)[X]) = 0 := by
      rw [show (3 : (ZMod 3)[X]) = C (3 : ZMod 3) from (map_ofNat C 3).symm, h3_zmod, map_zero]
    rw [hd]
    calc (1 : (ZMod 3)[X]) * (X ^ 4 + 1) + -X * (4 * X ^ 3)
        = 1 - 3 * X ^ 4 := by ring
      _ = 1 := by rw [h3]; ring
  numFactors := 2
  factors := fun j ↦ match j with | ⟨0, _⟩ => X ^ 2 + 5 * X - 1 | ⟨1, _⟩ => X ^ 2 - 5 * X - 1
  factors_monic := fun j ↦ by
    fin_cases j
    · exact monic_quad_five_pos
    · exact monic_quad_five_neg
  prod_mod_pow := by
    rw [Fin.prod_univ_two]
    dsimp only [Fin.isValue]
    have hmul : (X ^ 2 + 5 * X - 1 : ℤ[X]) * (X ^ 2 - 5 * X - 1) =
        (X ^ 4 + 1) - C 27 * X ^ 2 := by
      simp only [map_ofNat]; ring
    have h27 : (Int.castRingHom (ZMod (3 ^ 3))) 27 = 0 := by decide
    symm
    rw [hmul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, h27, map_zero,
      zero_mul, sub_zero]
  factors_irreducible_mod := fun j ↦ by
    obtain ⟨h0, h1⟩ := X_pow_four_add_one_mod3_factors_irr
    fin_cases j
    · exact h0
    · exact h1
  factor_coeff_bound := fun _ hg k ↦ X_pow_four_add_one_coeff_bound hg (by decide) k
  subset_not_dvd := by
    intro S hne hpr
    have hS_cases : S = {0} ∨ S = {1} := by
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · exfalso; apply hpr; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
      · right; ext x; fin_cases x <;> simp [h0, h1]
      · exfalso; obtain ⟨x, hx⟩ := hne; fin_cases x <;> contradiction
    rcases hS_cases with rfl | rfl
    · rw [Finset.prod_singleton]
      dsimp only [Fin.isValue]
      have hlift : symModPoly (3 ^ 3) (X ^ 2 + 5 * X - 1 : ℤ[X]) = X ^ 2 + 5 * X - 1 := by
        refine symModPoly_eq_of_map_eq_of_two_mul_abs_lt (by decide) rfl fun k ↦ ?_
        rcases k with _ | _ | _ | k <;>
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      rw [hlift]
      rintro ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval 1) hq
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at hev
      omega
    · rw [Finset.prod_singleton]
      dsimp only [Fin.isValue]
      have hlift : symModPoly (3 ^ 3) (X ^ 2 - 5 * X - 1 : ℤ[X]) = X ^ 2 - 5 * X - 1 := by
        refine symModPoly_eq_of_map_eq_of_two_mul_abs_lt (by decide) rfl fun k ↦ ?_
        rcases k with _ | _ | _ | k <;>
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      rw [hlift]
      rintro ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval 1) hq
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at hev
      omega

/-- Irreducibility of `X^4 + 1 ∈ ℤ[X]` (`main.tex:147`), proved end-to-end via
`preMusserCert_X_pow_four_add_one` and Mignotte's bound. -/
theorem irreducible_X_pow_four_add_one : Irreducible (X ^ 4 + 1 : ℤ[X]) := by
  have hf_monic : (X ^ 4 + 1 : ℤ[X]).Monic := (Polynomial.monic_X_pow 4).add_of_left (by simp)
  have hf_deg : (X ^ 4 + 1 : ℤ[X]).natDegree = 4 := by compute_degree!
  exact preMusserCert_X_pow_four_add_one.irreducible hf_monic (by omega)

/-- Concrete non-degenerate `ComplexPostMusserCert` for `X^4 + 1` (`C:Complex`, `main.tex:148-154`):
Musser prime `p_0 = 3` (degrees `2, 2`) eliminates candidate degrees `d = 1, 3`, while Hensel prime
`p = 17, n = 1` (four linear factors `X ± 2, X ± 8` and Mignotte bound `288 < 17^2`) only checks
the six degree-2 pairs under C.1. -/
noncomputable def complexPostMusserCert_X_pow_four_add_one :
    ComplexPostMusserCert (X ^ 4 + 1 : ℤ[X]) where
  p := 17
  hp := by decide
  n := 1
  squarefree_mod := by
    have h17_zmod : (17 : ZMod 17) = 0 := by decide
    have hmap : (X ^ 4 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 17)) =
        (X ^ 4 + 1 : (ZMod 17)[X]) := by simp
    rw [hmap]
    refine squarefree_of_bezout_derivative (lam := 1) (mu := 4 * X) ?_
    have hd : derivative (X ^ 4 + 1 : (ZMod 17)[X]) = 4 * X ^ 3 := by
      simp [Polynomial.derivative_pow, map_ofNat]
    rw [hd]
    have h17 : (17 : (ZMod 17)[X]) = 0 := by
      rw [show (17 : (ZMod 17)[X]) = C (17 : ZMod 17) from (map_ofNat C 17).symm, h17_zmod,
        map_zero]
    calc (1 : (ZMod 17)[X]) * (X ^ 4 + 1) + 4 * X * (4 * X ^ 3)
        = 17 * X ^ 4 + 1 := by ring
      _ = 1 := by rw [h17]; ring
  numLiftFactors := 4
  liftFactors := fun j ↦ match j with
    | ⟨0, _⟩ => X - 2
    | ⟨1, _⟩ => X + 2
    | ⟨2, _⟩ => X - 8
    | ⟨3, _⟩ => X + 8
  liftFactors_monic := fun j ↦ by
    fin_cases j
    · exact Polynomial.monic_X_sub_C 2
    · exact Polynomial.monic_X_add_C 2
    · exact Polynomial.monic_X_sub_C 8
    · exact Polynomial.monic_X_add_C 8
  prod_mod_pow := by
    rw [Fin.prod_univ_four]
    dsimp only [Fin.isValue]
    have hmul : (X - 2 : ℤ[X]) * (X + 2) * (X - 8) * (X + 8) =
        (X ^ 4 + 1) - C 17 * (4 * X ^ 2 - 15) := by
      simp only [map_ofNat]; ring
    have h17 : (Int.castRingHom (ZMod (17 ^ 1))) 17 = 0 := by decide
    symm
    rw [hmul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, h17, map_zero,
      zero_mul, sub_zero]
  liftFactors_irreducible_mod := fun j ↦ by
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    fin_cases j <;>
    · dsimp only
      refine Polynomial.irreducible_of_degree_eq_one ?_
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat]
      first
      | exact (show (X - 2 : (ZMod 17)[X]) = X - C 2 from by
          rw [show (2 : (ZMod 17)[X]) = C 2 from (map_ofNat C 2).symm]) ▸
            Polynomial.degree_X_sub_C (2 : ZMod 17)
      | exact (show (X + 2 : (ZMod 17)[X]) = X + C 2 from by
          rw [show (2 : (ZMod 17)[X]) = C 2 from (map_ofNat C 2).symm]) ▸
            Polynomial.degree_X_add_C (2 : ZMod 17)
      | exact (show (X - 8 : (ZMod 17)[X]) = X - C 8 from by
          rw [show (8 : (ZMod 17)[X]) = C 8 from (map_ofNat C 8).symm]) ▸
            Polynomial.degree_X_sub_C (8 : ZMod 17)
      | exact (show (X + 8 : (ZMod 17)[X]) = X + C 8 from by
          rw [show (8 : (ZMod 17)[X]) = C 8 from (map_ofNat C 8).symm]) ▸
            Polynomial.degree_X_add_C (8 : ZMod 17)
  factor_coeff_bound := fun _ hg k ↦ X_pow_four_add_one_coeff_bound hg (by decide) k
  numPrimes := 1
  primes := fun _ ↦ 3
  primes_prime := fun _ ↦ by decide
  numModFactors := fun _ ↦ 2
  modFactors := fun _ j ↦ match j with | ⟨0, _⟩ => X ^ 2 + 5 * X - 1 | ⟨1, _⟩ => X ^ 2 - 5 * X - 1
  prod_mod := fun _ ↦ by
    rw [Fin.prod_univ_two]
    dsimp only [Fin.isValue]
    have hmul : (X ^ 2 + 5 * X - 1 : ℤ[X]) * (X ^ 2 - 5 * X - 1) =
        (X ^ 4 + 1) - C 27 * X ^ 2 := by
      simp only [map_ofNat]; ring
    have h27 : (Int.castRingHom (ZMod 3)) 27 = 0 := by decide
    symm
    rw [hmul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, h27, map_zero,
      zero_mul, sub_zero]
  modFactors_irreducible := fun _ j ↦ by
    obtain ⟨h0, h1⟩ := X_pow_four_add_one_mod3_factors_irr
    fin_cases j
    · exact h0
    · exact h1
  subset_not_dvd := by
    intro d hd_pos hd_lt hall S _ _ hSdeg
    have hd2 : d = 2 := by
      obtain ⟨T, hT⟩ := hasSubsetDegreeSum_iff.mp (hall 0)
      have hdeg_m : ∀ j : Fin 2,
          ((match j with | ⟨0, _⟩ => (X ^ 2 + 5 * X - 1 : ℤ[X]) | ⟨1, _⟩ => X ^ 2 - 5 * X - 1).map
            (Int.castRingHom (ZMod 3))).natDegree = 2 := by
        have : Fact (Nat.Prime 3) := ⟨by decide⟩
        intro j
        fin_cases j
        · rw [monic_quad_five_pos.natDegree_map]; compute_degree!
        · rw [monic_quad_five_neg.natDegree_map]; compute_degree!
      have hsum_even : ∑ j ∈ T,
          ((match j with | ⟨0, _⟩ => (X ^ 2 + 5 * X - 1 : ℤ[X]) | ⟨1, _⟩ => X ^ 2 - 5 * X - 1).map
            (Int.castRingHom (ZMod 3))).natDegree = 2 * T.card := by
        rw [Finset.sum_congr rfl fun j _ ↦ hdeg_m j, Finset.sum_const, smul_eq_mul, mul_comm]
      have hdeg4 : (X ^ 4 + 1 : ℤ[X]).natDegree = 4 := by compute_degree!
      omega
    have hcard : S.card = 2 := by
      have hdeg1 : ∀ j : Fin 4,
          ((match j with
            | ⟨0, _⟩ => (X - 2 : ℤ[X])
            | ⟨1, _⟩ => X + 2
            | ⟨2, _⟩ => X - 8
            | ⟨3, _⟩ => X + 8).natDegree) = 1 := fun j ↦ by
        fin_cases j
        · exact Polynomial.natDegree_X_sub_C 2
        · exact Polynomial.natDegree_X_add_C 2
        · exact Polynomial.natDegree_X_sub_C 8
        · exact Polynomial.natDegree_X_add_C 8
      rw [Finset.sum_congr rfl fun j _ ↦ hdeg1 j, Finset.sum_const, smul_eq_mul, mul_one] at hSdeg
      omega
    have h6 : S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} := by
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | (left; ext x; fin_cases x <;> decide)
        | (right; left; ext x; fin_cases x <;> decide)
        | (right; right; left; ext x; fin_cases x <;> decide)
        | (right; right; right; left; ext x; fin_cases x <;> decide)
        | (right; right; right; right; left; ext x; fin_cases x <;> decide)
        | (right; right; right; right; right; ext x; fin_cases x <;> decide)
    have hnotdvd_eval : ∀ (P Q : ℤ[X]) (x₀ : ℤ),
        Q.map (Int.castRingHom (ZMod 17)) = P.map (Int.castRingHom (ZMod 17)) →
        (∀ k, 2 * |Q.coeff k| < 17) →
        ¬ (Q.eval x₀ ∣ (X ^ 4 + 1 : ℤ[X]).eval x₀) →
        ¬ (symModPoly (17 ^ 1) P ∣ X ^ 4 + 1) := by
      intro P Q x₀ hmap hb hnd ⟨q, hq⟩
      have hsym : symModPoly (17 ^ 1) P = Q := by
        simpa only [pow_one] using symModPoly_eq_of_map_eq_of_two_mul_abs_lt (by decide) hmap hb
      rw [hsym] at hq
      exact hnd ⟨q.eval x₀, by simpa [Polynomial.eval_mul] using congrArg (Polynomial.eval x₀) hq⟩
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Finset.prod_pair (by decide)]
      refine hnotdvd_eval _ (X ^ 2 - 4) 0 ?_ ?_ ?_
      · have heq : (X - 2 : ℤ[X]) * (X + 2) = X ^ 2 - 4 := by ring
        rw [heq]
      · intro k; rcases k with _ | _ | _ | k <;> simp [Polynomial.coeff_X_pow]
      · simp
    · rw [Finset.prod_pair (by decide)]
      refine hnotdvd_eval _ (X ^ 2 + 7 * X - 1) 1 ?_ ?_ ?_
      · have heq : (X - 2 : ℤ[X]) * (X - 8) = (X ^ 2 + 7 * X - 1) - C 17 * (X - 1) := by
          simp only [map_ofNat]; ring
        have h17 : (Int.castRingHom (ZMod 17)) 17 = 0 := by decide
        symm; rw [heq, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, h17, map_zero,
          zero_mul, sub_zero]
      · intro k; rcases k with _ | _ | _ | k <;>
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      · simp
    · rw [Finset.prod_pair (by decide)]
      refine hnotdvd_eval _ (X ^ 2 + 6 * X + 1) 1 ?_ ?_ ?_
      · have heq : (X - 2 : ℤ[X]) * (X + 8) = (X ^ 2 + 6 * X + 1) - C 17 := by
          simp only [map_ofNat]; ring
        have h17 : (Int.castRingHom (ZMod 17)) 17 = 0 := by decide
        symm; rw [heq, Polynomial.map_sub, Polynomial.map_C, h17, map_zero, sub_zero]
      · intro k; rcases k with _ | _ | _ | k <;>
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      · simp
    · rw [Finset.prod_pair (by decide)]
      refine hnotdvd_eval _ (X ^ 2 - 6 * X + 1) 1 ?_ ?_ ?_
      · have heq : (X + 2 : ℤ[X]) * (X - 8) = (X ^ 2 - 6 * X + 1) - C 17 := by
          simp only [map_ofNat]; ring
        have h17 : (Int.castRingHom (ZMod 17)) 17 = 0 := by decide
        symm; rw [heq, Polynomial.map_sub, Polynomial.map_C, h17, map_zero, sub_zero]
      · intro k; rcases k with _ | _ | _ | k <;>
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      · simp
    · rw [Finset.prod_pair (by decide)]
      refine hnotdvd_eval _ (X ^ 2 - 7 * X - 1) 1 ?_ ?_ ?_
      · have heq : (X + 2 : ℤ[X]) * (X + 8) = (X ^ 2 - 7 * X - 1) + C 17 * (X + 1) := by
          simp only [map_ofNat]; ring
        have h17 : (Int.castRingHom (ZMod 17)) 17 = 0 := by decide
        symm; rw [heq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h17, map_zero,
          zero_mul, add_zero]
      · intro k; rcases k with _ | _ | _ | k <;>
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      · simp
    · rw [Finset.prod_pair (by decide)]
      refine hnotdvd_eval _ (X ^ 2 + 4) 0 ?_ ?_ ?_
      · have heq : (X - 8 : ℤ[X]) * (X + 8) = (X ^ 2 + 4) - C 17 * 4 := by
          simp only [map_ofNat]; ring
        have h17 : (Int.castRingHom (ZMod 17)) 17 = 0 := by decide
        symm; rw [heq, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, h17, map_zero,
          zero_mul, sub_zero]
      · intro k; rcases k with _ | _ | _ | k <;> simp [Polynomial.coeff_X_pow]
      · simp

/-! ### Classic Degree-4 Simple post-Musser Witness (`main.tex:145`) -/

private lemma monic_classic_deg4 :
    (X ^ 4 + 2 * X ^ 3 - X ^ 2 + 2 * X - 1 : ℤ[X]).Monic := by
  have hlt : (2 * X ^ 3 - X ^ 2 + 2 * X - 1 : ℤ[X]).degree < (X ^ 4 : ℤ[X]).degree := by
    have hle : (2 * X ^ 3 - X ^ 2 + 2 * X - 1 : ℤ[X]).degree ≤ (3 : ℕ) := by compute_degree!
    rw [Polynomial.degree_X_pow]
    exact hle.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  have heq : (X ^ 4 + 2 * X ^ 3 - X ^ 2 + 2 * X - 1 : ℤ[X]) =
      X ^ 4 + (2 * X ^ 3 - X ^ 2 + 2 * X - 1) := by ring
  rw [heq]
  exact (Polynomial.monic_X_pow 4).add_of_left hlt

/-- Classic `(2, 2)` and `(1, 3)` Simple post-Musser Certificate (`main.tex:145`) certifying
`f = X^4 + 2X^3 - X^2 + 2X - 1`: modulo `2` it factors as `(X^2 + X + 1)^2` (ruling out `d = 1, 3`),
and modulo `3` as `(X - 1)(X^3 - X + 1)` (ruling out `d = 2`). -/
noncomputable def simplePostMusserCert_classic_deg4 :
    SimplePostMusserCert (X ^ 4 + 2 * X ^ 3 - X ^ 2 + 2 * X - 1 : ℤ[X]) where
  numPrimes := 2
  primes := fun i ↦ match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3
  primes_prime := fun i ↦ by fin_cases i <;> decide
  lc_not_dvd := fun i ↦ by
    rw [monic_classic_deg4.leadingCoeff]
    fin_cases i <;> decide
  numFactors := fun _ ↦ 2
  factors := fun i j ↦ match i, j with
    | ⟨0, _⟩, _ => X ^ 2 + X + 1
    | ⟨1, _⟩, ⟨0, _⟩ => X - 1
    | ⟨1, _⟩, ⟨1, _⟩ => X ^ 3 - X + 1
  prod_mod := fun i ↦ by
    fin_cases i
    · rw [Fin.prod_univ_two]
      dsimp only [Fin.isValue]
      have hmul : (X ^ 2 + X + 1 : ℤ[X]) * (X ^ 2 + X + 1) =
          (X ^ 4 + 2 * X ^ 3 - X ^ 2 + 2 * X - 1) + C 2 * (2 * X ^ 2 + 1) := by
        simp only [map_ofNat]; ring
      have h2 : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
      symm
      rw [hmul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h2, map_zero,
        zero_mul, add_zero]
    · rw [Fin.prod_univ_two]
      dsimp only [Fin.isValue]
      have hmul : (X - 1 : ℤ[X]) * (X ^ 3 - X + 1) =
          (X ^ 4 + 2 * X ^ 3 - X ^ 2 + 2 * X - 1) - C 3 * X ^ 3 := by
        simp only [map_ofNat]; ring
      have h3 : (Int.castRingHom (ZMod 3)) 3 = 0 := by decide
      symm
      rw [hmul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, h3, map_zero,
        zero_mul, sub_zero]
  factors_irreducible := fun i j ↦ by
    fin_cases i
    · have : Fact (Nat.Prime 2) := ⟨by decide⟩
      dsimp only [Fin.isValue]
      have hmap : (X ^ 2 + X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2)) =
          (X ^ 2 + X + 1 : (ZMod 2)[X]) := by simp
      rw [hmap]
      have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      exact irreducible_of_no_roots_deg_le_three (by omega) (by omega) eval_zmod2_quad_ne_zero
    · have : Fact (Nat.Prime 3) := ⟨by decide⟩
      fin_cases j
      · dsimp only [Fin.isValue]
        have hmap : (X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = (X - 1 : (ZMod 3)[X]) := by
          simp
        rw [hmap]
        refine Polynomial.irreducible_of_degree_eq_one ?_
        simpa only [map_one] using Polynomial.degree_X_sub_C (1 : ZMod 3)
      · dsimp only [Fin.isValue]
        have hmap : (X ^ 3 - X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) =
            (X ^ 3 - X + 1 : (ZMod 3)[X]) := by simp
        rw [hmap]
        have hdeg : (X ^ 3 - X + 1 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!
        exact irreducible_of_no_roots_deg_le_three (by omega) (by omega) eval_zmod3_cubic_ne_zero
  degree_incompatible := by
    intro d hd_pos hd_lt
    have hdeg4 : (X ^ 4 + 2 * X ^ 3 - X ^ 2 + 2 * X - 1 : ℤ[X]).natDegree = 4 := by
      compute_degree!
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    have h2 : ((X ^ 2 + X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))).natDegree = 2 := by
      have : Fact (Nat.Prime 2) := ⟨by decide⟩
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      compute_degree!
    rcases hd_cases with rfl | rfl | rfl
    · refine ⟨0, ?_⟩
      rw [hasSubsetDegreeSum_iff]
      rintro ⟨S, hS⟩
      dsimp only [Fin.isValue] at hS
      rw [Finset.sum_congr rfl fun _ _ ↦ h2, Finset.sum_const, smul_eq_mul] at hS
      omega
    · refine ⟨1, ?_⟩
      rw [hasSubsetDegreeSum_iff]
      rintro ⟨S, hS⟩
      have h0 : ((X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 3))).natDegree = 1 := by
        have : Fact (Nat.Prime 3) := ⟨by decide⟩
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
        exact Polynomial.natDegree_X_sub_C 1
      have h1 : ((X ^ 3 - X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3))).natDegree = 3 := by
        have : Fact (Nat.Prime 3) := ⟨by decide⟩
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_one]
        compute_degree!
      by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S
      · have hSeq : S = {0, 1} := by ext x; fin_cases x <;> simp [h0S, h1S]
        rw [hSeq, Finset.sum_pair (by decide)] at hS
        dsimp only [Fin.isValue] at hS
        rw [h0, h1] at hS
        omega
      · have hSeq : S = {0} := by ext x; fin_cases x <;> simp [h0S, h1S]
        rw [hSeq, Finset.sum_singleton] at hS
        dsimp only [Fin.isValue] at hS
        rw [h0] at hS
        omega
      · have hSeq : S = {1} := by ext x; fin_cases x <;> simp [h0S, h1S]
        rw [hSeq, Finset.sum_singleton] at hS
        dsimp only [Fin.isValue] at hS
        rw [h1] at hS
        omega
      · have hSeq : S = ∅ := by ext x; fin_cases x <;> simp [h0S, h1S]
        rw [hSeq, Finset.sum_empty] at hS
        omega
    · refine ⟨0, ?_⟩
      rw [hasSubsetDegreeSum_iff]
      rintro ⟨S, hS⟩
      dsimp only [Fin.isValue] at hS
      rw [Finset.sum_congr rfl fun _ _ ↦ h2, Finset.sum_const, smul_eq_mul] at hS
      omega

/-- Irreducibility of `X^4 + 2X^3 - X^2 + 2X - 1 ∈ ℤ[X]` via `simplePostMusserCert_classic_deg4`.
-/
theorem irreducible_classic_deg4 :
    Irreducible (X ^ 4 + 2 * X ^ 3 - X ^ 2 + 2 * X - 1 : ℤ[X]) := by
  have hdeg : (X ^ 4 + 2 * X ^ 3 - X ^ 2 + 2 * X - 1 : ℤ[X]).natDegree = 4 := by compute_degree!
  exact simplePostMusserCert_classic_deg4.irreducible monic_classic_deg4.isPrimitive (by omega)

/-! ### Simple Certificate Witness Wired to Section 4's Bézout `powMod` Criterion -/

/-- Non-degenerate `SimpleCert` for `X^2 + 1` at `p = 3`, certifying irreducibility modulo `3`
via Section 4's Bézout repeated-squaring criterion `irreducible_of_bezout_powMod`
(`main.tex:125-127,187-191`). -/
def simpleCert_X_sq_add_one : SimpleCert (X ^ 2 + 1 : ℤ[X]) where
  p := 3
  hp := by decide
  lc_not_dvd := by
    have hmon : (X ^ 2 + 1 : ℤ[X]).Monic := (Polynomial.monic_X_pow 2).add_of_left (by simp)
    rw [hmon.leadingCoeff]
    decide
  irreducible_mod := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hmap : (X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = (X ^ 2 + 1 : (ZMod 3)[X]) := by
      simp
    rw [hmap]
    have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    refine irreducible_of_bezout_powMod (by omega) ?_
    intro j hj
    rw [hdeg] at hj
    have hj1 : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
    subst hj1
    rw [ZMod.card, pow_one, powMod_sub_X_mod_eq]
    have hmod : ((X ^ 3 - X : (ZMod 3)[X]) % (X ^ 2 + 1)) = X := by
      have hdiv : (X ^ 2 + 1 : (ZMod 3)[X]) ∣ (X ^ 3 - X) - X := by
        refine ⟨X, ?_⟩
        have h3 : (3 : (ZMod 3)[X]) = 0 := by
          rw [show (3 : (ZMod 3)[X]) = C (3 : ZMod 3) from (map_ofNat C 3).symm,
            show (3 : ZMod 3) = ((3 : ℕ) : ZMod 3) from rfl, ZMod.natCast_self, map_zero]
        calc X ^ 3 - X - X = (X ^ 2 + 1) * X - 3 * X := by ring
          _ = (X ^ 2 + 1) * X := by rw [h3]; ring
      rw [Polynomial.mod_eq_of_dvd_sub hdiv]
      refine Polynomial.mod_eq_self_iff (by intro h0; simp [h0] at hdeg) |>.mpr ?_
      rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hdeg),
        hdeg]
      decide
    rw [hmod]
    refine ⟨1, -X, ?_⟩
    ring

/-- Irreducibility of `X^2 + 1 ∈ ℤ[X]` via `simpleCert_X_sq_add_one`. -/
theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : ℤ[X]) := by
  have hmon : (X ^ 2 + 1 : ℤ[X]).Monic := (Polynomial.monic_X_pow 2).add_of_left (by simp)
  exact simpleCert_X_sq_add_one.irreducible hmon.isPrimitive

/-! ### Non-Monic Pre-Musser Witness on `2X^2 + 1` -/

private lemma leadingCoeff_two_X_sq_add_one : (2 * X ^ 2 + 1 : ℤ[X]).leadingCoeff = 2 := by
  have hdeg : (2 * X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  rw [Polynomial.leadingCoeff, hdeg]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

/-- Concrete non-degenerate `PreMusserNonMonicCert` on the non-monic primitive polynomial
`2X^2 + 1 ∈ ℤ[X]` using `p = 3, n = 3` (`3^3 = 27`), monic lifted factors `X - 11` and `X + 11`,
and Mignotte's bound. -/
noncomputable def preMusserNonMonicCert_two_X_sq_add_one :
    PreMusserNonMonicCert (2 * X ^ 2 + 1 : ℤ[X]) where
  p := 3
  hp := by decide
  n := 3
  lc_not_dvd := by
    rw [leadingCoeff_two_X_sq_add_one]
    decide
  squarefree_mod := by
    have h6_zmod : (6 : ZMod 3) = 0 := by decide
    have hmap : (2 * X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) =
        (2 * X ^ 2 + 1 : (ZMod 3)[X]) := by simp
    rw [hmap]
    refine squarefree_of_bezout_derivative (lam := 1) (mu := X) ?_
    have hd : derivative (2 * X ^ 2 + 1 : (ZMod 3)[X]) = 4 * X := by
      simp [Polynomial.derivative_pow, map_ofNat]
      ring
    rw [hd]
    have h6 : (6 : (ZMod 3)[X]) = 0 := by
      rw [show (6 : (ZMod 3)[X]) = C (6 : ZMod 3) from (map_ofNat C 6).symm, h6_zmod, map_zero]
    calc (1 : (ZMod 3)[X]) * (2 * X ^ 2 + 1) + X * (4 * X)
        = 6 * X ^ 2 + 1 := by ring
      _ = 1 := by rw [h6]; ring
  numFactors := 2
  factors := fun j ↦ match j with | ⟨0, _⟩ => X - 11 | ⟨1, _⟩ => X + 11
  factors_monic := fun j ↦ by
    fin_cases j
    · exact Polynomial.monic_X_sub_C 11
    · exact Polynomial.monic_X_add_C 11
  prod_mod_pow := by
    rw [leadingCoeff_two_X_sq_add_one, Fin.prod_univ_two]
    dsimp only [Fin.isValue]
    have hmul : C (2 : ℤ) * ((X - 11 : ℤ[X]) * (X + 11)) =
        (2 * X ^ 2 + 1) - C 27 * 9 := by
      simp only [map_ofNat]; ring
    have h27 : (Int.castRingHom (ZMod (3 ^ 3))) 27 = 0 := by decide
    symm
    rw [hmul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, h27, map_zero,
      zero_mul, sub_zero]
  factors_irreducible_mod := fun j ↦ by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    fin_cases j
    · dsimp only [Fin.isValue]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
      refine Polynomial.irreducible_of_degree_eq_one ?_
      rw [show (11 : (ZMod 3)[X]) = C 11 from (map_ofNat C 11).symm]
      exact Polynomial.degree_X_sub_C (11 : ZMod 3)
    · dsimp only [Fin.isValue]
      simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat]
      refine Polynomial.irreducible_of_degree_eq_one ?_
      rw [show (11 : (ZMod 3)[X]) = C 11 from (map_ofNat C 11).symm]
      exact Polynomial.degree_X_add_C (11 : ZMod 3)
  factor_coeff_bound := fun g hg k ↦ by
    have hdeg : (2 * X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    have hf0 : (2 * X ^ 2 + 1 : ℤ[X]) ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
    rw [leadingCoeff_two_X_sq_add_one, abs_mul]
    have hg_lt : 2 * |g.coeff k| < (10 : ℤ) := by
      have hsupp :
          ∑ j ∈ (2 * X ^ 2 + 1 : ℤ[X]).support, ((2 * X ^ 2 + 1 : ℤ[X]).coeff j).natAbs ^ 2 =
            5 := by
        have hsub : (2 * X ^ 2 + 1 : ℤ[X]).support ⊆ Finset.range 3 := fun j hj ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le
            (hdeg ▸ Polynomial.le_natDegree_of_mem_supp j hj))
        have hsum_eq :
            ∑ j ∈ (2 * X ^ 2 + 1 : ℤ[X]).support, ((2 * X ^ 2 + 1 : ℤ[X]).coeff j).natAbs ^ 2 =
              ∑ j ∈ Finset.range 3, ((2 * X ^ 2 + 1 : ℤ[X]).coeff j).natAbs ^ 2 := by
          refine Finset.sum_subset hsub fun j _ hj ↦ ?_
          rw [Polynomial.mem_support_iff, not_not] at hj
          rw [hj]
          simp
        rw [hsum_eq]
        simp [Finset.sum_range_succ, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      refine two_mul_abs_coeff_lt_of_mignotte hf0 hg ?_ k
      rw [hdeg, hsupp]
      decide
    norm_num at hg_lt ⊢
    omega
  subset_not_dvd := by
    rw [leadingCoeff_two_X_sq_add_one]
    intro S hne hpr
    have hS_cases : S = {0} ∨ S = {1} := by
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · exfalso; apply hpr; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
      · right; ext x; fin_cases x <;> simp [h0, h1]
      · exfalso; obtain ⟨x, hx⟩ := hne; fin_cases x <;> contradiction
    rcases hS_cases with rfl | rfl
    · rw [Finset.prod_singleton]
      dsimp only [Fin.isValue]
      have hlift : symModPoly (3 ^ 3) (C 2 * (X - 11 : ℤ[X])) = 2 * X + 5 := by
        refine symModPoly_eq_of_map_eq_of_two_mul_abs_lt (by decide) ?_ fun k ↦ ?_
        · have heq : C (2 : ℤ) * (X - 11 : ℤ[X]) = (2 * X + 5) - C 27 := by
            simp only [map_ofNat]; ring
          have h27 : (Int.castRingHom (ZMod (3 ^ 3))) 27 = 0 := by decide
          symm; rw [heq, Polynomial.map_sub, Polynomial.map_C, h27, map_zero, sub_zero]
        · rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]
      rw [hlift]
      rintro ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval 0) hq
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat] at hev
      omega
    · rw [Finset.prod_singleton]
      dsimp only [Fin.isValue]
      have hlift : symModPoly (3 ^ 3) (C 2 * (X + 11 : ℤ[X])) = 2 * X - 5 := by
        refine symModPoly_eq_of_map_eq_of_two_mul_abs_lt (by decide) ?_ fun k ↦ ?_
        · have heq : C (2 : ℤ) * (X + 11 : ℤ[X]) = (2 * X - 5) + C 27 := by
            simp only [map_ofNat]; ring
          have h27 : (Int.castRingHom (ZMod (3 ^ 3))) 27 = 0 := by decide
          symm; rw [heq, Polynomial.map_add, Polynomial.map_C, h27, map_zero, add_zero]
        · rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]
      rw [hlift]
      rintro ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval 0) hq
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat] at hev
      omega

/-- Irreducibility of the non-monic polynomial `2X^2 + 1 ∈ ℤ[X]` via
`preMusserNonMonicCert_two_X_sq_add_one`. -/
theorem irreducible_two_X_sq_add_one : Irreducible (2 * X ^ 2 + 1 : ℤ[X]) := by
  have hprim : (2 * X ^ 2 + 1 : ℤ[X]).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_content_eq_one]
    have h1 : (2 * X ^ 2 + 1 : ℤ[X]).content ∣ 1 := by
      have hdvd : (2 * X ^ 2 + 1 : ℤ[X]).content ∣ (2 * X ^ 2 + 1 : ℤ[X]).coeff 0 :=
        Polynomial.content_dvd_coeff 0
      simpa [Polynomial.coeff_X_pow] using hdvd
    exact (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one h1)).eq_of_normalized
      Polynomial.normalize_content normalize_one
  have hdeg : (2 * X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  exact preMusserNonMonicCert_two_X_sq_add_one.irreducible hprim (by omega)

/-! ### Verified Factorisation Certificate Witness (Problem 1, `main.tex:72-74`) -/

/-- Concrete `FactorisationCert` solving Problem 1 (`prob:fact`, `main.tex:72-74`) for
`f = (X^2 + 1)(X^4 + 1) = X^6 + X^4 + X^2 + 1`. -/
noncomputable def factorisationCert_example :
    FactorisationCert ((X ^ 2 + 1) * (X ^ 4 + 1) : ℤ[X]) where
  factors := [X ^ 2 + 1, X ^ 4 + 1]
  prod_eq := by simp
  factors_irreducible := fun g hg ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact irreducible_X_sq_add_one
    · exact irreducible_X_pow_four_add_one

end Papers.arxiv_2409_09533
