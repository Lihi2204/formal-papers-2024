module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12688.KnownClassTable3

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Frobenius
import Papers.arxiv_2407_12688.KnownClassProp49

/-!
# Proposition 4.11: All-$k$ QM-Inequivalence for Table 3 Rows 17 and 18

This module establishes Proposition 4.11 (`\label{P8}`, Table 3 Rows 17 `[YD2]` and 18 `[ZZH]`)
of Sartaj Ul Hasan and Ramandeep Kaur, *Some new classes of permutation polynomials and their
compositional inverses* (`arXiv:2407.12688`, `main.tex`, lines
775–782) for arbitrary $k$ under the sharp non-additivity hypothesis on $x \mapsto x^s$ over
$\mathbb{F}_{p^m}$:

1. **`not_isQMEquivalent_cubicTrace_table3Row17`**: for all $0 < m, s, s'$ with
   $(p^k - 1) s' \equiv 0 \pmod{p^{3m} - 1}$ and $x \mapsto x^s$ non-additive on
   $\mathbb{F}_{p^m}$, no cubic local-method permutation polynomial over $\mathbb{F}_{p^{3m}}$ is
   QM-equivalent to `table3Row17Poly (GaloisField p (3 * m)) p k s'`.
   - When $3m \mid k$, Row 17 evaluates to $X$, handled by
     `not_isQMEquivalent_cubicTrace_of_isQLinearized_prime`.
   - When $m \mid k$ and $3m \nmid k$, Row 17 has a $(p^m)$-linearized inner part, handled by
     `not_isQMEquivalent_cubicTrace_of_linear_add_pow`.
   - When $m \nmid k$, the $F^\times$-homogeneity relation on the image of
     $\ker(\mathrm{Tr}_m^{3m})$ expresses $(y^{p^k} - y)^{s'}$ as $\lambda y + \mu y^{p^k}$,
     whose cyclic-gap shift ($2 k_0 \neq 3m$) or pigeonhole/character separation ($2 k_0 = 3m$)
     yields a contradiction.
2. **`not_isQMEquivalent_cubicTrace_table3Row18`**: the characteristic-$2$ specialization to
   `table3Row18Poly (GaloisField 2 (3 * m)) k s'`.

## Source correspondence

* `main.tex` (`\label{P8}`, lines 775–782; Table 3 Rows 17–18):
  `not_isQMEquivalent_cubicTrace_table3Row17`, `not_isQMEquivalent_cubicTrace_table3Row18`.

## Formalization Notes

* None in the repaired theorems proved here; see `KnownClassProps410And411.lean` for the
  counterexample `exists_counterexample_prop411_qm_additive` showing that non-additivity of
  $x \mapsto x^s$ on $\mathbb{F}_q$ is necessary when $m \nmid k$.
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

private lemma pow_prime_pow_gcd_eq_self {E : Type*} [CommMonoid E] {p : ℕ} (x : E) :
    ∀ a b : ℕ, x ^ (p ^ a) = x → x ^ (p ^ b) = x → x ^ (p ^ Nat.gcd a b) = x := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b => intro _ hb; rw [Nat.gcd_zero_left]; exact hb
  | H1 a b _ ih =>
    intro ha_eq hb_eq
    rw [Nat.gcd_rec]
    apply ih _ ha_eq
    have hpow_mul : ∀ t : ℕ, x ^ (p ^ (a * t)) = x := fun t ↦ by
      induction t with
      | zero => simp only [mul_zero, pow_zero, pow_one]
      | succ t iht => rw [Nat.mul_succ, pow_add, pow_mul, iht, ha_eq]
    have hb_rw : x ^ (p ^ (b % a)) = x ^ (p ^ b) := by
      conv_rhs => rw [← Nat.div_add_mod b a, pow_add, pow_mul, hpow_mul (b / a)]
    rw [hb_rw, hb_eq]

private lemma pow_prime_pow_eq_self_of_dvd {E : Type*} [CommMonoid E] {p d k : ℕ} (x : E)
    (hd : d ∣ k) (hx : x ^ (p ^ d) = x) : x ^ (p ^ k) = x := by
  obtain ⟨r, rfl⟩ := hd
  induction r with
  | zero => simp only [mul_zero, pow_zero, pow_one]
  | succ r ihr => rw [Nat.mul_succ, pow_add, pow_mul, ihr, hx]

private lemma pow_prime_pow_mod_three_mul {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (x : GaloisField p (3 * m)) (k : ℕ) :
    x ^ (p ^ k) = x ^ (p ^ (k % (3 * m))) := by
  have hx : x ^ (p ^ (3 * m * (k / (3 * m)))) = x :=
    pow_prime_pow_eq_self_of_dvd x (dvd_mul_right (3 * m) _) (pow_card_eq_self_galoisField hm x)
  conv_lhs => rw [← Nat.div_add_mod k (3 * m), pow_add, pow_mul, hx]

private lemma sub_pow_char_pow {E : Type*} [CommRing E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (n : ℕ) (x y : E) : (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) := by
  simpa only [iterateFrobenius_def] using map_sub (iterateFrobenius E p n) x y

private lemma isQLinearized_X_pow_sub_X (E : Type*) [CommRing E] (q r : ℕ) :
    (X ^ (q ^ r) - X : E[X]).IsQLinearized q := by
  rw [sub_eq_add_neg]
  exact Polynomial.IsQLinearized.add
    (by simpa only [map_one, one_mul] using Polynomial.IsQLinearized.C_mul_X_pow q r (1 : E))
    (by simpa only [map_neg, map_one, neg_mul, one_mul] using
      Polynomial.IsQLinearized.C_mul_X q (-1 : E))

private lemma natCard_range_frobSub {p m k : ℕ} [Fact p.Prime] (hm : 0 < m) :
    let E := GaloisField p (3 * m)
    Nat.card (Set.range (fun x : E ↦ x ^ (p ^ k) - x)) =
      p ^ (3 * m - Nat.gcd k (3 * m)) := by
  let E := GaloisField p (3 * m)
  set d := Nat.gcd k (3 * m)
  have hp : p.Prime := Fact.out
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hd_dvd : d ∣ 3 * m := Nat.gcd_dvd_right k (3 * m)
  have hd_le : d ≤ 3 * m := Nat.le_of_dvd h3m_pos hd_dvd
  have hker_iff : ∀ x : E, x ^ (p ^ k) - x = 0 ↔ x ∈ baseField p d (3 * m) := fun x ↦ by
    rw [sub_eq_zero, mem_baseField_iff]
    exact ⟨fun hxk ↦ pow_prime_pow_gcd_eq_self x k (3 * m) hxk (pow_card_eq_self_galoisField hm x),
      fun hxd ↦ pow_prime_pow_eq_self_of_dvd x (Nat.gcd_dvd_left k (3 * m)) hxd⟩
  let φ : E →+ E :=
    { toFun := fun x ↦ x ^ (p ^ k) - x
      map_zero' := by rw [zero_pow (pow_pos hp.pos k).ne', sub_self]
      map_add' := fun x y ↦ by rw [add_pow_char_pow]; ring }
  have hker_eq : (φ.ker : Set E) = (baseField p d (3 * m) : Set E) := by
    ext x; exact hker_iff x
  have hrange_eq : Set.range (fun x : E ↦ x ^ (p ^ k) - x) = (φ.range : Set E) := rfl
  dsimp only
  rw [hrange_eq]
  have hmul : Nat.card φ.range * Nat.card φ.ker = Nat.card E := by
    have h1 := AddSubgroup.card_mul_index φ.ker
    rw [AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, mul_comm] at h1
    exact h1
  have hcard_ker : Nat.card φ.ker = p ^ d := by
    rw [show Nat.card φ.ker = Nat.card (φ.ker : Set E) from rfl, hker_eq]
    exact natCard_baseField h3m_pos hd_dvd
  have hcard_E : Nat.card E = p ^ (3 * m) := GaloisField.card p (3 * m) h3m_pos.ne'
  rw [hcard_ker, hcard_E] at hmul
  have hpow_eq : p ^ (3 * m) = p ^ (3 * m - d) * p ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd_le]
  rw [hpow_eq] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos d) hmul

private lemma exists_shift_lt_two_mul {m k₀ k₂ : ℕ} (hk0_pos : 0 < k₀) (hk0_lt : k₀ < 3 * m)
    (hk2_pos : 0 < k₂) (hk2_lt : k₂ < 3 * m) (hne : k₀ ≠ k₂) (hndvd : ¬ m ∣ k₀) :
    ∃ t : ℕ, t % (3 * m) < 2 * m ∧ (k₀ + t) % (3 * m) < 2 * m ∧ (k₂ + t) % (3 * m) < 2 * m := by
  rcases lt_or_gt_of_ne hne with h02 | h20
  · by_cases hg3 : k₂ < 2 * m
    · refine ⟨0, by rw [Nat.zero_mod]; omega, ?_, ?_⟩
      · rw [add_zero, Nat.mod_eq_of_lt hk0_lt]; omega
      · rw [add_zero, Nat.mod_eq_of_lt hk2_lt]; omega
    · by_cases hg1 : m + 1 ≤ k₀
      · refine ⟨3 * m - k₀, ?_, ?_, ?_⟩
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.add_sub_cancel' hk0_lt.le, Nat.mod_self]; omega
        · rw [show k₂ + (3 * m - k₀) = 3 * m + (k₂ - k₀) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]; omega
      · have hg2 : m + 1 ≤ k₂ - k₀ := by
          by_contra hlt
          have : k₀ = m := by omega
          exact hndvd ⟨1, by omega⟩
        refine ⟨3 * m - k₂, ?_, ?_, ?_⟩
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.add_sub_cancel' hk2_lt.le, Nat.mod_self]; omega
  · by_cases hg3 : k₀ < 2 * m
    · refine ⟨0, by rw [Nat.zero_mod]; omega, ?_, ?_⟩
      · rw [add_zero, Nat.mod_eq_of_lt hk0_lt]; omega
      · rw [add_zero, Nat.mod_eq_of_lt hk2_lt]; omega
    · by_cases hg1 : m + 1 ≤ k₂
      · refine ⟨3 * m - k₂, ?_, ?_, ?_⟩
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show k₀ + (3 * m - k₂) = 3 * m + (k₀ - k₂) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.add_sub_cancel' hk2_lt.le, Nat.mod_self]; omega
      · have hg2 : m + 1 ≤ k₀ - k₂ := by
          by_contra hlt
          have : k₀ = 2 * m := by omega
          exact hndvd ⟨2, by omega⟩
        refine ⟨3 * m - k₀, ?_, ?_, ?_⟩
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.add_sub_cancel' hk0_lt.le, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma not_dvd_of_not_add_pow {F : Type*} [Field F] [Finite F] {s : ℕ} (hs : 0 < s)
    (hpow : ∃ u v : F, (u + v) ^ s ≠ u ^ s + v ^ s) :
    ¬ (Nat.card F - 1) ∣ (s - 1) := by
  intro ⟨r, hr⟩
  obtain ⟨u, v, huv⟩ := hpow
  let _ : Fintype F := Fintype.ofFinite F
  have hpow_id : ∀ z : F, z ^ s = z := fun z ↦ by
    by_cases hz : z = 0
    · rw [hz, zero_pow hs.ne']
    · have hz1 : z ^ (Nat.card F - 1) = 1 := by
        rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one z hz
      have hs_eq : s = (Nat.card F - 1) * r + 1 := by omega
      rw [hs_eq, pow_add, pow_mul, hz1, one_pow, one_mul, pow_one]
  exact huv (by rw [hpow_id (u + v), hpow_id u, hpow_id v])

private lemma not_isQMEquivalent_cubicTrace_table3Row17_not_dvd {p m k s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s') (hndvd_mk : ¬ m ∣ k)
    (hmod : (p ^ k - 1) * s' ≡ 0 [MOD p ^ (3 * m) - 1])
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (hs_cop : s.Coprime (p ^ m - 1)) (hndvd : ¬ (p ^ m - 1) ∣ (s - 1))
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m)) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row17Poly (GaloisField p (3 * m)) p k s') := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  set q := p ^ m
  have hp : p.Prime := Fact.out
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hcardE : Nat.card E = p ^ (3 * m) := GaloisField.card p (3 * m) h3m_pos.ne'
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
    have hq_eq : q = 2 := by omega
    rw [hq_eq] at hndvd
    exact hndvd (one_dvd _)
  have hcharE : CharP E p := inferInstance
  have hLt_smul : ∀ (c : F) (x : E),
      L_t.eval (algebraMap F E c * x) = algebraMap F E c * L_t.eval x := fun c x ↦ by
    have h := hLt; rw [← hcardF] at h
    rw [← Algebra.smul_def, ← Algebra.smul_def]; exact h.eval_smul c x
  have hTr_smul : ∀ (c : F) (x : E),
      Tr.eval (algebraMap F E c * x) = algebraMap F E c * Tr.eval x := fun c x ↦ by
    have h : Tr.IsQLinearized (Nat.card F) :=
      hcardF.symm ▸ isQLinearized_relTracePoly E p m (3 * m)
    rw [← Algebra.smul_def, ← Algebra.smul_def]; exact h.eval_smul c x
  intro hqm
  obtain ⟨e, he1, he2, hcop_e, α, hα, β, hβ, heval⟩ := hqm.symm
  rw [hcardE] at he2 hcop_e
  set k₀ := k % (3 * m)
  have hk0_lt : k₀ < 3 * m := Nat.mod_lt k h3m_pos
  have hmk0 : ¬ m ∣ k₀ := by
    intro hdvd
    apply hndvd_mk
    rw [← Nat.div_add_mod k (3 * m)]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left m 3) _) hdvd
  have hk0_pos : 0 < k₀ := by
    by_contra h0
    have : k₀ = 0 := by omega
    exact hmk0 (this ▸ dvd_zero m)
  let w : E → E := fun y ↦ (y ^ (p ^ k₀) - y) ^ s'
  have hg_eval : ∀ y : E, (table3Row17Poly E p k s').eval y = y + w y := fun y ↦ by
    rw [eval_table3Row17Poly, pow_prime_pow_mod_three_mul hm y k]
  have hw_fix : ∀ y : E, (w y) ^ (p ^ k₀) = w y := fun y ↦ by
    dsimp only [w]
    rw [← pow_prime_pow_mod_three_mul hm _ k, ← pow_mul]
    set z := y ^ (p ^ k₀) - y
    by_cases hz : z = 0
    · rw [hz, zero_pow (Nat.mul_pos hs' (pow_pos hp.pos k)).ne', zero_pow hs'.ne']
    · have h1pk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hsub1 : 1 ≤ (p ^ k - 1) * s' ∨ (p ^ k - 1) * s' = 0 := by omega
      have hpow_mul_1 : z ^ ((p ^ k - 1) * s') = 1 := by
        obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (Nat.zero_le _)).mp hmod.symm
        rw [Nat.sub_zero] at ht
        let _ : Fintype E := Fintype.ofFinite E
        have hz1 : z ^ (p ^ (3 * m) - 1) = 1 := by
          rw [← hcardE, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one z hz
        rw [ht, pow_mul, hz1, one_pow]
      have hexp : s' * p ^ k = (p ^ k - 1) * s' + s' := by
        calc s' * p ^ k = s' * (p ^ k - 1 + 1) := by rw [Nat.sub_add_cancel h1pk]
          _ = (p ^ k - 1) * s' + s' := by ring
      rw [hexp, pow_add, hpow_mul_1, one_mul]
  let S : Set E := {y : E | Tr.eval (β * y ^ e) = 0}
  have hbij : Function.Bijective (fun y : E ↦ β * y ^ e) := by
    have hp1 : ((C β * X) : E[X]).IsPermutation := (IsUnit.mk0 β hβ).isPermutation_C_mul_X
    have hp2 : (X ^ e : E[X]).IsPermutation :=
      (FiniteField.isPermutation_X_pow_iff he1).mpr (hcardE.symm ▸ hcop_e)
    have hp3 : Function.Bijective (fun y : E ↦ ((C β * X).comp (X ^ e : E[X])).eval y) :=
      Polynomial.isPermutation_iff.mp (hp1.comp hp2)
    simpa only [eval_comp, eval_mul, eval_C, eval_X, eval_X_pow] using hp3
  have hcardS : Nat.card S = p ^ (2 * m) := by
    let eB := Equiv.ofBijective (fun y : E ↦ β * y ^ e) hbij
    have heqv1 : S ≃ {x : E | Tr.eval x = 0} :=
      Equiv.subtypeEquiv eB fun y ↦ by simp [S, eB]
    have heqv2 : {x : E | Tr.eval x = 0} ≃ LinearMap.ker (Algebra.trace F E) :=
      Equiv.subtypeEquivRight fun x ↦ by
        rw [Set.mem_ofPred_eq, LinearMap.mem_ker,
          eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) x,
          ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
    rw [Nat.card_congr (heqv1.trans heqv2), FiniteField.natCard_ker_trace,
      finrank_baseField_three_mul hm, hcardF, ← pow_mul, mul_comm m 2]
  have hS_scale : ∀ (u : F) (y : E), y ∈ S → algebraMap F E u * y ∈ S := fun u y hy ↦ by
    change Tr.eval (β * (algebraMap F E u * y) ^ e) = 0
    have harg : β * (algebraMap F E u * y) ^ e = algebraMap F E (u ^ e) * (β * y ^ e) := by
      rw [mul_pow, ← map_pow]; ring
    rw [harg, hTr_smul, show Tr.eval (β * y ^ e) = 0 from hy, mul_zero]
  have hg_scale : ∀ (u : F) (y : E), y ∈ S →
      (table3Row17Poly E p k s').eval (algebraMap F E u * y) =
        algebraMap F E (u ^ e) * (table3Row17Poly E p k s').eval y := fun u y hy ↦ by
    rw [heval (algebraMap F E u * y), heval y]
    simp only [eval_add, eval_pow]
    have harg : β * (algebraMap F E u * y) ^ e = algebraMap F E (u ^ e) * (β * y ^ e) := by
      rw [mul_pow, ← map_pow]; ring
    rw [harg, hLt_smul, hTr_smul, show Tr.eval (β * y ^ e) = 0 from hy, zero_pow hs.ne',
      mul_zero, zero_pow hs.ne', add_zero, add_zero]
    ring
  have heq_w : ∀ (u : F) (y : E), y ∈ S →
      ((algebraMap F E (u ^ e)) ^ (p ^ k₀) - algebraMap F E (u ^ e)) * w y =
        (algebraMap F E (u ^ e) - algebraMap F E u) * y -
          ((algebraMap F E (u ^ e)) ^ (p ^ k₀) - (algebraMap F E u) ^ (p ^ k₀)) *
            y ^ (p ^ k₀) := by
    intro u y hy
    have h1 := hg_scale u y hy
    rw [hg_eval, hg_eval] at h1
    have h2 : ((algebraMap F E u * y + w (algebraMap F E u * y)) : E) ^ (p ^ k₀) =
        (algebraMap F E (u ^ e) * (y + w y)) ^ (p ^ k₀) := congrArg (· ^ (p ^ k₀)) h1
    rw [add_pow_char_pow, mul_pow, hw_fix, mul_pow, add_pow_char_pow, hw_fix] at h2
    linear_combination h1 - h2
  have hcopF : e.Coprime (q - 1) := by
    have hdvd : (q - 1) ∣ (p ^ (3 * m) - 1) := by
      rw [show 3 * m = m * 3 by ring, pow_mul]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 3
    exact hcop_e.coprime_dvd_right hdvd
  obtain ⟨u₀, hD_ne⟩ : ∃ u₀ : F,
      (algebraMap F E (u₀ ^ e)) ^ (p ^ k₀) - algebraMap F E (u₀ ^ e) ≠ 0 := by
    obtain ⟨gF, hgF⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf gF = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hgF, Nat.card_units, hcardF]
    refine ⟨(gF : F), fun h0 ↦ ?_⟩
    have hpowF_eq : (gF ^ e : Fˣ) ^ (p ^ k₀) = gF ^ e := by
      apply Units.ext
      have halg : algebraMap F E ((gF : F) ^ e) ^ (p ^ k₀) = algebraMap F E ((gF : F) ^ e) :=
        sub_eq_zero.mp h0
      rw [← map_pow] at halg
      simpa only [Units.val_pow_eq_pow_val] using (algebraMap F E).injective halg
    set k₁ := k₀ % m
    have hk1_pos : 0 < k₁ := by
      by_contra h0'; apply hmk0; exact Nat.dvd_of_mod_eq_zero (by omega)
    have hk1_lt : k₁ < m := Nat.mod_lt k₀ hm
    have hg_fix_m : ∀ z : F, z ^ q = z := fun z ↦ by
      apply (algebraMap F E).injective
      rw [map_pow]
      exact mem_baseField_iff.mp z.2
    have hg_pow_k1 : (gF ^ e : Fˣ) ^ (p ^ k₁) = gF ^ e := by
      apply Units.ext
      have hdiv : ((gF ^ e : Fˣ) : F) ^ (p ^ k₀) = ((gF ^ e : Fˣ) : F) ^ (p ^ k₁) := by
        have hm_fix : ∀ t : ℕ, ((gF ^ e : Fˣ) : F) ^ (p ^ (m * t)) = ((gF ^ e : Fˣ) : F) := by
          intro t; induction t with
          | zero => simp
          | succ t iht => rw [Nat.mul_succ, pow_add, pow_mul, iht, hg_fix_m]
        conv_lhs => rw [← Nat.div_add_mod k₀ m, pow_add, pow_mul, hm_fix (k₀ / m)]
      have h1 : ((gF ^ e : Fˣ) : F) ^ (p ^ k₀) = ((gF ^ e : Fˣ) : F) := by
        simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hpowF_eq
      exact hdiv.symm.trans h1
    have h1pk1 : 1 ≤ p ^ k₁ := Nat.one_le_pow k₁ p hp.pos
    have hpow_1 : (gF ^ e : Fˣ) ^ (p ^ k₁ - 1) = 1 := by
      apply mul_right_cancel (b := gF ^ e)
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel h1pk1, hg_pow_k1]
    have hdvd1 : (q - 1) ∣ e * (p ^ k₁ - 1) := by
      rw [← hord, orderOf_dvd_iff_pow_eq_one, pow_mul]
      exact hpow_1
    have hdvd2 : (q - 1) ∣ (p ^ k₁ - 1) := hcopF.symm.dvd_of_dvd_mul_left hdvd1
    have hpk1_pos : 0 < p ^ k₁ - 1 := by
      have : p ≤ p ^ k₁ := Nat.le_self_pow hk1_pos.ne' p
      have : 2 ≤ p := hp.two_le
      omega
    have hpk1_lt : p ^ k₁ < q := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr hk1_lt
    have hle := Nat.le_of_dvd hpk1_pos hdvd2
    omega
  set D : E := (algebraMap F E (u₀ ^ e)) ^ (p ^ k₀) - algebraMap F E (u₀ ^ e)
  set lam : E := (algebraMap F E (u₀ ^ e) - algebraMap F E u₀) / D
  set mu : E := -((algebraMap F E (u₀ ^ e)) ^ (p ^ k₀) - (algebraMap F E u₀) ^ (p ^ k₀)) / D
  have hw_formula : ∀ y ∈ S, w y = lam * y + mu * y ^ (p ^ k₀) := fun y hy ↦ by
    have h := heq_w u₀ y hy
    dsimp only [lam, mu]
    field_simp [hD_ne]
    linear_combination h
  set k₂ := (2 * k₀) % (3 * m)
  have hS_poly_eq : ∀ y ∈ S,
      mu ^ (p ^ k₀) * y ^ (p ^ k₂) + (lam ^ (p ^ k₀) - mu) * y ^ (p ^ k₀) - lam * y = 0 := by
    intro y hy
    have h1 := hw_fix y
    rw [hw_formula y hy] at h1
    rw [add_pow_char_pow, mul_pow, mul_pow, ← pow_mul y (p ^ k₀) (p ^ k₀), ← pow_add,
      show k₀ + k₀ = 2 * k₀ by ring, pow_prime_pow_mod_three_mul hm y (2 * k₀)] at h1
    linear_combination h1
  let _ : Fintype S := Fintype.ofFinite S
  have hcardS_fin : Fintype.card S = p ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card, hcardS]
  by_cases h2k0 : 2 * k₀ = 3 * m
  · have hk2_0 : k₂ = 0 := by dsimp only [k₂]; rw [h2k0, Nat.mod_self]
    have hk0_lt_2m : k₀ < 2 * m := by omega
    let P₁ : E[X] := C (lam ^ (p ^ k₀) - mu) * X ^ (p ^ k₀) + C (mu ^ (p ^ k₀) - lam) * X
    have hP1_eval : ∀ y : S, P₁.eval (y : E) = 0 := fun ⟨y, hy⟩ ↦ by
      have h := hS_poly_eq y hy
      rw [hk2_0, pow_zero, pow_one] at h
      simp only [P₁, eval_add, eval_mul, eval_C, eval_X_pow, eval_X]
      linear_combination h
    have hP1_deg : P₁.natDegree < Fintype.card S := by
      rw [hcardS_fin]
      have hlt : p ^ k₀ < p ^ (2 * m) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr hk0_lt_2m
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (natDegree_C_mul_X_pow_le _ _).trans_lt hlt
      · exact ((natDegree_C_mul_le _ X).trans natDegree_X_le).trans_lt
          (lt_of_lt_of_le (Nat.one_lt_pow hk0_pos.ne' hp.one_lt) hlt.le)
    have hP1_zero : P₁ = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P₁ Subtype.val_injective hP1_eval
        hP1_deg
    have hpk0_ne1 : p ^ k₀ ≠ 1 := (Nat.one_lt_pow hk0_pos.ne' hp.one_lt).ne'
    have hmu_eq : mu = lam ^ (p ^ k₀) := by
      have hc := congrArg (fun P : E[X] ↦ P.coeff (p ^ k₀)) hP1_zero
      simp only [P₁, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_zero,
        ite_true, ite_eq_right hpk0_ne1, add_zero] at hc
      exact (sub_eq_zero.mp hc).symm
    let R : Set E := Set.range (fun z : E ↦ z ^ (p ^ k₀) - z)
    let _ : Fintype R := Fintype.ofFinite R
    have hk0_dvd : k₀ ∣ 3 * m := ⟨2, by omega⟩
    have hcardR : Fintype.card R = p ^ k₀ := by
      rw [← Nat.card_eq_fintype_card, natCard_range_frobSub hm,
        Nat.gcd_eq_left hk0_dvd, show 3 * m - k₀ = k₀ by omega]
    have hcard_lt : Fintype.card R < Fintype.card S := by
      rw [hcardR, hcardS_fin]
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mpr hk0_lt_2m
    let ψ : S → R := fun y ↦ ⟨(y : E) ^ (p ^ k₀) - (y : E), ⟨(y : E), rfl⟩⟩
    obtain ⟨y₁, y₂, hy_ne, hψ⟩ := Fintype.exists_ne_map_eq_of_card_lt ψ hcard_lt
    have hψ_val : (y₁ : E) ^ (p ^ k₀) - (y₁ : E) = (y₂ : E) ^ (p ^ k₀) - (y₂ : E) :=
      congrArg Subtype.val hψ
    set z : E := (y₁ : E) - (y₂ : E)
    have hz_ne0 : z ≠ 0 := sub_ne_zero.mpr (fun h ↦ hy_ne (Subtype.ext h))
    have hz_fix : z ^ (p ^ k₀) = z := by
      dsimp only [z]
      rw [sub_pow_char_pow p k₀]
      linear_combination hψ_val
    have hw_eq : w (y₁ : E) = w (y₂ : E) := by
      dsimp only [w]; rw [hψ_val]
    have hmu_neg : mu = -lam := by
      have h1 := hw_formula y₁.1 y₁.2
      have h2 := hw_formula y₂.1 y₂.2
      have hsub : (lam + mu) * z = 0 := by
        calc (lam + mu) * z = lam * z + mu * z ^ (p ^ k₀) := by rw [hz_fix]; ring
          _ = (lam * y₁.1 + mu * y₁.1 ^ (p ^ k₀)) - (lam * y₂.1 + mu * y₂.1 ^ (p ^ k₀)) := by
              dsimp only [z]; rw [sub_pow_char_pow p k₀]; ring
          _ = w y₁.1 - w y₂.1 := by rw [← h1, ← h2]
          _ = 0 := by rw [hw_eq, sub_self]
      have hlm : lam + mu = 0 := (mul_eq_zero.mp hsub).resolve_right hz_ne0
      exact eq_neg_of_add_eq_zero_right hlm
    have hlam_ne0 : lam ≠ 0 := by
      intro hlam0
      have hmu0 : mu = 0 := by rw [hmu_neg, hlam0, neg_zero]
      have hsub_base : S ⊆ (baseField p k₀ (3 * m) : Set E) := fun y hy ↦ by
        have hw0 := hw_formula y hy
        rw [hlam0, hmu0, zero_mul, zero_mul, add_zero] at hw0
        dsimp only [w] at hw0
        have hy_fix : y ^ (p ^ k₀) - y = 0 := eq_zero_of_pow_eq_zero hw0
        exact mem_baseField_iff.mpr (sub_eq_zero.mp hy_fix)
      have hle : Nat.card S ≤ Nat.card (baseField p k₀ (3 * m)) := by
        rw [← SetLike.coe_sort_coe]
        exact Nat.card_mono (Set.toFinite _) hsub_base
      rw [hcardS, natCard_baseField h3m_pos hk0_dvd] at hle
      have hlt : p ^ k₀ < p ^ (2 * m) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr hk0_lt_2m
      omega
    obtain ⟨r, hr⟩ : 2 ∣ m := ⟨k₀ - m, by omega⟩
    have hr_pos : 0 < r := by omega
    have hk0_eq : k₀ = m + r := by omega
    have hm_eq : m = 2 * r := by omega
    have hpowF_pk0 : ∀ u : F, (algebraMap F E u) ^ (p ^ k₀) = (algebraMap F E u) ^ (p ^ r) :=
      fun u ↦ by
        have hu_fix : (algebraMap F E u) ^ (p ^ m) = algebraMap F E u :=
          mem_baseField_iff.mp u.2
        rw [hk0_eq, pow_add, pow_mul, hu_fix]
    have hue_eq : ∀ u : F, u ^ e = u ^ (p ^ r) := fun u ↦ by
      let c : E := algebraMap F E u
      let P₂ : E[X] := C ((c ^ (p ^ k₀) - algebraMap F E (u ^ e)) * lam) * X ^ (p ^ k₀) +
        C ((algebraMap F E (u ^ e) - c) * (1 + lam)) * X
      have hP2_eval : ∀ y : S, P₂.eval (y : E) = 0 := fun ⟨y, hy⟩ ↦ by
        have hsc := hg_scale u y hy
        have hcy := hS_scale u y hy
        rw [hg_eval, hg_eval, hw_formula (c * y) hcy, hw_formula y hy, hmu_neg] at hsc
        simp only [P₂, eval_add, eval_mul, eval_C, eval_X_pow, eval_X]
        rw [mul_pow] at hsc
        linear_combination -hsc
      have hP2_deg : P₂.natDegree < Fintype.card S := by
        rw [hcardS_fin]
        have hlt : p ^ k₀ < p ^ (2 * m) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr hk0_lt_2m
        refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact (natDegree_C_mul_X_pow_le _ _).trans_lt hlt
        · exact ((natDegree_C_mul_le _ X).trans natDegree_X_le).trans_lt
            (lt_of_lt_of_le (Nat.one_lt_pow hk0_pos.ne' hp.one_lt) hlt.le)
      have hP2_zero : P₂ = 0 :=
        Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P₂ Subtype.val_injective hP2_eval
          hP2_deg
      have hc := congrArg (fun P : E[X] ↦ P.coeff (p ^ k₀)) hP2_zero
      simp only [P₂, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_zero,
        ite_true, ite_eq_right hpk0_ne1, add_zero] at hc
      have hdiff0 : c ^ (p ^ k₀) - algebraMap F E (u ^ e) = 0 :=
        (mul_eq_zero.mp hc).resolve_right hlam_ne0
      have halg_eq : algebraMap F E (u ^ e) = algebraMap F E (u ^ (p ^ r)) := by
        rw [← sub_eq_zero.mp hdiff0, hpowF_pk0 u, ← map_pow]
      exact (algebraMap F E).injective halg_eq
    obtain ⟨x₀, hx₀⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
    have hTr_x0 : Tr.eval x₀ = 1 := by
      rw [eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) x₀, hx₀, map_one]
    obtain ⟨y₀, hy₀⟩ := hbij.2 x₀
    set A : E := α * L_t.eval x₀
    set B : E := α
    have hc_pr_pk0 : ∀ z : E, z ^ (p ^ m) = z → (z ^ (p ^ r)) ^ (p ^ k₀) = z := fun z hz ↦ by
      rw [← pow_mul, ← pow_add, show r + k₀ = 2 * m by omega, show 2 * m = m * 2 by ring,
        pow_mul, pow_two, pow_mul, hz, hz]
    have hg_line : ∀ u : F,
        (table3Row17Poly E p k s').eval (algebraMap F E u * y₀) =
          (algebraMap F E u) ^ (p ^ r) * A + (algebraMap F E u) ^ (p ^ r * s) * B := fun u ↦ by
      rw [heval (algebraMap F E u * y₀)]
      simp only [eval_add, eval_pow]
      have harg : β * (algebraMap F E u * y₀) ^ e =
          algebraMap F E (u ^ (p ^ r)) * (β * y₀ ^ e) := by
        rw [mul_pow, ← map_pow, hue_eq u]; ring
      change β * y₀ ^ e = x₀ at hy₀
      rw [harg, hy₀, hLt_smul, hTr_smul, hTr_x0, mul_one, ← map_pow, ← pow_mul, map_pow, map_pow]
      dsimp only [A, B]; ring
    have hdiff_line : ∀ u : F,
        (A ^ (p ^ k₀) + y₀) * algebraMap F E u -
          (A + y₀ ^ (p ^ k₀)) * (algebraMap F E u) ^ (p ^ r) +
          B ^ (p ^ k₀) * (algebraMap F E u) ^ s -
          B * (algebraMap F E u) ^ (p ^ r * s) = 0 := fun u ↦ by
      set c : E := algebraMap F E u
      have hu_fix : c ^ (p ^ m) = c := mem_baseField_iff.mp u.2
      have h1 := hg_eval (c * y₀)
      rw [hg_line u] at h1
      change c ^ (p ^ r) * A + c ^ (p ^ r * s) * B = c * y₀ + w (c * y₀) at h1
      have h2 := congrArg (· ^ (p ^ k₀)) h1
      have hc_prs : (c ^ (p ^ r * s)) ^ (p ^ k₀) = c ^ s := by
        rw [mul_comm (p ^ r) s, pow_mul]
        exact hc_pr_pk0 (c ^ s) (by rw [← pow_mul, mul_comm s, pow_mul, hu_fix])
      have hc_pr : c ^ (p ^ k₀) = c ^ (p ^ r) := hpowF_pk0 u
      rw [add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, mul_pow, mul_pow, hw_fix,
        hc_pr_pk0 c hu_fix, hc_prs, hc_pr] at h2
      linear_combination h2 - h1
    set e₁ : ℕ := 1
    set e₂ : ℕ := p ^ r
    set e₃ : ℕ := s % (q - 1)
    set e₄ : ℕ := (p ^ r * s) % (q - 1)
    have hpr_ge2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow hr_pos.ne' p)
    have hq_sq : q = (p ^ r) ^ 2 := by dsimp only [q]; rw [hm_eq, mul_comm 2 r, pow_mul]
    have hpr_lt' : p ^ r + 1 < q := by nlinarith [hq_sq, hpr_ge2]
    have hpr_lt : p ^ r < q - 1 := by omega
    have hcop_pr : (p ^ r).Coprime (q - 1) := by
      have hcop_q : (q - 1).Coprime q := by
        conv_rhs => rw [show q = 1 + (q - 1) by omega]
        exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
      have hcop_q' : (p ^ r * p ^ r).Coprime (q - 1) := by
        rw [← pow_add, ← show 2 * r = r + r by ring, ← hm_eq]
        exact hcop_q.symm
      exact Nat.Coprime.coprime_dvd_left (dvd_mul_right (p ^ r) (p ^ r)) hcop_q'
    have hcop_prs : (p ^ r * s).Coprime (q - 1) := hcop_pr.mul_left hs_cop
    have he3_pos : 0 < e₃ := by
      by_contra h0
      have hdvd : (q - 1) ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
      have h1 : (q - 1) ∣ Nat.gcd s (q - 1) := Nat.dvd_gcd hdvd dvd_rfl
      rw [hs_cop] at h1
      have : q - 1 ≤ 1 := Nat.le_of_dvd one_pos h1
      omega
    have he4_pos : 0 < e₄ := by
      by_contra h0
      have hdvd : (q - 1) ∣ p ^ r * s := Nat.dvd_of_mod_eq_zero (by omega)
      have h1 : (q - 1) ∣ Nat.gcd (p ^ r * s) (q - 1) := Nat.dvd_gcd hdvd dvd_rfl
      rw [hcop_prs] at h1
      have : q - 1 ≤ 1 := Nat.le_of_dvd one_pos h1
      omega
    have he3_lt : e₃ < q - 1 := Nat.mod_lt s (by omega)
    have he4_lt : e₄ < q - 1 := Nat.mod_lt (p ^ r * s) (by omega)
    have he4_ne1 : e₄ ≠ e₁ := by
      intro heq
      have hmod1 : p ^ r * s ≡ 1 [MOD q - 1] := by
        dsimp only [e₄, e₁] at heq
        rw [Nat.ModEq, heq, Nat.mod_eq_of_lt (by omega : 1 < q - 1)]
      have hs_mod : s ≡ p ^ r [MOD q - 1] := by
        have hq_mod : q ≡ 1 [MOD q - 1] :=
          Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr dvd_rfl)
        calc s = 1 * s := (one_mul s).symm
          _ ≡ q * s [MOD q - 1] := hq_mod.symm.mul_right s
          _ = p ^ r * (p ^ r * s) := by rw [hq_sq, sq, mul_assoc]
          _ ≡ p ^ r * 1 [MOD q - 1] := hmod1.mul_left (p ^ r)
          _ = p ^ r := mul_one _
      let _ : Fintype F := Fintype.ofFinite F
      have hpow_pr : ∀ u : F, u ^ s = u ^ (p ^ r) := fun u ↦ by
        by_cases hu : u = 0
        · rw [hu, zero_pow hs.ne', zero_pow (pow_pos hp.pos r).ne']
        · have hu1 : u ^ (q - 1) = 1 := by
            rw [← hcardF, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one u hu
          have hred : ∀ n : ℕ, u ^ n = u ^ (n % (q - 1)) := fun n ↦ by
            conv_lhs => rw [← Nat.div_add_mod n (q - 1), pow_add, pow_mul, hu1, one_pow, one_mul]
          rw [hred s, hred (p ^ r), hs_mod]
      obtain ⟨u, v, huv⟩ := hpow
      apply huv
      apply (algebraMap F E).injective
      rw [hpow_pr (u + v), hpow_pr u, hpow_pr v, map_add, map_pow, map_pow, map_pow, map_add,
        add_pow_char_pow]
    have he4_ne2 : e₄ ≠ e₂ := by
      intro heq
      have hmod2 : p ^ r * s ≡ p ^ r [MOD q - 1] := by
        dsimp only [e₄, e₂] at heq
        rw [Nat.ModEq, heq, Nat.mod_eq_of_lt hpr_lt]
      have hs_mod1 : s ≡ 1 [MOD q - 1] :=
        Nat.ModEq.cancel_left_of_coprime hcop_pr.symm (by simpa only [mul_one] using hmod2)
      exact hndvd ((Nat.modEq_iff_dvd' hs).mp hs_mod1.symm)
    have he4_ne3 : e₄ ≠ e₃ := by
      intro heq
      have hmod3 : p ^ r * s ≡ 1 * s [MOD q - 1] := by
        rw [one_mul]; exact heq
      have hpr_mod1 : p ^ r ≡ 1 [MOD q - 1] :=
        Nat.ModEq.cancel_right_of_coprime hs_cop.symm hmod3
      rw [Nat.ModEq, Nat.mod_eq_of_lt hpr_lt, Nat.mod_eq_of_lt (by omega : 1 < q - 1)] at hpr_mod1
      omega
    let Q : E[X] := C (A ^ (p ^ k₀) + y₀) * X ^ e₁ - C (A + y₀ ^ (p ^ k₀)) * X ^ e₂ +
      C (B ^ (p ^ k₀)) * X ^ e₃ - C B * X ^ e₄
    have hQ_eval : ∀ u : F, Q.eval (algebraMap F E u) = 0 := fun u ↦ by
      simp only [Q, eval_sub, eval_add, eval_mul, eval_C, eval_X_pow]
      by_cases hu : u = 0
      · subst hu
        rw [map_zero, zero_pow (by omega), zero_pow (pow_pos hp.pos r).ne',
          zero_pow he3_pos.ne', zero_pow he4_pos.ne']
        ring
      · let _ : Fintype F := Fintype.ofFinite F
        have hu1 : (algebraMap F E u) ^ (q - 1) = 1 := by
          rw [← map_pow, ← map_one (algebraMap F E)]
          congr 1
          rw [← hcardF, Nat.card_eq_fintype_card]
          exact FiniteField.pow_card_sub_one_eq_one u hu
        have hred : ∀ n : ℕ, (algebraMap F E u) ^ n = (algebraMap F E u) ^ (n % (q - 1)) :=
          fun n ↦ by
            conv_lhs => rw [← Nat.div_add_mod n (q - 1), pow_add, pow_mul, hu1, one_pow, one_mul]
        have h3 := hred s
        have h4 := hred (p ^ r * s)
        have hdl := hdiff_line u
        rw [h3, h4] at hdl
        simpa only [e₁, pow_one, e₂, e₃, e₄] using hdl
    let _ : Fintype F := Fintype.ofFinite F
    have hQ_deg : Q.natDegree < Fintype.card F := by
      rw [← Nat.card_eq_fintype_card, hcardF]
      refine (natDegree_sub_le _ _).trans_lt (max_lt
        ((natDegree_add_le _ _).trans_lt (max_lt
          ((natDegree_sub_le _ _).trans_lt (max_lt
            ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))
            ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))))
          ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega))))
        ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)))
    have hQ_zero : Q = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q (algebraMap F E).injective
        hQ_eval hQ_deg
    have hB0 : B = 0 := by
      have hc := congrArg (fun P : E[X] ↦ P.coeff e₄) hQ_zero
      simp only [Q, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_zero,
        ite_eq_right he4_ne1, ite_eq_right he4_ne2, ite_eq_right he4_ne3,
        ite_true, sub_zero, add_zero, zero_sub, neg_eq_zero] at hc
      exact hc
    exact hα hB0
  · have hk2_pos : 0 < k₂ := by
      by_contra h0
      have hdvd : 3 * m ∣ 2 * k₀ := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨t, ht⟩ := hdvd
      have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun h ↦ by subst h; omega)
      have ht_lt2 : t < 2 := by
        by_contra h2
        have : 3 * m * 2 ≤ 3 * m * t := Nat.mul_le_mul_left (3 * m) (by omega : 2 ≤ t)
        omega
      have ht1 : t = 1 := by omega
      exact h2k0 (by rw [ht, ht1, mul_one])
    have hk2_lt : k₂ < 3 * m := Nat.mod_lt (2 * k₀) h3m_pos
    have hk0_ne_k2 : k₀ ≠ k₂ := by
      intro heq
      have hk0_mod : 2 * k₀ % (3 * m) = k₀ % (3 * m) := by
        rw [Nat.mod_eq_of_lt hk0_lt]
        exact heq.symm
      have hmod_eq : k₀ ≡ 2 * k₀ [MOD 3 * m] := hk0_mod.symm
      have h1 := (Nat.modEq_iff_dvd' (by omega : k₀ ≤ 2 * k₀)).mp hmod_eq
      rw [show 2 * k₀ - k₀ = k₀ by omega] at h1
      have hle := Nat.le_of_dvd hk0_pos h1
      omega
    obtain ⟨t, ht0, ht1, ht2⟩ :=
      exists_shift_lt_two_mul hk0_pos hk0_lt hk2_pos hk2_lt hk0_ne_k2 hmk0
    set r₀ := t % (3 * m)
    set r₁ := (k₀ + t) % (3 * m)
    set r₂ := (k₂ + t) % (3 * m)
    have hr01 : r₀ ≠ r₁ := fun h ↦ by
      have hmod_0 : 0 ≡ k₀ [MOD 3 * m] := by
        refine Nat.ModEq.add_right_cancel' t ?_
        change (0 + t) % (3 * m) = (k₀ + t) % (3 * m)
        rw [zero_add]
        exact h
      have hk0_mod : k₀ % (3 * m) = 0 := by simpa only [Nat.ModEq, Nat.zero_mod] using hmod_0.symm
      rw [Nat.mod_eq_of_lt hk0_lt] at hk0_mod
      omega
    have hr02 : r₀ ≠ r₂ := fun h ↦ by
      have hmod_0 : 0 ≡ k₂ [MOD 3 * m] := by
        refine Nat.ModEq.add_right_cancel' t ?_
        change (0 + t) % (3 * m) = (k₂ + t) % (3 * m)
        rw [zero_add]
        exact h
      have hk2_mod : k₂ % (3 * m) = 0 := by simpa only [Nat.ModEq, Nat.zero_mod] using hmod_0.symm
      rw [Nat.mod_eq_of_lt hk2_lt] at hk2_mod
      omega
    have hr12 : r₁ ≠ r₂ := fun h ↦ by
      have hmod_0 : k₀ ≡ k₂ [MOD 3 * m] := (Nat.ModEq.add_right_cancel' t h)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hk0_lt, Nat.mod_eq_of_lt hk2_lt] at hmod_0
      exact hk0_ne_k2 hmod_0
    have hp_inj := Nat.pow_right_injective hp.two_le
    have hpr01 : p ^ r₀ ≠ p ^ r₁ := fun h ↦ hr01 (hp_inj h)
    have hpr02 : p ^ r₀ ≠ p ^ r₂ := fun h ↦ hr02 (hp_inj h)
    have hpr12 : p ^ r₁ ≠ p ^ r₂ := fun h ↦ hr12 (hp_inj h)
    let P : E[X] := C (mu ^ (p ^ (k₀ + t))) * X ^ (p ^ r₂) +
      C ((lam ^ (p ^ k₀) - mu) ^ (p ^ t)) * X ^ (p ^ r₁) - C (lam ^ (p ^ t)) * X ^ (p ^ r₀)
    have hP_eval : ∀ y : S, P.eval (y : E) = 0 := fun ⟨y, hy⟩ ↦ by
      have h1 := congrArg (iterateFrobenius E p t) (hS_poly_eq y hy)
      rw [map_zero, map_sub, map_add, map_mul, map_mul, map_mul] at h1
      simp only [iterateFrobenius_def] at h1
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add,
        pow_prime_pow_mod_three_mul hm y (k₂ + t),
        pow_prime_pow_mod_three_mul hm y (k₀ + t),
        pow_prime_pow_mod_three_mul hm y t] at h1
      simpa only [P, eval_sub, eval_add, eval_mul, eval_C, eval_X_pow] using h1
    have hP_deg : P.natDegree < Fintype.card S := by
      rw [hcardS_fin]
      have hl0 : p ^ r₀ < p ^ (2 * m) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr ht0
      have hl1 : p ^ r₁ < p ^ (2 * m) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr ht1
      have hl2 : p ^ r₂ < p ^ (2 * m) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr ht2
      refine (natDegree_sub_le _ _).trans_lt (max_lt
        ((natDegree_add_le _ _).trans_lt (max_lt
          ((natDegree_C_mul_X_pow_le _ _).trans_lt hl2)
          ((natDegree_C_mul_X_pow_le _ _).trans_lt hl1)))
        ((natDegree_C_mul_X_pow_le _ _).trans_lt hl0))
    have hP_zero : P = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P Subtype.val_injective hP_eval hP_deg
    have hlam0 : lam = 0 := by
      have hc := congrArg (fun Q : E[X] ↦ Q.coeff (p ^ r₀)) hP_zero
      simp only [P, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_zero,
        ite_eq_right hpr02, ite_eq_right hpr01, ite_true, add_zero, zero_sub,
        neg_eq_zero] at hc
      exact eq_zero_of_pow_eq_zero hc
    have hmu0 : mu = 0 := by
      have hc := congrArg (fun Q : E[X] ↦ Q.coeff (p ^ r₂)) hP_zero
      simp only [P, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_zero,
        ite_true, ite_eq_right hpr12.symm, ite_eq_right hpr02.symm, add_zero, sub_zero] at hc
      exact eq_zero_of_pow_eq_zero hc
    have hsub_base : S ⊆ (baseField p (Nat.gcd k₀ (3 * m)) (3 * m) : Set E) := fun y hy ↦ by
      have hw0 := hw_formula y hy
      rw [hlam0, hmu0, zero_mul, zero_mul, add_zero] at hw0
      dsimp only [w] at hw0
      have hy_fix : y ^ (p ^ k₀) = y := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hw0)
      exact mem_baseField_iff.mpr
        (pow_prime_pow_gcd_eq_self y k₀ (3 * m) hy_fix (pow_card_eq_self_galoisField hm y))
    have hle : Nat.card S ≤ Nat.card (baseField p (Nat.gcd k₀ (3 * m)) (3 * m)) := by
      rw [← SetLike.coe_sort_coe]
      exact Nat.card_mono (Set.toFinite _) hsub_base
    rw [hcardS, natCard_baseField h3m_pos (Nat.gcd_dvd_right k₀ (3 * m))] at hle
    have hgcd_le : 2 * m ≤ Nat.gcd k₀ (3 * m) := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    obtain ⟨t', ht'⟩ := Nat.gcd_dvd_right k₀ (3 * m)
    rcases eq_or_ne t' 0 with rfl | ht'0
    · omega
    · rcases eq_or_ne t' 1 with rfl | ht'1
      · rw [mul_one] at ht'
        have hdvd : 3 * m ∣ k₀ := by rw [ht']; exact Nat.gcd_dvd_left k₀ (3 * m)
        have := Nat.le_of_dvd hk0_pos hdvd
        omega
      · have ht'2 : 2 ≤ t' := by omega
        have hge : (2 * m) * 2 ≤ Nat.gcd k₀ (3 * m) * t' := Nat.mul_le_mul hgcd_le ht'2
        omega

/-- **Proposition 4.11 (`\label{P8}`, Table 3 Row 17 `[YD2]`, arbitrary $k$ — QM-inequivalence)**:
for all $0 < m, s, s'$ with $(p^k - 1) s' \equiv 0 \pmod{p^{3m} - 1}$, if $x \mapsto x^s$ is
non-additive on $\mathbb{F}_{p^m}$, then any cubic local-method permutation polynomial over
$\mathbb{F}_{p^{3m}}$ is not QM-equivalent to `table3Row17Poly (GaloisField p (3 * m)) p k s'`.
-/
theorem not_isQMEquivalent_cubicTrace_table3Row17 {p m k s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hmod : (p ^ k - 1) * s' ≡ 0 [MOD p ^ (3 * m) - 1])
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      (table3Row17Poly (GaloisField p (3 * m)) p k s') := by
  let E := GaloisField p (3 * m)
  have hp : p.Prime := Fact.out
  have hab := ne_of_isPermutation_cubicLocalMethod hm hs ha hb hf
  have hs_cop : s.Coprime (p ^ m - 1) :=
    ((isPermutation_cubicLocalMethod_iff hm hs ha hb).mp hf).1
  have hndvd : ¬ (p ^ m - 1) ∣ (s - 1) := by
    have hcardF : Nat.card (baseField p m (3 * m)) = p ^ m := natCard_baseField_three_mul hm
    exact hcardF ▸ not_dvd_of_not_add_pow hs hpow
  rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm] at hf ⊢
  have hLt_lin := cubicLinPart_isQLinearized (R := E) (p ^ m) a b
  have hLt_deg := cubicLinPart_natDegree_le (R := E) (Nat.one_le_pow m p hp.pos) a b
  have hLt_supp := two_le_support_card_cubicLinPart hm ha hb hab
  have hLt_ne : (2 * X ^ ((p ^ m) ^ 2) + C (a + b) * X ^ (p ^ m) +
      C (a ^ (1 + (p ^ m) ^ 2) + b ^ (1 + (p ^ m) ^ 2)) * X : E[X]) ≠ 0 := by
    intro h0
    rw [h0, support_zero, card_empty] at hLt_supp
    omega
  by_cases h3m : 3 * m ∣ k
  · intro hqm
    have hX_lin : (X : E[X]).IsQLinearized p := by
      simpa only [map_one, one_mul] using Polynomial.IsQLinearized.C_mul_X p (1 : E)
    apply not_isQMEquivalent_cubicTrace_of_isQLinearized_prime hm hs hLt_lin hLt_deg hLt_ne hpow
      hX_lin
    obtain ⟨d, hd1, hd2, hcop, α, hα, β, hβ, heval⟩ := hqm
    refine ⟨d, hd1, hd2, hcop, α, hα, β, hβ, fun x ↦ ?_⟩
    have hfix : (β * x ^ d) ^ (p ^ k) = β * x ^ d :=
      pow_prime_pow_eq_self_of_dvd (β * x ^ d) h3m (pow_card_eq_self_galoisField hm _)
    have hrow : (table3Row17Poly E p k s').eval (β * x ^ d) = (X : E[X]).eval (β * x ^ d) := by
      rw [eval_table3Row17Poly, hfix, sub_self, zero_pow hs'.ne', add_zero, eval_X]
    rw [← hrow]
    exact heval x
  · by_cases hmk : m ∣ k
    · obtain ⟨r, rfl⟩ := hmk
      have hrow : table3Row17Poly E p (m * r) s' =
          C (1 : E) * X + (X ^ ((p ^ m) ^ r) - X) ^ s' := by
        rw [table3Row17Poly_def, map_one, one_mul, pow_mul]
      rw [hrow]
      exact not_isQMEquivalent_cubicTrace_of_linear_add_pow hm hs hs' hndvd hLt_lin hLt_deg
        hLt_supp (injective_on_ker_trace_of_isPermutation hm hs hLt_lin hf) one_ne_zero
        (isQLinearized_X_pow_sub_X E (p ^ m) r)
    · exact not_isQMEquivalent_cubicTrace_table3Row17_not_dvd hm hs hs' hmk hmod hpow hs_cop hndvd
        hLt_lin

/-- **Proposition 4.11 (`\label{P8}`, Table 3 Row 18 `[ZZH]`, arbitrary $k$ — QM-inequivalence)**:
for all $0 < m, s, s'$ with $(2^k - 1) s' \equiv 0 \pmod{2^{3m} - 1}$, if $x \mapsto x^s$ is
non-additive on $\mathbb{F}_{2^m}$, then any cubic local-method permutation polynomial over
$\mathbb{F}_{2^{3m}}$ is not QM-equivalent to `table3Row18Poly (GaloisField 2 (3 * m)) k s'`. -/
theorem not_isQMEquivalent_cubicTrace_table3Row18 {m k s s' : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hmod : (2 ^ k - 1) * s' ≡ 0 [MOD 2 ^ (3 * m) - 1])
    (hpow : ∃ u v : baseField 2 m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {a b : GaloisField 2 (3 * m)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hf : (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      (table3Row18Poly (GaloisField 2 (3 * m)) k s') := by
  have heq : table3Row18Poly (GaloisField 2 (3 * m)) k s' =
      table3Row17Poly (GaloisField 2 (3 * m)) 2 k s' := by
    rw [table3Row18Poly_def, table3Row17Poly_def, sub_eq_add_neg, CharTwo.neg_eq]
  rw [heq]
  exact not_isQMEquivalent_cubicTrace_table3Row17 hm hs hs' hmod hpow ha hb hf

end Papers.arxiv_2407_12688
