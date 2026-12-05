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

/-!
# Inequivalence with Known Classes: Shared Helpers and Proposition 4.6 (Table 3, Rows 1–5)

This module provides shared finite-field helpers over $\mathbb{F}_{p^{3m}}$ used across
Propositions 4.6–4.8, and formalizes Proposition 4.6 (`\label{P3}`, Table 3 Rows 1–5 `[LHT]`) of
`main.tex` (Section 4.2.3, lines 736–745):

1. **Shared helpers**: ring characteristic (`ringChar_galoisField_three_mul`) and Frobenius
   identities on `GaloisField p (3 * m)`, kernel cardinality of the relative trace polynomial,
   injectivity of coprime monomials, the 3-term representation of $(p^m)$-linearized polynomials
   of degree $\le (p^m)^2$, linear-equivalence polynomial extraction, and
   non-vanishing/injectivity of the cubic local-method linear part.
2. **Proposition 4.6 (Table 3, Rows 1–5 `[LHT]`)**:
   - `prop46_exponent_generality`: the paper's exponent-generality witness $s = q - 2$.
   - `exists_counterexample_prop46_additive`: literal linear-inequivalence counterexample over
     $\mathbb{F}_{3^6}$ ($p = 3, m = 2, s = 3$) when $x \mapsto x^s$ is additive on
     $\mathbb{F}_q$.
   - `not_isLinearlyEquivalent_cubicTrace_table3Rows1To5` (and Row 1–5 specializations): sharp
     repaired linear inequivalence for any odd prime $p$ and non-additive exponent $s$.
   - `not_isQMEquivalent_cubicTrace_table3Rows1To5_of_linearized` and
     `not_isQMEquivalent_cubicTrace_table3Rows1To5_of_dvd`: linearized-collapse and $m \mid k$
     QM-inequivalence engines (combined with `mem_pow_base_of_eval_eq_mul_pow_on_ker_trace` into
     full all-$k$ QM-inequivalence in `KnownClassProp46QM`).
3. **Trace-kernel monomial rigidity**: `mem_pow_base_of_eval_eq_mul_pow_on_ker_trace` shows that a
   $(p^m)$-linearized polynomial of degree $\le (p^m)^2$ matching $C \cdot X^r$ on
   $\ker(\mathrm{Tr}_m^{3m})$ forces $r \in \{1, p^m, (p^m)^2\}$.

## Source correspondence

* `main.tex` (`\label{S4}`, Section 4.2.3, Table 3 Rows 1–5):
  * Proposition 4.6: `prop46_exponent_generality`,
    `exists_counterexample_prop46_additive`, `not_isLinearlyEquivalent_cubicTrace_table3Rows1To5`,
    `not_isLinearlyEquivalent_cubicTrace_table3Row1`–`Row5`,
    `not_isQMEquivalent_cubicTrace_table3Rows1To5_of_linearized`,
    `not_isQMEquivalent_cubicTrace_table3Rows1To5_of_dvd`, and
    `mem_pow_base_of_eval_eq_mul_pow_on_ker_trace`.

## Formalization Notes

* Proposition 4.6 (`\label{P3}`, `main.tex` lines 736–745) states linear inequivalence without
  assuming that $x \mapsto x^s$ is non-additive on $\mathbb{F}_q$;
  `exists_counterexample_prop46_additive` exhibits a counterexample over $\mathbb{F}_{3^6}$ at
  $s = 3$, and `not_isLinearlyEquivalent_cubicTrace_table3Rows1To5` restores linear inequivalence
  under the sharp non-additivity hypothesis.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

/-! ### 0. Shared Helpers for Propositions 4.6–4.8 -/

section SharedHelpers

/-- The ring characteristic of `GaloisField p (3 * m)` is `p`. -/
theorem ringChar_galoisField_three_mul (p m : ℕ) [Fact p.Prime] :
    ringChar (GaloisField p (3 * m)) = p := by
  rw [← Algebra.ringChar_eq (ZMod p) (GaloisField p (3 * m)), ZMod.ringChar_zmod_n]

/-- Every element of `GaloisField p (3 * m)` ($0 < m$) satisfies $x^{p^{3m}} = x$. -/
theorem pow_card_galoisField_three_mul {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (x : GaloisField p (3 * m)) : x ^ (p ^ (3 * m)) = x := by
  let _ : Fintype (GaloisField p (3 * m)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p (3 * m)) = p ^ (3 * m) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (3 * m) (by positivity)
  rw [← hcard]
  exact FiniteField.pow_card x

/-- Two polynomials over a field with identical evaluation maps are linearly equivalent. -/
theorem isLinearlyEquivalent_of_eval_eq {K : Type*} [Field K]
    {f g : K[X]} (heq : ∀ x : K, f.eval x = g.eval x) :
    FiniteField.IsLinearlyEquivalent f g := by
  rw [FiniteField.isLinearlyEquivalent_iff]
  exact ⟨X, X, Polynomial.IsQLinearized.X _, Polynomial.IsQLinearized.X _,
    Polynomial.isPermutation_X, Polynomial.isPermutation_X, fun x ↦ by simp [heq x]⟩

private lemma isQMEquivalent_of_eval_eq {K : Type*} [Field K]
    (hK : 3 ≤ Nat.card K) {f g : K[X]} (heq : ∀ x : K, f.eval x = g.eval x) :
    FiniteField.IsQMEquivalent f g := by
  rw [FiniteField.isQMEquivalent_iff]
  exact ⟨1, le_rfl, by omega, Nat.coprime_one_left _, 1, one_ne_zero, 1, one_ne_zero,
    fun x ↦ by simp [heq x]⟩

/-- The kernel of `relTracePoly` on `GaloisField p (3 * m)` has cardinality $(p^m)^2$. -/
theorem natCard_ker_relTracePoly {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    Nat.card {x : GaloisField p (3 * m) |
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0} = (p ^ m) ^ 2 := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  have heqv : {x : E | (relTracePoly E p m (3 * m)).eval x = 0} ≃
      LinearMap.ker (Algebra.trace F E) :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [Set.mem_ofPred_eq, LinearMap.mem_ker,
        eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x,
        ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
  rw [Nat.card_congr heqv, FiniteField.natCard_ker_trace, finrank_baseField_three_mul hm,
    natCard_baseField_three_mul hm]

private lemma natCard_additiveRadical_cubicTrace {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) {L_t : (GaloisField p (3 * m))[X]}
    (hLt : L_t.IsQLinearized (p ^ m))
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s) :
    Nat.card (FiniteField.additiveRadical
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)) = p ^ (2 * m) := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  have hcardF : Nat.card F = p ^ m := natCard_baseField_three_mul hm
  have hLt' : L_t.IsQLinearized (ringChar E) := by
    rw [ringChar_galoisField_three_mul]; exact isQLinearized_of_isQLinearized_pow hLt
  have hrad := additiveRadical_add_pow_eq_ker_of_isQLinearized
    (FiniteField.eval_add_of_isQLinearized_ringChar hLt')
    (hcardF.symm ▸ isQLinearized_relTracePoly E p m (3 * m)) hs hpow
  rw [hrad, natCard_ker_relTracePoly hm, ← pow_mul, mul_comm m 2]

/-- Scaling a monomial $x \mapsto \beta x^d$ with $\gcd(d, p^{3m} - 1) = 1$ and $\beta \neq 0$
is injective on `GaloisField p (3 * m)`. -/
theorem injective_mul_pow_coprime {p m d : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hcop : d.Coprime (p ^ (3 * m) - 1)) {β : GaloisField p (3 * m)} (hβ : β ≠ 0) :
    Function.Injective (fun x : GaloisField p (3 * m) ↦ β * x ^ d) := by
  let E := GaloisField p (3 * m)
  let _ : Fintype E := Fintype.ofFinite E
  have hp : p.Prime := Fact.out
  have hcardE : Fintype.card E = p ^ (3 * m) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (3 * m) (by positivity)
  have hM : 1 < p ^ (3 * m) - 1 := by
    have : 2 ^ 3 ≤ p ^ (3 * m) :=
      (Nat.pow_le_pow_left hp.two_le 3).trans (Nat.pow_le_pow_right hp.pos (by omega))
    omega
  obtain ⟨e, _, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hM
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    subst hd0'
    simp only [Nat.coprime_zero_left] at hcop
    omega
  have he_pos : 0 < e := by
    by_contra he0
    have he0' : e = 0 := by omega
    rw [he0', mul_zero, Nat.zero_mod] at he
    exact zero_ne_one he
  have hpow_inv : ∀ x : E, (x ^ d) ^ e = x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; rw [zero_pow hd_pos.ne', zero_pow he_pos.ne']
    · have hx1 : x ^ (p ^ (3 * m) - 1) = 1 := by
        rw [← hcardE]; exact FiniteField.pow_card_sub_one_eq_one x hx
      rw [← pow_mul]
      conv_lhs => rw [← Nat.div_add_mod (d * e) (p ^ (3 * m) - 1)]
      rw [pow_add, pow_mul, hx1, one_pow, one_mul, he, pow_one]
  intro x y hxy
  have hpow_eq : x ^ d = y ^ d := mul_left_cancel₀ hβ hxy
  have := congrArg (· ^ e) hpow_eq
  rwa [hpow_inv x, hpow_inv y] at this

/-- Every $(p^m)$-linearized polynomial over `GaloisField p (3 * m)` of degree $\le (p^m)^2$
expands as its $X$, $X^{p^m}$, and $X^{(p^m)^2}$ terms. -/
theorem eval_qLinearized_pow_q_three_eq {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {L : (GaloisField p (3 * m))[X]} (hL : L.IsQLinearized (p ^ m))
    (hdeg : L.natDegree ≤ (p ^ m) ^ 2) :
    L = C (L.coeff 1) * X + C (L.coeff (p ^ m)) * X ^ (p ^ m) +
      C (L.coeff ((p ^ m) ^ 2)) * X ^ ((p ^ m) ^ 2) := by
  have hp : p.Prime := Fact.out
  have hq : 1 < p ^ m := one_lt_pow₀ hp.one_lt hm.ne'
  have h1q : (1 : ℕ) ≠ p ^ m := by omega
  have h1q2 : (1 : ℕ) ≠ (p ^ m) ^ 2 := by nlinarith
  have hqq2 : p ^ m ≠ (p ^ m) ^ 2 := by nlinarith
  ext k
  simp only [coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow]
  by_cases hk1 : k = 1
  · subst hk1
    simp only [↓reduceIte, h1q, h1q2, add_zero]
  · by_cases hkq : k = p ^ m
    · subst hkq
      simp only [h1q.symm, hqq2, ↓reduceIte, zero_add, add_zero]
    · by_cases hkq2 : k = (p ^ m) ^ 2
      · subst hkq2
        simp only [h1q2.symm, hqq2.symm, ↓reduceIte, zero_add]
      · simp only [hk1, hkq, hkq2, ↓reduceIte, add_zero]
        by_contra hk0
        obtain ⟨i, rfl⟩ := (Polynomial.isQLinearized_iff.mp hL) k hk0
        have hi : i ≤ 2 :=
          (Nat.pow_le_pow_iff_right hq).mp ((le_natDegree_of_ne_zero hk0).trans hdeg)
        interval_cases i
        · exact hk1 (pow_zero _)
        · exact hkq (pow_one _)
        · exact hkq2 rfl

/-- When the cubic local-method polynomial is a permutation polynomial for $a, b \in \mu_{q^2+q+1}$,
both $a + b$ and $a^{1 + q^2} + b^{1 + q^2}$ are nonzero. -/
theorem cubicLocalMethod_add_ne_zero {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation) :
    a + b ≠ 0 ∧ a ^ (1 + (p ^ m) ^ 2) + b ^ (1 + (p ^ m) ^ 2) ≠ 0 := by
  set q := p ^ m
  have hp : p.Prime := Fact.out
  have hD2 : (FiniteField.localMethodD2 q 3 ![a, b, 1]).det ≠ 0 :=
    ((isPermutation_cubicLocalMethod_iff hm hs ha hb).mp hf).2.2
  have hab : a + b ≠ 0 := by
    intro h0
    have hba : b = -a := eq_neg_of_add_eq_zero_right h0
    by_cases hp2 : p = 2
    · have _ : CharP (GaloisField p (3 * m)) 2 := by
        subst hp2; infer_instance
      have hba' : b = a := by rw [hba, CharTwo.neg_eq]
      apply hD2
      rw [det_cubicD2, hba', sub_self]
    · have hodd_p : Odd p := hp.odd_of_ne_two hp2
      have hodd_q : Odd q := hodd_p.pow
      have hodd_exp : Odd (q ^ 2 + q + 1) := by
        obtain ⟨t, ht⟩ := hodd_q
        refine ⟨2 * t ^ 2 + 3 * t + 1, ?_⟩
        rw [ht]; ring
      have h1 : b ^ (q ^ 2 + q + 1) = 1 := mem_unitCircle.mp hb
      have h2 : a ^ (q ^ 2 + q + 1) = 1 := mem_unitCircle.mp ha
      rw [hba, neg_pow, hodd_exp.neg_one_pow, h2, mul_one] at h1
      have htwo : (2 : GaloisField p (3 * m)) = 0 := by linear_combination -h1
      have hcast : ((2 : ℕ) : GaloisField p (3 * m)) = 0 := by simpa using htwo
      rw [CharP.cast_eq_zero_iff (GaloisField p (3 * m)) p 2] at hcast
      exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hcast) hp.two_le)
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have hb0 : b ≠ 0 := ne_zero_of_mem_cubicUnitCircle hb
  have hab2 : a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2) ≠ 0 := by
    rw [pow_one_add_sq_eq_inv_pow ha, pow_one_add_sq_eq_inv_pow hb]
    intro h0
    have hmul : a ^ q * b ^ q * ((a ^ q)⁻¹ + (b ^ q)⁻¹) = 0 := by rw [h0, mul_zero]
    have hsum : a ^ q + b ^ q = 0 := by
      have haq : a ^ q ≠ 0 := pow_ne_zero q ha0
      have hbq : b ^ q ≠ 0 := pow_ne_zero q hb0
      calc a ^ q + b ^ q = a ^ q * b ^ q * ((a ^ q)⁻¹ + (b ^ q)⁻¹) := by
            field_simp [haq, hbq]; ring
        _ = 0 := hmul
    have hpow0 : (a + b) ^ q = 0 := by
      rw [show q = p ^ m from rfl, add_pow_char_pow, hsum]
    exact hab (eq_zero_of_pow_eq_zero hpow0)
  exact ⟨hab, hab2⟩

/-- When the cubic local-method polynomial is a permutation polynomial, its linearized part is
injective on the kernel of `relTracePoly`. -/
theorem cubicLocalMethod_linPart_inj_ker_trace {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) {a b : GaloisField p (3 * m)}
    (hf : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation) :
    ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 →
      (2 * X ^ ((p ^ m) ^ 2) + C (a + b) * X ^ (p ^ m) +
        C (a ^ (1 + (p ^ m) ^ 2) + b ^ (1 + (p ^ m) ^ 2)) * X).eval x = 0 → x = 0 := by
  intro x hTrx hLx
  have heq : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).eval x =
      (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).eval 0 := by
    rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm]
    simp only [eval_add, eval_pow, hTrx, zero_pow hs.ne', add_zero, hLx]
    have hTr0 : (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval 0 = 0 :=
      (isQLinearized_relTracePoly _ p m (3 * m)).eval_zero
        (one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne')
    have hq2 : (p ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
    have hq1 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
    simp [hTr0, zero_pow hs.ne', zero_pow hq2, zero_pow hq1]
  exact hf.1 heq

/-- If $u \mapsto u^s$ is non-additive on a finite field $F$ ($s > 0$), then
$(|F| - 1) \nmid (s - 1)$. -/
theorem not_dvd_sub_one_of_not_add_pow {F : Type*} [Field F] [Finite F]
    {s : ℕ} (hs : 0 < s) (hpow : ∃ u v : F, (u + v) ^ s ≠ u ^ s + v ^ s) :
    ¬ (Nat.card F - 1) ∣ (s - 1) := by
  rintro ⟨k, hk⟩
  obtain ⟨u, v, huv⟩ := hpow
  let _ : Fintype F := Fintype.ofFinite F
  have hpow_id : ∀ z : F, z ^ s = z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; rw [zero_pow hs.ne']
    · have hz1 : z ^ (Nat.card F - 1) = 1 := by
        rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one z hz
      have hs_eq : s = (Nat.card F - 1) * k + 1 := by omega
      rw [hs_eq, pow_add, pow_mul, hz1, one_pow, one_mul, pow_one]
  exact huv (by rw [hpow_id (u + v), hpow_id u, hpow_id v])

/-- Every `baseField`-linear automorphism of `GaloisField p (3 * m)` is realized by a
$(p^m)$-linearized permutation polynomial. -/
theorem exists_isQLinearized_eval_eq_of_linearEquiv {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (e : GaloisField p (3 * m) ≃ₗ[baseField p m (3 * m)] GaloisField p (3 * m)) :
    ∃ P : (GaloisField p (3 * m))[X],
      P.IsQLinearized (p ^ m) ∧ P.IsPermutation ∧ ∀ x, P.eval x = e x := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  set q := p ^ m
  have hp : p.Prime := Fact.out
  have hq : 1 < q := one_lt_pow₀ hp.one_lt hm.ne'
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hcardE : Nat.card E = q ^ 3 := by
    rw [GaloisField.card p (3 * m) (by positivity), show q = p ^ m from rfl, ← pow_mul,
      mul_comm m 3]
  let mkPoly : (Fin 3 → E) → E[X] := fun c ↦
    C (c 0) * X + C (c 1) * X ^ q + C (c 2) * X ^ (q ^ 2)
  have hmk_lin : ∀ c, (mkPoly c).IsQLinearized q := fun c ↦
    ((Polynomial.IsQLinearized.C_mul_X q (c 0)).add
      (by simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow q 1 (c 1))).add
      (Polynomial.IsQLinearized.C_mul_X_pow q 2 (c 2))
  let Φ : (Fin 3 → E) → (E →ₗ[F] E) := fun c ↦ (hcardF.symm ▸ hmk_lin c).evalLinearMap
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ h12
    have heval : ∀ x : E, (mkPoly c₁ - mkPoly c₂).eval x = 0 := fun x ↦ by
      have hx := LinearMap.congr_fun h12 x
      dsimp only [Φ] at hx
      rw [Polynomial.IsQLinearized.evalLinearMap_apply,
        Polynomial.IsQLinearized.evalLinearMap_apply] at hx
      rw [eval_sub, hx, sub_self]
    have hdeg : (mkPoly c₁ - mkPoly c₂).natDegree < Nat.card E := by
      have hle : ∀ c, (mkPoly c).natDegree ≤ q ^ 2 := fun c ↦ by
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans ?_) ?_)
        · exact max_le
            (((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by nlinarith))
            ((natDegree_C_mul_X_pow_le _ _).trans (by nlinarith))
        · exact natDegree_C_mul_X_pow_le _ _
      rw [hcardE]
      exact (natDegree_sub_le _ _).trans_lt ((max_le (hle c₁) (hle c₂)).trans_lt (by nlinarith))
    let _ : Fintype E := Fintype.ofFinite E
    have hpoly0 : mkPoly c₁ - mkPoly c₂ = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id heval
        (by rwa [← Nat.card_eq_fintype_card])
    have hpoly : mkPoly c₁ = mkPoly c₂ := sub_eq_zero.mp hpoly0
    have h1q : (1 : ℕ) ≠ q := by omega
    have h1q2 : (1 : ℕ) ≠ q ^ 2 := by nlinarith
    have hqq2 : q ≠ q ^ 2 := by nlinarith
    ext i
    fin_cases i
    · have h := congrArg (fun P : E[X] ↦ P.coeff 1) hpoly
      change c₁ 0 = c₂ 0
      simpa only [mkPoly, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow,
        ↓reduceIte, h1q, h1q2, add_zero] using h
    · have h := congrArg (fun P : E[X] ↦ P.coeff q) hpoly
      change c₁ 1 = c₂ 1
      simpa only [mkPoly, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow,
        h1q.symm, hqq2, ↓reduceIte, zero_add, add_zero] using h
    · have h := congrArg (fun P : E[X] ↦ P.coeff (q ^ 2)) hpoly
      change c₁ 2 = c₂ 2
      simpa only [mkPoly, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow,
        h1q2.symm, hqq2.symm, ↓reduceIte, zero_add] using h
  have _ : Finite (E →ₗ[F] E) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype (Fin 3 → E) := Fintype.ofFinite _
  let _ : Fintype (E →ₗ[F] E) := Fintype.ofFinite _
  let _ : Module.Finite F E := Module.Finite.of_finite
  have hcard_eq : Nat.card (Fin 3 → E) = Nat.card (E →ₗ[F] E) := by
    have hfin : Module.finrank F (E →ₗ[F] E) = 9 := by
      rw [Module.finrank_linearMap, finrank_baseField_three_mul hm]
    rw [Nat.card_fun, Nat.card_fin, hcardE, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := E →ₗ[F] E), hfin,
      ← Nat.card_eq_fintype_card, hcardF, ← pow_mul]
  have hΦ_surj : Function.Surjective Φ :=
    ((Fintype.bijective_iff_injective_and_card Φ).mpr
      ⟨hΦ_inj, by rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]⟩).2
  obtain ⟨c, hc⟩ := hΦ_surj e.toLinearMap
  have heval : ∀ x : E, (mkPoly c).eval x = e x := fun x ↦ by
    have hx := LinearMap.congr_fun hc x
    simpa [Φ, Polynomial.IsQLinearized.evalLinearMap_apply] using hx
  refine ⟨mkPoly c, hmk_lin c, ?_, heval⟩
  rw [Polynomial.isPermutation_iff]
  have hfun : (fun x : E ↦ (mkPoly c).eval x) = e := funext heval
  rw [hfun]
  exact e.bijective

end SharedHelpers

/-! ### 1. Proposition 4.6 (`\label{P3}`, Table 3 Rows 1–5 `[LHT]`) -/

section Proposition46

/-- **Proposition 4.6 (`\label{P3}`, exponent-generality witness)**: for every $q \ge 3$, the
exponent $s = q - 2$ satisfies $\gcd(q - 2, q - 1) = 1$, $q - 2 \neq (q^3 + 1)/2$ (Row 1), and
$q - 2 \neq (q^3 - 1)/2 + \ell$ for all $\ell \ge 1$ (Rows 2–5). -/
theorem prop46_exponent_generality {q : ℕ} (hq : 3 ≤ q) :
    (q - 2).Coprime (q - 1) ∧
      q - 2 ≠ (q ^ 3 + 1) / 2 ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → q - 2 ≠ (q ^ 3 - 1) / 2 + ℓ := by
  have hq2 : 9 ≤ q ^ 2 := by nlinarith
  have hq3 : 2 * q + 1 ≤ q ^ 3 := by nlinarith
  refine ⟨?_, by omega, fun ℓ hℓ ↦ by omega⟩
  have h1 : q - 1 = (q - 2) + 1 := by omega
  rw [h1]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

/-- **Counterexample to literal Proposition 4.6 when $x \mapsto x^s$ is additive on
$\mathbb{F}_q$**: over $\mathbb{F}_{3^6}$ ($p = 3, m = 2, s = 3$), there exists
$a \in \mu_{91} \setminus \{1\}$ such
that `permPolyF5 3 2 3 a` is a Table 2 permutation polynomial, `table3Row1Poly 3 2 3 365`
($k = 3, s_1 = (3^6 + 1)/2 = 365, \gcd(365, 8) = 1$) and `table3Row2Poly 3 2 6 1093`
($k = 6, s_2 = (3^6 - 1)/2 + 3^6 = 1093, \gcd(1093, 8) = 1$) are Table 3 permutation polynomials,
and `permPolyF5 3 2 3 a` is linearly equivalent to both. -/
theorem exists_counterexample_prop46_additive :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 2)) ((3 ^ 2) ^ 2 + 3 ^ 2 + 1),
      a ≠ 1 ∧
      Nat.Coprime 3 (3 ^ 2 - 1) ∧
      Nat.Coprime ((3 ^ (3 * 2) + 1) / 2) (3 ^ 2 - 1) ∧
      Nat.Coprime ((3 ^ (3 * 2) - 1) / 2 + 3 ^ 6) (3 ^ 2 - 1) ∧
      (permPolyF5 3 2 3 a).IsPermutation ∧
      (table3Row1Poly 3 2 3 ((3 ^ (3 * 2) + 1) / 2)).IsPermutation ∧
      (table3Row2Poly 3 2 6 ((3 ^ (3 * 2) - 1) / 2 + 3 ^ 6)).IsPermutation ∧
      FiniteField.IsLinearlyEquivalent
        (permPolyF5 3 2 3 a) (table3Row1Poly 3 2 3 ((3 ^ (3 * 2) + 1) / 2)) ∧
      FiniteField.IsLinearlyEquivalent
        (permPolyF5 3 2 3 a) (table3Row2Poly 3 2 6 ((3 ^ (3 * 2) - 1) / 2 + 3 ^ 6)) := by
  let E := GaloisField 3 (3 * 2)
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 3 (by decide : 0 < 2)
  have hf5_perm : (permPolyF5 3 2 3 a).IsPermutation :=
    (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
  have hrc : ringChar E = 3 := ringChar_galoisField_three_mul 3 2
  have hf5_lin : (permPolyF5 3 2 3 a).IsQLinearized (ringChar E) := by
    rw [hrc, permPolyF5_def]
    refine (isQLinearized_prime_linPartF5 3 2 a).add ?_
    have htr : (relTracePoly E 3 2 (3 * 2)).IsQLinearized (Nat.card (ZMod 3)) := by
      simpa only [Nat.card_zmod] using isQLinearized_prime_relTracePoly E 3 2 (3 * 2)
    simpa only [Nat.card_zmod] using htr.pow_natCard
  have hrow1_eval : ∀ x : E,
      (table3Row1Poly 3 2 3 ((3 ^ (3 * 2) + 1) / 2)).eval x =
        (C (2 : E) * X ^ (3 ^ 3)).eval x := by
    intro x
    rw [eval_table3Row1Poly, eval_mul, eval_C, eval_X_pow]
    set w : E := x ^ (3 ^ 3) - x
    have hw_pow : w ^ ((3 ^ (3 * 2) + 1) / 2) = w := by
      have h365 : (3 ^ (3 * 2) + 1) / 2 = 26 * 14 + 1 := by decide
      rw [h365, pow_succ, pow_mul]
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hx729 : x ^ (3 ^ (3 * 2)) = x := pow_card_galoisField_three_mul (by decide) x
        have hw27 : w ^ (3 ^ 3) = -w := by
          dsimp only [w]
          rw [sub_pow_char_pow, ← pow_mul, show 3 ^ 3 * 3 ^ 3 = 3 ^ (3 * 2) by decide, hx729,
            neg_sub]
        have hw26 : w ^ 26 = -1 := by
          apply mul_right_cancel₀ hw0
          rw [← pow_succ, show 26 + 1 = 3 ^ 3 by decide, hw27, neg_one_mul]
        rw [hw26, show (-1 : E) ^ 14 = 1 by norm_num, one_mul]
    rw [hw_pow]
    dsimp only [w]
    ring
  have htwo_ne : (2 : E) ≠ 0 := by
    intro h2
    have hcast : ((2 : ℕ) : E) = 0 := by simpa using h2
    rw [CharP.cast_eq_zero_iff E 3 2] at hcast
    norm_num at hcast
  have hR1_lin : (C (2 : E) * X ^ (3 ^ 3)).IsQLinearized (ringChar E) := by
    rw [hrc]; exact Polynomial.IsQLinearized.C_mul_X_pow 3 3 (2 : E)
  have hR1_perm : (C (2 : E) * X ^ (3 ^ 3)).IsPermutation := by
    rw [Polynomial.isPermutation_iff]
    refine (Finite.injective_iff_bijective).mp fun x y hxy ↦ ?_
    simp only [eval_mul, eval_C, eval_X_pow] at hxy
    have h27 : x ^ (3 ^ 3) = y ^ (3 ^ 3) := mul_left_cancel₀ htwo_ne hxy
    have hsub : (x - y) ^ (3 ^ 3) = 0 := by rw [sub_pow_char_pow, h27, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hrow1_eqv : FiniteField.IsLinearlyEquivalent
      (table3Row1Poly 3 2 3 ((3 ^ (3 * 2) + 1) / 2)) (C (2 : E) * X ^ (3 ^ 3)) :=
    isLinearlyEquivalent_of_eval_eq hrow1_eval
  have hrow1_perm : (table3Row1Poly 3 2 3 ((3 ^ (3 * 2) + 1) / 2)).IsPermutation :=
    hrow1_eqv.isPermutation_iff.mpr hR1_perm
  have hrow2_eval : ∀ x : E,
      (table3Row2Poly 3 2 6 ((3 ^ (3 * 2) - 1) / 2 + 3 ^ 6)).eval x = (X : E[X]).eval x := by
    intro x
    rw [eval_table3Row2Poly, eval_X, show (6 : ℕ) = 3 * 2 by rfl,
      pow_card_galoisField_three_mul (by decide) x, sub_self, zero_pow (by decide), add_zero]
  have hrow2_eqv : FiniteField.IsLinearlyEquivalent
      (table3Row2Poly 3 2 6 ((3 ^ (3 * 2) - 1) / 2 + 3 ^ 6)) (X : E[X]) :=
    isLinearlyEquivalent_of_eval_eq hrow2_eval
  have hrow2_perm : (table3Row2Poly 3 2 6 ((3 ^ (3 * 2) - 1) / 2 + 3 ^ 6)).IsPermutation :=
    hrow2_eqv.isPermutation_iff.mpr Polynomial.isPermutation_X
  exact ⟨a, ha, ha1, by decide, by decide, by decide, hf5_perm, hrow1_perm, hrow2_perm,
    (FiniteField.isLinearlyEquivalent_of_isQLinearized_ringChar hf5_lin hf5_perm hR1_lin
      hR1_perm).trans hrow1_eqv.symm,
    (FiniteField.isLinearlyEquivalent_of_isQLinearized_ringChar hf5_lin hf5_perm
      (Polynomial.IsQLinearized.X _) Polynomial.isPermutation_X).trans hrow2_eqv.symm⟩

private lemma iterate_pow_eq {α : Type*} [Monoid α] (p : ℕ) :
    ∀ (n : ℕ) (x : α), (fun y : α ↦ y ^ p)^[n] x = x ^ (p ^ n)
  | 0, x => by simp
  | n + 1, x => by
    rw [Function.iterate_succ_apply', iterate_pow_eq p n x, ← pow_mul, ← pow_succ]

private lemma iterate_gcd_fix {α : Type*} (f : α → α) (x : α) :
    ∀ a b : ℕ, f^[a] x = x → f^[b] x = x → f^[Nat.gcd a b] x = x := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b => intro _ hb; simpa using hb
  | H1 a b ha ih =>
    intro hfa hfb
    have hmul : ∀ q : ℕ, f^[a * q] x = x := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hfa]
    have hmod : f^[b % a] x = x := by
      have hdiv : b = b % a + a * (b / a) := (Nat.mod_add_div b a).symm
      rw [hdiv, Function.iterate_add_apply, hmul (b / a)] at hfb
      exact hfb
    rw [Nat.gcd_rec]
    exact ih hmod hfa

private lemma ker_pow_sub_eq_baseField_gcd {p m k : ℕ} [Fact p.Prime] (hm : 0 < m) :
    {x : GaloisField p (3 * m) | x ^ (p ^ k) - x = 0} =
      (baseField p (Nat.gcd k (3 * m)) (3 * m) : Set (GaloisField p (3 * m))) := by
  ext x
  rw [Set.mem_ofPred_eq, sub_eq_zero, SetLike.mem_coe, mem_baseField_iff]
  constructor
  · intro hxk
    have hx3m : x ^ (p ^ (3 * m)) = x := pow_card_galoisField_three_mul hm x
    have h1 : (fun y : GaloisField p (3 * m) ↦ y ^ p)^[k] x = x := by
      rwa [iterate_pow_eq]
    have h2 : (fun y : GaloisField p (3 * m) ↦ y ^ p)^[3 * m] x = x := by
      rwa [iterate_pow_eq]
    have hg := iterate_gcd_fix (fun y : GaloisField p (3 * m) ↦ y ^ p) x k (3 * m) h1 h2
    rwa [iterate_pow_eq] at hg
  · intro hxg
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left k (3 * m)
    have hpow_t : ∀ t : ℕ, x ^ (p ^ Nat.gcd k (3 * m)) ^ t = x := fun t ↦ by
      induction t with
      | zero => simp
      | succ t iht => rw [pow_succ, pow_mul, iht, hxg]
    rw [ht, pow_mul, hpow_t t]

private lemma card_ker_pow_sub {p m k : ℕ} [Fact p.Prime] (hm : 0 < m) :
    Nat.card {x : GaloisField p (3 * m) | x ^ (p ^ k) - x = 0} = p ^ Nat.gcd k (3 * m) := by
  rw [ker_pow_sub_eq_baseField_gcd hm]
  exact natCard_baseField (by positivity) (Nat.gcd_dvd_right k (3 * m))

/-- **Sharp Repaired Proposition 4.6 (linear inequivalence against Table 3, Rows 1–5 `[LHT]`)**:
for any odd prime $p$, $0 < m$, $0 < s$ with $u \mapsto u^s$ non-additive on $\mathbb{F}_{p^m}$,
any $(p^m)$-linearized $L_t$, any $k, j \in \mathbb{N}$, and any $p$-linearized $L_{\mathrm{row}}$,
$L_t(X) + \mathrm{Tr}_m^{3m}(X)^s$ is linearly inequivalent to
$L_{\mathrm{row}}(X) + (X^{p^k} - X)^{(p^{3m} - 1)/2 + p^j}$. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Rows1To5 {p m s k j : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t L_row : (GaloisField p (3 * m))[X]}
    (hLt : L_t.IsQLinearized (p ^ m)) (hLrow : L_row.IsQLinearized p) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (L_row + (X ^ (p ^ k) - X) ^ ((p ^ (3 * m) - 1) / 2 + p ^ j)) := by
  let E := GaloisField p (3 * m)
  have hp : p.Prime := Fact.out
  have hrc : ringChar E = p := ringChar_galoisField_three_mul p m
  have h3m_pos : 0 < 3 * m := by positivity
  have hcardE : Nat.card E = p ^ (3 * m) := GaloisField.card p (3 * m) h3m_pos.ne'
  set M : ℕ := (p ^ (3 * m) - 1) / 2
  set s' : ℕ := M + p ^ j
  have hs'_pos : 0 < s' := Nat.add_pos_right M (pow_pos hp.pos j)
  have h2M : 2 * M = p ^ (3 * m) - 1 := by
    have hodd : Odd (p ^ (3 * m)) := (hp.odd_of_ne_two hp2).pow
    obtain ⟨t, ht⟩ := hodd
    omega
  have htwo_ne : (2 : E) ≠ 0 := by
    intro h2
    have hcast : ((2 : ℕ) : E) = 0 := by simpa using h2
    rw [CharP.cast_eq_zero_iff E p 2] at hcast
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hcast) hp.two_le)
  let η : E → E := fun w ↦ w ^ M
  have hη_sq : ∀ w : E, w ≠ 0 → η w ^ 2 = 1 := fun w hw ↦ by
    let _ : Fintype E := Fintype.ofFinite E
    dsimp only [η]
    rw [← pow_mul, mul_comm M 2, h2M, ← hcardE, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one w hw
  have hη_pm : ∀ w : E, w ≠ 0 → η w = 1 ∨ η w = -1 := fun w hw ↦
    sq_eq_one_iff.mp (hη_sq w hw)
  have hη_ne0 : ∀ w : E, w ≠ 0 → η w ≠ 0 := fun w hw ↦ by
    rcases hη_pm w hw with h | h <;> simp [h]
  have hLrow_add : ∀ x y : E, L_row.eval (x + y) = L_row.eval x + L_row.eval y :=
    FiniteField.eval_add_of_isQLinearized_ringChar (hrc.symm ▸ hLrow)
  let φ : E →+ E :=
    { toFun := fun x ↦ x ^ (p ^ k) - x
      map_zero' := by rw [zero_pow (pow_ne_zero k hp.ne_zero), sub_self]
      map_add' := fun x y ↦ by rw [add_pow_char_pow]; ring }
  let W : Set E := Set.range φ
  let RHS : E[X] := L_row + (X ^ (p ^ k) - X) ^ s'
  have hRHS_eval : ∀ x : E, RHS.eval x = L_row.eval x + (φ x) ^ s' := fun x ↦ by
    simp [RHS, φ]
  intro hlin
  have hrad_eq := FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent hlin
  rw [natCard_additiveRadical_cubicTrace hm hs hLt hpow] at hrad_eq
  by_cases hconst : ∃ ε : E, ∀ w ∈ W, w ≠ 0 → η w = ε
  · obtain ⟨ε, hε⟩ := hconst
    have hRHS_add : ∀ x y : E, RHS.eval (x + y) = RHS.eval x + RHS.eval y := by
      have hpow_lin : ∀ w ∈ W, w ^ s' = ε * w ^ (p ^ j) := by
        intro w hw
        by_cases hw0 : w = 0
        · rw [hw0, zero_pow hs'_pos.ne', zero_pow (pow_ne_zero j hp.ne_zero), mul_zero]
        · rw [show s' = M + p ^ j from rfl, pow_add]
          change η w * w ^ (p ^ j) = ε * w ^ (p ^ j)
          rw [hε w hw hw0]
      intro x y
      rw [hRHS_eval, hRHS_eval, hRHS_eval, hLrow_add, map_add,
        hpow_lin (φ x + φ y) (by rw [← map_add]; exact ⟨x + y, rfl⟩),
        hpow_lin (φ x) ⟨x, rfl⟩, hpow_lin (φ y) ⟨y, rfl⟩, add_pow_char_pow]
      ring
    have hrad_univ : FiniteField.additiveRadical RHS = Set.univ := by
      ext u; simp [FiniteField.mem_additiveRadical, hRHS_add]
    rw [hrad_univ, Nat.card_congr (Equiv.Set.univ E), hcardE] at hrad_eq
    have hlt : p ^ (2 * m) < p ^ (3 * m) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
    omega
  · push Not at hconst
    have hrad_RHS : FiniteField.additiveRadical RHS = {u : E | φ u = 0} := by
      apply Set.Subset.antisymm
      · intro u hu
        change φ u = 0
        by_contra hy0
        set y : E := φ u
        have hadd_W : ∀ z ∈ W, (y + z) ^ s' = y ^ s' + z ^ s' := by
          rintro z ⟨x, rfl⟩
          have hux := FiniteField.mem_additiveRadical.mp hu x
          rw [hRHS_eval, hRHS_eval, hRHS_eval, hLrow_add, map_add] at hux
          linear_combination hux
        have hno_opp : ∀ z ∈ W, z ≠ 0 → y + z ≠ 0 → η z ≠ -η y := by
          intro z hz hz0 hyz0 hηz
          have hpow_eq := hadd_W z hz
          have h1 : (y + z) ^ s' = η (y + z) * (y ^ (p ^ j) + z ^ (p ^ j)) := by
            rw [show s' = M + p ^ j from rfl, pow_add, add_pow_char_pow]
          have h2 : y ^ s' = η y * y ^ (p ^ j) := by
            rw [show s' = M + p ^ j from rfl, pow_add]
          have h3 : z ^ s' = η z * z ^ (p ^ j) := by
            rw [show s' = M + p ^ j from rfl, pow_add]
          rw [h1, h2, h3, hηz] at hpow_eq
          have hcomb : (η (y + z) - η y) * y ^ (p ^ j) +
              (η (y + z) + η y) * z ^ (p ^ j) = 0 := by linear_combination hpow_eq
          rcases hη_pm (y + z) hyz0 with hyz1 | hyz1 <;> rcases hη_pm y hy0 with hy1 | hy1
          · rw [hyz1, hy1] at hcomb
            have : (2 : E) * z ^ (p ^ j) = 0 := by linear_combination hcomb
            exact (mul_ne_zero htwo_ne (pow_ne_zero _ hz0)) this
          · rw [hyz1, hy1] at hcomb
            have : (2 : E) * y ^ (p ^ j) = 0 := by linear_combination hcomb
            exact (mul_ne_zero htwo_ne (pow_ne_zero _ hy0)) this
          · rw [hyz1, hy1] at hcomb
            have : -(2 : E) * y ^ (p ^ j) = 0 := by linear_combination hcomb
            exact (mul_ne_zero (neg_ne_zero.mpr htwo_ne) (pow_ne_zero _ hy0)) this
          · rw [hyz1, hy1] at hcomb
            have : -(2 : E) * z ^ (p ^ j) = 0 := by linear_combination hcomb
            exact (mul_ne_zero (neg_ne_zero.mpr htwo_ne) (pow_ne_zero _ hz0)) this
        obtain ⟨w, hwW, hw0, hw_ne⟩ := hconst (η y)
        have hηw : η w = -η y := by
          rcases hη_pm w hw0 with h1 | h1 <;> rcases hη_pm y hy0 with h2 | h2
          · exact absurd (h1.trans h2.symm) hw_ne
          · rw [h1, h2, neg_neg]
          · rw [h1, h2]
          · exact absurd (h1.trans h2.symm) hw_ne
        by_cases hyw : y + w = 0
        · have hw_eq : w = -y := eq_neg_of_add_eq_zero_right hyw
          have hη_neg1 : η (-1 : E) = -1 := by
            have hmul : η (-1 : E) * η y = -η y := by
              rw [← hηw, hw_eq, show -y = (-1 : E) * y by ring]
              exact (mul_pow (-1 : E) y M).symm
            apply mul_right_cancel₀ (hη_ne0 y hy0)
            rw [hmul, neg_one_mul]
          set g := Nat.gcd k (3 * m)
          have hker_card : Nat.card φ.ker = p ^ g := by
            have hker_eq : (φ.ker : Type _) ≃ {x : E | x ^ (p ^ k) - x = 0} :=
              Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
            rw [Nat.card_congr hker_eq]
            exact card_ker_pow_sub hm
          have hrange_eq : W = (φ.range : Set E) := rfl
          have hcard_mul : Nat.card W * Nat.card φ.ker = p ^ (3 * m) := by
            have h1 : Nat.card (E ⧸ φ.ker) = Nat.card ↥φ.range :=
              Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
            have h2 := AddSubgroup.card_mul_index φ.ker
            rw [AddSubgroup.index_eq_card, h1, mul_comm] at h2
            rw [hrange_eq, ← hcardE]
            exact h2
          have hg_dvd : g ∣ 3 * m := Nat.gcd_dvd_right k (3 * m)
          have hg_lt : g < 3 * m := by
            have hg_le : g ≤ 3 * m := Nat.le_of_dvd h3m_pos hg_dvd
            rcases lt_or_eq_of_le hg_le with hlt | heq
            · exact hlt
            · exfalso
              rw [hker_card, heq] at hcard_mul
              have hW1 : Nat.card W = 1 :=
                Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (by simpa using hcard_mul)
              have hsub : Subsingleton W := Finite.card_le_one_iff_subsingleton.mp (by omega)
              have h0W : (0 : E) ∈ W := ⟨0, map_zero φ⟩
              have hyeq : (⟨y, ⟨u, rfl⟩⟩ : W) = ⟨0, h0W⟩ := Subsingleton.elim _ _
              exact hy0 (congrArg Subtype.val hyeq)
          have hdiff : 2 ≤ 3 * m - g := by
            obtain ⟨t, ht⟩ := hg_dvd
            have ht2 : 2 ≤ t := by
              by_contra ht1
              have : t = 0 ∨ t = 1 := by omega
              rcases this with rfl | rfl <;> omega
            have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right k h3m_pos
            by_cases hg1 : g = 1
            · omega
            · have h2g : 2 * g ≤ g * t := (Nat.mul_le_mul_right g ht2).trans_eq (mul_comm t g)
              omega
          have hcardW : 9 ≤ Nat.card W := by
            have hW_eq : Nat.card W = p ^ (3 * m - g) := by
              apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos g)
              calc Nat.card W * p ^ g = Nat.card W * Nat.card φ.ker := by rw [hker_card]
                _ = p ^ (3 * m) := hcard_mul
                _ = p ^ (3 * m - g + g) := by rw [Nat.sub_add_cancel hg_lt.le]
                _ = p ^ (3 * m - g) * p ^ g := pow_add p (3 * m - g) g
            rw [hW_eq]
            have hp3 : 3 ≤ p := by have := hp.two_le; omega
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
              _ ≤ p ^ (3 * m - g) := Nat.pow_le_pow_right hp.pos hdiff
          classical
          let _ : Fintype E := Fintype.ofFinite E
          let _ : Fintype W := Fintype.ofFinite W
          let S : Finset E := {0, y, -y}
          have hS_lt : S.card < Fintype.card W := by
            have hS3 : S.card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (by simp)))
            rw [← Nat.card_eq_fintype_card]; omega
          have hex : ∃ z ∈ W, z ∉ S := by
            by_contra hall
            push Not at hall
            have hinj : Function.Injective (fun z : W ↦ (⟨z.1, hall z.1 z.2⟩ : S)) :=
              fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : S → E) hab)
            have hle : Fintype.card W ≤ S.card := by
              simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
            omega
          obtain ⟨z, hzW, hzS⟩ := hex
          have hz0 : z ≠ 0 := fun h ↦ hzS (by simp [S, h])
          have hzy : z ≠ y := fun h ↦ hzS (by simp [S, h])
          have hzny : z ≠ -y := fun h ↦ hzS (by simp [S, h])
          have hnzW : -z ∈ W := by
            obtain ⟨x, rfl⟩ := hzW
            exact ⟨-x, map_neg φ x⟩
          have hyz0 : y + z ≠ 0 := fun h ↦ hzny (eq_neg_of_add_eq_zero_right h)
          have hynz0 : y + (-z) ≠ 0 := fun h ↦ hzy (sub_eq_zero.mp (by linear_combination h)).symm
          have hηnz : η (-z) = -η z := by
            rw [show -z = (-1 : E) * z by ring, show η ((-1 : E) * z) = η (-1 : E) * η z from
              mul_pow (-1 : E) z M, hη_neg1, neg_one_mul]
          rcases hη_pm z hz0 with h1 | h1 <;> rcases hη_pm y hy0 with h2 | h2
          · exact hno_opp (-z) hnzW (neg_ne_zero.mpr hz0) hynz0 (by rw [hηnz, h1, h2])
          · exact hno_opp z hzW hz0 hyz0 (by rw [h1, h2, neg_neg])
          · exact hno_opp z hzW hz0 hyz0 (by rw [h1, h2])
          · exact hno_opp (-z) hnzW (neg_ne_zero.mpr hz0) hynz0 (by rw [hηnz, h1, h2, neg_neg])
        · exact hno_opp w hwW hw0 hyw hηw
      · intro u hu
        rw [Set.mem_ofPred_eq] at hu
        rw [FiniteField.mem_additiveRadical]
        intro x
        rw [hRHS_eval, hRHS_eval, hRHS_eval, hLrow_add, map_add, hu, zero_add,
          zero_pow hs'_pos.ne', add_zero, add_assoc]
    rw [hrad_RHS, show {u : E | φ u = 0} = {u : E | u ^ (p ^ k) - u = 0} from rfl,
      card_ker_pow_sub hm] at hrad_eq
    have hge : 2 * m = Nat.gcd k (3 * m) := Nat.pow_right_injective hp.two_le hrad_eq
    have hdvd : 2 * m ∣ 3 * m := hge ▸ Nat.gcd_dvd_right k (3 * m)
    obtain ⟨t, ht⟩ := hdvd
    have h3 : 3 = 2 * t := Nat.eq_of_mul_eq_mul_right hm (by linarith)
    omega

/-- Specialization of `not_isLinearlyEquivalent_cubicTrace_table3Rows1To5` to Table 3, Row 1. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row1 {p m s k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row1Poly p m k ((p ^ (3 * m) + 1) / 2)) := by
  have hp : p.Prime := Fact.out
  have hodd : Odd (p ^ (3 * m)) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨t, ht⟩ := hodd
  have hexp : (p ^ (3 * m) + 1) / 2 = (p ^ (3 * m) - 1) / 2 + p ^ 0 := by
    rw [ht, pow_zero]; omega
  rw [table3Row1Poly_def, hexp]
  exact not_isLinearlyEquivalent_cubicTrace_table3Rows1To5 hp2 hm hs hpow hLt
    ((Polynomial.IsQLinearized.X_pow p k).add (Polynomial.IsQLinearized.X p))

/-- Specialization of `not_isLinearlyEquivalent_cubicTrace_table3Rows1To5` to Table 3, Row 2. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row2 {p m s k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row2Poly p m k ((p ^ (3 * m) - 1) / 2 + p ^ k)) := by
  rw [table3Row2Poly_def]
  exact not_isLinearlyEquivalent_cubicTrace_table3Rows1To5 hp2 hm hs hpow hLt
    (Polynomial.IsQLinearized.X p)

/-- Specialization of `not_isLinearlyEquivalent_cubicTrace_table3Rows1To5` to Table 3, Row 3. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row3 {m s k : ℕ}
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField 3 m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField 3 (3 * m))[X]} (hLt : L_t.IsQLinearized (3 ^ m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField 3 (3 * m)) 3 m (3 * m)) ^ s)
      (table3Row3Poly m k ((3 ^ (3 * m) - 1) / 2 + 3 ^ k)) := by
  rw [table3Row3Poly_def]
  exact not_isLinearlyEquivalent_cubicTrace_table3Rows1To5 (by decide) hm hs hpow hLt
    ((Polynomial.IsQLinearized.X_pow 3 k).add (Polynomial.IsQLinearized.X 3))

/-- Specialization of `not_isLinearlyEquivalent_cubicTrace_table3Rows1To5` to Table 3, Row 4. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row4 {p m s k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row4Poly p m k ((p ^ (3 * m) - 1) / 2 + p ^ (2 * k))) := by
  rw [table3Row4Poly_def]
  exact not_isLinearlyEquivalent_cubicTrace_table3Rows1To5 hp2 hm hs hpow hLt
    ((Polynomial.IsQLinearized.X_pow p k).add (Polynomial.IsQLinearized.X p))

/-- Specialization of `not_isLinearlyEquivalent_cubicTrace_table3Rows1To5` to Table 3, Row 5. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row5 {p m s k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row5Poly p m k ((p ^ (3 * m) - 1) / 2 + p ^ (2 * k))) := by
  rw [table3Row5Poly_def]
  exact not_isLinearlyEquivalent_cubicTrace_table3Rows1To5 hp2 hm hs hpow hLt
    (((Polynomial.IsQLinearized.X_pow p k).add (Polynomial.IsQLinearized.X p)).neg)

/-- **Sharp Proposition 4.6 QM-inequivalence (linearized-collapse regime)**: whenever the
quadratic character $w \mapsto w^{(p^{3m} - 1)/2}$ is constant on
$\{x^{p^k} - x \mid x \in \mathbb{F}_{p^{3m}}\} \setminus \{0\}$ (for instance $3m \mid k$ or
$2k = 3m$), $L_{\mathrm{row}} + (X^{p^k} - X)^{(p^{3m} - 1)/2 + p^j}$ collapses to a $p$-linearized
polynomial on $\mathbb{F}_{p^{3m}}$ and is therefore QM-inequivalent to
$L_t + \mathrm{Tr}_m^{3m}(X)^s$ for any nonzero $(p^m)$-linearized $L_t$ of degree $\le (p^m)^2$
and any non-additive exponent $s$. -/
theorem not_isQMEquivalent_cubicTrace_table3Rows1To5_of_linearized {p m s k j : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    {L_t L_row : (GaloisField p (3 * m))[X]}
    (hLt_lin : L_t.IsQLinearized (p ^ m)) (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2)
    (hLt_ne : L_t ≠ 0)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (hLrow : L_row.IsQLinearized p)
    (hconst : ∃ ε : GaloisField p (3 * m), ∀ x : GaloisField p (3 * m),
      x ^ (p ^ k) - x ≠ 0 → (x ^ (p ^ k) - x) ^ ((p ^ (3 * m) - 1) / 2) = ε) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (L_row + (X ^ (p ^ k) - X) ^ ((p ^ (3 * m) - 1) / 2 + p ^ j)) := by
  let E := GaloisField p (3 * m)
  have hp : p.Prime := Fact.out
  obtain ⟨ε, hε⟩ := hconst
  let R : E[X] := L_row + C ε * (X ^ (p ^ (k + j)) - X ^ (p ^ j))
  have hR_lin : R.IsQLinearized p :=
    hLrow.add (((Polynomial.IsQLinearized.X_pow p (k + j)).sub
      (Polynomial.IsQLinearized.X_pow p j)).C_mul ε)
  have hR_eval : ∀ x : E,
      (L_row + (X ^ (p ^ k) - X) ^ ((p ^ (3 * m) - 1) / 2 + p ^ j)).eval x = R.eval x := by
    intro x
    simp only [R, eval_add, eval_pow, eval_sub, eval_X, eval_mul, eval_C]
    congr 1
    by_cases hw : x ^ (p ^ k) - x = 0
    · rw [hw, zero_pow (Nat.add_pos_right _ (pow_pos hp.pos j)).ne']
      have hsub0 : x ^ (p ^ (k + j)) - x ^ (p ^ j) = 0 := by
        have h1 : (x ^ (p ^ k) - x) ^ (p ^ j) = 0 := by
          rw [hw, zero_pow (pow_ne_zero j hp.ne_zero)]
        rw [sub_pow_char_pow, ← pow_mul, ← pow_add] at h1
        exact h1
      rw [hsub0, mul_zero]
    · rw [pow_add, hε x hw, sub_pow_char_pow, ← pow_mul, ← pow_add]
  have hcardE : 3 ≤ Nat.card E := by
    rw [GaloisField.card p (3 * m) (by positivity)]
    calc 3 ≤ 2 ^ 3 := by decide
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
      _ ≤ p ^ (3 * m) := Nat.pow_le_pow_right hp.pos (by omega)
  intro hqm
  exact not_isQMEquivalent_cubicTrace_of_isQLinearized_prime hm hs hLt_lin hLt_deg hLt_ne hpow
    hR_lin (hqm.trans (isQMEquivalent_of_eval_eq hcardE hR_eval))

/-- **Sharp Proposition 4.6 QM-inequivalence ($m \mid k$, $3m \nmid k$ regime)**: when $m \mid k$,
$3m \nmid k$, $(p^m - 1) \nmid (s' - 1)$, $L_t$ is injective on $\ker(\mathrm{Tr}_m^{3m})$, and
$L_{\mathrm{row}}$ is $(p^m)$-linearized with $|\ker(L_{\mathrm{row}})| < (p^m)^2$,
$L_t + \mathrm{Tr}_m^{3m}(X)^s$ is QM-inequivalent to $L_{\mathrm{row}} + (X^{p^k} - X)^{s'}$. -/
theorem not_isQMEquivalent_cubicTrace_table3Rows1To5_of_dvd {p m s s' k : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s') (hmk : m ∣ k) (hndvd3 : ¬ 3 * m ∣ k)
    (hndvd' : ¬ (p ^ m - 1) ∣ (s' - 1))
    {L_t L_row : (GaloisField p (3 * m))[X]}
    (hLt : L_t.IsQLinearized (p ^ m)) (hLrow : L_row.IsQLinearized (p ^ m))
    (hLt_inj : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 →
      L_t.eval x = 0 → x = 0)
    (hker_row : Nat.card {y : GaloisField p (3 * m) | L_row.eval y = 0} < (p ^ m) ^ 2) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (L_row + (X ^ (p ^ k) - X) ^ s') := by
  let E := GaloisField p (3 * m)
  have hp : p.Prime := Fact.out
  obtain ⟨t, rfl⟩ := hmk
  have hg₂ : (X ^ (p ^ (m * t)) - X : E[X]).IsQLinearized (p ^ m) := by
    rw [pow_mul]
    exact (Polynomial.IsQLinearized.X_pow (p ^ m) t).sub (Polynomial.IsQLinearized.X (p ^ m))
  have hcardE : Nat.card E = p ^ (3 * m) := GaloisField.card p (3 * m) (by positivity)
  rintro ⟨d, hd1, hd2, hcop, α, hα, β, hβ, heval⟩
  rw [hcardE] at hd2 hcop
  rcases isQMEquivalent_cubicTrace_decompose hm hs hs' hndvd' hLt hLrow hg₂ hLt_inj hd1 hcop hα
      heval with ⟨_, hzero⟩ | ⟨_, hzero⟩
  · have hinj : Function.Injective
        (fun x : {x : E | (relTracePoly E p m (3 * m)).eval x = 0} ↦
          (⟨β * x.1 ^ d, by
            simpa only [Set.mem_ofPred_eq, eval_sub, eval_pow, eval_X] using hzero x.1 x.2⟩ :
            {y : E | y ^ (p ^ (m * t)) - y = 0})) :=
      fun x y hxy ↦ Subtype.ext
        (injective_mul_pow_coprime hm hcop hβ (congrArg Subtype.val hxy))
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [natCard_ker_relTracePoly hm, card_ker_pow_sub hm, ← pow_mul] at hle
    have hle_exp : m * 2 ≤ Nat.gcd (m * t) (3 * m) :=
      (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    have hgcd_dvd : Nat.gcd (m * t) (3 * m) ∣ 3 * m := Nat.gcd_dvd_right (m * t) (3 * m)
    obtain ⟨q, hq⟩ := hgcd_dvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · rw [mul_zero] at hq; omega
      · exact hpos
    have hq_ne1 : q ≠ 1 := by
      intro hq1
      rw [hq1, mul_one] at hq
      exact hndvd3 (hq ▸ Nat.gcd_dvd_left (m * t) (3 * m))
    have h2le : 2 ≤ q := by omega
    have hmul : Nat.gcd (m * t) (3 * m) * 2 ≤ 3 * m := by
      calc Nat.gcd (m * t) (3 * m) * 2 ≤ Nat.gcd (m * t) (3 * m) * q :=
            Nat.mul_le_mul_left _ h2le
        _ = 3 * m := hq.symm
    omega
  · have hinj : Function.Injective
        (fun x : {x : E | (relTracePoly E p m (3 * m)).eval x = 0} ↦
          (⟨β * x.1 ^ d, hzero x.1 x.2⟩ : {y : E | L_row.eval y = 0})) :=
      fun x y hxy ↦ Subtype.ext
        (injective_mul_pow_coprime hm hcop hβ (congrArg Subtype.val hxy))
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [natCard_ker_relTracePoly hm] at hle
    exact absurd (hle.trans_lt hker_row) (lt_irrefl _)

end Proposition46

/-! ### 3. Trace-Kernel Monomial Rigidity -/

section TraceKernelRigidity

open Finset Polynomial

private lemma sum_three_base_digits {q r : ℕ} (hq : 2 ≤ q) (hr1 : 1 ≤ r)
    (hr_lt : r < q ^ 3 - 1) (hrmod : r ≡ 1 [MOD q - 1]) :
    let r₀ := r % q; let r₁ := (r / q) % q; let r₂ := (r / q ^ 2) % q
    r = r₀ + r₁ * q + r₂ * q ^ 2 ∧ r₀ < q ∧ r₁ < q ∧ r₂ < q ∧
      (r₀ + r₁ + r₂ = 1 ∨ r₀ + r₁ + r₂ = q ∨ r₀ + r₁ + r₂ = 2 * q - 1) := by
  have hr2_lt : r / q ^ 2 < q := Nat.div_lt_of_lt_mul
    (by simpa only [← pow_succ] using lt_of_lt_of_le hr_lt (Nat.sub_le _ 1))
  set r₀ := r % q; set r₁ := (r / q) % q; set r₂ := (r / q ^ 2) % q
  have hr0 : r₀ < q := Nat.mod_lt _ (by omega)
  have hr1' : r₁ < q := Nat.mod_lt _ (by omega)
  have hr2' : r₂ < q := Nat.mod_lt _ (by omega)
  have hr_eq : r = r₀ + r₁ * q + r₂ * q ^ 2 := by
    dsimp only [r₀, r₁, r₂]; rw [Nat.mod_eq_of_lt hr2_lt]
    conv_lhs => rw [← Nat.mod_add_div r q, ← Nat.mod_add_div (r / q) q,
      Nat.div_div_eq_div_mul, ← sq]
    ring
  have hS_pos : 1 ≤ r₀ + r₁ + r₂ := by_contra fun h0 ↦ by
    have : r = 0 := by
      rw [hr_eq, show r₀ = 0 by omega, show r₁ = 0 by omega, show r₂ = 0 by omega]; simp
    omega
  have hmul : (q - 1) + (q - 1) * q + (q - 1) * q ^ 2 + 1 = q ^ 3 := by
    cases q with | zero => omega | succ n => simp; ring
  have hS_lt : r₀ + r₁ + r₂ < 3 * (q - 1) := by_contra fun hge ↦ by
    have : r + 1 = q ^ 3 := by
      rw [hr_eq, show r₀ = q - 1 by omega, show r₁ = q - 1 by omega,
        show r₂ = q - 1 by omega]; exact hmul
    omega
  have hqmod : q ≡ 1 [MOD q - 1] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr dvd_rfl).symm
  have hS_mod : r₀ + r₁ + r₂ ≡ 1 [MOD q - 1] := by
    have hred : r ≡ r₀ + r₁ * 1 + r₂ * 1 ^ 2 [MOD q - 1] := by
      conv_lhs => rw [hr_eq]
      exact ((Nat.ModEq.refl r₀).add ((Nat.ModEq.refl r₁).mul hqmod)).add
        ((Nat.ModEq.refl r₂).mul (hqmod.pow 2))
    simpa only [mul_one, one_pow] using hred.symm.trans hrmod
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hS_pos).mp hS_mod.symm
  have ht3 : t < 3 := Nat.lt_of_mul_lt_mul_left (by omega : (q - 1) * t < (q - 1) * 3)
  refine ⟨hr_eq, hr0, hr1', hr2', ?_⟩
  interval_cases t <;> [left; (right; left); (right; right)] <;> omega

private lemma natCard_pow_sub_one_image_ker_trace {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    let E := GaloisField p (3 * m); let q := p ^ m; let Tr := relTracePoly E p m (3 * m)
    ∃ Y : Finset E, q + 1 ≤ Y.card ∧ (∀ y ∈ Y, y ^ (q + 1) + y + 1 = 0) ∧
      (∀ y ∈ Y, ∃ x : E, Tr.eval x = 0 ∧ x ≠ 0 ∧ x ^ (q - 1) = y) := by
  classical
  intro E q Tr
  have hq : 2 ≤ q := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hm.ne' p)
  let _ : Fintype E := Fintype.ofFinite E
  let K : Finset E := Finset.univ.filter (fun x : E ↦ Tr.eval x = 0)
  have hK_card : K.card = q ^ 2 := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr
      (Equiv.subtypeEquivRight (q := fun x : E ↦ Tr.eval x = 0) fun _ ↦ by simp [K])]
    exact natCard_ker_relTracePoly hm
  have h0K : (0 : E) ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_univ 0, (isQLinearized_relTracePoly E p m (3 * m)).eval_zero (by omega : 1 < q)⟩
  let K0 : Finset E := K.erase 0; let Y : Finset E := K0.image (fun x : E ↦ x ^ (q - 1))
  have hfiber : ∀ y ∈ Y, {x ∈ K0 | x ^ (q - 1) = y}.card ≤ q - 1 := fun y _ ↦ by
    let P : E[X] := X ^ (q - 1) - C y
    have hP_deg : P.natDegree = q - 1 := Polynomial.natDegree_X_pow_sub_C y
    have hP_ne0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP_deg; omega
    refine (Finset.card_le_card fun x hx ↦ ?_).trans
      ((Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans_eq hP_deg))
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
    simp [P, (Finset.mem_filter.mp hx).2]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ q)
  have hmul_eq : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    have : (q - 1) * (q + 1) + 1 = q ^ 2 := by rw [hn]; simp only [Nat.add_sub_cancel]; ring
    omega
  have hK0_card : K0.card = q ^ 2 - 1 := by rw [Finset.card_erase_of_mem h0K, hK_card]
  have hY_card : q + 1 ≤ Y.card := Nat.le_of_mul_le_mul_left (by
    rw [hmul_eq, ← hK0_card]; exact Finset.card_le_mul_card_image K0 (q - 1) hfiber) (by omega)
  refine ⟨Y, hY_card, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨x, hxK0, rfl⟩ := Finset.mem_image.mp hy
    have hxTr : Tr.eval x = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hxK0).2).2
    have hx_sum : x + x ^ q + x ^ (q ^ 2) = 0 := by
      dsimp only [Tr] at hxTr
      rwa [relTracePoly_three_mul E p hm, eval_add, eval_add, eval_X, eval_X_pow, eval_X_pow]
        at hxTr
    have hpow1 : x * x ^ (q - 1) = x ^ q := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h1q2 : 1 ≤ q ^ 2 := by nlinarith
    have hpow2 : x * (x ^ (q - 1)) ^ (q + 1) = x ^ (q ^ 2) := by
      rw [← pow_mul, ← pow_succ', show (q - 1) * (q + 1) + 1 = q ^ 2 by rw [hmul_eq]; omega]
    have hmul0 : x * ((x ^ (q - 1)) ^ (q + 1) + x ^ (q - 1) + 1) = 0 := by
      rw [mul_add, mul_add, mul_one, hpow1, hpow2]; linear_combination hx_sum
    exact (mul_eq_zero.mp hmul0).resolve_left (Finset.mem_erase.mp hxK0).1
  · obtain ⟨x, hxK0, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, (Finset.mem_filter.mp (Finset.mem_erase.mp hxK0).2).2,
      (Finset.mem_erase.mp hxK0).1, rfl⟩

/-- **Trace-kernel monomial rigidity**: if a $(p^m)$-linearized polynomial
$L_t \in \mathbb{F}_{p^{3m}}[X]$ of degree $\le (p^m)^2$ agrees with $C \cdot X^r$ ($C \neq 0$,
$1 \le r < (p^m)^3 - 1$, $r \equiv 1 \pmod{p^m - 1}$) on $\ker(\mathrm{Tr}_m^{3m})$, then
$r \in \{1, p^m, (p^m)^2\}$. -/
theorem mem_pow_base_of_eval_eq_mul_pow_on_ker_trace {p m r : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hr1 : 1 ≤ r) (hr_lt : r < (p ^ m) ^ 3 - 1)
    (hrmod : r ≡ 1 [MOD p ^ m - 1]) {L_t : (GaloisField p (3 * m))[X]}
    (hLt : L_t.IsQLinearized (p ^ m)) (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2)
    {C_coeff : GaloisField p (3 * m)} (hC : C_coeff ≠ 0)
    (heval : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 →
      L_t.eval x = C_coeff * x ^ r) :
    r = 1 ∨ r = p ^ m ∨ r = (p ^ m) ^ 2 := by
  let E := GaloisField p (3 * m); let Tr := relTracePoly E p m (3 * m); set q := p ^ m
  have hq : 2 ≤ q := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hm.ne' p)
  obtain ⟨hr_eq, _, _, _, hsum⟩ := sum_three_base_digits hq hr1 hr_lt hrmod
  set r₀ := r % q; set r₁ := (r / q) % q; set r₂ := (r / q ^ 2) % q
  have hLt_form := eval_qLinearized_pow_q_three_eq hm hLt hLt_deg
  set A : E := L_t.coeff q - L_t.coeff (q ^ 2); set B : E := L_t.coeff 1 - L_t.coeff (q ^ 2)
  obtain ⟨Y, hY_card, hY_rel, hY_pre⟩ := natCard_pow_sub_one_image_ker_trace hm (p := p)
  have hker_sum : ∀ x : E, Tr.eval x = 0 → x + x ^ q + x ^ (q ^ 2) = 0 := fun x hx ↦ by
    dsimp only [Tr] at hx
    rwa [relTracePoly_three_mul E p hm, eval_add, eval_add, eval_X, eval_X_pow, eval_X_pow] at hx
  have hLt_eval_ker : ∀ x : E, Tr.eval x = 0 → L_t.eval x = B * x + A * x ^ q := fun x hx ↦ by
    have hx_q2 : x ^ (q ^ 2) = -x - x ^ q := by linear_combination hker_sum x hx
    rw [hLt_form, eval_add, eval_add, eval_mul, eval_mul, eval_mul, eval_C, eval_C, eval_C,
      eval_X, eval_X_pow, eval_X_pow, hx_q2]; dsimp only [A, B]; ring
  have hker_xq : ∀ x : E, x ^ q = x * x ^ (q - 1) := fun x ↦ by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hker_xq2 : ∀ x : E, Tr.eval x = 0 → x ^ (q ^ 2) = x * (-x ^ (q - 1) - 1) := fun x hx ↦ by
    have h1 := hker_sum x hx; rw [hker_xq x] at h1; rw [eq_neg_of_add_eq_zero_right h1]; ring
  have hpow_decomp : ∀ x : E, Tr.eval x = 0 →
      x ^ r = x ^ (r₀ + r₁ + r₂) * (x ^ (q - 1)) ^ r₁ * (-x ^ (q - 1) - 1) ^ r₂ := fun x hx ↦ by
    conv_lhs => rw [hr_eq]
    rw [pow_add, pow_add, mul_comm r₁ q, pow_mul, mul_comm r₂ (q ^ 2), pow_mul, hker_xq x,
      hker_xq2 x hx, mul_pow, mul_pow, pow_add, pow_add]; ring
  have hvanish : ∀ (P : E[X]), (∀ y ∈ Y, P.eval y = 0) → P.natDegree ≤ q → P = 0 :=
    fun P hPeval hPdeg ↦ by
      let _ : Fintype Y := Fintype.ofFinite Y
      exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P Subtype.val_injective
        (fun y ↦ hPeval y.1 y.2) (hPdeg.trans_lt (by rw [Fintype.card_coe]; exact hY_card))
  have hlin_deg : (C A * X + C B : E[X]).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  rcases hsum with hS1 | hSq | hS2q
  · rcases (by omega : (r₀ = 1 ∧ r₁ = 0 ∧ r₂ = 0) ∨ (r₀ = 0 ∧ r₁ = 1 ∧ r₂ = 0) ∨
        (r₀ = 0 ∧ r₁ = 0 ∧ r₂ = 1)) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; rw [hr_eq, h0, h1, h2]; ring
    · right; left; rw [hr_eq, h0, h1, h2]; ring
    · right; right; rw [hr_eq, h0, h1, h2]; ring
  · have hQ_eval : ∀ y ∈ Y, C_coeff * y ^ (r₁ + 1) * (-y - 1) ^ r₂ - (A * y + B) = 0 :=
      fun y hy ↦ by
        obtain ⟨x, hxTr, hx0, rfl⟩ := hY_pre y hy
        have h1 := heval x hxTr
        rw [hLt_eval_ker x hxTr, hpow_decomp x hxTr, hSq, hker_xq x] at h1
        refine (mul_eq_zero.mp ?_).resolve_left hx0
        rw [pow_succ'] at *; rw [mul_sub, mul_add]; linear_combination -h1
    let Q₁ : E[X] := C C_coeff * X ^ (r₁ + 1) * (-X - 1) ^ r₂
    let L₁ : E[X] := C A * X + C B; let Q : E[X] := Q₁ - L₁
    have hQ₁_rw : Q₁ = C (C_coeff * (-1) ^ r₂) * (X ^ (r₁ + 1) * (X + 1) ^ r₂) := by
      dsimp only [Q₁]
      rw [show (-X - 1 : E[X]) = C (-1 : E) * (X + 1) by simp; ring, mul_pow, ← C_pow, map_mul]
      ring
    have hM₁_monic : (X ^ (r₁ + 1) * (X + 1) ^ r₂ : E[X]).Monic := (Polynomial.monic_X_pow _).mul
      (by simpa only [map_one] using (Polynomial.monic_X_add_C (1 : E)).pow r₂)
    have hM₁_deg : (X ^ (r₁ + 1) * (X + 1) ^ r₂ : E[X]).natDegree = r₁ + 1 + r₂ := by
      have hpow_deg : ((X + 1 : E[X]) ^ r₂).natDegree = r₂ := by
        have h := (Polynomial.monic_X_add_C (1 : E)).natDegree_pow r₂
        rw [Polynomial.natDegree_X_add_C, mul_one, map_one] at h; exact h
      rw [(Polynomial.monic_X_pow (r₁ + 1)).natDegree_mul'
        (by simpa only [map_one] using ((Polynomial.monic_X_add_C (1 : E)).pow r₂).ne_zero),
        Polynomial.natDegree_X_pow, hpow_deg]
    have hQ₁_ne0 : C_coeff * (-1) ^ r₂ ≠ 0 :=
      mul_ne_zero hC (pow_ne_zero r₂ (neg_ne_zero.mpr one_ne_zero))
    have hQ₁_deg : Q₁.natDegree = r₁ + 1 + r₂ := by
      rw [hQ₁_rw, Polynomial.natDegree_C_mul hQ₁_ne0, hM₁_deg]
    by_cases hr0_pos : 0 < r₀
    · exfalso
      have hQ_deg : Q.natDegree = r₁ + 1 + r₂ := by
        rw [show Q = Q₁ - L₁ from rfl, Polynomial.natDegree_sub_eq_left_of_natDegree_lt
          (hlin_deg.trans_lt (by rw [hQ₁_deg]; omega)), hQ₁_deg]
      exact (fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega)
        (hvanish Q (fun y hy ↦ by simpa [Q, Q₁, L₁] using hQ_eval y hy) (by omega))
    · exfalso; have hr12_eq : r₁ + 1 + r₂ = q + 1 := by omega
      let M₁ : E[X] := X ^ (r₁ + 1) * (X + 1) ^ r₂; let M₂ : E[X] := X ^ (q + 1) + X + 1
      have hM₂_deg : M₂.natDegree = q + 1 := by
        have hlt : (X + 1 : E[X]).natDegree < (X ^ (q + 1) : E[X]).natDegree := by
          rw [Polynomial.natDegree_X_pow, show (X + 1 : E[X]).natDegree = 1 by
            rw [← map_one C, Polynomial.natDegree_X_add_C]]; omega
        rw [show M₂ = X ^ (q + 1) + (X + 1) by simp only [M₂]; ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have h0q : (0 : ℕ) ≠ q + 1 := by omega
      have h1q : (1 : ℕ) ≠ q + 1 := by omega
      have hM12_deg : (M₁ - M₂).natDegree ≤ q := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk; rw [coeff_sub]
        rcases eq_or_ne k (q + 1) with rfl | hkne
        · rw [show M₁.coeff (q + 1) = 1 by
              dsimp only [M₁]; rw [← hr12_eq, ← hM₁_deg]; exact hM₁_monic.leadingCoeff,
            show M₂.coeff (q + 1) = 1 by
              simp only [M₂, coeff_add, coeff_X_pow_self, coeff_X, coeff_one, h1q, h0q.symm,
                ↓reduceIte]; ring, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [M₁]; rw [hM₁_deg]; omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hM₂_deg]; omega), sub_self]
      let P : E[X] := Q - C (C_coeff * (-1) ^ r₂) * M₂
      have hP_deg : P.natDegree ≤ q := by
        rw [show P = C (C_coeff * (-1) ^ r₂) * (M₁ - M₂) - L₁ by
          dsimp only [P, Q]; rw [hQ₁_rw]; ring]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hM12_deg) (hlin_deg.trans (by omega)))
      have hQ_eq : Q = C (C_coeff * (-1) ^ r₂) * M₂ := sub_eq_zero.mp (hvanish P (fun y hy ↦ by
        simp only [P, eval_sub, eval_mul, eval_C,
          show Q.eval y = 0 by simpa [Q, Q₁, L₁] using hQ_eval y hy,
          show M₂.eval y = 0 by simpa [M₂] using hY_rel y hy, mul_zero, sub_zero]) hP_deg)
      have hQ₁_c : ∀ k < 2, Q₁.coeff k = 0 := fun k hk ↦ by
        have hfac : Q₁ = X ^ 2 * (C C_coeff * X ^ (r₁ - 1) * (-X - 1) ^ r₂) := by
          dsimp only [Q₁]; rw [show C C_coeff * X ^ (r₁ + 1) = C C_coeff * (X ^ 2 * X ^ (r₁ - 1)) by
            rw [← pow_add, show 2 + (r₁ - 1) = r₁ + 1 by omega]]; ring
        rw [hfac, Polynomial.coeff_X_pow_mul', ite_eq_right_iff]; exact fun h ↦ absurd h (by omega)
      have hAB : A = B := by
        have hQ0 := congrArg (fun f : E[X] ↦ f.coeff 0) hQ_eq
        have hQ1 := congrArg (fun f : E[X] ↦ f.coeff 1) hQ_eq
        simp only [Q, L₁, M₂, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_zero,
          coeff_X_one, coeff_C, coeff_one, hQ₁_c 0 (by decide), hQ₁_c 1 (by decide),
          h0q, h1q, one_ne_zero, ↓reduceIte, mul_zero, mul_one, zero_sub, zero_add, add_zero]
          at hQ0 hQ1
        linear_combination -hQ1 + hQ0
      have hev := congrArg (fun f : E[X] ↦ f.eval (-1)) hQ_eq
      simp only [Q, Q₁, L₁, M₂, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
        eval_neg, eval_one, show -(-1 : E) - 1 = 0 by ring, zero_pow (by omega : r₂ ≠ 0),
        mul_zero, hAB] at hev
      exact mul_ne_zero hQ₁_ne0 (pow_ne_zero (q + 1) (neg_ne_zero.mpr one_ne_zero))
        (by linear_combination -hev)
  · exfalso; set r' := (q ^ 3 - 1) - r
    set r'₀ := q - 1 - r₀; set r'₁ := q - 1 - r₁; set r'₂ := q - 1 - r₂
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ q)
    have hq3_sub : (q - 1) + (q - 1) * q + (q - 1) * q ^ 2 + 1 = q ^ 3 := by
      rw [hn]; simp only [Nat.add_sub_cancel]; ring
    have hr'_eq : r' = r'₀ + r'₁ * q + r'₂ * q ^ 2 := by
      have hsum_eq : (r'₀ + r'₁ * q + r'₂ * q ^ 2) + r =
          (r'₀ + r₀) + (r'₁ + r₁) * q + (r'₂ + r₂) * q ^ 2 := by rw [hr_eq]; ring
      rw [show r'₀ + r₀ = q - 1 by omega, show r'₁ + r₁ = q - 1 by omega,
        show r'₂ + r₂ = q - 1 by omega] at hsum_eq; omega
    have hsum' : 1 + r'₀ + r'₁ + r'₂ = q - 1 := by omega
    have hR_eval : ∀ y ∈ Y,
        y ^ (r'₁ + 1) * (A * y + B) * (-y - 1) ^ r'₂ - C_coeff = 0 := fun y hy ↦ by
      obtain ⟨x, hxTr, hx0, rfl⟩ := hY_pre y hy
      have h1' : (A * x ^ (q - 1) + B) * x = C_coeff * x ^ r :=
        calc (A * x ^ (q - 1) + B) * x = B * x + A * (x * x ^ (q - 1)) := by ring
          _ = B * x + A * x ^ q := by rw [hker_xq x]
          _ = C_coeff * x ^ r := (hLt_eval_ker x hxTr).symm.trans (heval x hxTr)
      have hrr' : x ^ r * x ^ r' = 1 := by
        let _ : Fintype E := Fintype.ofFinite E
        rw [← pow_add, show r + r' = q ^ 3 - 1 by omega,
          show q ^ 3 = p ^ (3 * m) by dsimp only [q]; rw [← pow_mul, mul_comm m 3],
          ← GaloisField.card p (3 * m) (by positivity), Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one x hx0
      have hx_r' : x * x ^ r' = x ^ (q - 1) * (x ^ (q - 1)) ^ r'₁ * (-x ^ (q - 1) - 1) ^ r'₂ := by
        conv_lhs => rw [hr'_eq, pow_add, pow_add, mul_comm r'₁ q, pow_mul, mul_comm r'₂ (q ^ 2),
          pow_mul, hker_xq x, hker_xq2 x hxTr, mul_pow, mul_pow]
        calc x * (x ^ r'₀ * (x ^ r'₁ * (x ^ (q - 1)) ^ r'₁) *
              (x ^ r'₂ * (-x ^ (q - 1) - 1) ^ r'₂))
            = x ^ (1 + r'₀ + r'₁ + r'₂) * (x ^ (q - 1)) ^ r'₁ * (-x ^ (q - 1) - 1) ^ r'₂ := by
              rw [pow_add, pow_add, pow_add, pow_one]; ring
          _ = _ := by rw [hsum']
      have hstep : (A * x ^ (q - 1) + B) * (x * x ^ r') = C_coeff := by
        rw [← mul_assoc, h1', mul_assoc, hrr', mul_one]
      rw [hx_r'] at hstep; rw [pow_succ']; linear_combination hstep
    let R : E[X] := X ^ (r'₁ + 1) * (C A * X + C B) * (-X - 1) ^ r'₂ - C C_coeff
    have hR_deg : R.natDegree ≤ q := by
      have h1 : (-X - 1 : E[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      have hprod_deg : (X ^ (r'₁ + 1) * (C A * X + C B) * (-X - 1) ^ r'₂ : E[X]).natDegree ≤
          (r'₁ + 1) + 1 + r'₂ := (Polynomial.natDegree_mul_le).trans (Nat.add_le_add
        ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add (Polynomial.natDegree_X_pow_le _)
          hlin_deg)) (Polynomial.natDegree_pow_le.trans (by nlinarith)))
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hprod_deg.trans (by omega)) (by simp))
    have hR0 := congrArg (fun f : E[X] ↦ f.eval 0) (hvanish R (fun y hy ↦ by
      simpa only [R, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_neg, eval_one]
        using hR_eval y hy) hR_deg)
    simp only [R, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_neg, eval_one,
      zero_pow (Nat.succ_ne_zero r'₁), zero_mul, zero_sub, eval_zero] at hR0
    exact hC (neg_eq_zero.mp hR0)

end TraceKernelRigidity

end Papers.arxiv_2407_12688
