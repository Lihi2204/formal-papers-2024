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

public import Papers.arxiv_2407_12688.EvenCharacteristic
public import Papers.arxiv_2407_12688.KnownClassProp46

/-!
# Inequivalence with Known Classes: Proposition 4.8 (Table 3, Rows 7–10, Even Characteristic)

This module formalizes Proposition 4.8 (`\label{P5}`, Table 3 Rows 7–10 `[VS]`, even
characteristic) of `main.tex` (Section 4.2.3, lines 754–759):

1. `prop48_degree_generality`: when $3 \mid m$ and $\gcd(s, 2^m - 1) = 1$, $m \not\equiv 1, 2
   \pmod 3$ excludes Table 3 Rows 7–10 while Table 2's even-characteristic families `permPolyF1`,
   `permPolyF5`, and `permPolyF6` all produce permutation polynomials over $\mathbb{F}_{2^{3m}}$.
2. `exists_counterexample_prop48_linearlyEquivalent`: literal linear-equivalence counterexample
   over $\mathbb{F}_{2^3}$ ($m = 1 \equiv 1 \pmod 3, s = 2 > 1$), showing `permPolyF5 2 1 2 a`
   is linearly equivalent to `table3Row8Poly 1 2 γ` for $a \in \mu_7 \setminus \{1\}$ and
   $\gamma \in \ker(\mathrm{Tr}_1^3) \setminus \{0\}$.
3. `not_isLinearlyEquivalent_evenChar_table3Rows7To10`: sharp repaired linear inequivalence over
   $\mathbb{F}_{2^{3m}}$ comparing $L_t + \mathrm{Tr}_m^{3m}(X)^s$ against all four families
   `table3Row7Poly`–`table3Row10Poly` for non-additive $s$ and
   $\gamma \in \mathbb{F}_{2^{3m}} \setminus \{0, 1\}$.
4. `not_isQMEquivalent_evenChar_table3Rows7To10`: sharp repaired QM-inequivalence over
   $\mathbb{F}_{2^{3m}}$ comparing the cubic local-method polynomial against all four families
   `table3Row7Poly`–`table3Row10Poly` for non-additive $s$ and $(2^m - 1) \nmid (s' - 1)$.

## Source correspondence

* `main.tex` (`\label{S4}`, Section 4.2.3, Table 3 Rows 7–10):
  * Proposition 4.8: `prop48_degree_generality`,
    `exists_counterexample_prop48_linearlyEquivalent`,
    `not_isLinearlyEquivalent_evenChar_table3Rows7To10`,
    `not_isQMEquivalent_evenChar_table3Rows7To10`.

## Formalization Notes

* Proposition 4.8 (`\label{P5}`, `main.tex` lines 754–759) claims linear and QM-inequivalence
  against Rows 7–10 `[VS]` for arbitrary $s$ with $\gcd(s, 2^m - 1) = 1$; at $m = 1, s = 2 > 1$
  over $\mathbb{F}_{2^3}$, `exists_counterexample_prop48_linearlyEquivalent` gives
  `permPolyF5 2 1 2 a` $\sim_L$ `table3Row8Poly 1 2 γ`, while
  `not_isLinearlyEquivalent_evenChar_table3Rows7To10` and
  `not_isQMEquivalent_evenChar_table3Rows7To10` establish sharp linear and QM-inequivalence when
  $u \mapsto u^s$ is non-additive on $\mathbb{F}_{2^m}$ (and $(2^m - 1) \nmid (s' - 1)$ for QM).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

/-! ### Proposition 4.8 (`\label{P5}`, Table 3 Rows 7–10 `[VS]`, Even Characteristic) -/

section Proposition48

/-- **Proposition 4.8 (`\label{P5}`, degree-generality witness)**: for every $0 < m$ with
$3 \mid m$ and every $0 < s$ with $\gcd(s, 2^m - 1) = 1$, we have $m \not\equiv 1, 2 \pmod 3$
(excluding Table 3 Rows 7–10), while Table 2's even-characteristic families `permPolyF1`,
`permPolyF5`, and `permPolyF6` all yield permutation polynomials over $\mathbb{F}_{2^{3m}}$. -/
theorem prop48_degree_generality {m s : ℕ} (hm : 0 < m) (h3m : 3 ∣ m) (hs : 0 < s)
    (hcop : s.Coprime (2 ^ m - 1)) :
    m % 3 ≠ 1 ∧ m % 3 ≠ 2 ∧
      ∃ a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1),
        a ≠ 1 ∧
        (permPolyF1 m 1 s a).IsPermutation ∧
        (permPolyF5 2 m s a).IsPermutation ∧
        (permPolyF6 2 m s a).IsPermutation := by
  have hm0 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 hm
  have hval : padicValNat 3 1 ≤ padicValNat 3 m := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide)]
    exact Nat.zero_le _
  have hf1 : (permPolyF1 m 1 s a).IsPermutation :=
    (isPermutation_permPolyF1_iff_of_odd hm one_pos hs hval odd_one ha).mpr ⟨ha1, hcop⟩
  exact ⟨by omega, by omega, a, ha, ha1, hf1,
    (isPermutation_permPolyF5_iff hm hs ha).mpr ⟨ha1, hcop⟩,
    (isPermutation_permPolyF6_iff hm hs ha).mpr ⟨ha1, hcop⟩⟩

/-- **Counterexample to literal Proposition 4.8 linear inequivalence**: over $\mathbb{F}_{2^3}$
($m = 1 \equiv 1 \pmod 3$, $s = 2 > 1$, $\gcd(2, 2^1 - 1) = 1$), there exist
$a \in \mu_7 \setminus \{1\}$ and $\gamma \in \mathbb{F}_{2^3} \setminus \{0, 1\}$ such that
`permPolyF5 2 1 2 a` and `table3Row8Poly 1 2 γ` are both permutation polynomials and are linearly
equivalent. -/
theorem exists_counterexample_prop48_linearlyEquivalent :
    ∃ a ∈ unitCircle (GaloisField 2 (3 * 1)) ((2 ^ 1) ^ 2 + 2 ^ 1 + 1),
      ∃ γ : GaloisField 2 (3 * 1),
        a ≠ 1 ∧ γ ≠ 0 ∧ γ ≠ 1 ∧
        (permPolyF5 2 1 2 a).IsPermutation ∧
        (table3Row8Poly 1 2 γ).IsPermutation ∧
        FiniteField.IsLinearlyEquivalent (permPolyF5 2 1 2 a) (table3Row8Poly 1 2 γ) := by
  let E := GaloisField 2 (3 * 1)
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 (by decide : 0 < 1)
  have hf5_perm : (permPolyF5 2 1 2 a).IsPermutation :=
    (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
  have hrc : ringChar E = 2 := ringChar_galoisField_three_mul 2 1
  let Tr := relTracePoly E 2 1 (3 * 1)
  have hTr_eq : Tr = X + X ^ 2 + X ^ 4 := by
    simpa [Tr, show (2 ^ 1) ^ 2 = 4 by decide] using relTracePoly_three_mul E 2 (by decide : 0 < 1)
  have hf5_lin : (permPolyF5 2 1 2 a).IsQLinearized (ringChar E) := by
    rw [hrc, permPolyF5_def]
    refine (isQLinearized_prime_linPartF5 2 1 a).add ?_
    have htr : Tr.IsQLinearized (Nat.card (ZMod 2)) := by
      simpa only [Nat.card_zmod] using isQLinearized_prime_relTracePoly E 2 1 (3 * 1)
    simpa only [Nat.card_zmod] using htr.pow_natCard
  have hker_card : Nat.card {x : E | Tr.eval x = 0} = 4 := by
    simpa [Tr] using natCard_ker_relTracePoly (p := 2) (m := 1) (by decide)
  have : Finite {x : E | Tr.eval x = 0} := Subtype.finite
  have : Nontrivial {x : E | Tr.eval x = 0} :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hker_card]; decide)
  have h0_mem : (0 : E) ∈ {x : E | Tr.eval x = 0} := by
    rw [Set.mem_ofPred_eq, hTr_eq]
    simp
  obtain ⟨⟨γ, hγ_ker⟩, hγ_ne⟩ := exists_ne (⟨0, h0_mem⟩ : {x : E | Tr.eval x = 0})
  have hγ0 : γ ≠ 0 := fun h ↦ hγ_ne (Subtype.ext h)
  have hTr1 : Tr.eval 1 = 1 := by
    rw [hTr_eq]
    simp only [eval_add, eval_X, eval_X_pow, one_pow]
    rw [CharTwo.add_self_eq_zero, zero_add]
  have hγ1 : γ ≠ 1 := by
    intro h
    have hmem : Tr.eval γ = 0 := hγ_ker
    rw [h, hTr1] at hmem
    exact one_ne_zero hmem
  have hγ_tr : γ + γ ^ 2 + γ ^ 4 = 0 := by
    have hmem : Tr.eval γ = 0 := hγ_ker
    simpa [hTr_eq] using hmem
  have hγ4 : γ ^ 4 = γ ^ 2 + γ := by
    have h2 : γ + γ ^ 2 + γ ^ 4 = 0 := hγ_tr
    have h3 : (γ + γ ^ 2) + (γ + γ ^ 2) = 0 := CharTwo.add_self_eq_zero _
    linear_combination h2 - h3
  have hrow8_eval : ∀ x : E,
      (table3Row8Poly 1 2 γ).eval x = (C (γ ^ 2 + γ) * X ^ 2).eval x := fun x ↦ by
    rw [eval_table3Row8Poly, eval_mul, eval_C, eval_X_pow]
    simp only [pow_one, show (2 : ℕ) ^ 2 = 4 by decide]
    have hx8 : x ^ 8 = x := by
      simpa only [show 2 ^ (3 * 1) = 8 by decide] using
        pow_card_galoisField_three_mul (p := 2) (m := 1) (by decide) x
    have h2 : ∀ z : E, z + z = 0 := CharTwo.add_self_eq_zero
    calc (γ ^ 2 * x + (γ ^ 2 + γ) * x ^ 2 + γ * x ^ 4) +
          ((γ + γ ^ 2) * x ^ 2 + γ * x ^ 4) ^ 2
        = γ ^ 2 * x + (γ ^ 2 + γ) * x ^ 2 + γ * x ^ 4 +
            ((γ ^ 2 + γ ^ 4) * x ^ 4 + γ ^ 2 * x ^ 8) := by
          rw [add_pow_char, mul_pow, mul_pow, add_pow_char, ← pow_mul, ← pow_mul, ← pow_mul]
      _ = γ ^ 2 * x + (γ ^ 2 + γ) * x ^ 2 + γ * x ^ 4 +
            (γ * x ^ 4 + γ ^ 2 * x) := by
          rw [hx8, hγ4, ← add_assoc (γ ^ 2), h2 (γ ^ 2), zero_add]
      _ = (γ ^ 2 + γ) * x ^ 2 := by
          have h2b := h2 (γ ^ 2 * x); have h2c := h2 (γ * x ^ 4)
          linear_combination h2b + h2c
  have hγ_add_ne0 : γ ^ 2 + γ ≠ 0 := by
    have hfac : γ ^ 2 + γ = γ * (γ - 1) := by
      have h2 : γ + γ = 0 := CharTwo.add_self_eq_zero γ
      linear_combination h2
    rw [hfac]
    exact mul_ne_zero hγ0 (sub_ne_zero.mpr hγ1)
  have hR_lin : (C (γ ^ 2 + γ) * X ^ 2).IsQLinearized (ringChar E) := by
    rw [hrc]
    simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow 2 1 (γ ^ 2 + γ)
  have hR_perm : (C (γ ^ 2 + γ) * X ^ 2).IsPermutation := by
    rw [Polynomial.isPermutation_iff]
    refine (Finite.injective_iff_bijective).mp fun x y hxy ↦ ?_
    simp only [eval_mul, eval_C, eval_X_pow] at hxy
    have hsq : x ^ 2 = y ^ 2 := mul_left_cancel₀ hγ_add_ne0 hxy
    have hsub : (x - y) ^ 2 = 0 := by rw [sub_pow_char, hsq, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hrow8_eqv : FiniteField.IsLinearlyEquivalent
      (table3Row8Poly 1 2 γ) (C (γ ^ 2 + γ) * X ^ 2) :=
    isLinearlyEquivalent_of_eval_eq hrow8_eval
  exact ⟨a, ha, γ, ha1, hγ0, hγ1, hf5_perm, hrow8_eqv.isPermutation_iff.mpr hR_perm,
    (FiniteField.isLinearlyEquivalent_of_isQLinearized_ringChar hf5_lin hf5_perm hR_lin
      hR_perm).trans hrow8_eqv.symm⟩

private lemma exists_choose_odd_of_not_pow_two {r : ℕ} (hr : 2 ≤ r)
    (hnpow : ¬ ∃ j : ℕ, r = 2 ^ j) :
    ∃ j : ℕ, 0 < j ∧ j < r ∧ ¬ 2 ∣ Nat.choose r j := by
  let v := multiplicity 2 r
  let u := r / 2 ^ v
  have hr0 : r ≠ 0 := by omega
  have hdv : 2 ^ v ∣ r := pow_multiplicity_dvd 2 r
  have hru : 2 ^ v * u = r := Nat.mul_div_cancel' hdv
  have hu_odd : ¬ 2 ∣ u := by
    intro h2u
    have hsucc : 2 ^ (v + 1) ∣ r := by
      obtain ⟨w, hw⟩ := h2u
      exact ⟨w, by rw [pow_succ, mul_assoc, ← hw, hru]⟩
    have hle : v + 1 ≤ v := (multiplicity_dvd_iff_le hr0).mp hsucc
    omega
  have hu_ne1 : u ≠ 1 := by
    intro hu1; rw [hu1, mul_one] at hru; exact hnpow ⟨v, hru.symm⟩
  have hu_ge3 : 3 ≤ u := by
    by_contra hlt
    have hlt3 : u < 3 := by omega
    interval_cases u
    · rw [mul_zero] at hru; omega
    · exact hu_ne1 rfl
    · exact hu_odd dvd_rfl
  refine ⟨2 ^ v, pow_pos (by decide) v, by nlinarith [pow_pos (by decide : 0 < 2) v], ?_⟩
  -- Compute ((1 + X : (ZMod 2)[X]) ^ r).coeff (2 ^ v) in two ways.
  have hpoly : ((1 + X : (ZMod 2)[X]) ^ r) = (1 + X ^ (2 ^ v)) ^ u := by
    rw [← hru, pow_mul, add_pow_char_pow, one_pow]
  have hlhs :
      ((1 + X : (ZMod 2)[X]) ^ r).coeff (2 ^ v) = (Nat.choose r (2 ^ v) : ZMod 2) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff, coeff_mul_natCast, coeff_X_pow]
    rw [Finset.sum_eq_single (2 ^ v)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem
      exfalso; apply hmem; rw [Finset.mem_range]; nlinarith [pow_pos (by decide : 0 < 2) v]
  have hrhs : ((1 + X ^ (2 ^ v) : (ZMod 2)[X]) ^ u).coeff (2 ^ v) = (u : ZMod 2) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, ← pow_mul, finsetSum_coeff, coeff_mul_natCast, coeff_X_pow]
    rw [Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right]
    · intro b _ hb
      have hne : 2 ^ v ≠ 2 ^ v * b := by
        intro heq
        have hb1 : 1 = b := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) v)
          (by simpa using heq)
        exact hb hb1.symm
      simp [hne]
    · intro hmem
      exfalso; apply hmem; rw [Finset.mem_range]; omega
  have heq : (Nat.choose r (2 ^ v) : ZMod 2) = (u : ZMod 2) := by
    rw [← hlhs, hpoly, hrhs]
  intro h2c
  have hc0 : (Nat.choose r (2 ^ v) : ZMod 2) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mpr h2c
  rw [hc0] at heq
  exact hu_odd ((CharP.cast_eq_zero_iff (ZMod 2) 2 u).mp heq.symm)

private lemma natCard_ker_eval_le_of_comp {E : Type*} [Field E] [Finite E]
    {L' P : E[X]} (hP0 : P ≠ 0) {φ : E → E} (hφ : Function.Injective φ)
    (himp : ∀ x : E, L'.eval x = 0 → P.eval (φ x) = 0) :
    Nat.card {x : E | L'.eval x = 0} ≤ P.natDegree := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let S : Finset E := P.roots.toFinset
  let f : {x : E | L'.eval x = 0} → {y : E // y ∈ S} := fun x ↦
    ⟨φ x.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (himp x.1 x.2))⟩
  have hf : Function.Injective f := fun x y hxy ↦
    Subtype.ext (hφ (congrArg Subtype.val hxy))
  have hcardS : Nat.card {y : E // y ∈ S} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (Nat.card_le_card_of_injective f hf).trans
    (hcardS ▸ (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))

private lemma two_le_of_not_add_pow {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField 2 m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s) : 2 ≤ m := by
  by_contra hm1
  have hm1' : m = 1 := by omega
  let F := baseField 2 m (3 * m)
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF2 : Fintype.card F = 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_baseField_three_mul hm, hm1', pow_one]
  have hpow2 : ∀ k : ℕ, 1 ≤ k → ∀ z : F, z ^ k = z := fun k hk z ↦ by
    have hz2 : z ^ 2 = z := by
      have hzcard : z ^ Fintype.card F = z := FiniteField.pow_card z
      rwa [hcardF2] at hzcard
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k _ ih => rw [pow_succ, ih, ← sq, hz2]
  obtain ⟨u, v, huv⟩ := hpow
  exact huv (by rw [hpow2 s hs (u + v), hpow2 s hs u, hpow2 s hs v])

private lemma nat_baseQ_digit_sum_cases {q s'' : ℕ} (hq : 4 ≤ q) (hs0 : 0 < s'')
    (hs_lt : s'' < q ^ 3 - 1) (hmod : s'' ≡ 1 [MOD q - 1]) :
    let d₀ := s'' % q
    let d₁ := (s'' / q) % q
    let d₂ := s'' / q ^ 2
    s'' = d₀ + d₁ * q + d₂ * q ^ 2 ∧ d₀ < q ∧ d₁ < q ∧ d₂ < q ∧
      (d₀ + d₁ + d₂ = 1 ∨ d₀ + d₁ + d₂ = q ∨ d₀ + d₁ + d₂ = 2 * q - 1) := by
  intro d₀ d₁ d₂
  have hq0 : 0 < q := by omega
  have hq_sq : q ^ 2 = q * q := sq q
  have hd₀ : d₀ < q := Nat.mod_lt s'' hq0
  have hd₁ : d₁ < q := Nat.mod_lt (s'' / q) hq0
  have hd₂ : d₂ < q := by
    dsimp only [d₂]
    exact Nat.div_lt_of_lt_mul (calc s'' < q ^ 3 - 1 := hs_lt
      _ < q ^ 3 := by omega
      _ = q ^ 2 * q := by ring)
  have hs''_eq : s'' = d₀ + d₁ * q + d₂ * q ^ 2 := by
    have h1 : s'' % q + q * (s'' / q) = s'' := Nat.mod_add_div s'' q
    have h2 : (s'' / q) % q + q * ((s'' / q) / q) = s'' / q := Nat.mod_add_div (s'' / q) q
    have h3 : (s'' / q) / q = s'' / q ^ 2 := by rw [Nat.div_div_eq_div_mul, hq_sq]
    rw [h3] at h2
    dsimp only [d₀, d₁, d₂]
    linear_combination -h1 - q * h2
  have hsum_pos : 0 < d₀ + d₁ + d₂ := by
    by_contra h0
    rcases Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0) with ⟨h01, h2⟩
    rcases Nat.add_eq_zero_iff.mp h01 with ⟨h0', h1'⟩
    rw [h0', h1', h2, zero_add, zero_mul, zero_add, zero_mul] at hs''_eq
    omega
  have hsum_lt : d₀ + d₁ + d₂ < 3 * (q - 1) := by
    by_contra hge
    have h0' : d₀ = q - 1 := by omega
    have h1' : d₁ = q - 1 := by omega
    have h2' : d₂ = q - 1 := by omega
    set q1 := q - 1
    have hq1 : q = q1 + 1 := by omega
    have hq3_id : q1 + q1 * q + q1 * q ^ 2 + 1 = q ^ 3 := by rw [hq1]; ring
    have hs_ge : s'' + 1 = q ^ 3 := by rw [hs''_eq, h0', h1', h2']; exact hq3_id
    omega
  have hq1_mod : q ≡ 1 [MOD q - 1] := by
    change q % (q - 1) = 1 % (q - 1)
    have hq_eq : q = (q - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hq_eq]
    rw [Nat.add_mod_left]
  have hmod_sum : d₀ + d₁ + d₂ ≡ 1 [MOD q - 1] := by
    have h1 : d₀ + d₁ * q + d₂ * q ^ 2 ≡ d₀ + d₁ * 1 + d₂ * 1 ^ 2 [MOD q - 1] :=
      ((Nat.ModEq.refl d₀).add ((Nat.ModEq.refl d₁).mul hq1_mod)).add
        ((Nat.ModEq.refl d₂).mul (hq1_mod.pow 2))
    rw [mul_one, one_pow, mul_one, ← hs''_eq] at h1
    exact h1.symm.trans hmod
  refine ⟨hs''_eq, hd₀, hd₁, hd₂, ?_⟩
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' hsum_pos).mp hmod_sum.symm
  have hu3 : u < 3 := by
    by_contra hge
    have hu_ge : 3 ≤ u := by omega
    have : 3 * (q - 1) ≤ (q - 1) * u := by nlinarith
    omega
  interval_cases u <;> omega

private lemma monic_natDegree_three_X_add_C_pow {E : Type*} [CommRing E] [Nontrivial E]
    (a₀ a₁ a₂ : E) (n₀ n₁ n₂ : ℕ) :
    ((X + C a₀) ^ n₀ * (X + C a₁) ^ n₁ * (X + C a₂) ^ n₂).Monic ∧
    ((X + C a₀) ^ n₀ * (X + C a₁) ^ n₁ * (X + C a₂) ^ n₂).natDegree = n₀ + n₁ + n₂ := by
  have m₀ : ((X + C a₀ : E[X]) ^ n₀).Monic := (monic_X_add_C a₀).pow n₀
  have m₁ : ((X + C a₁ : E[X]) ^ n₁).Monic := (monic_X_add_C a₁).pow n₁
  have m₂ : ((X + C a₂ : E[X]) ^ n₂).Monic := (monic_X_add_C a₂).pow n₂
  have m01 : ((X + C a₀ : E[X]) ^ n₀ * (X + C a₁) ^ n₁).Monic := m₀.mul m₁
  refine ⟨m01.mul m₂, ?_⟩
  rw [m01.natDegree_mul' m₂.ne_zero, m₀.natDegree_mul' m₁.ne_zero,
    (monic_X_add_C a₀).natDegree_pow, (monic_X_add_C a₁).natDegree_pow,
    (monic_X_add_C a₂).natDegree_pow, natDegree_X_add_C, natDegree_X_add_C, natDegree_X_add_C]
  ring

private lemma contradiction_sum_eq_two_q_sub_one {E F : Type*} [Field E] [Field F] [Algebra F E]
    [Fintype F] [Finite E] {q s'' d₀ d₁ d₂ : ℕ} {z : E} (hq4 : 4 ≤ q)
    (hcardF_fin : Fintype.card F = q) (hcardE : Nat.card E = q ^ 3)
    (hs''_eq : s'' = d₀ + d₁ * q + d₂ * q ^ 2) (hd₀ : d₀ < q) (hd₁ : d₁ < q) (hd₂ : d₂ < q)
    (hsum2q : d₀ + d₁ + d₂ = 2 * q - 1)
    (haz_ne0 : ∀ a : F, algebraMap F E a + z ≠ 0)
    (hz_add_s'' : ∀ a : F, (algebraMap F E a + z) ^ s'' = algebraMap F E a + z ^ s'')
    (hpow_q : ∀ a : F, (algebraMap F E a + z) ^ q = algebraMap F E a + z ^ q)
    (hpow_q2 : ∀ a : F, (algebraMap F E a + z) ^ (q ^ 2) = algebraMap F E a + z ^ (q ^ 2)) :
    False := by
  let _ : Fintype E := Fintype.ofFinite E
  let d'₀ : ℕ := q - 1 - d₀
  let d'₁ : ℕ := q - 1 - d₁
  let d'₂ : ℕ := q - 1 - d₂
  have hd'_sum : d'₀ + d'₁ + d'₂ = q - 2 := by dsimp only [d'₀, d'₁, d'₂]; omega
  have hsum_M : s'' + (d'₀ + d'₁ * q + d'₂ * q ^ 2) = q ^ 3 - 1 := by
    have hd₀_sum : d₀ + d'₀ = q - 1 := Nat.add_sub_cancel' (by omega)
    have hd₁_sum : d₁ + d'₁ = q - 1 := Nat.add_sub_cancel' (by omega)
    have hd₂_sum : d₂ + d'₂ = q - 1 := Nat.add_sub_cancel' (by omega)
    set q1 := q - 1
    have hq1 : q = q1 + 1 := by omega
    have hid : q1 + q1 * q + q1 * q ^ 2 + 1 = q ^ 3 := by rw [hq1]; ring
    have hcomb : s'' + (d'₀ + d'₁ * q + d'₂ * q ^ 2) = q1 + q1 * q + q1 * q ^ 2 := by
      rw [hs''_eq]; linear_combination hd₀_sum + q * hd₁_sum + q ^ 2 * hd₂_sum
    omega
  let P : E[X] := (X + C z) ^ d'₀ * (X + C (z ^ q)) ^ d'₁ * (X + C (z ^ (q ^ 2))) ^ d'₂
  have hP : P.Monic ∧ P.natDegree = d'₀ + d'₁ + d'₂ :=
    monic_natDegree_three_X_add_C_pow z (z ^ q) (z ^ (q ^ 2)) d'₀ d'₁ d'₂
  rcases hP with ⟨hP_mon, hP_deg⟩
  let R : E[X] := (X + C (z ^ s'')) * P - 1
  have hR_prod_mon : ((X + C (z ^ s'')) * P).Monic := (monic_X_add_C (z ^ s'')).mul hP_mon
  have hR_prod_deg : ((X + C (z ^ s'')) * P).natDegree = q - 1 := by
    rw [(monic_X_add_C (z ^ s'')).natDegree_mul' hP_mon.ne_zero, natDegree_X_add_C, hP_deg,
      hd'_sum]; omega
  have hR_mon : R.Monic := hR_prod_mon.sub_of_left (by
    rw [degree_one]
    calc (0 : WithBot ℕ) < ((q - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : 0 < q - 1)
      _ = _ := by rw [← hR_prod_deg, Polynomial.degree_eq_natDegree hR_prod_mon.ne_zero])
  have hR_deg : R.natDegree < Fintype.card F := by
    rw [hcardF_fin]; dsimp only [R]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, hR_prod_deg]; omega),
      hR_prod_deg]; omega
  have hR_eval : ∀ a : F, R.eval (algebraMap F E a) = 0 := fun a ↦ by
    have h1 : (algebraMap F E a + z) ^ (q ^ 3 - 1) = 1 := by
      rw [← hcardE, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one (algebraMap F E a + z) (haz_ne0 a)
    have hexp : s'' + (d'₀ + q * d'₁ + q ^ 2 * d'₂) = q ^ 3 - 1 := by rw [← hsum_M]; ring
    dsimp only [R, P]
    simp only [eval_sub, eval_one, eval_mul, eval_pow, eval_add, eval_X, eval_C]
    rw [← hz_add_s'' a, ← hpow_q a, ← hpow_q2 a, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, ← pow_add, hexp, h1, sub_self]
  exact hR_mon.ne_zero (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R
    (algebraMap F E).injective hR_eval hR_deg)

private lemma natCard_additiveRadical_add_pow_ne_sq {m s' : ℕ} (hm : 2 ≤ m) (hs' : 0 < s')
    {L L' : (GaloisField 2 (3 * m))[X]}
    (hL : L.IsQLinearized (2 ^ m)) (hL' : L'.IsQLinearized (2 ^ m))
    (hker : Nat.card {x : GaloisField 2 (3 * m) | L'.eval x = 0} ≤ 2 ^ m) :
    Nat.card (FiniteField.additiveRadical (L + L' ^ s')) ≠ (2 ^ m) ^ 2 := by
  classical
  let E := GaloisField 2 (3 * m)
  let F := baseField 2 m (3 * m)
  set q := 2 ^ m
  have hm_pos : 0 < m := by omega
  have hq4 : 4 ≤ q := calc
    4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hq_lt_q2 : q < q ^ 2 := by nlinarith
  have hq2_lt_q3 : q ^ 2 < q ^ 3 := by nlinarith
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm_pos
  have hcardE : Nat.card E = q ^ 3 := by
    rw [GaloisField.card 2 (3 * m) (by positivity), show q = 2 ^ m from rfl, ← pow_mul,
      mul_comm m 3]
  have hq3_eq : 2 ^ (3 * m) = q ^ 3 := by
    rw [show q = 2 ^ m from rfl, ← pow_mul, mul_comm m 3]
  have hx_q3 : ∀ x : E, x ^ (q ^ 3) = x := fun x ↦ by
    rw [← hq3_eq]; exact pow_card_galoisField_three_mul hm_pos x
  have hL_add : ∀ x y : E, L.eval (x + y) = L.eval x + L.eval y :=
    FiniteField.eval_add_of_isQLinearized_ringChar
      (by rw [ringChar_galoisField_three_mul]; exact isQLinearized_of_isQLinearized_pow hL)
  have hL'_linF : L'.IsQLinearized (Nat.card F) := hcardF.symm ▸ hL'
  let fL' : E →ₗ[F] E := hL'_linF.evalLinearMap
  let V : Submodule F E := LinearMap.range fL'
  have hrad_iff : ∀ x : E, x ∈ FiniteField.additiveRadical (L + L' ^ s') ↔
      ∀ v ∈ V, (L'.eval x + v) ^ s' = (L'.eval x) ^ s' + v ^ s' := by
    intro x
    rw [FiniteField.mem_additiveRadical]
    constructor
    · intro h y hy
      rcases hy with ⟨y₀, rfl⟩
      have hxy := h y₀
      simp only [eval_add, eval_pow] at hxy
      rw [hL_add x y₀, hL'_linF.eval_add x y₀] at hxy
      change (L'.eval x + fL' y₀) ^ s' = (L'.eval x) ^ s' + (fL' y₀) ^ s'
      rw [Polynomial.IsQLinearized.evalLinearMap_apply]
      linear_combination hxy
    · intro h y
      simp only [eval_add, eval_pow]
      have hyV : L'.eval y ∈ V := ⟨y, Polynomial.IsQLinearized.evalLinearMap_apply hL'_linF y⟩
      rw [hL_add x y, hL'_linF.eval_add x y, h (L'.eval y) hyV]
      ring
  let W : Set E := {w : E | w ∈ V ∧ ∀ v ∈ V, (w + v) ^ s' = w ^ s' + v ^ s'}
  by_cases hW : ∃ w₀ ∈ W, w₀ ≠ 0
  case neg =>
    push Not at hW
    have hsub : FiniteField.additiveRadical (L + L' ^ s') ⊆ {x : E | L'.eval x = 0} := by
      intro x hx
      have hxV : L'.eval x ∈ V := ⟨x, Polynomial.IsQLinearized.evalLinearMap_apply hL'_linF x⟩
      exact hW (L'.eval x) ⟨hxV, (hrad_iff x).mp hx⟩
    let incl : FiniteField.additiveRadical (L + L' ^ s') → {x : E | L'.eval x = 0} :=
      fun x ↦ ⟨x.1, hsub x.2⟩
    have hincl : Function.Injective incl := fun _ _ h ↦ Subtype.ext (by simpa [incl] using h)
    exact (((Nat.card_le_card_of_injective incl hincl).trans hker).trans_lt hq_lt_q2).ne
  case pos =>
    obtain ⟨w₀, ⟨hw₀V, hw₀⟩, hw₀_ne⟩ := hW
    have hsmul_W : ∀ (c : F) (v : E), v ∈ V →
        (algebraMap F E c * w₀ + v) ^ s' = (algebraMap F E c * w₀) ^ s' + v ^ s' := by
      intro c v hv
      by_cases hc : c = 0
      · subst hc; rw [map_zero, zero_mul, zero_add, zero_pow hs'.ne', zero_add]
      · have hcv : c⁻¹ • v ∈ V := V.smul_mem c⁻¹ hv
        have hscale : algebraMap F E c * w₀ + v = algebraMap F E c * (w₀ + c⁻¹ • v) := by
          rw [mul_add, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one,
            one_mul]
        rw [hscale, mul_pow, hw₀ (c⁻¹ • v) hcv, mul_add, ← mul_pow, ← mul_pow]
        congr 1
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    have hadd_F : ∀ c₁ c₂ : F, (c₁ + c₂) ^ s' = c₁ ^ s' + c₂ ^ s' := fun c₁ c₂ ↦ by
      have hc₂V : c₂ • w₀ ∈ V := V.smul_mem c₂ hw₀V
      have h := hsmul_W c₁ (c₂ • w₀) hc₂V
      rw [Algebra.smul_def, ← add_mul, ← map_add] at h
      simp only [mul_pow, ← map_pow] at h
      rw [← add_mul, ← map_add] at h
      exact (algebraMap F E).injective (mul_right_cancel₀ (pow_ne_zero s' hw₀_ne) h)
    let _ : Fintype F := Fintype.ofFinite F
    let _ : Fintype E := Fintype.ofFinite E
    have hcardF_fin : Fintype.card F = q := by rw [← Nat.card_eq_fintype_card, hcardF]
    have hF_pow_q : ∀ c : F, c ^ q = c := fun c ↦ by
      rw [← hcardF_fin]; exact FiniteField.pow_card c
    let r : ℕ := s' % (q - 1)
    have hr_lt : r < q - 1 := Nat.mod_lt s' (by omega)
    have hr_pos : 0 < r := by
      by_contra hr0
      have hdvd : (q - 1) ∣ s' := Nat.dvd_of_mod_eq_zero (by omega)
      have hsub_card : ({(0 : F), 1} : Finset F).card < (Finset.univ : Finset F).card := by
        rw [Finset.card_univ, hcardF_fin]
        exact Finset.card_le_two.trans_lt (by omega)
      obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub_card
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
      obtain ⟨hc0, hc1⟩ := hc_not
      have hc_add0 : 1 + c ≠ 0 := by
        intro h0
        have h1 : (algebraMap F E) (1 + c) = 0 := by rw [h0, map_zero]
        rw [map_add, map_one] at h1
        have h2 : (algebraMap F E c) + (algebraMap F E c) = 0 := CharTwo.add_self_eq_zero _
        have hce : algebraMap F E c = 1 := by linear_combination -h1 + h2
        exact hc1 ((algebraMap F E).injective (hce.trans (map_one _).symm))
      have hpow_one : ∀ z : F, z ≠ 0 → z ^ s' = 1 := fun z hz ↦ by
        obtain ⟨k, hk⟩ := hdvd
        have hz1 : z ^ (q - 1) = 1 := by
          rw [← hcardF_fin]; exact FiniteField.pow_card_sub_one_eq_one z hz
        rw [hk, pow_mul, hz1, one_pow]
      have hbad := hadd_F 1 c
      rw [hpow_one (1 + c) hc_add0, one_pow, hpow_one c hc0] at hbad
      have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
      have hbadE := congrArg (algebraMap F E) hbad
      rw [map_add, map_one] at hbadE
      exact one_ne_zero (hbadE.trans h2)
    have hpow_r_F : ∀ c : F, c ^ s' = c ^ r := fun c ↦ by
      by_cases hc : c = 0
      · subst hc; rw [zero_pow hs'.ne', zero_pow hr_pos.ne']
      · have hc1 : c ^ (q - 1) = 1 := by
          rw [← hcardF_fin]; exact FiniteField.pow_card_sub_one_eq_one c hc
        conv_lhs => rw [← Nat.div_add_mod s' (q - 1)]
        rw [pow_add, pow_mul, hc1, one_pow, one_mul]
    have hr_pow2 : ∃ t : ℕ, t < m ∧ r = 2 ^ t := by
      have hex : ∃ j : ℕ, r = 2 ^ j := by
        by_contra hnpow
        have hr2 : 2 ≤ r := by
          by_contra hlt2
          exact hnpow ⟨0, by rw [pow_zero]; omega⟩
        obtain ⟨j, hj0, hjr, hchoose⟩ := exists_choose_odd_of_not_pow_two hr2 hnpow
        let P : F[X] := (1 + X) ^ r - (1 + X ^ r)
        have hPeval : ∀ c : F, P.eval c = 0 := fun c ↦ by
          dsimp only [P]
          simp only [eval_sub, eval_add, eval_pow, eval_one, eval_X]
          rw [← hpow_r_F (1 + c), ← hpow_r_F c, hadd_F 1 c, one_pow, sub_self]
        have hPdeg : P.natDegree < Fintype.card F := by
          rw [hcardF_fin]
          refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
          · calc ((1 + X : F[X]) ^ r).natDegree ≤ r * (1 + X : F[X]).natDegree :=
                  natDegree_pow_le
              _ = r * 1 := by rw [add_comm (1 : F[X]) X, ← C_1, natDegree_X_add_C]
              _ < q := by omega
          · exact ((natDegree_add_le _ _).trans
              (max_le (by simp) (natDegree_X_pow_le r))).trans_lt (by omega)
        have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
          Function.injective_id hPeval hPdeg
        have hj_coeff : P.coeff j = (Nat.choose r j : F) := by
          dsimp only [P]
          rw [coeff_sub, coeff_add, coeff_one, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hj0.ne'),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hjr.ne), add_zero, sub_zero,
            add_comm (1 : F[X]) X, add_pow]
          simp only [one_pow, mul_one, finsetSum_coeff, coeff_mul_natCast, coeff_X_pow]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
        rw [hP0, coeff_zero] at hj_coeff
        have hjE : (Nat.choose r j : E) = 0 := by
          simpa using congrArg (algebraMap F E) hj_coeff.symm
        exact hchoose ((CharP.cast_eq_zero_iff E 2 _).mp hjE)
      obtain ⟨t, ht⟩ := hex
      refine ⟨t, ?_, ht⟩
      by_contra htm
      have hqt : q ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨t, htm, ht⟩ := hr_pow2
    let _ : Module.Finite F E := Module.Finite.of_finite
    let _ : Fintype (LinearMap.ker fL') := Fintype.ofFinite _
    let _ : Fintype V := Fintype.ofFinite V
    have hfinE : Module.finrank F E = 3 := finrank_baseField_three_mul hm_pos
    have hker_eqv : {x : E | L'.eval x = 0} ≃ LinearMap.ker fL' :=
      Equiv.subtypeEquivRight fun x ↦ by
        rw [Set.mem_ofPred_eq, LinearMap.mem_ker, Polynomial.IsQLinearized.evalLinearMap_apply]
    have hcard_ker : Nat.card (LinearMap.ker fL') ≤ q :=
      (Nat.card_congr hker_eqv).symm ▸ hker
    have hfin_ker : Module.finrank F (LinearMap.ker fL') ≤ 1 := by
      have h1 := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker fL')
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardF] at h1
      rw [h1] at hcard_ker
      by_contra hgt
      have hpow_le : q ^ 2 ≤ q ^ Module.finrank F (LinearMap.ker fL') :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hrank := LinearMap.finrank_range_add_finrank_ker fL'
    rw [hfinE] at hrank
    have hfinV : 2 ≤ Module.finrank F V := by
      change Module.finrank F V + Module.finrank F (LinearMap.ker fL') = 3 at hrank
      omega
    have hv₁ : ∃ v₁ ∈ V, v₁ ∉ Submodule.span F ({w₀} : Set E) := by
      by_contra hsub
      push Not at hsub
      have hle_rank := Submodule.finrank_mono (fun v hv ↦ hsub v hv : V ≤ Submodule.span F {w₀})
      rw [finrank_span_singleton hw₀_ne] at hle_rank
      omega
    obtain ⟨v₁, hv₁V, hv₁_not⟩ := hv₁
    let z : E := v₁ / w₀
    have hz_not_F : ∀ a : F, algebraMap F E a ≠ z := by
      intro a ha
      apply hv₁_not
      have hv1_eq : v₁ = a • w₀ := by
        dsimp only [z] at ha
        rw [Algebra.smul_def, ha, div_mul_cancel₀ _ hw₀_ne]
      rw [hv1_eq]
      exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton w₀))
    have hz_add : ∀ a : F, (algebraMap F E a + z) ^ s' = (algebraMap F E a) ^ s' + z ^ s' := by
      intro a
      have h := hsmul_W a v₁ hv₁V
      have hdiv : (algebraMap F E a + z) * w₀ = algebraMap F E a * w₀ + v₁ := by
        dsimp only [z]; rw [add_mul, div_mul_cancel₀ _ hw₀_ne]
      have hdiv_lhs : (algebraMap F E a + z) ^ s' * w₀ ^ s' =
          ((algebraMap F E a) ^ s' + z ^ s') * w₀ ^ s' := by
        rw [← mul_pow, hdiv, h, add_mul, ← mul_pow, ← mul_pow, div_mul_cancel₀ _ hw₀_ne]
      exact mul_right_cancel₀ (pow_ne_zero s' hw₀_ne) hdiv_lhs
    let k : ℕ := 2 ^ (m - t)
    have htk : 2 ^ t * k = q := by
      dsimp only [k]; rw [← pow_add, Nat.add_sub_cancel' htm.le]
    have hpow_k_F : ∀ a : F, (a ^ s') ^ k = a := fun a ↦ by
      rw [hpow_r_F a, ht, ← pow_mul, htk, hF_pow_q a]
    have hz_add_k : ∀ a : F,
        (algebraMap F E a + z) ^ (s' * k) = algebraMap F E a + z ^ (s' * k) := by
      intro a
      calc (algebraMap F E a + z) ^ (s' * k)
          = ((algebraMap F E a + z) ^ s') ^ k := by rw [pow_mul]
        _ = ((algebraMap F E a) ^ s' + z ^ s') ^ k := by rw [hz_add a]
        _ = (algebraMap F E a) ^ (s' * k) + z ^ (s' * k) := by
            dsimp only [k]; rw [add_pow_char_pow, ← pow_mul, ← pow_mul]
        _ = algebraMap F E a + z ^ (s' * k) := by
            rw [← map_pow, pow_mul, hpow_k_F a]
    let s'' : ℕ := (s' * k) % (q ^ 3 - 1)
    have hz0 : z ≠ 0 := fun h0 ↦ hz_not_F 0 (by rw [map_zero, h0])
    have haz_ne0 : ∀ a : F, algebraMap F E a + z ≠ 0 := by
      intro a h0
      apply hz_not_F a
      have h2 := CharTwo.add_self_eq_zero (algebraMap F E a)
      linear_combination -h0 + h2
    have hs''_pos : 0 < s'' := by
      by_contra hs0
      have hdvd : (q ^ 3 - 1) ∣ (s' * k) := Nat.dvd_of_mod_eq_zero (by omega)
      have hpow_one_E : ∀ u : E, u ≠ 0 → u ^ (s' * k) = 1 := fun u hu ↦ by
        obtain ⟨n, hn⟩ := hdvd
        have hu1 : u ^ (q ^ 3 - 1) = 1 := by
          rw [← hcardE, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one u hu
        rw [hn, pow_mul, hu1, one_pow]
      have hbad := hz_add_k 1
      rw [hpow_one_E _ (haz_ne0 1), map_one, hpow_one_E z hz0] at hbad
      exact one_ne_zero (hbad.trans (CharTwo.add_self_eq_zero 1))
    have hs''_lt : s'' < q ^ 3 - 1 := Nat.mod_lt _ (by omega)
    have hpow_s''_E : ∀ u : E, u ≠ 0 → u ^ (s' * k) = u ^ s'' := fun u hu ↦ by
      have hu1 : u ^ (q ^ 3 - 1) = 1 := by
        rw [← hcardE, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one u hu
      conv_lhs => rw [← Nat.div_add_mod (s' * k) (q ^ 3 - 1)]
      rw [pow_add, pow_mul, hu1, one_pow, one_mul]
    have hz_add_s'' : ∀ a : F,
        (algebraMap F E a + z) ^ s'' = algebraMap F E a + z ^ s'' := fun a ↦ by
      have h := hz_add_k a
      rwa [hpow_s''_E _ (haz_ne0 a), hpow_s''_E z hz0] at h
    have hmod_s'' : s'' ≡ 1 [MOD q - 1] := by
      have hdvd_M : (q - 1) ∣ (q ^ 3 - 1) := by
        refine ⟨q ^ 2 + q + 1, ?_⟩
        set q1 := q - 1
        have hq1 : q = q1 + 1 := by omega
        have hid : q ^ 3 = q1 * (q ^ 2 + q + 1) + 1 := by rw [hq1]; ring
        have hq3_pos : 1 ≤ q ^ 3 := by nlinarith
        omega
      have h1 : s' ≡ 2 ^ t [MOD q - 1] := by
        rw [← ht]; exact (Nat.mod_modEq s' (q - 1)).symm
      have h2 : s' * k ≡ 1 [MOD q - 1] := by
        have hmul := h1.mul_right k
        rw [htk] at hmul
        refine hmul.trans ?_
        change q % (q - 1) = 1 % (q - 1)
        have hq_eq : q = (q - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hq_eq]
        rw [Nat.add_mod_left]
      have h3 : s'' ≡ s' * k [MOD q - 1] :=
        (Nat.mod_modEq (s' * k) (q ^ 3 - 1)).of_dvd hdvd_M
      exact h3.trans h2
    let d₀ : ℕ := s'' % q
    let d₁ : ℕ := (s'' / q) % q
    let d₂ : ℕ := s'' / q ^ 2
    obtain ⟨hs''_eq, hd₀, hd₁, hd₂, hsum_cases⟩ :=
      nat_baseQ_digit_sum_cases hq4 hs''_pos hs''_lt hmod_s''
    have hFq : ∀ a : F, (algebraMap F E a) ^ q = algebraMap F E a := fun a ↦ by
      rw [← map_pow, hF_pow_q a]
    have hpow_q : ∀ a : F, (algebraMap F E a + z) ^ q = algebraMap F E a + z ^ q := fun a ↦ by
      rw [show q = 2 ^ m from rfl, add_pow_char_pow, hFq a]
    have hpow_q2 : ∀ a : F,
        (algebraMap F E a + z) ^ (q ^ 2) = algebraMap F E a + z ^ (q ^ 2) := fun a ↦ by
      have h1 : (algebraMap F E a) ^ (q ^ 2) = algebraMap F E a := by
        rw [sq, pow_mul, hFq a, hFq a]
      rw [show q ^ 2 = 2 ^ (2 * m) by rw [← pow_mul, mul_comm m 2], add_pow_char_pow]
      rw [show 2 ^ (2 * m) = q ^ 2 by rw [← pow_mul, mul_comm m 2], h1]
    rcases hsum_cases with hsum1 | hsumq | hsum2q
    · have hs''_pow2 : ∃ j : ℕ, s'' = 2 ^ j := by
        have hcases : (s'' % q = 1 ∧ (s'' / q) % q = 0 ∧ s'' / q ^ 2 = 0) ∨
            (s'' % q = 0 ∧ (s'' / q) % q = 1 ∧ s'' / q ^ 2 = 0) ∨
            (s'' % q = 0 ∧ (s'' / q) % q = 0 ∧ s'' / q ^ 2 = 1) := by
          rcases Nat.eq_zero_or_pos (s'' / q ^ 2) with h2 | h2
          · rw [h2, add_zero] at hsum1; omega
          · have : 1 ≤ s'' / q ^ 2 := h2; omega
        rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · exact ⟨0, by rw [hs''_eq, h0, h1, h2]; norm_num⟩
        · exact ⟨m, by rw [hs''_eq, h0, h1, h2, zero_add, one_mul, zero_mul, add_zero]⟩
        · exact ⟨2 * m, by rw [hs''_eq, h0, h1, h2, zero_add, zero_mul, zero_add, one_mul,
            show q ^ 2 = (2 ^ m) ^ 2 from rfl, ← pow_mul, mul_comm m 2]⟩
      obtain ⟨j, hj⟩ := hs''_pow2
      have hmod_all : s' ≡ 2 ^ (j + 2 * m + t) [MOD q ^ 3 - 1] := by
        have hpow_3m : k * 2 ^ (2 * m + t) ≡ 1 [MOD q ^ 3 - 1] := by
          dsimp only [k]
          rw [← pow_add, show m - t + (2 * m + t) = 3 * m by omega, hq3_eq]
          change q ^ 3 % (q ^ 3 - 1) = 1 % (q ^ 3 - 1)
          have hq3_1 : q ^ 3 = (q ^ 3 - 1) + 1 := by omega
          conv_lhs => arg 1; rw [hq3_1]
          rw [Nat.add_mod_left]
        have h1 : s' * k ≡ s'' [MOD q ^ 3 - 1] := (Nat.mod_modEq _ _).symm
        have h2 : s' * k * 2 ^ (2 * m + t) ≡ 2 ^ (j + 2 * m + t) [MOD q ^ 3 - 1] := by
          have := h1.mul_right (2 ^ (2 * m + t))
          rwa [hj, ← pow_add, ← add_assoc] at this
        have h3 : s' ≡ s' * (k * 2 ^ (2 * m + t)) [MOD q ^ 3 - 1] := by
          simpa only [mul_one] using (Nat.ModEq.refl s').mul hpow_3m.symm
        rw [← mul_assoc] at h3
        exact h3.trans h2
      have hs'_pow2 : ∀ u : E, u ^ s' = u ^ (2 ^ (j + 2 * m + t)) := fun u ↦ by
        by_cases hu : u = 0
        · subst hu; rw [zero_pow hs'.ne', zero_pow (pow_ne_zero _ (by decide))]
        · have hu1 : u ^ (q ^ 3 - 1) = 1 := by
            rw [← hcardE, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one u hu
          have hpow_mod : ∀ n : ℕ, u ^ n = u ^ (n % (q ^ 3 - 1)) := fun n ↦ by
            conv_lhs => rw [← Nat.div_add_mod n (q ^ 3 - 1)]
            rw [pow_add, pow_mul, hu1, one_pow, one_mul]
          rw [hpow_mod s', hpow_mod (2 ^ (j + 2 * m + t))]
          change s' % (q ^ 3 - 1) = (2 ^ (j + 2 * m + t)) % (q ^ 3 - 1) at hmod_all
          rw [hmod_all]
      have hrad_univ : FiniteField.additiveRadical (L + L' ^ s') = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        rw [hrad_iff x]
        intro v _
        rw [hs'_pow2 (L'.eval x + v), hs'_pow2 (L'.eval x), hs'_pow2 v, add_pow_char_pow]
      rw [hrad_univ, Nat.card_congr (Equiv.Set.univ E), hcardE]
      exact hq2_lt_q3.ne'
    · let A : E[X] := (X + C z) ^ d₀ * (X + C (z ^ q)) ^ d₁ * (X + C (z ^ (q ^ 2))) ^ d₂
      let B : E[X] := X ^ q + C (z ^ s'')
      let Q : E[X] := A - B
      have hA_md : A.Monic ∧ A.natDegree = d₀ + d₁ + d₂ :=
        monic_natDegree_three_X_add_C_pow z (z ^ q) (z ^ (q ^ 2)) d₀ d₁ d₂
      have hA_mon : A.Monic := hA_md.1
      have hA_deg : A.natDegree = q := hA_md.2.trans hsumq
      have hB_mon : B.Monic := by
        dsimp only [B]
        refine (monic_X_pow q).add_of_left ?_
        rw [degree_X_pow]
        exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < q))
      have hB_deg : B.natDegree = q := by
        dsimp only [B]
        have hlt : (C (z ^ s'') : E[X]).natDegree < (X ^ q : E[X]).natDegree := by
          rw [natDegree_C, natDegree_X_pow]; omega
        rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
      have hQ_deg : Q.natDegree < Fintype.card F := by
        rw [hcardF_fin]
        have hQ_le : Q.natDegree ≤ q := (natDegree_sub_le A B).trans (max_le hA_deg.le hB_deg.le)
        by_cases hQ0 : Q = 0
        · rw [hQ0, natDegree_zero]; omega
        · have hcoeff_q : Q.coeff q = 0 := by
            dsimp only [Q]
            have hAq : A.coeff q = 1 := by rw [← hA_deg, A.coeff_natDegree, hA_mon.leadingCoeff]
            have hBq : B.coeff q = 1 := by rw [← hB_deg, B.coeff_natDegree, hB_mon.leadingCoeff]
            rw [coeff_sub, hAq, hBq, sub_self]
          have hne : Q.natDegree ≠ q := fun heq ↦ by
            have := Q.leadingCoeff_ne_zero.mpr hQ0
            rw [← Q.coeff_natDegree, heq, hcoeff_q] at this
            exact this rfl
          omega
      have hQ_eval : ∀ a : F, Q.eval (algebraMap F E a) = 0 := fun a ↦ by
        have hA_val : A.eval (algebraMap F E a) = (algebraMap F E a + z) ^ s'' := by
          dsimp only [A]
          simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
          rw [← hpow_q a, ← hpow_q2 a, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
            mul_comm q d₁, mul_comm (q ^ 2) d₂, ← hs''_eq]
        have hB_val : B.eval (algebraMap F E a) = algebraMap F E a + z ^ s'' := by
          dsimp only [B]
          simp only [eval_add, eval_X_pow, eval_C, hFq a]
        dsimp only [Q]
        rw [eval_sub, hA_val, hB_val, hz_add_s'' a, sub_self]
      have hAB : A = B := sub_eq_zero.mp
        (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
          (algebraMap F E).injective hQ_eval hQ_deg)
      have hz_ne_zq : z ≠ z ^ q := fun heq ↦
        hz_not_F ⟨z, mem_baseField_iff.mpr (by simpa [q] using heq.symm)⟩ rfl
      have hzq_ne_zq2 : z ^ q ≠ z ^ (q ^ 2) := fun heq ↦ by
        apply hz_ne_zq
        have h1 := congrArg (· ^ q) heq
        rw [← pow_mul, ← pow_mul, ← sq, ← pow_succ, hx_q3 z] at h1
        exact (heq.trans h1).symm
      have hz_ne_zq2 : z ≠ z ^ (q ^ 2) := fun heq ↦ by
        apply hz_ne_zq
        have h1 := congrArg (· ^ q) heq
        rw [← pow_mul, ← pow_succ, hx_q3 z] at h1
        exact h1.symm
      have hroot_eq : ∀ r₁ r₂ : E, A.eval r₁ = 0 → A.eval r₂ = 0 → r₁ = r₂ := by
        intro r₁ r₂ hr₁ hr₂
        rw [hAB] at hr₁ hr₂
        dsimp only [B] at hr₁ hr₂
        simp only [eval_add, eval_X_pow, eval_C] at hr₁ hr₂
        have h12 : r₁ ^ q = r₂ ^ q := by linear_combination hr₁ - hr₂
        have hsub : (r₁ - r₂) ^ q = 0 := by
          rw [show q = 2 ^ m from rfl, sub_pow_char_pow, h12, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      have hrt0 : 0 < d₀ → A.eval z = 0 := fun hd ↦ by
        dsimp only [A]; simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
        rw [CharTwo.add_self_eq_zero z, zero_pow hd.ne', zero_mul, zero_mul]
      have hrt1 : 0 < d₁ → A.eval (z ^ q) = 0 := fun hd ↦ by
        dsimp only [A]; simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
        rw [CharTwo.add_self_eq_zero (z ^ q), zero_pow hd.ne', mul_zero, zero_mul]
      have hrt2 : 0 < d₂ → A.eval (z ^ (q ^ 2)) = 0 := fun hd ↦ by
        dsimp only [A]; simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
        rw [CharTwo.add_self_eq_zero (z ^ (q ^ 2)), zero_pow hd.ne', mul_zero]
      by_cases h0 : 0 < d₀
      · by_cases h1 : 0 < d₁
        · exact False.elim (hz_ne_zq (hroot_eq _ _ (hrt0 h0) (hrt1 h1)))
        · exact False.elim (hz_ne_zq2 (hroot_eq _ _ (hrt0 h0) (hrt2 (by omega))))
      · exact False.elim (hzq_ne_zq2 (hroot_eq _ _ (hrt1 (by omega)) (hrt2 (by omega))))
    · exact False.elim (contradiction_sum_eq_two_q_sub_one hq4 hcardF_fin hcardE hs''_eq hd₀ hd₁ hd₂
        hsum2q haz_ne0 hz_add_s'' hpow_q hpow_q2)

private lemma isQLinearized_three {E : Type*} [CommRing E] (q : ℕ) (c₀ c₁ c₂ : E) :
    (C c₀ * X + C c₁ * X ^ q + C c₂ * X ^ (q ^ 2)).IsQLinearized q :=
  ((Polynomial.IsQLinearized.C_mul_X q c₀).add
    (by simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow q 1 c₁)).add
    (Polynomial.IsQLinearized.C_mul_X_pow q 2 c₂)

private lemma isQLinearized_two {E : Type*} [CommRing E] (q : ℕ) (c₁ c₂ : E) :
    (C c₁ * X ^ q + C c₂ * X ^ (q ^ 2)).IsQLinearized q := by
  have h1 : (C c₁ * X ^ q : E[X]).IsQLinearized q := by
    simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow q 1 c₁
  exact h1.add (Polynomial.IsQLinearized.C_mul_X_pow q 2 c₂)

/-- **Sharp Repaired Proposition 4.8 (linear inequivalence against Table 3, Rows 7–10 `[VS]`)**:
in characteristic $2$, for any $0 < m, s, s'$ with $u \mapsto u^s$ non-additive on
$\mathbb{F}_{2^m}$, any $(2^m)$-linearized $L_t \in \mathbb{F}_{2^{3m}}[X]$, and any
$\gamma \in \mathbb{F}_{2^{3m}} \setminus \{0, 1\}$, $L_t + \mathrm{Tr}_m^{3m}(X)^s$ is
linearly inequivalent to all four families `table3Row7Poly`, `table3Row8Poly`, `table3Row9Poly`,
and `table3Row10Poly`. -/
theorem not_isLinearlyEquivalent_evenChar_table3Rows7To10 {m s s' : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hpow : ∃ u v : baseField 2 m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L_t : (GaloisField 2 (3 * m))[X]} (hLt : L_t.IsQLinearized (2 ^ m))
    {γ : GaloisField 2 (3 * m)} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    ¬ FiniteField.IsLinearlyEquivalent
        (L_t + (relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)) ^ s)
        (table3Row7Poly m s' γ) ∧
      ¬ FiniteField.IsLinearlyEquivalent
        (L_t + (relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)) ^ s)
        (table3Row8Poly m s' γ) ∧
      ¬ FiniteField.IsLinearlyEquivalent
        (L_t + (relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)) ^ s)
        (table3Row9Poly m s' γ) ∧
      ¬ FiniteField.IsLinearlyEquivalent
        (L_t + (relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)) ^ s)
        (table3Row10Poly m s' γ) := by
  let E := GaloisField 2 (3 * m)
  let F := baseField 2 m (3 * m)
  let Tr := relTracePoly E 2 m (3 * m)
  set q := 2 ^ m
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hm2 : 2 ≤ m := two_le_of_not_add_pow hm hs hpow
  have hq4 : 4 ≤ q := calc
    4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
  have hq1 : q ≠ 1 := by omega
  have hq0 : 0 < q := by omega
  have hq3_eq : 2 ^ (3 * m) = q ^ 3 := by
    rw [show q = 2 ^ m from rfl, ← pow_mul, mul_comm m 3]
  have hx_q3 : ∀ x : E, x ^ (q ^ 3) = x := fun x ↦ by
    rw [← hq3_eq]; exact pow_card_galoisField_three_mul hm x
  have hLt_add : ∀ x y : E, L_t.eval (x + y) = L_t.eval x + L_t.eval y :=
    FiniteField.eval_add_of_isQLinearized_ringChar
      (by rw [ringChar_galoisField_three_mul]; exact isQLinearized_of_isQLinearized_pow hLt)
  have hTr_linF : Tr.IsQLinearized (Nat.card F) := by
    rw [hcardF]; exact isQLinearized_relTracePoly E 2 m (3 * m)
  have hrad := additiveRadical_add_pow_eq_ker_of_isQLinearized hLt_add hTr_linF hs hpow
  have hrad_card : Nat.card (FiniteField.additiveRadical (L_t + Tr ^ s)) = q ^ 2 := by
    rw [hrad, natCard_ker_relTracePoly hm]
  have h2 : ∀ z : E, z + z = 0 := CharTwo.add_self_eq_zero
  have h1γ : 1 + γ ≠ 0 := fun h0 ↦ by
    apply hγ1; have h2_1 := h2 1; linear_combination h0 - h2_1
  have hγ_add : γ + γ ^ 2 ≠ 0 := by
    have hfac : γ + γ ^ 2 = γ * (γ - 1) := by have h2γ := h2 γ; linear_combination h2γ
    rw [hfac]; exact mul_ne_zero hγ0 (sub_ne_zero.mpr hγ1)
  have hfq_inj : Function.Injective (fun x : E ↦ x ^ q) := fun x y (hxy : x ^ q = y ^ q) ↦
    sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show (x - y) ^ q = 0 by
      rw [show q = 2 ^ m from rfl, sub_pow_char_pow]; exact sub_eq_zero.mpr hxy))
  have hker_three : ∀ {c₀ c₁ c₂ : E},
      (c₁ ^ q * c₁ + c₂ * c₀ ^ q ≠ 0 ∨ c₁ ^ q * c₀ + c₂ * c₂ ^ q ≠ 0) →
      Nat.card {x : E | (C c₀ * X + C c₁ * X ^ q + C c₂ * X ^ (q ^ 2)).eval x = 0} ≤ q := by
    intro c₀ c₁ c₂ hne
    let a₁ : E := c₁ ^ q * c₁ + c₂ * c₀ ^ q
    let a₀ : E := c₁ ^ q * c₀ + c₂ * c₂ ^ q
    let P : E[X] := C a₁ * X ^ q + C a₀ * X
    have hPcq : P.coeff q = a₁ := by
      dsimp only [P]; rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hq1), add_zero]
    have hPc1 : P.coeff 1 = a₀ := by
      dsimp only [P]; rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hq1.symm),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
    have hP0 : P ≠ 0 := by
      intro h0
      rcases hne with ha1 | ha0
      · exact ha1 (by simpa [hPcq] using congrArg (fun p : E[X] ↦ p.coeff q) h0)
      · exact ha0 (by simpa [hPc1] using congrArg (fun p : E[X] ↦ p.coeff 1) h0)
    have hPdeg : P.natDegree ≤ q := (natDegree_add_le _ _).trans
      (max_le (natDegree_C_mul_X_pow_le _ _) ((natDegree_C_mul_le _ _).trans
        (natDegree_X_le.trans (by omega))))
    refine (natCard_ker_eval_le_of_comp hP0 Function.injective_id fun x hx ↦ ?_).trans hPdeg
    have hL0 : c₀ * x + c₁ * x ^ q + c₂ * x ^ (q ^ 2) = 0 := by
      simpa [eval_add, eval_mul, eval_C, eval_X, eval_X_pow] using hx
    have hLq : c₀ ^ q * x ^ q + c₁ ^ q * x ^ (q ^ 2) + c₂ ^ q * x = 0 := by
      have h := congrArg (· ^ q) hL0
      rw [zero_pow hq0.ne', show q = 2 ^ m from rfl, add_pow_char_pow, add_pow_char_pow,
        mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← sq, ← pow_succ, hx_q3 x] at h
      exact h
    dsimp only [P, a₁, a₀]
    simp only [id_eq, eval_add, eval_mul, eval_C, eval_X, eval_X_pow]
    linear_combination c₁ ^ q * hL0 + c₂ * hLq - h2 (c₁ ^ q * c₂ * x ^ (q ^ 2))
  have hker_two : ∀ {c₁ c₂ : E}, c₂ ≠ 0 →
      Nat.card {x : E | (C c₁ * X ^ q + C c₂ * X ^ (q ^ 2)).eval x = 0} ≤ q := by
    intro c₁ c₂ hc₂
    let P : E[X] := C c₂ * X ^ q + C c₁ * X
    have hPcq : P.coeff q = c₂ := by
      dsimp only [P]; rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hq1), add_zero]
    have hP0 : P ≠ 0 := fun h0 ↦ hc₂ (by simpa [hPcq] using congrArg (fun p : E[X] ↦ p.coeff q) h0)
    have hPdeg : P.natDegree ≤ q := (natDegree_add_le _ _).trans
      (max_le (natDegree_C_mul_X_pow_le _ _) ((natDegree_C_mul_le _ _).trans
        (natDegree_X_le.trans (by omega))))
    refine (natCard_ker_eval_le_of_comp hP0 hfq_inj fun x hx ↦ ?_).trans hPdeg
    have hL0 : c₁ * x ^ q + c₂ * x ^ (q ^ 2) = 0 := by
      simpa [eval_add, eval_mul, eval_C, eval_X_pow] using hx
    dsimp only [P]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_X_pow, ← pow_mul, ← sq]
    rwa [add_comm]
  have h7 : γ ^ q * (1 + γ) + (1 + γ) * (1 + γ) ^ q = 1 + γ := by
    rw [show q = 2 ^ m from rfl, add_pow_char_pow, one_pow]
    linear_combination (1 + γ) * h2 (γ ^ (2 ^ m))
  have h9 : (1 + γ) ^ q * (1 + γ) + γ * (1 + γ) ^ q = (1 + γ) ^ q := by
    linear_combination (1 + γ) ^ q * h2 γ
  have hne : ∀ {L L' : E[X]}, L.IsQLinearized q → L'.IsQLinearized q →
      Nat.card {x : E | L'.eval x = 0} ≤ q →
      ¬ FiniteField.IsLinearlyEquivalent (L_t + Tr ^ s) (L + L' ^ s') := by
    intro L L' hL hL' hker heqv
    have hcard_eq := FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent heqv
    rw [hrad_card] at hcard_eq
    exact natCard_additiveRadical_add_pow_ne_sq hm2 hs' hL hL' hker hcard_eq.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [table3Row7Poly_def]; exact hne (isQLinearized_three q _ _ _)
      (isQLinearized_three q _ _ _) (hker_three (Or.inr (h7.symm ▸ h1γ)))
  · rw [table3Row8Poly_def]; exact hne (isQLinearized_three q _ _ _)
      (isQLinearized_two q _ _) (hker_two hγ0)
  · rw [table3Row9Poly_def]; exact hne (isQLinearized_three q _ _ _)
      (isQLinearized_three q _ _ _) (hker_three (Or.inl (h9.symm ▸ pow_ne_zero q h1γ)))
  · rw [table3Row10Poly_def]; exact hne (isQLinearized_three q _ _ _)
      (isQLinearized_two q _ _) (hker_two hγ_add)

private lemma four_le_card_support_relTracePoly_pow {m r : ℕ} (hm : 0 < m)
    (hr2 : 2 ≤ r) (hrq : r < 2 ^ m) (hnpow : ¬ ∃ j : ℕ, r = 2 ^ j) :
    4 ≤ ((relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m) ^ r).support).card := by
  let E := GaloisField 2 (3 * m)
  set q := 2 ^ m
  have hq : 3 ≤ q := by omega
  have hq_sq : q ^ 2 = q * q := sq q
  have hq_lt_q2 : q < q ^ 2 := by nlinarith
  obtain ⟨j, hj0, hjr, hchoose⟩ := exists_choose_odd_of_not_pow_two hr2 hnpow
  have hTr : relTracePoly E 2 m (3 * m) = X + X ^ q + X ^ (q ^ 2) :=
    relTracePoly_three_mul E 2 hm
  rw [hTr]
  -- For b ≤ r, coeff ((r - b) + b * q) of (X + X^q + X^(q^2))^r equals (choose r b : E).
  have hcoeff_low : ∀ b : ℕ, b ≤ r →
      (((X + X ^ q + X ^ (q ^ 2) : E[X]) ^ r).coeff ((r - b) + b * q)) =
        (Nat.choose r b : E) := by
    intro b hb
    have hlt_q2 : (r - b) + b * q < q ^ 2 := by
      have h1 : (r - b) + b * q ≤ r * q := by
        have : r - b + b = r := Nat.sub_add_cancel hb
        nlinarith
      nlinarith
    rw [add_pow]
    simp only [finsetSum_coeff]
    rw [Finset.sum_eq_single r]
    · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      rw [add_pow]
      simp only [finsetSum_coeff]
      rw [Finset.sum_eq_single (r - b)]
      · rw [Nat.sub_sub_self hb, ← pow_mul, ← pow_add, mul_comm q b, coeff_mul_natCast,
          coeff_X_pow]
        simp [Nat.choose_symm hb]
      · intro i hi hne
        have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← pow_mul, ← pow_add, coeff_mul_natCast, coeff_X_pow]
        have hneq : (r - b) + b * q ≠ i + q * (r - i) := by
          intro heq
          have : (r - i) * (q - 1) = b * (q - 1) := by
            have hrb : r - b + b = r := Nat.sub_add_cancel hb
            have hri : r - i + i = r := Nat.sub_add_cancel hi_le
            zify [hb, hi_le, show 1 ≤ q by omega] at heq ⊢
            linear_combination -heq
          have hri_b : r - i = b := Nat.eq_of_mul_eq_mul_right (by omega) this
          exact hne (by omega)
        rw [ite_eq_right_iff.mpr (fun heq' ↦ absurd heq' hneq), zero_mul]
      · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
    · intro i hi hne
      have hi_lt : i < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      rw [← pow_mul, mul_assoc, mul_comm (X ^ (q ^ 2 * (r - i))), ← mul_assoc,
        coeff_mul_X_pow']
      have hge : q ^ 2 ≤ q ^ 2 * (r - i) := Nat.le_mul_of_pos_right _ (by omega)
      exact ite_eq_right_iff.mpr (fun h ↦ by omega)
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
  -- Also leading coefficient at r * q^2 is 1 ≠ 0.
  have hmonic : ((X + X ^ q + X ^ (q ^ 2) : E[X]) ^ r).coeff (r * q ^ 2) = 1 := by
    have hdeg_tr : (X + X ^ q + X ^ (q ^ 2) : E[X]).natDegree = q ^ 2 := by
      have hlt : (X + X ^ q : E[X]).natDegree < (X ^ (q ^ 2) : E[X]).natDegree := by
        rw [natDegree_X_pow]
        exact (natDegree_add_le _ _).trans_lt
          (max_lt (natDegree_X_le.trans_lt (by omega))
            ((natDegree_X_pow_le q).trans_lt (by omega)))
      rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
    have hmon_tr : (X + X ^ q + X ^ (q ^ 2) : E[X]).Monic := by
      have hlt : (X + X ^ q : E[X]).degree < (X ^ (q ^ 2) : E[X]).degree := by
        rw [degree_X_pow]
        refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact (degree_X_le.trans_lt (by exact_mod_cast (by omega : 1 < q ^ 2)))
        · rw [degree_X_pow]; exact_mod_cast hq_lt_q2
      exact (monic_X_pow (q ^ 2)).add_of_right hlt
    have hmon_r : ((X + X ^ q + X ^ (q ^ 2) : E[X]) ^ r).Monic := hmon_tr.pow r
    have hdeg_r : ((X + X ^ q + X ^ (q ^ 2) : E[X]) ^ r).natDegree = r * q ^ 2 := by
      rw [hmon_tr.natDegree_pow, hdeg_tr]
    rw [← hdeg_r]
    exact hmon_r.leadingCoeff
  let S : Finset ℕ := {r, (r - j) + j * q, r * q, r * q ^ 2}
  have hS_sub : S ⊆ ((X + X ^ q + X ^ (q ^ 2) : E[X]) ^ r).support := by
    intro k hk
    rw [mem_support_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk1 | hk2 | hk3 | hk4
    · have h0 := hcoeff_low 0 (Nat.zero_le r)
      simp only [Nat.sub_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one] at h0
      rw [hk1, h0]; exact one_ne_zero
    · rw [hk2, hcoeff_low j hjr.le]
      intro h0
      exact hchoose ((CharP.cast_eq_zero_iff E 2 _).mp h0)
    · have hr0 := hcoeff_low r le_rfl
      simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one] at hr0
      rw [hk3, hr0]; exact one_ne_zero
    · rw [hk4, hmonic]; exact one_ne_zero
  have h1 : r < (r - j) + j * q := by nlinarith [Nat.sub_add_cancel hjr.le]
  have h2 : (r - j) + j * q < r * q := by nlinarith [Nat.sub_add_cancel hjr.le]
  have h3 : r * q < r * q ^ 2 := by nlinarith
  have hS_card : S.card = 4 := by
    have ha1 : r ∉ ({(r - j) + j * q, r * q, r * q ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have ha2 : (r - j) + j * q ∉ ({r * q, r * q ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have ha3 : r * q ∉ ({r * q ^ 2} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; omega
    dsimp only [S]
    rw [Finset.card_insert_of_notMem ha1, Finset.card_insert_of_notMem ha2,
      Finset.card_insert_of_notMem ha3, Finset.card_singleton]
  exact hS_card ▸ Finset.card_le_card hS_sub

private lemma not_isQMEquivalent_evenChar_cubicTrace_of_three_nonzero {m s s' : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hpow : ∃ u v : baseField 2 m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (hndvd' : ¬ (2 ^ m - 1) ∣ (s' - 1))
    {a b c₀ c₁ c₂ : GaloisField 2 (3 * m)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hf : (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation)
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {g₂ : (GaloisField 2 (3 * m))[X]} (hg₂ : g₂.IsQLinearized (2 ^ m)) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      ((C c₀ * X + C c₁ * X ^ (2 ^ m) + C c₂ * X ^ ((2 ^ m) ^ 2)) + g₂ ^ s') := by
  let E := GaloisField 2 (3 * m)
  let F := baseField 2 m (3 * m)
  let Tr := relTracePoly E 2 m (3 * m)
  set q := 2 ^ m
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hcardE : Nat.card E = q ^ 3 := by
    rw [GaloisField.card 2 (3 * m) (by positivity), show q = 2 ^ m from rfl, ← pow_mul,
      mul_comm m 3]
  have hq3_eq : 2 ^ (3 * m) = q ^ 3 := by
    rw [show q = 2 ^ m from rfl, ← pow_mul, mul_comm m 3]
  have hndvd : ¬ (q - 1) ∣ (s - 1) := hcardF ▸ not_dvd_sub_one_of_not_add_pow hs hpow
  have hm2 : 2 ≤ m := two_le_of_not_add_pow hm hs hpow
  have hq3 : 3 ≤ q := calc
    3 ≤ 2 ^ 2 := by decide
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
  have hq_sq : q ^ 2 = q * q := sq q
  have hq_cu : q ^ 3 = q * q ^ 2 := by ring
  have hq_lt_q2 : q < q ^ 2 := by nlinarith
  have hq2_lt_q3 : q ^ 2 + 1 < q ^ 3 := by nlinarith
  let L_t : E[X] := C (a + b) * X ^ q + C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X
  have h2zero : (2 : E[X]) = 0 := CharTwo.two_eq_zero
  have hLHS_eq : FiniteField.localMethodPoly q 3 ![a, b, 1] 1 ![1, 1, s] = L_t + Tr ^ s := by
    rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one _ 2 hm,
      h2zero, zero_mul, zero_add]
  have hLt_lin : L_t.IsQLinearized q := by
    have h1 : (C (a + b) * X ^ q : E[X]).IsQLinearized q := by
      simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow q 1 (a + b)
    exact h1.add (Polynomial.IsQLinearized.C_mul_X q _)
  have hLt_deg : L_t.natDegree ≤ q := by
    refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) ?_)
    exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by omega)
  have hLt_inj : ∀ x : E, Tr.eval x = 0 → L_t.eval x = 0 → x = 0 := by
    intro x hTrx hLx
    apply cubicLocalMethod_linPart_inj_ker_trace hm hs hf x hTrx
    rwa [h2zero, zero_mul, zero_add]
  let g₁ : E[X] := C c₀ * X + C c₁ * X ^ q + C c₂ * X ^ (q ^ 2)
  have hg₁ : g₁.IsQLinearized q := isQLinearized_three q c₀ c₁ c₂
  rw [hLHS_eq]
  rintro ⟨d, hd1, hd2, hcop, α, hα, β, hβ, heval⟩
  rw [hcardE, ← hq3_eq] at hd2 hcop
  have hM_pos : 0 < q ^ 3 - 1 := by omega
  have hcop_q : q.Coprime (q ^ 3 - 1) := by
    have h1 : q ^ 3 - 1 + 1 = q ^ 3 := by omega
    refine Nat.coprime_of_dvd fun r hr hr1 hr2 ↦ ?_
    exact hr.not_dvd_one ((Nat.dvd_add_right hr2).mp (h1 ▸ dvd_pow hr1 (by decide : 3 ≠ 0)))
  have hmod_ne0 : ∀ i : ℕ, (q ^ i * d) % (q ^ 3 - 1) ≠ 0 := fun i h0 ↦ by
    have hdvd : (q ^ 3 - 1) ∣ d :=
      (hcop_q.pow_left i).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
    have hle := Nat.le_of_dvd hd1 hdvd
    omega
  -- Reduce α * g₁(β * X^d) mod (X^(q^3) - X) to R₁ of degree < q^3 with 3 terms.
  let e : Fin 3 → ℕ := fun i ↦ (q ^ i.1 * d) % (q ^ 3 - 1)
  let coef : Fin 3 → E := ![α * c₀ * β, α * c₁ * β ^ q, α * c₂ * β ^ (q ^ 2)]
  let R₁ : E[X] := C (coef 0) * X ^ e 0 + C (coef 1) * X ^ e 1 + C (coef 2) * X ^ e 2
  have he_inj : Function.Injective e := by
    intro i j hij
    have hmod_ij : q ^ i.1 * d ≡ q ^ j.1 * d [MOD q ^ 3 - 1] := hij
    have hmod_q : q ^ i.1 ≡ q ^ j.1 [MOD q ^ 3 - 1] :=
      Nat.ModEq.cancel_right_of_coprime (hq3_eq ▸ hcop).symm hmod_ij
    have hlt_pow : ∀ k : ℕ, k < 3 → q ^ k < q ^ 3 - 1 := fun k hk ↦ by
      interval_cases k
      · rw [pow_zero]; omega
      · rw [pow_one]; omega
      · omega
    have hval : q ^ i.1 = q ^ j.1 := by
      have hi_lt := hlt_pow i.1 i.2
      have hj_lt := hlt_pow j.1 j.2
      change (q ^ i.1) % (q ^ 3 - 1) = (q ^ j.1) % (q ^ 3 - 1) at hmod_q
      rwa [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod_q
    exact Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ q) hval)
  have hR₁_deg : R₁.natDegree < q ^ 3 := by
    refine (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt ?_) ?_)
    · exact max_lt
        ((natDegree_C_mul_X_pow_le _ _).trans_lt ((Nat.mod_lt _ hM_pos).trans_le (Nat.sub_le _ 1)))
        ((natDegree_C_mul_X_pow_le _ _).trans_lt ((Nat.mod_lt _ hM_pos).trans_le (Nat.sub_le _ 1)))
    · exact (natDegree_C_mul_X_pow_le _ _).trans_lt
        ((Nat.mod_lt _ hM_pos).trans_le (Nat.sub_le _ 1))
  have hR₁_eval : ∀ x : E, R₁.eval x = α * g₁.eval (β * x ^ d) := fun x ↦ by
    dsimp only [R₁, g₁, coef, e]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, eval_add, eval_mul, eval_C, eval_X, eval_X_pow, mul_pow, ← pow_mul]
    have hexp : ∀ i : ℕ, x ^ (d * q ^ i) = x ^ ((q ^ i * d) % (q ^ 3 - 1)) := fun i ↦ by
      rw [mul_comm d (q ^ i)]
      by_cases hx : x = 0
      · subst hx; rw [zero_pow (Nat.mul_pos (pow_pos (by omega) i) hd1).ne',
          zero_pow (hmod_ne0 i)]
      · let _ : Fintype E := Fintype.ofFinite E
        have hx1 : x ^ (q ^ 3 - 1) = 1 := by
          rw [← hcardE, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one x hx
        conv_lhs => rw [← Nat.div_add_mod (q ^ i * d) (q ^ 3 - 1)]
        rw [pow_add, pow_mul, hx1, one_pow, one_mul]
    have h0 := hexp 0; simp only [pow_zero, mul_one] at h0
    have h1 := hexp 1; simp only [pow_one] at h1
    rw [h0, h1, hexp 2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one]
    ring
  have hR₁_supp_card : R₁.support.card = 3 := by
    have h01 : e 0 ≠ e 1 := fun h ↦ absurd (he_inj h) (by decide)
    have h02 : e 0 ≠ e 2 := fun h ↦ absurd (he_inj h) (by decide)
    have h12 : e 1 ≠ e 2 := fun h ↦ absurd (he_inj h) (by decide)
    have hR₁_supp : R₁.support = {e 0, e 1, e 2} := by
      ext k
      rw [mem_support_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [R₁]
      simp only [coeff_add, coeff_C_mul_X_pow]
      by_cases hk0 : k = e 0
      · subst hk0
        simp only [↓reduceIte, h01, h02, add_zero, true_or, iff_true]
        exact mul_ne_zero (mul_ne_zero hα hc₀) hβ
      · by_cases hk1 : k = e 1
        · subst hk1
          simp only [↓reduceIte, hk0, h12, zero_add, add_zero, true_or, or_true, iff_true]
          exact mul_ne_zero (mul_ne_zero hα hc₁) (pow_ne_zero q hβ)
        · by_cases hk2 : k = e 2
          · subst hk2
            simp only [↓reduceIte, hk0, hk1, zero_add, or_true, iff_true]
            exact mul_ne_zero (mul_ne_zero hα hc₂) (pow_ne_zero (q ^ 2) hβ)
          · simp [hk0, hk1, hk2]
    rw [hR₁_supp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [h01, h02, h12]
  rcases isQMEquivalent_cubicTrace_decompose hm hs hs' hndvd' hLt_lin hg₁ hg₂ hLt_inj hd1 hcop hα
      heval with ⟨hmod, _⟩ | ⟨hmod_ds', _⟩
  · -- Branch 1: L_t = R₁, impossible since |support L_t| ≤ 2 < 3 = |support R₁|.
    have hL_eq := (isQMEquivalent_cubicTrace_eq_of_modEq hm hs hndvd hLt_lin hg₁ hg₂ hd1 hmod
      heval).2.1
    let _ : Fintype E := Fintype.ofFinite E
    have hLt_R₁ : L_t = R₁ := by
      apply sub_eq_zero.mp
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (L_t - R₁) Function.injective_id
      · intro x; simp only [id_eq, eval_sub, hL_eq x, hR₁_eval x, sub_self]
      · rw [← Nat.card_eq_fintype_card, hcardE]
        exact (natDegree_sub_le L_t R₁).trans_lt (max_lt (hLt_deg.trans_lt (by omega)) hR₁_deg)
    obtain ⟨hab_ne, hab2_ne⟩ := cubicLocalMethod_add_ne_zero hm hs ha hb hf
    have h1q : (1 : ℕ) ≠ q := by omega
    have hLt_supp : L_t.support = {1, q} := by
      ext k
      rw [mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [L_t]
      rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X]
      by_cases hkq : k = q
      · have hk1 : k ≠ 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkq h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), add_zero]
        exact ⟨fun _ ↦ Or.inr hkq, fun _ ↦ hab_ne⟩
      · by_cases hk1 : k = 1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkq),
            ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), zero_add]
          exact ⟨fun _ ↦ Or.inl hk1, fun _ ↦ hab2_ne⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkq),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), add_zero]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ False.elim (h.elim hk1 hkq)⟩
    have hLt_card : L_t.support.card = 2 := by
      rw [hLt_supp, Finset.card_insert_of_notMem (by simp [h1q]), Finset.card_singleton]
    rw [hLt_R₁, hR₁_supp_card] at hLt_card
    omega
  · -- Branch 2: d * s' ≡ 1 [MOD q - 1] forces Tr^r = R₁, impossible since 4 ≤ |support(Tr^r)|.
    let _ : Fintype F := Fintype.ofFinite F
    have hpow_ds' : ∀ c : F, c ≠ 0 → c ^ (d * s') = c := fun c hc ↦ by
      have hds1 : 1 ≤ d * s' := Nat.mul_pos hd1 hs'
      change d * s' ≡ 1 [MOD q - 1] at hmod_ds'
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hds1).mp hmod_ds'.symm
      have h1 : d * s' = (q - 1) * k + 1 := by omega
      have hc1 : c ^ (q - 1) = 1 := by
        rw [← hcardF, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one c hc
      rw [h1, pow_add, pow_mul, hc1, one_pow, one_mul, pow_one]
    have hsmul_lin : ∀ (P : E[X]), P.IsQLinearized q → ∀ (c : F) (x : E),
        P.eval (algebraMap F E c * x) = algebraMap F E c * P.eval x := fun P hP c x ↦ by
      simpa [Algebra.smul_def] using (hcardF.symm ▸ hP).eval_smul c x
    have heq_all : ∀ (x : E) (c : F), c ≠ 0 →
        algebraMap F E c * (L_t.eval x - α * (g₂.eval (β * x ^ d)) ^ s') +
          algebraMap F E (c ^ s) * (Tr.eval x) ^ s =
          algebraMap F E (c ^ d) * (α * g₁.eval (β * x ^ d)) := by
      intro x c hc
      have h := heval (algebraMap F E c * x)
      change (L_t + Tr ^ s).eval (algebraMap F E c * x) =
        α * (g₁ + g₂ ^ s').eval (β * (algebraMap F E c * x) ^ d) at h
      simp only [eval_add, eval_pow] at h
      have harg : β * (algebraMap F E c * x) ^ d = algebraMap F E (c ^ d) * (β * x ^ d) := by
        rw [mul_pow, ← map_pow]; ring
      rw [hsmul_lin L_t hLt_lin, hsmul_lin Tr (isQLinearized_relTracePoly E 2 m (3 * m)),
        mul_pow, ← map_pow, harg, hsmul_lin g₁ hg₁, hsmul_lin g₂ hg₂, mul_pow, ← map_pow,
        ← pow_mul, hpow_ds' c hc] at h
      linear_combination h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcardF]
    have hgs_ne : (g : F) ^ s ≠ (g : F) := by
      intro heq
      apply hndvd
      have hmul : (g : F) ^ (s - 1) * (g : F) = 1 * (g : F) := by
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel hs, heq]
      have hg1 : g ^ (s - 1) = 1 :=
        Units.ext (by simpa using mul_right_cancel₀ g.ne_zero hmul)
      rwa [← hord, orderOf_dvd_iff_pow_eq_one]
    have hgs_gd : (g : F) ^ s = (g : F) ^ d := by
      obtain ⟨x₀, hx₀⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
      have hTr0 : Tr.eval x₀ = 1 := by
        rw [eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x₀, hx₀,
          map_one]
      set u : E := L_t.eval x₀ - α * (g₂.eval (β * x₀ ^ d)) ^ s'
      set v : E := α * g₁.eval (β * x₀ ^ d)
      have hrel : ∀ c : F, c ≠ 0 →
          algebraMap F E c * u + algebraMap F E (c ^ s) = algebraMap F E (c ^ d) * v := by
        intro c hc
        have h := heq_all x₀ c hc
        rw [hTr0, one_pow, mul_one] at h
        exact h
      by_contra hne
      let a₁ : E := algebraMap F E (g : F)
      let a₂ : E := algebraMap F E ((g : F) ^ s)
      let a₃ : E := algebraMap F E ((g : F) ^ d)
      have e0 : u + 1 - v = 0 := by
        have h0 := hrel 1 one_ne_zero
        simp only [one_pow, map_one, one_mul] at h0
        linear_combination h0
      have e1 : a₁ * u + a₂ * 1 - a₃ * v = 0 := by
        have h1 := hrel (g : F) g.ne_zero; linear_combination h1
      have e2 : a₁ ^ 2 * u + a₂ ^ 2 * 1 - a₃ ^ 2 * v = 0 := by
        have h2 := hrel ((g : F) ^ 2) (pow_ne_zero 2 g.ne_zero)
        have hp2 : ∀ n : ℕ,
            algebraMap F E (((g : F) ^ 2) ^ n) = (algebraMap F E ((g : F) ^ n)) ^ 2 :=
          fun n ↦ by rw [← pow_mul, mul_comm 2 n, pow_mul, map_pow]
        rw [map_pow, hp2 s, hp2 d] at h2; linear_combination h2
      have hvand : (a₂ - a₁) * (a₂ - a₃) * (1 : E) = 0 := by
        linear_combination e2 - (a₁ + a₃) * e1 + a₁ * a₃ * e0
      rw [mul_one, mul_eq_zero] at hvand
      rcases hvand with h21 | h23
      · exact hgs_ne ((algebraMap F E).injective (sub_eq_zero.mp h21))
      · exact hne ((algebraMap F E).injective (sub_eq_zero.mp h23))
    have hTr_R₁_eval : ∀ x : E, (Tr.eval x) ^ s = R₁.eval x := fun x ↦ by
      rw [hR₁_eval x]
      have h0 := heq_all x 1 one_ne_zero
      simp only [one_pow, map_one, one_mul] at h0
      have h1 := heq_all x (g : F) g.ne_zero
      rw [← hgs_gd] at h1
      have hdiff : (algebraMap F E ((g : F) ^ s) - algebraMap F E (g : F)) *
          ((Tr.eval x) ^ s - α * g₁.eval (β * x ^ d)) = 0 := by
        linear_combination h1 - algebraMap F E (g : F) * h0
      have hne_g : algebraMap F E ((g : F) ^ s) - algebraMap F E (g : F) ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hgs_ne ((algebraMap F E).injective h))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne_g)
    -- Reduce s mod (q - 1) to r ∈ [2, q - 1], not a power of 2, so Tr^r = R₁.
    let r : ℕ := if s % (q - 1) = 0 then q - 1 else s % (q - 1)
    have hpow_r : ∀ z : F, z ^ s = z ^ r := fun z ↦ by
      by_cases hz : z = 0
      · subst hz; dsimp only [r]; split_ifs with h0
        · rw [zero_pow hs.ne', zero_pow (by omega)]
        · rw [zero_pow hs.ne', zero_pow h0]
      · have hz1 : z ^ (q - 1) = 1 := by
          rw [← hcardF, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one z hz
        have hsm : z ^ s = z ^ (s % (q - 1)) := by
          conv_lhs => rw [← Nat.div_add_mod s (q - 1)]
          rw [pow_add, pow_mul, hz1, one_pow, one_mul]
        dsimp only [r]; split_ifs with h0
        · rw [hsm, h0, pow_zero, hz1]
        · exact hsm
    have hr2 : 2 ≤ r := by
      dsimp only [r]; split_ifs with h0
      · omega
      · by_contra hlt
        have hmod1 : s % (q - 1) = 1 := by omega
        obtain ⟨u, v, huv⟩ := hpow
        have h1 : ∀ z : F, z ^ s = z := fun z ↦ by
          have := hpow_r z
          dsimp only [r] at this
          rw [ite_eq_right_iff.mpr (fun he ↦ absurd he h0), hmod1, pow_one] at this
          exact this
        exact huv (by rw [h1 (u + v), h1 u, h1 v])
    have hrq : r < q := by
      dsimp only [r]; split_ifs with h0
      · omega
      · exact (Nat.mod_lt s (by omega)).trans_le (Nat.sub_le q 1)
    have hnpow : ¬ ∃ j : ℕ, r = 2 ^ j := by
      rintro ⟨j, hj⟩
      obtain ⟨u, v, huv⟩ := hpow
      have hadd_r : (u + v) ^ r = u ^ r + v ^ r := by
        rw [hj]; exact add_pow_char_pow (p := 2) u v j
      exact huv (by rw [hpow_r (u + v), hpow_r u, hpow_r v, hadd_r])
    have hTr_r_eval : ∀ x : E, (Tr ^ r).eval x = R₁.eval x := fun x ↦ by
      rw [eval_pow, ← hTr_R₁_eval x,
        eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x,
        ← map_pow (algebraMap F E), ← map_pow (algebraMap F E), hpow_r]
    have hTr_r_deg : (Tr ^ r).natDegree < q ^ 3 := by
      have hTr_deg : Tr.natDegree ≤ q ^ 2 := by
        dsimp only [Tr]; rw [relTracePoly_three_mul E 2 hm]
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans ?_) ?_)
        · exact max_le (natDegree_X_le.trans (by nlinarith))
            ((natDegree_X_pow_le q).trans (by nlinarith))
        · exact natDegree_X_pow_le (q ^ 2)
      calc (Tr ^ r).natDegree ≤ r * Tr.natDegree := natDegree_pow_le
        _ ≤ (q - 1) * q ^ 2 := Nat.mul_le_mul (by omega) hTr_deg
        _ < q * q ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = q ^ 3 := by ring
    let _ : Fintype E := Fintype.ofFinite E
    have hTr_R₁ : Tr ^ r = R₁ := by
      apply sub_eq_zero.mp
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Tr ^ r - R₁)
        Function.injective_id
      · intro x; simp only [id_eq, eval_sub, hTr_r_eval x, sub_self]
      · rw [← Nat.card_eq_fintype_card, hcardE]
        exact (natDegree_sub_le _ _).trans_lt (max_lt hTr_r_deg hR₁_deg)
    have h4 := four_le_card_support_relTracePoly_pow hm hr2 hrq hnpow
    rw [hTr_R₁, hR₁_supp_card] at h4
    omega

/-- **Sharp Repaired Proposition 4.8 (QM-inequivalence against Table 3, Rows 7–10 `[VS]`)**:
in characteristic $2$, for any $0 < m, s, s'$ with $u \mapsto u^s$ non-additive on
$\mathbb{F}_{2^m}$ and $(2^m - 1) \nmid (s' - 1)$, $a, b \in \mu_{(2^m)^2 + 2^m + 1}$ yielding a
Table 2 permutation polynomial, and any $\gamma \in \mathbb{F}_{2^{3m}} \setminus \{0, 1\}$, the
cubic local-method polynomial is QM-inequivalent to all four families `table3Row7Poly`,
`table3Row8Poly`, `table3Row9Poly`, and `table3Row10Poly`. -/
theorem not_isQMEquivalent_evenChar_table3Rows7To10 {m s s' : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hpow : ∃ u v : baseField 2 m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (hndvd' : ¬ (2 ^ m - 1) ∣ (s' - 1))
    {a b γ : GaloisField 2 (3 * m)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hf : (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation)
    (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    ¬ FiniteField.IsQMEquivalent
        (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
        (table3Row7Poly m s' γ) ∧
      ¬ FiniteField.IsQMEquivalent
        (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
        (table3Row8Poly m s' γ) ∧
      ¬ FiniteField.IsQMEquivalent
        (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
        (table3Row9Poly m s' γ) ∧
      ¬ FiniteField.IsQMEquivalent
        (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
        (table3Row10Poly m s' γ) := by
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ0
  have hγ_add : γ ^ 2 + γ ≠ 0 := by
    have hfac : γ ^ 2 + γ = γ * (γ - 1) := by
      have h2 : γ + γ = 0 := CharTwo.add_self_eq_zero γ
      linear_combination h2
    rw [hfac]
    exact mul_ne_zero hγ0 (sub_ne_zero.mpr hγ1)
  have hγ_add' : γ + γ ^ 2 ≠ 0 := by rw [add_comm]; exact hγ_add
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [table3Row7Poly_def]
    exact not_isQMEquivalent_evenChar_cubicTrace_of_three_nonzero hm hs hs' hpow hndvd' ha hb hf
      hγ2 hγ_add hγ0 (isQLinearized_three (2 ^ m) _ _ _)
  · rw [table3Row8Poly_def]
    exact not_isQMEquivalent_evenChar_cubicTrace_of_three_nonzero hm hs hs' hpow hndvd' ha hb hf
      hγ2 hγ_add hγ0 (isQLinearized_two (2 ^ m) _ _)
  · rw [table3Row9Poly_def]
    exact not_isQMEquivalent_evenChar_cubicTrace_of_three_nonzero hm hs hs' hpow hndvd' ha hb hf
      hγ2 hγ0 hγ_add' (isQLinearized_three (2 ^ m) _ _ _)
  · rw [table3Row10Poly_def]
    exact not_isQMEquivalent_evenChar_cubicTrace_of_three_nonzero hm hs hs' hpow hndvd' ha hb hf
      hγ2 hγ0 hγ_add' (isQLinearized_two (2 ^ m) _ _)

end Proposition48

end Papers.arxiv_2407_12688
