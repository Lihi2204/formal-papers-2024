module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences and a Conjecture of Bibak", arXiv:2403.01923,
   https://arxiv.org/abs/2403.01923. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01923.SquareSolutions

/-!
# Existence Criteria and Benchmarks for Square Solutions (Section 2)

This module formalizes Section 2 of `arXiv:2403.01923v1` under standard Lean axioms:

1. Subset-sum existence criteria for restricted square solutions modulo odd prime powers and odd
   moduli `n > 0` (`exists_squareSolution_prime_pow_of_subset`,
   `exists_squareSolution_odd_of_subset`, `exists_squareSolution_odd_of_single_subset`).
2. Hull's Theorem 23 two- and three-square congruence solvability conditions modulo odd prime
   powers (`hull_sum_two_squares_prime_pow_of_coprime`,
   `hull_sum_three_squares_prime_pow_of_dvd`).
3. Existence for `k ≥ 3` unit coefficients for odd `n`
   (`squareSolutionCount_pos_of_three_le_of_odd`), with `counterexample_three_squares_even`
   showing `n = 8`, `k = 3`, `b = 7` fails for even `n`.
4. The `k = 1` characterization (`squareSolutionCount_one_iff_isSquare`), the modulo `9` negative
   example (`squareSolutionCount_nine_three_eq_zero`), and the modulo `27` counting discrepancy
   benchmark (`squareSolutionCount_twentySeven_one_benchmark`).

## Main declarations

* `Papers.«arxiv-2403.01923».exists_squareSolution_prime_pow_of_subset`,
  `Papers.«arxiv-2403.01923».exists_squareSolution_odd_of_subset`,
  `Papers.«arxiv-2403.01923».exists_squareSolution_odd_of_single_subset`: subset-sum existence
  criteria.
* `Papers.«arxiv-2403.01923».hull_sum_two_squares_prime_pow_of_coprime`,
  `Papers.«arxiv-2403.01923».hull_sum_three_squares_prime_pow_of_dvd`: Hull's conditions (i)–(ii).
* `Papers.«arxiv-2403.01923».squareSolutionCount_pos_of_three_le_of_odd`,
  `Papers.«arxiv-2403.01923».counterexample_three_squares_even`: repaired $k \ge 3$ unit-coefficient
  existence for odd $n$ and even-modulus counterexample.
* `Papers.«arxiv-2403.01923».squareSolutionCount_one_iff_isSquare`,
  `Papers.«arxiv-2403.01923».squareSolutionCount_nine_three_eq_zero`,
  `Papers.«arxiv-2403.01923».squareSolutionCount_twentySeven_one_benchmark`: $k = 1$
  characterization and modulo $9$ / $27$ illustrations.
-/

public section

namespace Papers.arxiv_2403_01923

open Finset

private lemma isSquare_zmod_iff_mem_image_ex {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (himg : (Finset.univ : Finset (ZMod n)).image (fun y : ZMod n ↦ y * y) = S)
    (z : ZMod n) : IsSquare z ↔ z ∈ S := by
  rw [← himg, Finset.mem_image]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Finset.mem_univ _, hy.symm⟩, fun ⟨y, _, hy⟩ ↦ ⟨y, hy.symm⟩⟩

private lemma squareSolutionCount_two_eq_card_prod_ex {n : ℕ} [NeZero n] (a₀ a₁ b : ℤ)
    (S : Finset (ZMod n)) (hS : ∀ z : ZMod n, IsSquare z ↔ z ∈ S) :
    squareSolutionCount n b ![a₀, a₁] =
      #((S ×ˢ S).filter (fun p : ZMod n × ZMod n ↦
        (a₀ : ZMod n) * p.1 + (a₁ : ZMod n) * p.2 = (b : ZMod n))) := by
  classical
  rw [squareSolutionCount_eq_card]
  refine Finset.card_nbij' (fun x ↦ (x 0, x 1)) (fun p ↦ ![p.1, p.2]) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨(hS _).mp (hx.2.1 0), (hS _).mp (hx.2.1 1)⟩, ?_⟩
    simpa [isLinearCongruenceSol_def, Fin.sum_univ_two] using hx.2.2
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact (hS _).mpr hp.1.1
      · exact (hS _).mpr hp.1.2
    · simpa [isLinearCongruenceSol_def, Fin.sum_univ_two] using hp.2
  · intro x _; ext i; fin_cases i <;> rfl
  · intro p _; rfl

/-! ### Section 2: Subset-Sum Criteria, Hull's Conditions, Counterexample, and Benchmarks -/

/-- **Subset-sum existence criterion modulo $p^\ell$**: for an odd prime $p$, $\ell \ge 1$, and
$(b, p) = 1$, if there exists a subset $S \subseteq \{1, \dots, k\}$ such that
$s = \sum_{i \in S} a_i$ is coprime to $p$ and
$\left(\frac{s}{p}\right) = \left(\frac{b}{p}\right)$,
then $\sum_{i=1}^k a_i x_i \equiv b \pmod{p^\ell}$ has a square solution (given explicitly by
$x_i = s^{-1} b$ for $i \in S$ and $x_i = 0$ for $i \notin S$). -/
theorem exists_squareSolution_prime_pow_of_subset {p ℓ k : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hℓ : 1 ≤ ℓ) (b : ℤ) (a : Fin k → ℤ) (hb : Nat.Coprime b.natAbs p)
    (hS : ∃ S : Finset (Fin k),
      Nat.Coprime (∑ i ∈ S, a i).natAbs p ∧
      legendreSym p (∑ i ∈ S, a i) = legendreSym p b) :
    0 < squareSolutionCount (p ^ ℓ) b a := by
  classical
  have hp : p.Prime := Fact.out
  have hpl_pos : 0 < p ^ ℓ := pow_pos hp.pos ℓ
  have : NeZero (p ^ ℓ) := ⟨hpl_pos.ne'⟩
  obtain ⟨S, hs_cop, hs_leg⟩ := hS
  let s : ℤ := ∑ i ∈ S, a i
  have hs_unit : IsUnit (s : ZMod (p ^ ℓ)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (hs_cop.pow_right ℓ).symm
  let u : ZMod (p ^ ℓ) := (s : ZMod (p ^ ℓ))⁻¹ * (b : ZMod (p ^ ℓ))
  have hb_unit : IsUnit (b : ZMod (p ^ ℓ)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (hb.pow_right ℓ).symm
  have hu_unit : IsUnit u := (ZMod.isUnit_inv hs_unit).mul hb_unit
  have hu_sq : IsSquare u := by
    rw [isSquare_zmod_prime_pow_unit_iff hp_odd hℓ hu_unit]
    have hsu_modp : ((s * (u.val : ℤ) : ℤ) : ZMod p) = (b : ZMod p) := by
      have hsu_pl : (s : ZMod (p ^ ℓ)) * u = (b : ZMod (p ^ ℓ)) := by
        dsimp [u]; rw [← mul_assoc, ZMod.mul_inv_of_unit _ hs_unit, one_mul]
      let φ := ZMod.castHom (dvd_pow_self p (by omega : ℓ ≠ 0)) (ZMod p)
      have hmap := congrArg φ hsu_pl
      have hcast_u : φ u = ((u.val : ℤ) : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val u]
        rw [map_natCast, Int.cast_natCast]
      simpa [φ, map_mul, hcast_u, Int.cast_mul] using hmap
    have hleg_su : legendreSym p (s * (u.val : ℤ)) = legendreSym p b := by
      change quadraticChar (ZMod p) ((s * (u.val : ℤ) : ℤ) : ZMod p) =
        quadraticChar (ZMod p) (b : ZMod p)
      rw [hsu_modp]
    have hsu_mul : legendreSym p s * legendreSym p (u.val : ℤ) = legendreSym p b := by
      rw [← legendreSym.mul, hleg_su]
    have hs_modp : (s : ZMod p) ≠ 0 := fun h0 ↦ hp.not_dvd_one
      (hs_cop ▸ Nat.dvd_gcd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h0))
        (dvd_refl p))
    have hs_ne : legendreSym p s ≠ 0 := by rwa [ne_eq, legendreSym.eq_zero_iff]
    rw [← hs_leg] at hsu_mul
    exact mul_left_cancel₀ hs_ne (by simpa using hsu_mul)
  let x : Fin k → ZMod (p ^ ℓ) := fun i ↦ if i ∈ S then u else 0
  have hx_sol : (∀ i, IsSquare (x i)) ∧ IsLinearCongruenceSol a b x := by
    refine ⟨fun i ↦ by dsimp only [x]; split_ifs; exacts [hu_sq, ⟨0, by simp⟩], ?_⟩
    rw [isLinearCongruenceSol_def]
    calc ∑ i : Fin k, (a i : ZMod (p ^ ℓ)) * x i
        = ∑ i ∈ S, (a i : ZMod (p ^ ℓ)) * u := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_; dsimp only [x]; rw [ite_eq_left hi]
          · intro i _ hi; dsimp only [x]; rw [ite_eq_right hi, mul_zero]
      _ = (s : ZMod (p ^ ℓ)) * u := by simp only [s, Int.cast_sum, Finset.sum_mul]
      _ = (b : ZMod (p ^ ℓ)) := by
          dsimp [u]; rw [← mul_assoc, ZMod.mul_inv_of_unit _ hs_unit, one_mul]
  rw [squareSolutionCount_eq_card, Finset.card_pos]
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_sol⟩⟩

/-- **Per-prime subset-sum existence criterion for odd $n$**: if $n > 0$ is odd, $(b, n) = 1$, and
for every prime $p \mid n$ there exists $S_p \subseteq \{1, \dots, k\}$ with $(s_p, p) = 1$ and
$\left(\frac{s_p}{p}\right) = \left(\frac{b}{p}\right)$, then $S_n(b; a_1, \dots, a_k) > 0$. -/
theorem exists_squareSolution_odd_of_subset {n k : ℕ} (hn : 0 < n) (hodd : Odd n) (b : ℤ)
    (a : Fin k → ℤ) (hb : Nat.Coprime b.natAbs n)
    (hS : ∀ p ∈ n.primeFactors, ∀ [Fact p.Prime],
      ∃ S : Finset (Fin k),
        Nat.Coprime (∑ i ∈ S, a i).natAbs p ∧
        legendreSym p (∑ i ∈ S, a i) = legendreSym p b) :
    0 < squareSolutionCount n b a := by
  rw [squareSolutionCount_eq_prod_primeFactors_nat hn]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  exact exists_squareSolution_prime_pow_of_subset (hodd.of_dvd_nat hp_dvd)
    (hp_prime.factorization_pos_of_dvd hn.ne' hp_dvd) b a (hb.coprime_dvd_right hp_dvd) (hS p hp)

/-- **Single-subset existence criterion for odd $n$**: if $n > 0$ is odd, $(b, n) = 1$, and a
single subset $S \subseteq \{1, \dots, k\}$ satisfies $(s, n) = 1$ and
$\left(\frac{s}{p}\right) = \left(\frac{b}{p}\right)$ for every prime $p \mid n$, then
$S_n(b; a_1, \dots, a_k) > 0$. -/
theorem exists_squareSolution_odd_of_single_subset {n k : ℕ} (hn : 0 < n) (hodd : Odd n) (b : ℤ)
    (a : Fin k → ℤ) (hb : Nat.Coprime b.natAbs n)
    (hS : ∃ S : Finset (Fin k),
      Nat.Coprime (∑ i ∈ S, a i).natAbs n ∧
      ∀ p ∈ n.primeFactors, ∀ [Fact p.Prime],
        legendreSym p (∑ i ∈ S, a i) = legendreSym p b) :
    0 < squareSolutionCount n b a := by
  obtain ⟨S, hs_cop, hs_leg⟩ := hS
  exact exists_squareSolution_odd_of_subset hn hodd b a hb fun p hp _ ↦
    ⟨S, hs_cop.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp), hs_leg p hp⟩

/-- **Hull's condition (i)**: for an odd prime $p$, $\ell \ge 1$, $p \nmid b$, and $k \ge 2$, the
congruence $\sum_{i=1}^k y_i^2 \equiv b \pmod{p^\ell}$ has a solution. -/
theorem hull_sum_two_squares_prime_pow_of_coprime {p ℓ k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hℓ : 1 ≤ ℓ) (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) (hk : 2 ≤ k) :
    ∃ y : Fin k → ZMod (p ^ ℓ), ∑ i, y i ^ 2 = (b : ZMod (p ^ ℓ)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpl_pos : 0 < p ^ ℓ := pow_pos hp.pos ℓ
  have : NeZero (p ^ ℓ) := ⟨hpl_pos.ne'⟩
  have hex_modp : ∃ x₀ y₀ : ZMod p, x₀ ^ 2 + y₀ ^ 2 = (b : ZMod p) := by
    let A : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter IsSquare
    let B : Finset (ZMod p) := A.image (fun z : ZMod p ↦ (b : ZMod p) - z)
    have hA_card : 2 * A.card = p + 1 := by
      have hz := zmodSquareCount_prime hp hp_odd
      rw [zmodSquareCount_eq_card] at hz
      exact hz.2
    have hinj : Function.Injective (fun z : ZMod p ↦ (b : ZMod p) - z) := fun _ _ h ↦ by
      linear_combination -h
    have hnot_disj : ¬ Disjoint A B := fun hdisj ↦ by
      have hle := Finset.card_le_univ (A ∪ B)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective A hinj,
        ZMod.card] at hle
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨u, huA, huB⟩ := hnot_disj
    rw [Finset.mem_filter] at huA
    rw [Finset.mem_image] at huB
    obtain ⟨v, hvA, huv⟩ := huB
    rw [Finset.mem_filter] at hvA
    obtain ⟨x₀, hx₀⟩ := huA.2
    obtain ⟨y₀, hy₀⟩ := hvA.2
    exact ⟨x₀, y₀, by rw [sq, ← hx₀, sq, ← hy₀, ← huv]; ring⟩
  obtain ⟨x₀, y₀, hxy₀⟩ := hex_modp
  have hnot_both : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rw [hboth.1, hboth.2, zero_pow (by decide), add_zero] at hxy₀
    exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hxy₀.symm)
  have hex2 : ∃ x y : ZMod (p ^ ℓ), x ^ 2 + y ^ 2 = (b : ZMod (p ^ ℓ)) := by
    have hfrom_nonzero : ∀ u₀ v₀ : ZMod p, u₀ ^ 2 + v₀ ^ 2 = (b : ZMod p) → u₀ ≠ 0 →
        ∃ u v : ZMod (p ^ ℓ), u ^ 2 + v ^ 2 = (b : ZMod (p ^ ℓ)) := by
      intro u₀ v₀ huv₀ hu₀
      let vZ : ℤ := (v₀.val : ℤ)
      let f : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C (b - vZ ^ 2)
      let a₀ : ℤ := (u₀.val : ℤ)
      have hfa : (p : ℤ) ∣ f.eval a₀ := by
        dsimp only [f]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast [a₀, vZ]
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← huv₀]
        ring
      have hf'a : ¬ (p : ℤ) ∣ f.derivative.eval a₀ := by
        have hder : f.derivative = 2 * Polynomial.X := by
          dsimp only [f]; simp [Polynomial.derivative_pow]
        rw [hder, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        intro hdvd
        rcases Int.Prime.dvd_mul' hp hdvd with h2 | ha₀
        · have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp h2)
          have hp2 : p = 2 := Nat.le_antisymm hp_le hp.two_le
          exact absurd (hp2 ▸ hp_odd) (by decide)
        · apply hu₀
          rw [← ZMod.natCast_zmod_val u₀, ZMod.natCast_eq_zero_iff]
          exact Int.natCast_dvd.mp ha₀
      obtain ⟨a, ha_dvd, _⟩ := hensel_lift_prime_pow hp hℓ f a₀ hfa hf'a
      dsimp only [f] at ha_dvd
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at ha_dvd
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
        Int.cast_sub, Int.cast_pow, sub_eq_zero] at ha_dvd
      exact ⟨(a : ZMod (p ^ ℓ)), (vZ : ZMod (p ^ ℓ)), by linear_combination ha_dvd⟩
    rcases hnot_both with hx0 | hy0
    · exact hfrom_nonzero x₀ y₀ hxy₀ hx0
    · obtain ⟨u, v, huv⟩ := hfrom_nonzero y₀ x₀ (by rw [add_comm]; exact hxy₀) hy0
      exact ⟨v, u, by rw [add_comm]; exact huv⟩
  obtain ⟨u, v, huv⟩ := hex2
  refine ⟨fun i ↦ if (i : ℕ) = 0 then u else if (i : ℕ) = 1 then v else 0, ?_⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hsum :
      ∑ i : Fin k, (if (i : ℕ) = 0 then u else if (i : ℕ) = 1 then v else 0) ^ 2 =
        u ^ 2 + v ^ 2 := by
    rw [← Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]; simp [i0, i1]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1] at hi
      push Not at hi
      rw [ite_eq_right hi.1, ite_eq_right hi.2, zero_pow (by decide)]
  rw [hsum, huv]

/-- **Hull's condition (ii)**: for an odd prime $p$, $\ell \ge 1$, $p \mid b$, and $k \ge 3$, the
congruence $\sum_{i=1}^k y_i^2 \equiv b \pmod{p^\ell}$ has a solution. -/
theorem hull_sum_three_squares_prime_pow_of_dvd {p ℓ k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hℓ : 1 ≤ ℓ) (b : ℤ) (hb : (p : ℤ) ∣ b) (hk : 3 ≤ k) :
    ∃ y : Fin k → ZMod (p ^ ℓ), ∑ i, y i ^ 2 = (b : ZMod (p ^ ℓ)) := by
  have hb1 : ¬ (p : ℤ) ∣ b - 1 := fun h ↦ by
    have h1 : (p : ℤ) ∣ 1 := by
      have : (1 : ℤ) = b - (b - 1) := by ring
      rw [this]; exact dvd_sub hb h
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1))
  obtain ⟨z, hz⟩ := hull_sum_two_squares_prime_pow_of_coprime hp hp_odd hℓ (b - 1) hb1
    (by decide : 2 ≤ 2)
  refine ⟨fun i ↦ if (i : ℕ) = 0 then z 0 else if (i : ℕ) = 1 then z 1
      else if (i : ℕ) = 2 then 1 else 0, ?_⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have hsum :
      ∑ i : Fin k,
          (if (i : ℕ) = 0 then z 0 else if (i : ℕ) = 1 then z 1
            else if (i : ℕ) = 2 then 1 else 0) ^ 2 =
        z 0 ^ 2 + z 1 ^ 2 + 1 := by
    rw [← Finset.sum_subset (s₁ := {i0, i1, i2}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [Fin.ext_iff, i0, i1, i2]),
        Finset.sum_pair (by simp [Fin.ext_iff, i1, i2])]
      simp [i0, i1, i2, add_assoc]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2] at hi
      push Not at hi
      rw [ite_eq_right hi.1, ite_eq_right hi.2.1, ite_eq_right hi.2.2, zero_pow (by decide)]
  have hz' : z 0 ^ 2 + z 1 ^ 2 = ((b - 1 : ℤ) : ZMod (p ^ ℓ)) := by
    simpa [Fin.sum_univ_two] using hz
  rw [hsum, hz', Int.cast_sub, Int.cast_one, sub_add_cancel]

/-- **Existence of square solutions for $k \ge 3$ and unit coefficients (repaired with `Odd n`)**:
for any odd positive integer $n$, $k \ge 3$, and $b \in \mathbb{Z}$,
$\sum_{i=1}^k x_i \equiv b \pmod n$ admits a square solution. -/
theorem squareSolutionCount_pos_of_three_le_of_odd {n k : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hk : 3 ≤ k) (b : ℤ) :
    0 < squareSolutionCount n b (fun _ : Fin k ↦ 1) := by
  classical
  rw [squareSolutionCount_eq_prod_primeFactors_nat hn]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
  have hℓ : 1 ≤ n.factorization p := hp_prime.factorization_pos_of_dvd hn.ne' hp_dvd
  have : NeZero (p ^ n.factorization p) := ⟨(pow_pos hp_prime.pos _).ne'⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin k → ZMod (p ^ n.factorization p),
      ∑ i, y i ^ 2 = (b : ZMod (p ^ n.factorization p)) := by
    by_cases hpb : (p : ℤ) ∣ b
    · exact hull_sum_three_squares_prime_pow_of_dvd hp_prime hp_odd hℓ b hpb hk
    · exact hull_sum_two_squares_prime_pow_of_coprime hp_prime hp_odd hℓ b hpb (by omega)
  rw [squareSolutionCount_eq_card, Finset.card_pos]
  exact ⟨fun i ↦ y i ^ 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun i ↦ ⟨y i, sq (y i)⟩, by simpa [isLinearCongruenceSol_def] using hy⟩⟩

/-- **Counterexample to unguarded $k \ge 3$ unit-coefficient square existence**: for even
$n = 8$, $k = 3$, and $b = 7$, the squares modulo $8$ are $\{0, 1, 4\}$, so
$x_1 + x_2 + x_3 \equiv 7 \pmod 8$ has no square solutions. -/
theorem counterexample_three_squares_even :
    squareSolutionCount 8 7 ![1, 1, 1] = 0 := by
  classical
  have hsq : ∀ z : ZMod 8, IsSquare z ↔ z ∈ ({0, 1, 4} : Finset (ZMod 8)) :=
    isSquare_zmod_iff_mem_image_ex ({0, 1, 4} : Finset (ZMod 8)) (by decide)
  rw [squareSolutionCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have h0 : x 0 ∈ ({0, 1, 4} : Finset (ZMod 8)) := (hsq (x 0)).mp (hx.1 0)
  have h1 : x 1 ∈ ({0, 1, 4} : Finset (ZMod 8)) := (hsq (x 1)).mp (hx.1 1)
  have h2 : x 2 ∈ ({0, 1, 4} : Finset (ZMod 8)) := (hsq (x 2)).mp (hx.1 2)
  have hsum := hx.2
  rw [isLinearCongruenceSol_def, Fin.sum_univ_three] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Int.cast_one, one_mul, Int.cast_ofNat] at hsum
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> rw [h0, h1, h2] at hsum <;> exact absurd hsum (by decide)

/-- **Single-variable characterization ($k = 1$)**: for $n > 0$ and $b \in \mathbb{Z}$, the
congruence $x_1 \equiv b \pmod n$ has a square solution if and only if $b$ is a square modulo
$n$. -/
theorem squareSolutionCount_one_iff_isSquare {n : ℕ} (hn : 0 < n) (b : ℤ) :
    0 < squareSolutionCount n b ![1] ↔ IsSquare (b : ZMod n) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  rw [squareSolutionCount_eq_card, Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_filter] at hx
    have hx0 : x 0 = (b : ZMod n) := by simpa [isLinearCongruenceSol_def] using hx.2.2
    exact hx0 ▸ hx.2.1 0
  · intro hb
    exact ⟨fun _ ↦ (b : ZMod n), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun _ ↦ hb, by simp [isLinearCongruenceSol_def]⟩⟩

/-- **Negative example for $k = 2$ with non-coprime $b$**: $x_1 + x_2 \equiv 3 \pmod 9$ has no
square solutions ($S_9(3; 1, 1) = 0$). -/
theorem squareSolutionCount_nine_three_eq_zero :
    squareSolutionCount 9 3 ![1, 1] = 0 := by
  rw [squareSolutionCount_two_eq_card_prod_ex 1 1 3 _
    (isSquare_zmod_iff_mem_image_ex ({0, 1, 4, 7} : Finset (ZMod 9)) (by decide))]
  decide

private lemma zmod27_sq_counts :
    #{x : ZMod 27 | x ^ 2 = 0} = 3 ∧ #{x : ZMod 27 | x ^ 2 = 1} = 2 ∧
    #{x : ZMod 27 | x ^ 2 = 9} = 6 ∧ #{x : ZMod 27 | x ^ 2 = 19} = 2 := by
  decide

private lemma zmod27_sq_prod_filter_eq (a b : ZMod 27) (hab : a + b = 1) :
    #{y : ZMod 27 × ZMod 27 | y.1 ^ 2 + y.2 ^ 2 = 1 ∧ (y.1 ^ 2, y.2 ^ 2) = (a, b)} =
      #{x : ZMod 27 | x ^ 2 = a} * #{x : ZMod 27 | x ^ 2 = b} := by
  rw [← Finset.card_product]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.mk.injEq]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2, hab], h1, h2⟩⟩

private lemma zmod27_squareSolutions_card : squareSolutionCount 27 1 ![1, 1] = 4 := by
  rw [squareSolutionCount_two_eq_card_prod_ex 1 1 1 _
    (isSquare_zmod_iff_mem_image_ex
      ({0, 1, 4, 7, 9, 10, 13, 16, 19, 22, 25} : Finset (ZMod 27)) (by decide))]
  decide

/-- **Modulo $27$ counting discrepancy benchmark**: $x_1 + x_2 \equiv 1 \pmod{27}$ has $4$
square solutions $\{(1, 0), (0, 1), (9, 19), (19, 9)\}$, whereas
$y_1^2 + y_2^2 \equiv 1 \pmod{27}$ has $6$ preimage pairs above $(1, 0)$ and $12$ above
$(9, 19)$, reflecting that $x^2 \equiv 0 \pmod{27}$ has $3$ solutions and
$x^2 \equiv 9 \pmod{27}$ has $6$ solutions. -/
theorem squareSolutionCount_twentySeven_one_benchmark :
    squareSolutionCount 27 1 ![1, 1] = 4 ∧
    #{y : ZMod 27 × ZMod 27 | y.1 ^ 2 + y.2 ^ 2 = 1 ∧ (y.1 ^ 2, y.2 ^ 2) = (1, 0)} = 6 ∧
    #{y : ZMod 27 × ZMod 27 | y.1 ^ 2 + y.2 ^ 2 = 1 ∧ (y.1 ^ 2, y.2 ^ 2) = (9, 19)} = 12 ∧
    #{x : ZMod 27 | x ^ 2 = 0} = 3 ∧
    #{x : ZMod 27 | x ^ 2 = 9} = 6 := by
  obtain ⟨h0, h1, h9, h19⟩ := zmod27_sq_counts
  refine ⟨zmod27_squareSolutions_card, ?_, ?_, h0, h9⟩
  · rw [zmod27_sq_prod_filter_eq 1 0 (by decide), h1, h0]
  · rw [zmod27_sq_prod_filter_eq 9 19 (by decide), h9, h19]

end Papers.arxiv_2403_01923
