module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, "Generalizations of wreath
   product identities via Garsia-Gessel bijections", arXiv:2408.13941 (v1),
   https://arxiv.org/abs/2408.13941. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13941.BipartiteBijection
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Bounded Column-Multiset Identity and the Six-Variate Generating Function Identity

This module formalizes Theorem 4.5 and Remark 4.6 of Tingyao Xiong's paper on wreath product
identities under standard Lean axioms: the bounded column-multiset generating function identity
on `BipartiteCol r k₁ k₂` (`boundedBipartite_gen_poly` and `boundedBipartite_gen_poly_six`), the
counterexample `literal_tx_r2_n1_counterexample` showing that unrestricted $m > 0$ at $j = 0$ fails
at $r = 2, n = 1, k_1 = k_2 = 0$, the repaired six-variate generating function identity
`six_variate_identity` in `MvPowerSeries (Fin 6) R`, its $r = 1$ Garsia--Gessel specialization
`six_variate_identity_one`, and Remark 4.6 (`remark_4_6_witness`).

## Main declarations

* `geomSeries`, `suppConfigs`, `coeff_prod_geomSeries`, `boundedBipartite_gen_poly`,
  `boundedBipartite_gen_poly_six`, `literal_tx_r2_n1_counterexample`.
* `bipartiteGenSeries`, `boundedBipartiteGenSeries`, `six_variate_identity`,
  `six_variate_identity_one`, `remark_4_6_witness`.

## Source correspondence

- `main.tex` (Section 4, lines 688--740):
  - `\label{six-variate}`:
    `boundedBipartite_gen_poly`, `boundedBipartite_gen_poly_six`,
    `literal_tx_r2_n1_counterexample`, `bipartiteGenSeries`, `boundedBipartiteGenSeries`,
    `six_variate_identity`, `six_variate_identity_one`.
  - `\label{final words}`: `remark_4_6_witness`.

## Formalization Notes

Theorem 4.5 takes the unrestricted product $\prod_{m = 0}^{r - 1}$ even at $j = 0$
and $i = 0$, causing $r = 2, n = 1, k_1 = k_2 = 0$ to evaluate to $1 + ab \ne 1$
(`literal_tx_r2_n1_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2408_13941

/-- Geometric formal power series $\sum_{k \ge 0} a^k X^k$ in `PowerSeries S`. -/
noncomputable def geomSeries {S : Type*} [Semiring S] (a : S) : PowerSeries S :=
  PowerSeries.mk fun k ↦ a ^ k

@[simp]
theorem coeff_geomSeries {S : Type*} [Semiring S] (a : S) (k : ℕ) :
    PowerSeries.coeff k (geomSeries a) = a ^ k :=
  PowerSeries.coeff_mk k _

theorem one_sub_C_mul_X_mul_geomSeries {S : Type*} [Ring S] (a : S) :
    (1 - PowerSeries.C a * PowerSeries.X) * geomSeries a = 1 := by
  ext k; rcases k with _ | k
  · simp [geomSeries]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_geomSeries, coeff_geomSeries,
      pow_succ', sub_self]

/-- Finset of multiplicity functions supported on `s` summing to `n`. -/
def suppConfigs {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (n : ℕ) :
    Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι ↦ Finset.range (n + 1)).filter fun κ ↦
    (∀ c, c ∉ s → κ c = 0) ∧ ∑ c ∈ s, κ c = n

private lemma coeff_prod_geomSeries_aux {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring S] (w : ι → S) (s : Finset ι) (n : ℕ) :
    PowerSeries.coeff n (∏ c ∈ s, geomSeries (w c)) =
      ∑ κ ∈ suppConfigs s n, ∏ c ∈ s, w c ^ κ c := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn
      have h1 : suppConfigs (∅ : Finset ι) 0 = {0} := by
        ext κ
        simp only [suppConfigs, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Nat.lt_succ_iff, nonpos_iff_eq_zero, Finset.notMem_empty, not_false_eq_true,
          forall_true_left, Finset.sum_empty, and_true, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ funext h, fun h ↦ ⟨fun c ↦ by simp [h], fun c ↦ by simp [h]⟩⟩
      rw [h1, Finset.sum_singleton, Finset.prod_empty]
    · have h0 : suppConfigs (∅ : Finset ι) n = ∅ := by
        ext κ; simp only [suppConfigs, Finset.mem_filter, Finset.sum_empty, Finset.notMem_empty,
          iff_false, not_and]
        exact fun _ _ h ↦ absurd h (Ne.symm hn)
      rw [h0, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (geomSeries (w a)) *
          PowerSeries.coeff j (∏ c ∈ s, geomSeries (w c))) n]
    simp_rw [coeff_geomSeries, ih, Finset.mul_sum]
    rw [← Finset.sum_sigma (s := Finset.range (n + 1)) (t := fun i ↦ suppConfigs s (n - i))
      (f := fun p ↦ w a ^ p.1 * ∏ c ∈ s, w c ^ p.2 c)]
    refine Finset.sum_bij (fun p _ c ↦ if c = a then p.1 else p.2 c) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, suppConfigs, Finset.mem_filter,
        Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun c ↦ ?_, fun c hc ↦ ?_, ?_⟩
      · split_ifs with hca
        · exact hp.1
        · have hc_le := hp.2.1 c
          exact Nat.lt_succ_of_le ((Nat.le_of_lt_succ hc_le).trans (Nat.sub_le n p.1))
      · have hne : c ≠ a := fun h ↦ hc (h ▸ Finset.mem_insert_self a s)
        simp [hne, hp.2.2.1 c fun h ↦ hc (Finset.mem_insert_of_mem h)]
      · rw [Finset.sum_insert ha, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          Finset.sum_congr rfl fun c hc ↦ ite_eq_right_iff.mpr fun h : c = a ↦ absurd (h ▸ hc) ha,
          hp.2.2.2]
        omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, suppConfigs, Finset.mem_filter] at hp₁ hp₂
      refine Sigma.ext (by simpa using congrFun heq a) (heq_of_eq (funext fun c ↦ ?_))
      by_cases hca : c = a
      · subst hca; rw [hp₁.2.2.1 c ha, hp₂.2.2.1 c ha]
      · simpa [hca] using congrFun heq c
    · intro κ hκ
      simp only [suppConfigs, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hκ
      rw [Finset.sum_insert ha] at hκ
      have hκ_a : κ a < n + 1 := hκ.1 a
      have hκ_sum : κ a + ∑ c ∈ s, κ c = n := hκ.2.2
      let κ' : ι → ℕ := fun c ↦ if c = a then 0 else κ c
      refine ⟨⟨κ a, κ'⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, suppConfigs, Finset.mem_filter,
          Fintype.mem_piFinset]
        refine ⟨by omega, fun c ↦ ?_, fun c hc ↦ ?_, ?_⟩
        · dsimp only [κ']; split_ifs with hca
          · exact Nat.zero_lt_succ _
          · by_cases hcs : c ∈ s
            · have hle := Finset.single_le_sum (f := κ) (fun _ _ ↦ Nat.zero_le _) hcs; omega
            · have hc0 := hκ.2.1 c (by simp [Finset.mem_insert, hca, hcs]); omega
        · dsimp only [κ']; split_ifs with hca
          · rfl
          · exact hκ.2.1 c (by simp [Finset.mem_insert, hca, hc])
        · rw [Finset.sum_congr rfl fun c hc ↦
            ite_eq_right_iff.mpr fun h : c = a ↦ absurd (h ▸ hc) ha]
          exact Nat.eq_sub_of_add_eq' hκ_sum
      · ext c; dsimp only [κ']; split_ifs with hca <;> simp [hca]
    · intro p _
      dsimp only
      rw [Finset.prod_insert ha, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      congr 1
      exact Finset.prod_congr rfl fun c hc ↦ by
        have hne : c ≠ a := fun h ↦ ha (h ▸ hc)
        simp only [hne, ↓reduceIte]

/-- Finiteness of multiplicity functions `κ : ι → ℕ` summing to `n`. -/
@[instance_reducible]
def boundedMultFintype (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Fintype {κ : ι → ℕ // ∑ c : ι, κ c = n} :=
  Fintype.ofEquiv (suppConfigs Finset.univ n)
    ⟨fun κ ↦ ⟨κ.1, (Finset.mem_filter.mp κ.2).2.2⟩,
     fun κ ↦ ⟨κ.1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun c ↦
       Finset.mem_range.mpr (by
         have hle := Finset.single_le_sum (f := κ.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
         omega),
       fun c hc ↦ absurd (Finset.mem_univ c) hc, κ.2⟩⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Coefficient extraction `[u^n]` from a finite product of formal geometric series
$\prod_{c \in \iota} (1 - u w(c))^{-1}$. -/
theorem coeff_prod_geomSeries {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring S]
    (w : ι → S) (n : ℕ) :
    let _ := boundedMultFintype ι n
    PowerSeries.coeff n (∏ c : ι, geomSeries (w c)) =
      ∑ κ : {κ : ι → ℕ // ∑ c : ι, κ c = n}, ∏ c : ι, w c ^ κ.1 c := by
  let _ := boundedMultFintype ι n
  rw [coeff_prod_geomSeries_aux]
  refine Finset.sum_bij (fun κ hκ ↦ ⟨κ, (Finset.mem_filter.mp hκ).2.2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg (fun x : {κ : ι → ℕ // ∑ c : ι, κ c = n} ↦ x.1) h
  · intro κ _
    refine ⟨κ.1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun c ↦ ?_,
      fun c hc ↦ absurd (Finset.mem_univ c) hc, κ.2⟩, rfl⟩
    rw [Finset.mem_range]
    have hle := Finset.single_le_sum (f := κ.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    omega
  · intro _ _; rfl

/-- Bounded column-multiset generating identity for $\mathfrak{B}(k_1, k_2)$ in
`PowerSeries (MvPolynomial (Fin 3) R)` (`x = X 0`, `y = X 1`, `z = X 2`):
$$\sum_{B \in \mathfrak{B}(k_1, k_2)} x^{|g|} y^{|f|} z^{\mathrm{col}(f)} =
[u^n] \prod_{c \in \mathrm{BipartiteCol}(r, k_1, k_2)} \frac{1}{1 - u x^{c.i} y^{c.j} z^{c.m}}.$$ -/
theorem boundedBipartite_gen_poly (R : Type*) [CommSemiring R] (r n k₁ k₂ : ℕ) :
    (∑ B : {B : ColoredBipartite r n // B.top.maxVal ≤ k₁ ∧ B.bot.maxVal ≤ k₂},
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) ^ B.1.top.weight *
        MvPolynomial.X 1 ^ B.1.bot.weight *
        MvPolynomial.X 2 ^ B.1.bot.colWeight) =
      PowerSeries.coeff n
        (∏ c : BipartiteCol r k₁ k₂,
          geomSeries ((MvPolynomial.X 0 : MvPolynomial (Fin 3) R) ^ c.top.val *
            MvPolynomial.X 1 ^ c.botVal.val * MvPolynomial.X 2 ^ c.botColor.val)) := by
  let _ := boundedMultFintype (BipartiteCol r k₁ k₂) n
  rw [coeff_prod_geomSeries]
  refine Fintype.sum_equiv (boundedBipartiteEquivMultiplicity r n k₁ k₂) _ _ fun B ↦ ?_
  obtain ⟨hg, hf, hcol⟩ := weights_boundedBipartiteEquivMultiplicity B
  set κ := (boundedBipartiteEquivMultiplicity r n k₁ k₂ B).1
  rw [hg, hf, hcol, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp only [mul_pow, ← pow_mul]; congr 2 <;> ring

/-- Complementary-exponent version of the bounded column-multiset identity in
`MvPowerSeries (Fin 6) R` (`t₁ = X 0`, `t₂ = X 1`, `q₁ = X 2`, `q₂ = X 3`, `a = X 4`, `b = X 5`),
with nonnegative exponents $q_1^{k_1 - i} q_2^{k_2 - j} (ab)^m$. -/
theorem boundedBipartite_gen_poly_six (R : Type*) [CommSemiring R] (r n k₁ k₂ : ℕ) :
    (∑ B : {B : ColoredBipartite r n // B.top.maxVal ≤ k₁ ∧ B.bot.maxVal ≤ k₂},
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 6) R) ^ k₁ *
        MvPowerSeries.X 1 ^ k₂ *
        MvPowerSeries.X 2 ^ (n * k₁ - B.1.top.weight) *
        MvPowerSeries.X 3 ^ (n * k₂ - B.1.bot.weight) *
        (MvPowerSeries.X 4 * MvPowerSeries.X 5) ^ B.1.bot.colWeight) =
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 6) R) ^ k₁ * MvPowerSeries.X 1 ^ k₂ *
        PowerSeries.coeff n
          (∏ c : BipartiteCol r k₁ k₂,
            geomSeries ((MvPowerSeries.X 2 : MvPowerSeries (Fin 6) R) ^ (k₁ - c.top.val) *
              MvPowerSeries.X 3 ^ (k₂ - c.botVal.val) *
              (MvPowerSeries.X 4 * MvPowerSeries.X 5) ^ c.botColor.val)) := by
  let _ := boundedMultFintype (BipartiteCol r k₁ k₂) n
  rw [coeff_prod_geomSeries, Finset.mul_sum]
  refine Fintype.sum_equiv (boundedBipartiteEquivMultiplicity r n k₁ k₂) _ _ fun B ↦ ?_
  obtain ⟨hg, hf, hcol⟩ := weights_boundedBipartiteEquivMultiplicity B
  set κ := (boundedBipartiteEquivMultiplicity r n k₁ k₂ B).1
  have hsum_κ := (boundedBipartiteEquivMultiplicity r n k₁ k₂ B).2
  have hn_k₁ : n * k₁ - B.1.top.weight =
      ∑ c : BipartiteCol r k₁ k₂, κ c * (k₁ - c.top.val) := by
    apply Nat.sub_eq_of_eq_add; rw [hg, ← Finset.sum_add_distrib]
    have hcongr : ∀ c : BipartiteCol r k₁ k₂,
        κ c * (k₁ - c.top.val) + κ c * c.top.val = κ c * k₁ := fun c ↦ by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp c.top.isLt)]
    rw [Finset.sum_congr rfl fun c _ ↦ hcongr c, ← Finset.sum_mul, hsum_κ]
  have hn_k₂ : n * k₂ - B.1.bot.weight =
      ∑ c : BipartiteCol r k₁ k₂, κ c * (k₂ - c.botVal.val) := by
    apply Nat.sub_eq_of_eq_add; rw [hf, ← Finset.sum_add_distrib]
    have hcongr : ∀ c : BipartiteCol r k₁ k₂,
        κ c * (k₂ - c.botVal.val) + κ c * c.botVal.val = κ c * k₂ := fun c ↦ by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp c.botVal.isLt)]
    rw [Finset.sum_congr rfl fun c _ ↦ hcongr c, ← Finset.sum_mul, hsum_κ]
  have hp1 := (Finset.prod_pow_eq_pow_sum Finset.univ (fun c ↦ κ c * (k₁ - c.top.val))
    (MvPowerSeries.X 2 : MvPowerSeries (Fin 6) R)).symm
  have hp2 := (Finset.prod_pow_eq_pow_sum Finset.univ (fun c ↦ κ c * (k₂ - c.botVal.val))
    (MvPowerSeries.X 3 : MvPowerSeries (Fin 6) R)).symm
  have hp3 := (Finset.prod_pow_eq_pow_sum Finset.univ (fun c ↦ κ c * c.botColor.val)
    ((MvPowerSeries.X 4 : MvPowerSeries (Fin 6) R) * MvPowerSeries.X 5)).symm
  have hgrp : ∀ A B C D : MvPowerSeries (Fin 6) R, A * B * C * D = A * (B * C * D) :=
    fun _ _ _ _ ↦ by ring
  rw [hn_k₁, hn_k₂, hcol, hp1, hp2, hp3, hgrp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp only [mul_pow, ← pow_mul]; congr 2 <;> ring

/-- Counterexample showing that including unrestricted $m > 0$ at $j = 0$ (and $i = 0$) in
Theorem 4.5 (`\ref{TX!}`) fails at $r = 2, n = 1, k_1 = k_2 = 0$: the unrestricted product
$(1 - u)^{-1}(1 - u z)^{-1}$ has $[u^1]$ coefficient $1 + z \ne 1$. -/
theorem literal_tx_r2_n1_counterexample :
    let z : MvPowerSeries (Fin 3) ℤ := MvPowerSeries.X 2
    PowerSeries.coeff 1 (∏ m ∈ Finset.range 2, geomSeries (z ^ m)) = 1 + z ∧
      PowerSeries.coeff 1
        (∏ c : BipartiteCol 2 0 0,
          geomSeries ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℤ) ^ c.top.val *
            MvPowerSeries.X 1 ^ c.botVal.val * MvPowerSeries.X 2 ^ c.botColor.val)) = 1 ∧
      (1 + z : MvPowerSeries (Fin 3) ℤ) ≠ 1 := by
  intro z
  let _ := boundedMultFintype (BipartiteCol 2 0 0) 1
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (geomSeries 1) * PowerSeries.coeff j (geomSeries z)) 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  · rw [coeff_prod_geomSeries]
    have hc0 : ∀ c : BipartiteCol 2 0 0, c = ⟨0, 0, 0, fun _ ↦ rfl, fun _ ↦ rfl⟩ := fun c ↦ by
      ext
      · exact Fin.val_eq_zero c.top
      · exact Fin.val_eq_zero c.botVal
      · exact c.color_eq_zero_of_top_eq_zero (Fin.val_eq_zero c.top)
    have h1 : (Finset.univ : Finset (BipartiteCol 2 0 0)) =
        {⟨0, 0, 0, fun _ ↦ rfl, fun _ ↦ rfl⟩} := by ext c; simp [hc0 c]
    have hcard : Fintype.card {κ : BipartiteCol 2 0 0 → ℕ // ∑ c, κ c = 1} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ 1, by rw [h1, Finset.sum_singleton]⟩, fun κ ↦ ?_⟩
      ext c; have hsum := κ.2; simp only [h1, Finset.sum_singleton] at hsum; rw [hc0 c, hsum]
    have huniv : (Finset.univ : Finset {κ : BipartiteCol 2 0 0 → ℕ // ∑ c, κ c = 1}) =
        {⟨fun _ ↦ 1, by rw [h1, Finset.sum_singleton]⟩} := by
      ext κ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hcard; exact (hx κ).trans (hx _).symm
    rw [huniv, Finset.sum_singleton]
    exact Finset.prod_eq_one fun c _ ↦ by rw [hc0 c]; simp
  · intro h
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single 2 1)) h
    simp [z, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one] at hcoeff

/-! ### Theorem 4.5, $r = 1$ specialization, and Remark 4.6 -/

section SixVariateSeries
open MvPowerSeries

/-- Six-variate generating series of anchored colored bipartite partitions
$\sum_{B \in \mathfrak{B}(r, n)} t_1^{\max(g)} t_2^{\max(f)} q_1^{n \max(g) - |g|}
q_2^{n \max(f) - |f|} a^{\mathrm{col}(f)} b^{\mathrm{col}(f)}$ in `MvPowerSeries (Fin 6) R`
(`t₁ = X 0`, `t₂ = X 1`, `q₁ = X 2`, `q₂ = X 3`, `a = X 4`, `b = X 5`). -/
noncomputable def bipartiteGenSeries (R : Type*) [Semiring R] (r n : ℕ) :
    MvPowerSeries (Fin 6) R :=
  fun s ↦
    ((Finset.univ.filter fun
        B : {B : ColoredBipartite r n // B.top.maxVal ≤ s 0 ∧ B.bot.maxVal ≤ s 1} ↦
      B.1.top.maxVal = s 0 ∧ B.1.bot.maxVal = s 1 ∧
        n * B.1.top.maxVal - B.1.top.weight = s 2 ∧
        n * B.1.bot.maxVal - B.1.bot.weight = s 3 ∧
        B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5).card : R)

/-- Six-variate generating series summed over bounded boxes $\mathfrak{B}(k_1, k_2)$:
$\sum_{k_1, k_2 \ge 0} \sum_{B \in \mathfrak{B}(k_1, k_2)} t_1^{k_1} t_2^{k_2}
q_1^{n k_1 - |g|} q_2^{n k_2 - |f|} (ab)^{\mathrm{col}(f)}$ in `MvPowerSeries (Fin 6) R`. -/
noncomputable def boundedBipartiteGenSeries (R : Type*) [Semiring R] (r n : ℕ) :
    MvPowerSeries (Fin 6) R :=
  fun s ↦
    ((Finset.univ.filter fun
        B : {B : ColoredBipartite r n // B.top.maxVal ≤ s 0 ∧ B.bot.maxVal ≤ s 1} ↦
      n * s 0 - B.1.top.weight = s 2 ∧ n * s 1 - B.1.bot.weight = s 3 ∧
        B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5).card : R)

/-- Each $(k_1, k_2)$-graded slice of `boundedBipartiteGenSeries` matches the $[u^n]$ coefficient
of $t_1^{k_1} t_2^{k_2} \prod_{c \in \mathrm{BipartiteCol}(r, k_1, k_2)}
(1 - u q_1^{k_1 - i} q_2^{k_2 - j} (ab)^m)^{-1}$. -/
theorem coeff_boundedBipartiteGenSeries_eq_poly_coeff (R : Type*) [CommSemiring R]
    (r n : ℕ) (s : Fin 6 →₀ ℕ) :
    coeff s (boundedBipartiteGenSeries R r n) =
      coeff s
        ((X 0 : MvPowerSeries (Fin 6) R) ^ s 0 * X 1 ^ s 1 *
          PowerSeries.coeff n
            (∏ c : BipartiteCol r (s 0) (s 1),
              geomSeries ((X 2 : MvPowerSeries (Fin 6) R) ^ (s 0 - c.top.val) *
                X 3 ^ (s 1 - c.botVal.val) * (X 4 * X 5) ^ c.botColor.val))) := by
  rw [← boundedBipartite_gen_poly_six, map_sum]
  change ((Finset.univ.filter fun
      B : {B : ColoredBipartite r n // B.top.maxVal ≤ s 0 ∧ B.bot.maxVal ≤ s 1} ↦
    n * s 0 - B.1.top.weight = s 2 ∧ n * s 1 - B.1.bot.weight = s 3 ∧
      B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5).card : R) = _
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hmon : (X 0 : MvPowerSeries (Fin 6) R) ^ s 0 * X 1 ^ s 1 *
      X 2 ^ (n * s 0 - B.1.top.weight) * X 3 ^ (n * s 1 - B.1.bot.weight) *
      (X 4 * X 5) ^ B.1.bot.colWeight =
      monomial
        (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) +
          Finsupp.single 2 (n * s 0 - B.1.top.weight) +
          Finsupp.single 3 (n * s 1 - B.1.bot.weight) +
          Finsupp.single 4 B.1.bot.colWeight + Finsupp.single 5 B.1.bot.colWeight) 1 := by
    rw [mul_pow, ← mul_assoc]
    simp only [X, monomial_pow, monomial_mul_monomial, one_pow, mul_one,
      Finsupp.smul_single, smul_eq_mul]
  rw [hmon, coeff_monomial]
  split_ifs with hcond heq heq
  · simp
  · exfalso; apply heq; ext j
    fin_cases j <;> simp [hcond.1, hcond.2.1, hcond.2.2.1, ← hcond.2.2.2]
  · exfalso; apply hcond
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := congrFun (congrArg DFunLike.coe heq) 2; simp at h; exact h.symm
    · have h := congrFun (congrArg DFunLike.coe heq) 3; simp at h; exact h.symm
    · have h := congrFun (congrArg DFunLike.coe heq) 4; simp at h; exact h.symm
    · have h := congrFun (congrArg DFunLike.coe heq) 5; simp at h; exact h.symm
  · rfl

private abbrev BoundedBip (r n k₁ k₂ : ℕ) :=
  {B : ColoredBipartite r n // B.top.maxVal ≤ k₁ ∧ B.bot.maxVal ≤ k₂}

private noncomputable def sliceSeries (R : Type*) [Semiring R] (r n : ℕ) (eqTop eqBot : Bool) :
    MvPowerSeries (Fin 6) R :=
  fun s ↦
    ((Finset.univ.filter fun B : BoundedBip r n (s 0) (s 1) ↦
      (eqTop → B.1.top.maxVal = s 0) ∧ (eqBot → B.1.bot.maxVal = s 1) ∧
        n * s 0 - B.1.top.weight = s 2 ∧ n * s 1 - B.1.bot.weight = s 3 ∧
        B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5).card : R)

private lemma sliceSeries_mul_left (R : Type*) [CommRing R] (r n : ℕ) (eqBot : Bool) :
    sliceSeries R r n false eqBot * (1 - (X 0 : MvPowerSeries (Fin 6) R) * X 2 ^ n) =
      sliceSeries R r n true eqBot := by
  rw [mul_sub, mul_one]; refine MvPowerSeries.ext fun s ↦ ?_
  rw [map_sub, X, X, monomial_pow, monomial_mul_monomial, one_mul, one_pow,
    Finsupp.smul_single, smul_eq_mul, mul_one, coeff_mul_monomial]
  let S_all := Finset.univ.filter fun B : BoundedBip r n (s 0) (s 1) ↦
    (eqBot → B.1.bot.maxVal = s 1) ∧ n * s 0 - B.1.top.weight = s 2 ∧
      n * s 1 - B.1.bot.weight = s 3 ∧ B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5
  let S_eq := S_all.filter fun B ↦ B.1.top.maxVal = s 0
  let S_lt := S_all.filter fun B ↦ ¬ (B.1.top.maxVal = s 0)
  have hsplit : (S_all.card : R) = (S_eq.card : R) + (S_lt.card : R) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  have hlt_eq : (S_lt.card : R) =
      if hle : Finsupp.single 0 1 + Finsupp.single 2 n ≤ s then
        coeff (s - (Finsupp.single 0 1 + Finsupp.single 2 n)) (sliceSeries R r n false eqBot)
      else 0 := by
    split_ifs with hle
    · have hs0 : 1 ≤ s 0 := by simpa using hle (0 : Fin 6)
      have hs2 : n ≤ s 2 := by simpa using hle (2 : Fin 6)
      let d := s - (Finsupp.single (0 : Fin 6) 1 + Finsupp.single (2 : Fin 6) n)
      have hd : d 0 = s 0 - 1 ∧ d 1 = s 1 ∧ d 2 = s 2 - n ∧ d 3 = s 3 ∧ d 4 = s 4 ∧ d 5 = s 5 :=
        ⟨by simp [d], by simp [d], by simp [d], by simp [d], by simp [d], by simp [d]⟩
      change (S_lt.card : R) = ((Finset.univ.filter fun B : BoundedBip r n (d 0) (d 1) ↦
        (false = true → B.1.top.maxVal = d 0) ∧ (eqBot → B.1.bot.maxVal = d 1) ∧
          n * d 0 - B.1.top.weight = d 2 ∧ n * d 1 - B.1.bot.weight = d 3 ∧
          B.1.bot.colWeight = d 4 ∧ B.1.bot.colWeight = d 5).card : R)
      rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]; congr 1
      have hmul : n * s 0 = n * (s 0 - 1) + n := by
        have := Nat.mul_add n (s 0 - 1) 1; rwa [mul_one, Nat.sub_add_cancel hs0] at this
      refine Finset.card_bij
        (fun (B : BoundedBip r n (s 0) (s 1)) hB ↦
          (⟨B.1, by simp only [S_lt, Finset.mem_filter] at hB; have := B.2.1; omega, B.2.2⟩ :
            BoundedBip r n (s 0 - 1) (s 1)))
        ?_ (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : BoundedBip r n (s 0 - 1) (s 1) ↦ x.1) h))
        ?_
      · intro B hB
        simp only [S_lt, S_all, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.false_eq_true, false_implies] at hB ⊢
        have hB1 : B.1.top.maxVal ≤ s 0 - 1 := by have := B.2.1; omega
        have hwt : B.1.top.weight ≤ n * (s 0 - 1) :=
          B.1.top.weight_le_mul_maxVal.trans (Nat.mul_le_mul_left n hB1)
        have hsub0 : n * s 0 - B.1.top.weight = s 2 := hB.1.2.1
        exact ⟨hB.1.1, by omega, hB.1.2.2.1, hB.1.2.2.2⟩
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
          false_implies] at hB
        have hwt : B.1.top.weight ≤ n * (s 0 - 1) :=
          B.1.top.weight_le_mul_maxVal.trans (Nat.mul_le_mul_left n B.2.1)
        have hsub0 : n * (s 0 - 1) - B.1.top.weight = s 2 - n := hB.2.1
        refine ⟨⟨B.1, by have := B.2.1; omega, B.2.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨hB.1, by dsimp only at hsub0 ⊢; omega, hB.2.2.1, hB.2.2.2⟩⟩,
            by dsimp only; have := B.2.1; omega⟩, rfl⟩
    · have h0 : S_lt.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hB hne; simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hB
        apply hle; have hs0 : 1 ≤ s 0 := by have := B.2.1; omega
        have hwt : B.1.top.weight ≤ n * (s 0 - 1) :=
          B.1.top.weight_le_mul_maxVal.trans (Nat.mul_le_mul_left n (by have := B.2.1; omega))
        have hmul : n * s 0 = n * (s 0 - 1) + n := by
          have := Nat.mul_add n (s 0 - 1) 1; rwa [mul_one, Nat.sub_add_cancel hs0] at this
        intro j; fin_cases j <;> simp <;> omega
      simp [h0]
  have hS_eq : (S_eq.card : R) = coeff s (sliceSeries R r n true eqBot) := by
    change (S_eq.card : R) = ((Finset.univ.filter fun B : BoundedBip r n (s 0) (s 1) ↦
      (true = true → B.1.top.maxVal = s 0) ∧ (eqBot → B.1.bot.maxVal = s 1) ∧
        n * s 0 - B.1.top.weight = s 2 ∧ n * s 1 - B.1.bot.weight = s 3 ∧
        B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5).card : R)
    congr 2; ext B
    simp only [S_eq, S_all, Finset.mem_filter, Finset.mem_univ, true_and, true_implies]; tauto
  change (S_all.card : R) - _ = _; rw [hsplit, hlt_eq, hS_eq]; split_ifs with hle <;> simp

private lemma sliceSeries_mul_right (R : Type*) [CommRing R] (r n : ℕ) (eqTop : Bool) :
    sliceSeries R r n eqTop false * (1 - (X 1 : MvPowerSeries (Fin 6) R) * X 3 ^ n) =
      sliceSeries R r n eqTop true := by
  rw [mul_sub, mul_one]; refine MvPowerSeries.ext fun s ↦ ?_
  rw [map_sub, X, X, monomial_pow, monomial_mul_monomial, one_mul, one_pow,
    Finsupp.smul_single, smul_eq_mul, mul_one, coeff_mul_monomial]
  let S_all := Finset.univ.filter fun B : BoundedBip r n (s 0) (s 1) ↦
    (eqTop → B.1.top.maxVal = s 0) ∧ n * s 0 - B.1.top.weight = s 2 ∧
      n * s 1 - B.1.bot.weight = s 3 ∧ B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5
  let S_eq := S_all.filter fun B ↦ B.1.bot.maxVal = s 1
  let S_lt := S_all.filter fun B ↦ ¬ (B.1.bot.maxVal = s 1)
  have hsplit : (S_all.card : R) = (S_eq.card : R) + (S_lt.card : R) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  have hlt_eq : (S_lt.card : R) =
      if hle : Finsupp.single 1 1 + Finsupp.single 3 n ≤ s then
        coeff (s - (Finsupp.single 1 1 + Finsupp.single 3 n)) (sliceSeries R r n eqTop false)
      else 0 := by
    split_ifs with hle
    · have hs1 : 1 ≤ s 1 := by simpa using hle (1 : Fin 6)
      have hs3 : n ≤ s 3 := by simpa using hle (3 : Fin 6)
      let d := s - (Finsupp.single (1 : Fin 6) 1 + Finsupp.single (3 : Fin 6) n)
      have hd : d 0 = s 0 ∧ d 1 = s 1 - 1 ∧ d 2 = s 2 ∧ d 3 = s 3 - n ∧ d 4 = s 4 ∧ d 5 = s 5 :=
        ⟨by simp [d], by simp [d], by simp [d], by simp [d], by simp [d], by simp [d]⟩
      change (S_lt.card : R) = ((Finset.univ.filter fun B : BoundedBip r n (d 0) (d 1) ↦
        (eqTop → B.1.top.maxVal = d 0) ∧ (false = true → B.1.bot.maxVal = d 1) ∧
          n * d 0 - B.1.top.weight = d 2 ∧ n * d 1 - B.1.bot.weight = d 3 ∧
          B.1.bot.colWeight = d 4 ∧ B.1.bot.colWeight = d 5).card : R)
      rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]; congr 1
      have hmul : n * s 1 = n * (s 1 - 1) + n := by
        have := Nat.mul_add n (s 1 - 1) 1; rwa [mul_one, Nat.sub_add_cancel hs1] at this
      refine Finset.card_bij
        (fun (B : BoundedBip r n (s 0) (s 1)) hB ↦
          (⟨B.1, B.2.1, by simp only [S_lt, Finset.mem_filter] at hB; have := B.2.2; omega⟩ :
            BoundedBip r n (s 0) (s 1 - 1)))
        ?_ (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : BoundedBip r n (s 0) (s 1 - 1) ↦ x.1) h))
        ?_
      · intro B hB
        simp only [S_lt, S_all, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.false_eq_true, false_implies] at hB ⊢
        have hB2 : B.1.bot.maxVal ≤ s 1 - 1 := by have := B.2.2; omega
        have hwt : B.1.bot.weight ≤ n * (s 1 - 1) :=
          B.1.bot.weight_le_mul_maxVal.trans (Nat.mul_le_mul_left n hB2)
        have hsub1 : n * s 1 - B.1.bot.weight = s 3 := hB.1.2.2.1
        exact ⟨hB.1.1, hB.1.2.1, by omega, hB.1.2.2.2.1, hB.1.2.2.2.2⟩
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
          false_implies] at hB
        have hwt : B.1.bot.weight ≤ n * (s 1 - 1) :=
          B.1.bot.weight_le_mul_maxVal.trans (Nat.mul_le_mul_left n B.2.2)
        have hsub1 : n * (s 1 - 1) - B.1.bot.weight = s 3 - n := hB.2.2.1
        refine ⟨⟨B.1, B.2.1, by have := B.2.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨hB.1, hB.2.1, by dsimp only at hsub1 ⊢; omega, hB.2.2.2.1, hB.2.2.2.2⟩⟩,
            by dsimp only; have := B.2.2; omega⟩,
          rfl⟩
    · have h0 : S_lt.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hB hne; simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hB
        apply hle; have hs1 : 1 ≤ s 1 := by have := B.2.2; omega
        have hwt : B.1.bot.weight ≤ n * (s 1 - 1) :=
          B.1.bot.weight_le_mul_maxVal.trans (Nat.mul_le_mul_left n (by have := B.2.2; omega))
        have hmul : n * s 1 = n * (s 1 - 1) + n := by
          have := Nat.mul_add n (s 1 - 1) 1; rwa [mul_one, Nat.sub_add_cancel hs1] at this
        intro j; fin_cases j <;> simp <;> omega
      simp [h0]
  have hS_eq : (S_eq.card : R) = coeff s (sliceSeries R r n eqTop true) := by
    change (S_eq.card : R) = ((Finset.univ.filter fun B : BoundedBip r n (s 0) (s 1) ↦
      (eqTop → B.1.top.maxVal = s 0) ∧ (true = true → B.1.bot.maxVal = s 1) ∧
        n * s 0 - B.1.top.weight = s 2 ∧ n * s 1 - B.1.bot.weight = s 3 ∧
        B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5).card : R)
    congr 2; ext B
    simp only [S_eq, S_all, Finset.mem_filter, Finset.mem_univ, true_and, true_implies]; tauto
  change (S_all.card : R) - _ = _; rw [hsplit, hlt_eq, hS_eq]; split_ifs with hle <;> simp

private lemma boundedBipartiteGenSeries_mul_one_sub (R : Type*) [CommRing R] (r n : ℕ) :
    boundedBipartiteGenSeries R r n *
        (1 - (X 0 : MvPowerSeries (Fin 6) R) * X 2 ^ n) *
        (1 - (X 1 : MvPowerSeries (Fin 6) R) * X 3 ^ n) =
      bipartiteGenSeries R r n := by
  have h0 : boundedBipartiteGenSeries R r n = sliceSeries R r n false false := by
    refine MvPowerSeries.ext fun s ↦ ?_
    change ((Finset.univ.filter _).card : R) = ((Finset.univ.filter _).card : R); congr 2
  have h1 : sliceSeries R r n true true = bipartiteGenSeries R r n := by
    refine MvPowerSeries.ext fun s ↦ ?_
    change ((Finset.univ.filter _).card : R) = ((Finset.univ.filter _).card : R); congr 2; ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_implies]
    refine ⟨fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, ?_, ?_, e, f⟩,
            fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, ?_, ?_, e, f⟩⟩
    · exact (congrArg (fun x ↦ n * x - B.1.top.weight) a).trans c
    · exact (congrArg (fun x ↦ n * x - B.1.bot.weight) b).trans d
    · exact (congrArg (fun x ↦ n * x - B.1.top.weight) a.symm).trans c
    · exact (congrArg (fun x ↦ n * x - B.1.bot.weight) b.symm).trans d
  rw [h0, sliceSeries_mul_left, sliceSeries_mul_right, h1]

private noncomputable def embedPair (R : Type*) [Semiring R] (i₀ i₁ : Fin 6) (hne : i₀ ≠ i₁) :
    MvPowerSeries (Fin 2) R →+* MvPowerSeries (Fin 6) R where
  toFun F s :=
    if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → s j = 0 then
      coeff (Finsupp.single 0 (s i₀) + Finsupp.single 1 (s i₁)) F
    else 0
  map_zero' := by
    refine MvPowerSeries.ext fun s ↦ ?_
    change (if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → s j = 0 then _ else 0) = _; split_ifs <;> simp
  map_one' := by
    refine MvPowerSeries.ext fun s ↦ ?_
    change (if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → s j = 0 then
      coeff (Finsupp.single 0 (s i₀) + Finsupp.single 1 (s i₁)) 1 else 0) = coeff s 1
    rw [coeff_one, coeff_one]; split_ifs <;> try rfl
    · rename_i hP hA hB; exfalso; apply hB; ext j
      by_cases hj0 : j = i₀
      · subst hj0; simpa [hne] using congrFun (congrArg DFunLike.coe hA) 0
      · by_cases hj1 : j = i₁
        · subst hj1; simpa [hne.symm] using congrFun (congrArg DFunLike.coe hA) 1
        · exact hP j hj0 hj1
    · rename_i hP hA hB; exfalso; apply hA; subst hB; ext j; fin_cases j <;> simp
    · rename_i hP hB; exfalso; apply hP; subst hB; intro j _ _; simp
  map_add' F G := by
    refine MvPowerSeries.ext fun s ↦ ?_
    change (if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → s j = 0 then
      coeff (Finsupp.single 0 (s i₀) + Finsupp.single 1 (s i₁)) (F + G) else 0) =
      (if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → s j = 0 then
        coeff (Finsupp.single 0 (s i₀) + Finsupp.single 1 (s i₁)) F else 0) +
      (if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → s j = 0 then
        coeff (Finsupp.single 0 (s i₀) + Finsupp.single 1 (s i₁)) G else 0)
    rw [map_add]; split_ifs <;> simp
  map_mul' F G := by
    refine MvPowerSeries.ext fun s ↦ ?_
    let emb : MvPowerSeries (Fin 2) R → MvPowerSeries (Fin 6) R := fun H t ↦
      if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → t j = 0 then
        coeff (Finsupp.single 0 (t i₀) + Finsupp.single 1 (t i₁)) H else 0
    change emb (F * G) s = coeff s (emb F * emb G); rw [coeff_mul]; dsimp only [emb]
    split_ifs with hs
    · rw [coeff_mul]
      refine Finset.sum_bij (fun p _ ↦
        (Finsupp.single i₀ (p.1 0) + Finsupp.single i₁ (p.1 1),
         Finsupp.single i₀ (p.2 0) + Finsupp.single i₁ (p.2 1))) ?_ ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_antidiagonal] at hp ⊢; ext j
        by_cases hj0 : j = i₀
        · subst hj0; simpa [hne] using congrFun (congrArg DFunLike.coe hp) 0
        · by_cases hj1 : j = i₁
          · subst hj1; simpa [hne.symm] using congrFun (congrArg DFunLike.coe hp) 1
          · simp [hj0, hj1, hs j hj0 hj1]
      · intro p₁ _ p₂ _ heq; have h1 := Prod.ext_iff.mp heq
        refine Prod.ext (Finsupp.ext fun j ↦ ?_) (Finsupp.ext fun j ↦ ?_) <;> fin_cases j
        · simpa [hne] using congrFun (congrArg DFunLike.coe h1.1) i₀
        · simpa [hne.symm] using congrFun (congrArg DFunLike.coe h1.1) i₁
        · simpa [hne] using congrFun (congrArg DFunLike.coe h1.2) i₀
        · simpa [hne.symm] using congrFun (congrArg DFunLike.coe h1.2) i₁
      · intro q hq; rw [Finset.mem_antidiagonal] at hq
        have hq0 : ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → q.1 j = 0 ∧ q.2 j = 0 := fun j hj0 hj1 ↦ by
          have hj := congrFun (congrArg DFunLike.coe hq) j; simp [hs j hj0 hj1] at hj; omega
        refine ⟨(Finsupp.single 0 (q.1 i₀) + Finsupp.single 1 (q.1 i₁),
                 Finsupp.single 0 (q.2 i₀) + Finsupp.single 1 (q.2 i₁)), ?_, ?_⟩
        · rw [Finset.mem_antidiagonal]; ext j; fin_cases j
          · simpa using congrFun (congrArg DFunLike.coe hq) i₀
          · simpa using congrFun (congrArg DFunLike.coe hq) i₁
        · refine Prod.ext (Finsupp.ext fun j ↦ ?_) (Finsupp.ext fun j ↦ ?_)
          · by_cases hj0 : j = i₀
            · subst hj0; simp [hne]
            · by_cases hj1 : j = i₁
              · subst hj1; simp [hne.symm]
              · simp [hj0, hj1, (hq0 j hj0 hj1).1]
          · by_cases hj0 : j = i₀
            · subst hj0; simp [hne]
            · by_cases hj1 : j = i₁
              · subst hj1; simp [hne.symm]
              · simp [hj0, hj1, (hq0 j hj0 hj1).2]
      · intro p _
        change coeff p.1 F * coeff p.2 G =
          (if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ →
            (Finsupp.single i₀ (p.1 0) + Finsupp.single i₁ (p.1 1)) j = 0 then _ else 0) *
          (if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ →
            (Finsupp.single i₀ (p.2 0) + Finsupp.single i₁ (p.2 1)) j = 0 then _ else 0)
        have h1 : ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ →
            (Finsupp.single i₀ (p.1 0) + Finsupp.single i₁ (p.1 1)) j = 0 :=
          fun j a b ↦ by simp [a, b]
        have h2 : ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ →
            (Finsupp.single i₀ (p.2 0) + Finsupp.single i₁ (p.2 1)) j = 0 :=
          fun j a b ↦ by simp [a, b]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        refine congrArg₂ (· * ·) (congrArg (fun m ↦ coeff m F) ?_) (congrArg (fun m ↦ coeff m G) ?_)
        · ext j; fin_cases j <;> simp [hne, hne.symm]
        · ext j; fin_cases j <;> simp [hne, hne.symm]
    · symm; refine Finset.sum_eq_zero fun q hq ↦ ?_; rw [Finset.mem_antidiagonal] at hq
      change (if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → q.1 j = 0 then _ else 0) *
        (if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → q.2 j = 0 then _ else 0) = 0
      by_cases hq1 : ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → q.1 j = 0
      · have hq2 : ¬ ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → q.2 j = 0 := fun hq2 ↦ hs fun j hj0 hj1 ↦ by
          have hj := congrFun (congrArg DFunLike.coe hq) j
          simp [hq1 j hj0 hj1, hq2 j hj0 hj1] at hj; exact hj.symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq1, zero_mul]

private lemma embedPair_X (R : Type*) [Semiring R] (i₀ i₁ : Fin 6) (hne : i₀ ≠ i₁) (k : Fin 2) :
    embedPair R i₀ i₁ hne (X k) = (X (if k = 0 then i₀ else i₁) : MvPowerSeries (Fin 6) R) := by
  refine MvPowerSeries.ext fun s ↦ ?_
  change (if ∀ j : Fin 6, j ≠ i₀ → j ≠ i₁ → s j = 0 then
    coeff (Finsupp.single 0 (s i₀) + Finsupp.single 1 (s i₁)) (X k) else 0) = coeff s _
  rw [X, X, coeff_monomial, coeff_monomial]
  fin_cases k <;> simp only [↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero]
  · split_ifs <;> try rfl
    · rename_i hP hA hB; exfalso; apply hB; ext j
      by_cases hj0 : j = i₀
      · subst hj0; simpa [hne] using congrFun (congrArg DFunLike.coe hA) 0
      · by_cases hj1 : j = i₁
        · subst hj1; simpa [hne.symm] using congrFun (congrArg DFunLike.coe hA) 1
        · simp [hj0, hP j hj0 hj1]
    · rename_i hP hA hB; exfalso; apply hA; subst hB; ext j; fin_cases j <;> simp [hne.symm]
    · rename_i hP hB; exfalso; apply hP; subst hB; intro j hj0 _; simp [hj0]
  · split_ifs <;> try rfl
    · rename_i hP hA hB; exfalso; apply hB; ext j
      by_cases hj0 : j = i₀
      · subst hj0; simpa [hne] using congrFun (congrArg DFunLike.coe hA) 0
      · by_cases hj1 : j = i₁
        · subst hj1; simpa [hne.symm] using congrFun (congrArg DFunLike.coe hA) 1
        · simp [hj1, hP j hj0 hj1]
    · rename_i hP hA hB; exfalso; apply hA; subst hB; ext j; fin_cases j <;> simp [hne]
    · rename_i hP hB; exfalso; apply hP; subst hB; intro j _ hj1; simp [hj1]

private noncomputable def embedLeft (R : Type*) [Semiring R] := embedPair R 0 2 (by decide)
private noncomputable def embedRight (R : Type*) [Semiring R] := embedPair R 1 3 (by decide)

private lemma embedLeft_X0 (R : Type*) [Semiring R] :
    embedLeft R (X 0) = (X 0 : MvPowerSeries (Fin 6) R) := embedPair_X R 0 2 (by decide) 0
private lemma embedLeft_X1 (R : Type*) [Semiring R] :
    embedLeft R (X 1) = (X 2 : MvPowerSeries (Fin 6) R) := embedPair_X R 0 2 (by decide) 1
private lemma embedRight_X0 (R : Type*) [Semiring R] :
    embedRight R (X 0) = (X 1 : MvPowerSeries (Fin 6) R) := embedPair_X R 1 3 (by decide) 0
private lemma embedRight_X1 (R : Type*) [Semiring R] :
    embedRight R (X 1) = (X 3 : MvPowerSeries (Fin 6) R) := embedPair_X R 1 3 (by decide) 1

private lemma coeff_embedLeft_mul_embedRight_mul_col (R : Type*) [CommSemiring R]
    (F G : MvPowerSeries (Fin 2) R) (c : ℕ) (s : Fin 6 →₀ ℕ) :
    coeff s (embedLeft R F * embedRight R G * (X 4 : MvPowerSeries (Fin 6) R) ^ c *
        (X 5 : MvPowerSeries (Fin 6) R) ^ c) =
      if s 4 = c ∧ s 5 = c then
        coeff (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 2)) F *
          coeff (Finsupp.single 0 (s 1) + Finsupp.single 1 (s 3)) G
      else 0 := by
  rw [mul_assoc (embedLeft R F * embedRight R G), X, X, monomial_pow, monomial_pow,
    monomial_mul_monomial, one_pow, one_mul, coeff_mul_monomial, mul_one]
  split_ifs <;> try rfl
  · rename_i hle h45
    let t := s - (c • Finsupp.single (4 : Fin 6) 1 + c • Finsupp.single (5 : Fin 6) 1)
    have ht : t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = s 2 ∧ t 3 = s 3 ∧ t 4 = 0 ∧ t 5 = 0 :=
      ⟨by simp [t], by simp [t], by simp [t], by simp [t], by simp [t, h45.1], by simp [t, h45.2]⟩
    rw [coeff_mul]
    let qL : Fin 6 →₀ ℕ := Finsupp.single 0 (t 0) + Finsupp.single 2 (t 2)
    let qR : Fin 6 →₀ ℕ := Finsupp.single 1 (t 1) + Finsupp.single 3 (t 3)
    have hsum : (qL, qR) ∈ Finset.antidiagonal t := by
      rw [Finset.mem_antidiagonal]; ext j; fin_cases j <;> simp [qL, qR, ht.2.2.2.2.1, ht.2.2.2.2.2]
    rw [Finset.sum_eq_single (qL, qR) (fun q hq hne ↦ ?_) (fun h ↦ absurd hsum h)]
    · have hL : coeff qL (embedLeft R F) =
          coeff (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 2)) F := by
        change (if ∀ j : Fin 6, j ≠ 0 → j ≠ 2 → qL j = 0 then _ else 0) = _
        have hqL : ∀ j : Fin 6, j ≠ 0 → j ≠ 2 → qL j = 0 := fun j a b ↦ by
          fin_cases j <;> simp [qL] at a b ⊢
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hqL h]; simp [qL, ht.1, ht.2.2.1]
      have hR : coeff qR (embedRight R G) =
          coeff (Finsupp.single 0 (s 1) + Finsupp.single 1 (s 3)) G := by
        change (if ∀ j : Fin 6, j ≠ 1 → j ≠ 3 → qR j = 0 then _ else 0) = _
        have hqR : ∀ j : Fin 6, j ≠ 1 → j ≠ 3 → qR j = 0 := fun j a b ↦ by
          fin_cases j <;> simp [qR] at a b ⊢
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hqR h]; simp [qR, ht.2.1, ht.2.2.2.1]
      rw [hL, hR]
    · rw [Finset.mem_antidiagonal] at hq
      by_cases hcL : ∀ j : Fin 6, j ≠ 0 → j ≠ 2 → q.1 j = 0
      · by_cases hcR : ∀ j : Fin 6, j ≠ 1 → j ≠ 3 → q.2 j = 0
        · exfalso; apply hne
          refine Prod.ext (Finsupp.ext fun j ↦ ?_) (Finsupp.ext fun j ↦ ?_)
          · fin_cases j
            · simpa [qL, hcR 0 (by decide) (by decide)] using congrFun (congrArg DFunLike.coe hq) 0
            · simp [qL, hcL 1 (by decide) (by decide)]
            · simpa [qL, hcR 2 (by decide) (by decide)] using congrFun (congrArg DFunLike.coe hq) 2
            · simp [qL, hcL 3 (by decide) (by decide)]
            · simp [qL, hcL 4 (by decide) (by decide)]
            · simp [qL, hcL 5 (by decide) (by decide)]
          · fin_cases j
            · simp [qR, hcR 0 (by decide) (by decide)]
            · simpa [qR, hcL 1 (by decide) (by decide)] using congrFun (congrArg DFunLike.coe hq) 1
            · simp [qR, hcR 2 (by decide) (by decide)]
            · simpa [qR, hcL 3 (by decide) (by decide)] using congrFun (congrArg DFunLike.coe hq) 3
            · simp [qR, hcR 4 (by decide) (by decide)]
            · simp [qR, hcR 5 (by decide) (by decide)]
        · have h0 : coeff q.2 (embedRight R G) = 0 := by
            change (if ∀ j : Fin 6, j ≠ 1 → j ≠ 3 → q.2 j = 0 then _ else 0) = 0
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hcR
          rw [h0, mul_zero]
      · have h0 : coeff q.1 (embedLeft R F) = 0 := by
          change (if ∀ j : Fin 6, j ≠ 0 → j ≠ 2 → q.1 j = 0 then _ else 0) = 0
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hcL
        rw [h0, zero_mul]
  · rename_i hle h45
    have hc4 : c ≤ s 4 := by simpa using hle (4 : Fin 6)
    have hc5 : c ≤ s 5 := by simpa using hle (5 : Fin 6)
    let t := s - (c • Finsupp.single (4 : Fin 6) 1 + c • Finsupp.single (5 : Fin 6) 1)
    have ht45 : ¬ (t 4 = 0 ∧ t 5 = 0) := fun ⟨h4, h5⟩ ↦ by
      apply h45; simp [t] at h4 h5; exact ⟨by omega, by omega⟩
    rw [coeff_mul]; refine Finset.sum_eq_zero fun q hq ↦ ?_; rw [Finset.mem_antidiagonal] at hq
    by_cases hq1 : q.1 4 = 0 ∧ q.1 5 = 0
    · have hq2 : ¬ (q.2 4 = 0 ∧ q.2 5 = 0) := fun hq2 ↦ ht45 <| by
        have h4 := congrFun (congrArg DFunLike.coe hq) 4
        have h5 := congrFun (congrArg DFunLike.coe hq) 5
        simp [hq1, hq2] at h4 h5; exact ⟨by omega, by omega⟩
      have h0 : coeff q.2 (embedRight R G) = 0 := by
        change (if ∀ j : Fin 6, j ≠ 1 → j ≠ 3 → q.2 j = 0 then _ else 0) = 0
        exact ite_eq_right_iff.mpr fun h ↦
          absurd ⟨h 4 (by decide) (by decide), h 5 (by decide) (by decide)⟩ hq2
      rw [h0, mul_zero]
    · have h0 : coeff q.1 (embedLeft R F) = 0 := by
        change (if ∀ j : Fin 6, j ≠ 0 → j ≠ 2 → q.1 j = 0 then _ else 0) = 0
        exact ite_eq_right_iff.mpr fun h ↦
          absurd ⟨h 4 (by decide) (by decide), h 5 (by decide) (by decide)⟩ hq1
      rw [h0, zero_mul]
  · rename_i hle h45; exfalso; apply hle; intro j; fin_cases j <;> simp [h45.1, h45.2]

private lemma secondBijection_compat {r n : ℕ} [NeZero r] (B : ColoredBipartite r n)
    {γ : ColoredPerm r n} (hγ : (secondBijection B).1.1 = γ) :
    (secondBijection B).1.2.2.IsCompatible (arLinearOrder r n) γ ∧
      (secondBijection B).1.2.1.IsCompatible (arLinearOrder r n) γ.symInv := by
  subst hγ; exact (secondBijection B).2

private lemma mkBip_eq_of_parts_eq {r n : ℕ} [NeZero r] (γ : ColoredPerm r n)
    {lam₁ lam₂ mu₁ mu₂ : PartitionLen n}
    (hlam : lam₁ = lam₂) (hmu : mu₁ = mu₂)
    (h1 : mu₁.IsCompatible (arLinearOrder r n) γ)
    (h2 : lam₁.IsCompatible (arLinearOrder r n) γ.symInv)
    (h3 : mu₂.IsCompatible (arLinearOrder r n) γ)
    (h4 : lam₂.IsCompatible (arLinearOrder r n) γ.symInv) :
    secondBijection.symm ⟨(γ, lam₁, mu₁), h1, h2⟩ =
      secondBijection.symm ⟨(γ, lam₂, mu₂), h3, h4⟩ := by
  subst hlam; subst hmu; rfl

private noncomputable def fiberPairEquivBipartite (r n : ℕ) [NeZero r] (s : Fin 6 →₀ ℕ)
    (γ : ColoredPerm r n) :
    {B : BoundedBip r n (s 0) (s 1) //
        toColoredPerm (arLinearOrder r n) B.1.bot = γ ∧
        B.1.top.maxVal = s 0 ∧ B.1.bot.maxVal = s 1 ∧
        n * B.1.top.maxVal - B.1.top.weight = s 2 ∧
        n * B.1.bot.maxVal - B.1.bot.weight = s 3} ≃
      {f₁ : {f : ColoredSeq r n // f.maxVal ≤ s 0} //
        toColoredPerm (arLinearOrder r n) f₁.1 = γ.symInv ∧ f₁.1.maxVal = s 0 ∧
          n * f₁.1.maxVal - f₁.1.weight = s 2} ×
      {f₂ : {f : ColoredSeq r n // f.maxVal ≤ s 1} //
        toColoredPerm (arLinearOrder r n) f₂.1 = γ ∧ f₂.1.maxVal = s 1 ∧
          n * f₂.1.maxVal - f₂.1.weight = s 3} where
  toFun B := by
    let O := arLinearOrder r n; let hO := isPositiveDominant_arLinearOrder r n
    let t := secondBijection B.1.1
    obtain ⟨hc2, hc1⟩ := secondBijection_compat B.1.1 B.2.1
    let f₁ := compatiblePartitionEquivFiber O hO γ.symInv ⟨t.1.2.1, hc1⟩
    let f₂ := compatiblePartitionEquivFiber O hO γ ⟨t.1.2.2, hc2⟩
    have hm1 : f₁.1.maxVal = s 0 :=
      (maxVal_compatiblePartitionEquivFiber O hO γ.symInv ⟨t.1.2.1, hc1⟩).trans B.2.2.1
    have hw1 : f₁.1.weight = B.1.1.top.weight :=
      weight_compatiblePartitionEquivFiber O hO γ.symInv ⟨t.1.2.1, hc1⟩
    have hm2 : f₂.1.maxVal = s 1 :=
      (maxVal_compatiblePartitionEquivFiber O hO γ ⟨t.1.2.2, hc2⟩).trans
        ((secondBijection_maxVal_bot B.1.1).symm.trans B.2.2.2.1)
    have hw2 : f₂.1.weight = B.1.1.bot.weight :=
      (weight_compatiblePartitionEquivFiber O hO γ ⟨t.1.2.2, hc2⟩).trans
        (secondBijection_weight_bot B.1.1).symm
    have hmw1 : n * f₁.1.maxVal - f₁.1.weight = s 2 :=
      (congrArg₂ (fun x y ↦ n * x - y) (hm1.trans B.2.2.1.symm) hw1).trans B.2.2.2.2.1
    have hmw2 : n * f₂.1.maxVal - f₂.1.weight = s 3 :=
      (congrArg₂ (fun x y ↦ n * x - y) (hm2.trans B.2.2.2.1.symm) hw2).trans B.2.2.2.2.2
    exact (⟨⟨f₁.1, hm1.le⟩, f₁.2, hm1, hmw1⟩, ⟨⟨f₂.1, hm2.le⟩, f₂.2, hm2, hmw2⟩)
  invFun p :=
    let O := arLinearOrder r n; let hO := isPositiveDominant_arLinearOrder r n
    let lam := (compatiblePartitionEquivFiber O hO γ.symInv).symm ⟨p.1.1.1, p.1.2.1⟩
    let mu := (compatiblePartitionEquivFiber O hO γ).symm ⟨p.2.1.1, p.2.2.1⟩
    let B₀ := secondBijection.symm ⟨(γ, lam.1, mu.1), mu.2, lam.2⟩
    have hsec : secondBijection B₀ = ⟨(γ, lam.1, mu.1), mu.2, lam.2⟩ :=
      secondBijection.apply_symm_apply _
    have hlam : B₀.top = lam.1 :=
      (secondBijection_top B₀).symm.trans (congrArg (fun t ↦ t.1.2.1) hsec)
    have hmax1 : lam.1.maxVal = s 0 := by
      have h := maxVal_compatiblePartitionEquivFiber O hO γ.symInv lam
      rw [(compatiblePartitionEquivFiber O hO γ.symInv).apply_symm_apply] at h
      exact h.symm.trans p.1.2.2.1
    have hwt1 : lam.1.weight = p.1.1.1.weight := by
      have h := weight_compatiblePartitionEquivFiber O hO γ.symInv lam
      rw [(compatiblePartitionEquivFiber O hO γ.symInv).apply_symm_apply] at h; exact h.symm
    have hmax2 : mu.1.maxVal = s 1 := by
      have h := maxVal_compatiblePartitionEquivFiber O hO γ mu
      rw [(compatiblePartitionEquivFiber O hO γ).apply_symm_apply] at h
      exact h.symm.trans p.2.2.2.1
    have hwt2 : mu.1.weight = p.2.1.1.weight := by
      have h := weight_compatiblePartitionEquivFiber O hO γ mu
      rw [(compatiblePartitionEquivFiber O hO γ).apply_symm_apply] at h; exact h.symm
    have hB0_top : B₀.top.maxVal = s 0 := by rw [hlam]; exact hmax1
    have hB0_bot : B₀.bot.maxVal = s 1 := by rw [secondBijection_maxVal_bot, hsec]; exact hmax2
    have hB0_w1 : n * B₀.top.maxVal - B₀.top.weight = s 2 := by
      have h1 : B₀.top.maxVal = p.1.1.1.maxVal := hB0_top.trans p.1.2.2.1.symm
      have h2 : B₀.top.weight = p.1.1.1.weight := by rw [hlam]; exact hwt1
      exact (congrArg₂ (fun x y ↦ n * x - y) h1 h2).trans p.1.2.2.2
    have hB0_w2 : n * B₀.bot.maxVal - B₀.bot.weight = s 3 := by
      have h1 : B₀.bot.maxVal = p.2.1.1.maxVal := hB0_bot.trans p.2.2.2.1.symm
      have h2 : B₀.bot.weight = p.2.1.1.weight := by
        rw [secondBijection_weight_bot, hsec]; exact hwt2
      exact (congrArg₂ (fun x y ↦ n * x - y) h1 h2).trans p.2.2.2.2
    ⟨⟨B₀, hB0_top.le, hB0_bot.le⟩,
      congrArg (fun t ↦ t.1.1) hsec, hB0_top, hB0_bot, hB0_w1, hB0_w2⟩
  left_inv B := by
    let O := arLinearOrder r n; let hO := isPositiveDominant_arLinearOrder r n
    obtain ⟨hc2, hc1⟩ := secondBijection_compat B.1.1 B.2.1
    have hlam := congrArg (fun x : {mu : PartitionLen n // _} ↦ x.1)
      ((compatiblePartitionEquivFiber O hO γ.symInv).left_inv ⟨(secondBijection B.1.1).1.2.1, hc1⟩)
    have hmu := congrArg (fun x : {mu : PartitionLen n // _} ↦ x.1)
      ((compatiblePartitionEquivFiber O hO γ).left_inv ⟨(secondBijection B.1.1).1.2.2, hc2⟩)
    apply Subtype.ext; apply Subtype.ext
    refine (mkBip_eq_of_parts_eq γ hlam hmu
      ((compatiblePartitionEquivFiber O hO γ).symm _).2
      ((compatiblePartitionEquivFiber O hO γ.symInv).symm _).2 hc2 hc1).trans ?_
    have hB1 : B.1.1 = secondBijection.symm (secondBijection B.1.1) :=
      (secondBijection.symm_apply_apply B.1.1).symm
    conv_rhs => rw [hB1]
    congr 1
    apply Subtype.ext
    exact Prod.ext B.2.1.symm (Prod.ext rfl rfl)
  right_inv p := by
    let O := arLinearOrder r n; let hO := isPositiveDominant_arLinearOrder r n
    let lam := (compatiblePartitionEquivFiber O hO γ.symInv).symm ⟨p.1.1.1, p.1.2.1⟩
    let mu := (compatiblePartitionEquivFiber O hO γ).symm ⟨p.2.1.1, p.2.2.1⟩
    let B₀ := secondBijection.symm ⟨(γ, lam.1, mu.1), mu.2, lam.2⟩
    have hsec : secondBijection B₀ = ⟨(γ, lam.1, mu.1), mu.2, lam.2⟩ :=
      secondBijection.apply_symm_apply _
    have hlam_eq : (secondBijection B₀).1.2.1 = lam.1 := congrArg (fun t ↦ t.1.2.1) hsec
    have hmu_eq : (secondBijection B₀).1.2.2 = mu.1 := congrArg (fun t ↦ t.1.2.2) hsec
    have hp1 := (compatiblePartitionEquivFiber O hO γ.symInv).apply_symm_apply ⟨p.1.1.1, p.1.2.1⟩
    have hp2 := (compatiblePartitionEquivFiber O hO γ).apply_symm_apply ⟨p.2.1.1, p.2.2.1⟩
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext (Subtype.ext ?_))
    · have h1 : ∀ hc, (compatiblePartitionEquivFiber O hO γ.symInv
          ⟨(secondBijection B₀).1.2.1, hc⟩).1 =
            (compatiblePartitionEquivFiber O hO γ.symInv lam).1 := fun hc ↦
        congrArg (fun x ↦ (compatiblePartitionEquivFiber O hO γ.symInv x).1)
          (Subtype.ext hlam_eq : (⟨(secondBijection B₀).1.2.1, hc⟩ :
            {mu : PartitionLen n // mu.IsCompatible O γ.symInv}) = lam)
      exact (h1 _).trans (congrArg (fun x ↦ x.1) hp1)
    · have h2 : ∀ hc, (compatiblePartitionEquivFiber O hO γ
          ⟨(secondBijection B₀).1.2.2, hc⟩).1 =
            (compatiblePartitionEquivFiber O hO γ mu).1 := fun hc ↦
        congrArg (fun x ↦ (compatiblePartitionEquivFiber O hO γ x).1)
          (Subtype.ext hmu_eq : (⟨(secondBijection B₀).1.2.2, hc⟩ :
            {mu : PartitionLen n // mu.IsCompatible O γ}) = mu)
      exact (h2 _).trans (congrArg (fun x ↦ x.1) hp2)

private lemma bipartiteGenSeries_eq_sum_fiberSeries (R : Type*) [CommSemiring R] (r n : ℕ)
    [NeZero r] :
    bipartiteGenSeries R r n =
      ∑ γ : ColoredPerm r n,
        embedLeft R (fiberSeries R (arLinearOrder r n) γ.symInv) *
          embedRight R (fiberSeries R (arLinearOrder r n) γ) *
          (X 4 : MvPowerSeries (Fin 6) R) ^ γ.colWeight *
          (X 5 : MvPowerSeries (Fin 6) R) ^ γ.colWeight := by
  let O := arLinearOrder r n
  refine MvPowerSeries.ext fun s ↦ ?_
  rw [map_sum]; simp_rw [coeff_embedLeft_mul_embedRight_mul_col]
  by_cases hs45 : s 4 = s 5
  · have hsum : (∑ γ : ColoredPerm r n,
        if s 4 = γ.colWeight ∧ s 5 = γ.colWeight then
          coeff (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 2)) (fiberSeries R O γ.symInv) *
            coeff (Finsupp.single 0 (s 1) + Finsupp.single 1 (s 3)) (fiberSeries R O γ)
        else 0) =
        ∑ γ ∈ Finset.univ.filter (fun γ : ColoredPerm r n ↦ γ.colWeight = s 4),
          ((Fintype.card {B : BoundedBip r n (s 0) (s 1) //
              toColoredPerm O B.1.bot = γ ∧ B.1.top.maxVal = s 0 ∧ B.1.bot.maxVal = s 1 ∧
              n * B.1.top.maxVal - B.1.top.weight = s 2 ∧
              n * B.1.bot.maxVal - B.1.bot.weight = s 3} : ℕ) : R) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext γ; simp [hs45, eq_comm]) fun γ _ ↦ ?_
      let u02 : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 2)
      let u13 : Fin 2 →₀ ℕ := Finsupp.single 0 (s 1) + Finsupp.single 1 (s 3)
      have hs02_0 : u02 0 = s 0 := by simp [u02]
      have hs02_1 : u02 1 = s 2 := by simp [u02]
      have hs13_0 : u13 0 = s 1 := by simp [u13]
      have hs13_1 : u13 1 = s 3 := by simp [u13]
      rw [Fintype.card_congr (fiberPairEquivBipartite r n s γ), Fintype.card_prod, Nat.cast_mul,
        coeff_fiberSeries, coeff_fiberSeries, hs02_0, hs02_1, hs13_0, hs13_1,
        Fintype.card_subtype, Fintype.card_subtype]
    rw [hsum, ← Nat.cast_sum]
    change ((Finset.univ.filter fun B : BoundedBip r n (s 0) (s 1) ↦
      B.1.top.maxVal = s 0 ∧ B.1.bot.maxVal = s 1 ∧
        n * B.1.top.maxVal - B.1.top.weight = s 2 ∧
        n * B.1.bot.maxVal - B.1.bot.weight = s 3 ∧
        B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5).card : R) = _
    congr 1; simp_rw [Fintype.card_subtype]; rw [← Finset.card_sigma]
    refine Finset.card_bij
      (t := (Finset.univ.filter fun γ : ColoredPerm r n ↦ γ.colWeight = s 4).sigma fun γ ↦
        Finset.univ.filter fun B : BoundedBip r n (s 0) (s 1) ↦
          toColoredPerm O B.1.bot = γ ∧ B.1.top.maxVal = s 0 ∧ B.1.bot.maxVal = s 1 ∧
            n * B.1.top.maxVal - B.1.top.weight = s 2 ∧
            n * B.1.bot.maxVal - B.1.bot.weight = s 3)
      (fun B _ ↦ ⟨toColoredPerm O B.1.bot, B⟩) ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      refine ⟨?_, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
      rw [colWeight_toColoredPerm]; exact hB.2.2.2.2.1
    · intro _ _ _ _ h
      exact Subtype.ext (congrArg (fun x : Σ _ : ColoredPerm r n, BoundedBip r n (s 0) (s 1) ↦
        x.2.1) h)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hcol, hγ, hm0, hm1, hw0, hw1⟩ := hp
      refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0, hm1, hw0, hw1, ?_, ?_⟩, ?_⟩
      · rw [← colWeight_toColoredPerm O p.2.1.bot, hγ]; exact hcol
      · rw [← colWeight_toColoredPerm O p.2.1.bot, hγ, ← hs45]; exact hcol
      · exact Sigma.ext hγ (heq_of_eq rfl)
  · change ((Finset.univ.filter fun B : BoundedBip r n (s 0) (s 1) ↦
      B.1.top.maxVal = s 0 ∧ B.1.bot.maxVal = s 1 ∧
        n * B.1.top.maxVal - B.1.top.weight = s 2 ∧
        n * B.1.bot.maxVal - B.1.bot.weight = s 3 ∧
        B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5).card : R) = _
    have h0 : (Finset.univ.filter fun B : BoundedBip r n (s 0) (s 1) ↦
      B.1.top.maxVal = s 0 ∧ B.1.bot.maxVal = s 1 ∧
        n * B.1.top.maxVal - B.1.top.weight = s 2 ∧
        n * B.1.bot.maxVal - B.1.bot.weight = s 3 ∧
        B.1.bot.colWeight = s 4 ∧ B.1.bot.colWeight = s 5).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ _ h; exact hs45 (h.2.2.2.2.1.symm.trans h.2.2.2.2.2)
    rw [h0, Nat.cast_zero, Finset.sum_eq_zero]
    intro γ _; rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2.symm) hs45]

/-- Theorem 4.5: cleared-denominator six-variate generating identity for
$(\mathrm{des}(\gamma), \mathrm{des}(\gamma^{-1}), \mathrm{maj}(\gamma),
\mathrm{maj}(\gamma^{-1}), \mathrm{col}(\gamma), \mathrm{col}(\gamma^{-1}))$ on
$\mathfrak{G}(r, n)$ under the Adin--Roichman ordering in `MvPowerSeries (Fin 6) R`
(`t₁ = X 0`, `t₂ = X 1`, `q₁ = X 2`, `q₂ = X 3`, `a = X 4`, `b = X 5`). -/
theorem six_variate_identity (R : Type*) [CommRing R] (r n : ℕ) [NeZero r] :
    (∑ γ : ColoredPerm r n,
      (X 0 : MvPowerSeries (Fin 6) R) ^ des (arLinearOrder r n) γ *
        X 1 ^ des (arLinearOrder r n) γ.symInv *
        X 2 ^ maj (arLinearOrder r n) γ *
        X 3 ^ maj (arLinearOrder r n) γ.symInv *
        X 4 ^ γ.colWeight *
        X 5 ^ γ.symInv.colWeight) =
      (∏ i ∈ Finset.range (n + 1),
        (1 - (X 0 : MvPowerSeries (Fin 6) R) * X 2 ^ i) *
          (1 - (X 1 : MvPowerSeries (Fin 6) R) * X 3 ^ i)) *
        boundedBipartiteGenSeries R r n := by
  let O := arLinearOrder r n; let hO := isPositiveDominant_arLinearOrder r n
  let P₁ : MvPowerSeries (Fin 2) R := ∏ i ∈ Finset.range n, (1 - X 0 * X 1 ^ i)
  have hprod_split :
      (∏ i ∈ Finset.range (n + 1),
        (1 - (X 0 : MvPowerSeries (Fin 6) R) * X 2 ^ i) *
          (1 - (X 1 : MvPowerSeries (Fin 6) R) * X 3 ^ i)) =
      (embedLeft R P₁ * embedRight R P₁) *
      ((1 - (X 0 : MvPowerSeries (Fin 6) R) * X 2 ^ n) *
        (1 - (X 1 : MvPowerSeries (Fin 6) R) * X 3 ^ n)) := by
    rw [Finset.prod_range_succ, Finset.prod_mul_distrib]
    dsimp only [P₁]; rw [map_prod, map_prod]
    simp only [map_sub, map_one, map_mul, map_pow, embedLeft_X0, embedLeft_X1,
      embedRight_X0, embedRight_X1]
  have hterm : ∀ γ : ColoredPerm r n,
      (embedLeft R P₁ * embedRight R P₁) *
      (embedLeft R (fiberSeries R O γ.symInv) * embedRight R (fiberSeries R O γ) *
        (X 4 : MvPowerSeries (Fin 6) R) ^ γ.colWeight *
        (X 5 : MvPowerSeries (Fin 6) R) ^ γ.colWeight) =
      (X 0 : MvPowerSeries (Fin 6) R) ^ des O γ.symInv *
        X 1 ^ des O γ * X 2 ^ maj O γ.symInv * X 3 ^ maj O γ *
        X 4 ^ γ.symInv.colWeight * X 5 ^ γ.colWeight := by
    intro γ
    have h1 : embedLeft R (fiberSeries R O γ.symInv) * embedLeft R P₁ =
        (X 0 : MvPowerSeries (Fin 6) R) ^ des O γ.symInv * X 2 ^ maj O γ.symInv := by
      rw [← map_mul, fiberSeries_mul_prod_one_sub R hO γ.symInv, map_mul, map_pow, map_pow,
        embedLeft_X0, embedLeft_X1]
    have h2 : embedRight R (fiberSeries R O γ) * embedRight R P₁ =
        (X 1 : MvPowerSeries (Fin 6) R) ^ des O γ * X 3 ^ maj O γ := by
      rw [← map_mul, fiberSeries_mul_prod_one_sub R hO γ, map_mul, map_pow, map_pow,
        embedRight_X0, embedRight_X1]
    calc
      (embedLeft R P₁ * embedRight R P₁) *
        (embedLeft R (fiberSeries R O γ.symInv) * embedRight R (fiberSeries R O γ) *
          (X 4 : MvPowerSeries (Fin 6) R) ^ γ.colWeight *
          (X 5 : MvPowerSeries (Fin 6) R) ^ γ.colWeight)
          = (embedLeft R (fiberSeries R O γ.symInv) * embedLeft R P₁) *
            (embedRight R (fiberSeries R O γ) * embedRight R P₁) *
            X 4 ^ γ.colWeight * X 5 ^ γ.colWeight := by ring
      _ = ((X 0 : MvPowerSeries (Fin 6) R) ^ des O γ.symInv * X 2 ^ maj O γ.symInv) *
            (X 1 ^ des O γ * X 3 ^ maj O γ) *
            X 4 ^ γ.colWeight * X 5 ^ γ.colWeight := by rw [h1, h2]
      _ = (X 0 : MvPowerSeries (Fin 6) R) ^ des O γ.symInv *
            X 1 ^ des O γ * X 2 ^ maj O γ.symInv * X 3 ^ maj O γ *
            X 4 ^ γ.symInv.colWeight * X 5 ^ γ.colWeight := by rw [colWeight_symInv]; ring
  calc
    (∑ γ : ColoredPerm r n,
      (X 0 : MvPowerSeries (Fin 6) R) ^ des (arLinearOrder r n) γ *
        X 1 ^ des (arLinearOrder r n) γ.symInv * X 2 ^ maj (arLinearOrder r n) γ *
        X 3 ^ maj (arLinearOrder r n) γ.symInv * X 4 ^ γ.colWeight * X 5 ^ γ.symInv.colWeight)
        = ∑ γ : ColoredPerm r n,
            (X 0 : MvPowerSeries (Fin 6) R) ^ des O γ.symInv *
              X 1 ^ des O γ * X 2 ^ maj O γ.symInv * X 3 ^ maj O γ *
              X 4 ^ γ.symInv.colWeight * X 5 ^ γ.colWeight := by
          dsimp only [O]
          refine Fintype.sum_equiv (ColoredPerm.symInvEquiv r n) _ _ fun γ ↦ ?_
          simp only [ColoredPerm.symInvEquiv_apply, ColoredPerm.symInv_symInv]
    _ = ∑ γ : ColoredPerm r n,
          (embedLeft R P₁ * embedRight R P₁) *
            (embedLeft R (fiberSeries R O γ.symInv) * embedRight R (fiberSeries R O γ) *
              X 4 ^ γ.colWeight * X 5 ^ γ.colWeight) := by simp_rw [hterm]
    _ = (embedLeft R P₁ * embedRight R P₁) * bipartiteGenSeries R r n := by
          rw [bipartiteGenSeries_eq_sum_fiberSeries, Finset.mul_sum]
    _ = (embedLeft R P₁ * embedRight R P₁) *
          (boundedBipartiteGenSeries R r n *
            (1 - X 0 * X 2 ^ n) * (1 - X 1 * X 3 ^ n)) := by
          rw [boundedBipartiteGenSeries_mul_one_sub]
    _ = ((embedLeft R P₁ * embedRight R P₁) *
          ((1 - X 0 * X 2 ^ n) * (1 - X 1 * X 3 ^ n))) *
          boundedBipartiteGenSeries R r n := by ring
    _ = (∏ i ∈ Finset.range (n + 1),
          (1 - (X 0 : MvPowerSeries (Fin 6) R) * X 2 ^ i) *
            (1 - (X 1 : MvPowerSeries (Fin 6) R) * X 3 ^ i)) *
          boundedBipartiteGenSeries R r n := by rw [← hprod_split]

/-- $r = 1$ Garsia--Gessel specialization of Theorem 4.5 on $S_n$:
$\sum_{\pi \in S_n} t_1^{\mathrm{des}(\pi)} t_2^{\mathrm{des}(\pi^{-1})}
q_1^{\mathrm{maj}(\pi)} q_2^{\mathrm{maj}(\pi^{-1})}$ equals
$\prod_{i = 0}^n (1 - t_1 q_1^i)(1 - t_2 q_2^i) \cdot
\mathrm{boundedBipartiteGenSeries}\ R\ 1\ n$. -/
theorem six_variate_identity_one (R : Type*) [CommRing R] (n : ℕ) :
    (∑ π : Equiv.Perm (Fin n),
      (X 0 : MvPowerSeries (Fin 6) R) ^ π.descentCount *
        X 1 ^ π⁻¹.descentCount * X 2 ^ π.majorIndex * X 3 ^ π⁻¹.majorIndex) =
      (∏ i ∈ Finset.range (n + 1),
        (1 - (X 0 : MvPowerSeries (Fin 6) R) * X 2 ^ i) *
          (1 - (X 1 : MvPowerSeries (Fin 6) R) * X 3 ^ i)) *
        boundedBipartiteGenSeries R 1 n := by
  rw [← six_variate_identity R 1 n]
  let e : ColoredPerm 1 n ≃ Equiv.Perm (Fin n) :=
    ⟨fun γ ↦ γ.perm, fun π ↦ ⟨π, fun _ ↦ 0⟩, fun γ ↦ by
      ext i
      · rfl
      · exact (Fin.val_eq_zero (γ.colorVec i)).symm, fun _ ↦ rfl⟩
  refine Fintype.sum_equiv e.symm _ _ fun π ↦ ?_
  have hO := isPositiveDominant_arLinearOrder 1 n
  have hcol1 : (e.symm π).colWeight = 0 := by
    rw [ColoredPerm.colWeight_def]; simp [Fin.val_eq_zero]
  have hcol2 : (e.symm π).symInv.colWeight = 0 := by rw [colWeight_symInv, hcol1]
  rw [des_one_eq_descentCount hO (e.symm π), des_one_eq_descentCount hO (e.symm π).symInv,
    maj_one_eq_majorIndex hO (e.symm π), maj_one_eq_majorIndex hO (e.symm π).symInv, hcol1, hcol2]
  simp [e]

end SixVariateSeries

/-- Remark 4.6: for $r = 3, n = 4$ and $g = (1, 1, 1, 1) \in \mathscr{P}_4$,
the unique bottom sequence $f \in \mathbb{N}_0^{3, 4}$ with value multiset $\{2, 2, 2, 2\}$ and
color multiset $\{2, 2, 1, 1\}$ forming an element of $\mathfrak{B}(3, 4)$ is
$f = (2^2, 2^2, 2^1, 2^1)$, whereas all six permutations of $(2^2, 2^2, 2^1, 2^1)$ yield the same
sorted partition $(2, 2, 2, 2)$. -/
theorem remark_4_6_witness :
    let g : PartitionLen 4 := ⟨![1, 1, 1, 1], by decide⟩
    let f₀ : ColoredSeq 3 4 :=
      ![⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, ⟨2, 1, by decide⟩, ⟨2, 1, by decide⟩]
    let f₁ : ColoredSeq 3 4 :=
      ![⟨2, 2, by decide⟩, ⟨2, 1, by decide⟩, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩]
    let f₂ : ColoredSeq 3 4 :=
      ![⟨2, 2, by decide⟩, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨2, 1, by decide⟩]
    let f₃ : ColoredSeq 3 4 :=
      ![⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩]
    let f₄ : ColoredSeq 3 4 :=
      ![⟨2, 1, by decide⟩, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩]
    let f₅ : ColoredSeq 3 4 :=
      ![⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨2, 2, by decide⟩, ⟨2, 1, by decide⟩]
    IsColoredBipartite 3 4 g f₀ ∧
      ¬ IsColoredBipartite 3 4 g f₁ ∧ ¬ IsColoredBipartite 3 4 g f₂ ∧
      ¬ IsColoredBipartite 3 4 g f₃ ∧ ¬ IsColoredBipartite 3 4 g f₄ ∧
      ¬ IsColoredBipartite 3 4 g f₅ ∧
      (∀ f : ColoredSeq 3 4,
        (∀ i : Fin 4, (f i).val = 2) →
        (Finset.univ.filter fun i : Fin 4 ↦ (f i).color = 2).card = 2 →
        (Finset.univ.filter fun i : Fin 4 ↦ (f i).color = 1).card = 2 →
        (IsColoredBipartite 3 4 g f ↔ f = f₀)) := by
  intro g f₀ f₁ f₂ f₃ f₄ f₅
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun f hval hc2 hc1 ↦ ?_⟩
  refine ⟨fun hB ↦ ?_, by rintro rfl; decide⟩
  have hle : ∀ i : Fin 3, (f i.succ).color.val ≤ (f i.castSucc).color.val := fun i ↦ by
    have hstep := hB.1 i
    have hg : g.parts ⟨i.val, by omega⟩ = g.parts ⟨i.val + 1, by omega⟩ := by fin_cases i <;> rfl
    rcases hstep with hlt | ⟨_, hord⟩
    · omega
    · rw [arColoredNatOrder_le_iff] at hord
      rcases hord with hclt | ⟨hceq, _⟩
      · exact hclt.le
      · exact (congrArg Fin.val hceq).symm.le
  set c0 := (f 0).color.val; set c1 := (f 1).color.val
  set c2 := (f 2).color.val; set c3 := (f 3).color.val
  have h01 : c1 ≤ c0 := hle 0; have h12 : c2 ≤ c1 := hle 1; have h23 : c3 ≤ c2 := hle 2
  have hc0_lt : c0 < 3 := (f 0).color.isLt
  obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun i : Fin 4 ↦ (f i).color = 2).card)
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun i : Fin 4 ↦ (f i).color = 1).card)
  have hi₂_eq : (f i₂).color.val = 2 := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
  have hi₁_eq : (f i₁).color.val = 1 := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
  have hf0_c : c0 = 2 := by
    fin_cases i₂
    · exact hi₂_eq
    · have : c1 = 2 := hi₂_eq; omega
    · have : c2 = 2 := hi₂_eq; omega
    · have : c3 = 2 := hi₂_eq; omega
  have hf3_c : c3 = 1 := by
    have hle1 : c3 ≤ 1 := by
      fin_cases i₁
      · have : c0 = 1 := hi₁_eq; omega
      · have : c1 = 1 := hi₁_eq; omega
      · have : c2 = 1 := hi₁_eq; omega
      · exact hi₁_eq.le
    by_contra hne1
    have hc3_0 : c3 = 0 := by omega
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin 4 ↦ (f i).color = 2)
        (Finset.univ.filter fun i : Fin 4 ↦ (f i).color = 1) :=
      Finset.disjoint_filter.mpr fun i _ h2 h1 ↦ by rw [h2] at h1; cases h1
    have hsub : (Finset.univ.filter fun i : Fin 4 ↦ (f i).color = 2) ∪
        (Finset.univ.filter fun i : Fin 4 ↦ (f i).color = 1) ⊆ Finset.univ.erase 3 := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq] at hi ⊢
      refine ⟨?_, trivial⟩
      rintro rfl
      rcases hi with h2 | h1
      · have : c3 = 2 := congrArg Fin.val h2; omega
      · have : c3 = 1 := congrArg Fin.val h1; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hc2, hc1, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin] at hcard
    omega
  have hrest : c1 = 2 ∧ c2 = 1 := by
    by_cases h1 : c1 = 2
    · refine ⟨h1, ?_⟩
      by_cases h2 : c2 = 2
      · exfalso
        have hall2 : (Finset.univ.filter fun i : Fin 4 ↦ (f i).color = 2) = {0, 1, 2} := by
          ext j; fin_cases j <;> simp [Fin.ext_iff, c0, c1, c2, c3] at * <;> omega
        rw [hall2] at hc2; revert hc2; decide
      · omega
    · exfalso
      have hnone2 : (Finset.univ.filter fun i : Fin 4 ↦ (f i).color = 2) = {0} := by
        ext j; fin_cases j <;> simp [Fin.ext_iff, c0, c1, c2, c3] at * <;> omega
      rw [hnone2] at hc2; revert hc2; decide
  ext i
  · fin_cases i <;> simp [f₀, hval]
  · fin_cases i <;> simp [f₀, c0, c1, c2, c3] at * <;> omega

end Papers.arxiv_2408_13941
