module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2401_10497.RadicalSummatoryBasic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Saddle-Point Upper Bound for the Radical Quotient Sum via Rankin's Trick

This module establishes the asymptotic upper bound
$$\limsup_{x \to \infty}
  \frac{\log\bigl(\sum_{m \le x} m / \mathrm{rad}(m) / x\bigr)}
       {\sqrt{8 \log x / \log \log x}} \le 1$$
by applying Rankin's trick with $\sigma = \sqrt{2 / (\log x \log \log x)}$ and splitting the
Euler product over primes up to $x$ at $z = (\sigma (\log(1/\sigma))^2)^{-1}$ and
$t_1 = \exp(1/\sigma)$.

## Main declarations

- `Nat.eventually_log_sumDivRadical_div_le`: for every $\varepsilon > 0$, eventually
  $\log(\mathrm{sumDivRadical}(x) / x) / \sqrt{8 \log x / \log \log x} \le 1 + \varepsilon$.

## Source correspondence

Upper-bound half of `\label{advancedthm}` in Section 4 of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset UniqueFactorizationMonoid
open scoped Nat Topology

namespace Papers.arxiv_2401_10497



private lemma Nat.sumDivRadical_div_le_rankin (x : ℕ) (hx : 1 ≤ x) {σ : ℝ} (hσ : 0 ≤ σ) :
    sumDivRadical x / (x : ℝ) ≤
      (x : ℝ) ^ σ *
        ∑ m ∈ Finset.Icc 1 x,
          1 / (((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) * (m : ℝ) ^ σ) := by
  rw [sumDivRadical_def, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.1
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hrad_pos : (0 : ℝ) < ((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.radical_pos m)
  have hmx : (m : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hm.2
  have hrpow : (m : ℝ) ^ σ ≤ (x : ℝ) ^ σ := Real.rpow_le_rpow hm_pos.le hmx hσ
  have hmσ_pos : 0 < (m : ℝ) ^ σ := Real.rpow_pos_of_pos hm_pos σ
  have h1 : (m : ℝ) / ((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) / (x : ℝ) ≤
      1 / ((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) := by
    rw [div_div, div_le_div_iff₀ (mul_pos hrad_pos hx_pos) hrad_pos]
    nlinarith
  have h2 : 1 / ((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) ≤
      (x : ℝ) ^ σ * (1 / (((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) * (m : ℝ) ^ σ)) := by
    rw [mul_one_div, le_div_iff₀ (mul_pos hrad_pos hmσ_pos)]
    calc (1 / ((UniqueFactorizationMonoid.radical m : ℕ) : ℝ)) *
            (((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) * (m : ℝ) ^ σ)
        = (m : ℝ) ^ σ := by field_simp
      _ ≤ (x : ℝ) ^ σ := hrpow
  exact h1.trans h2

private lemma Nat.sum_inv_radical_mul_rpow_le_prod_sum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (H : ℕ) (σ : ℝ) :
    ∑ m ∈ (Finset.Icc 1 H).filter (fun m ↦ m.primeFactors ⊆ P),
        1 / (((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) * (m : ℝ) ^ σ) ≤
      ∏ p ∈ P,
        (1 + ∑ k ∈ Finset.Icc 1 H, 1 / ((p : ℝ) * ((p : ℝ) ^ σ) ^ k)) := by
  classical
  induction P using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 H).filter (fun m ↦ m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty, Nat.primeFactors_eq_empty] at hm
      rcases hm.2 with rfl | rfl
      · omega
      · simp
    calc ∑ m ∈ (Finset.Icc 1 H).filter (fun m ↦ m.primeFactors ⊆ ∅),
            1 / (((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) * (m : ℝ) ^ σ)
        ≤ ∑ m ∈ ({1} : Finset ℕ),
            1 / (((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) * (m : ℝ) ^ σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 1 := by simp
  | insert q P hqP ih =>
    have hq : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqP]
    let S := fun Q : Finset ℕ ↦ (Finset.Icc 1 H).filter (fun m ↦ m.primeFactors ⊆ Q)
    let g : ℕ → ℝ := fun m ↦
      1 / (((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) * (m : ℝ) ^ σ)
    let w : ℕ → ℝ := fun k ↦
      if k = 0 then 1 else 1 / ((q : ℝ) * ((q : ℝ) ^ σ) ^ k)
    let f : ℕ → ℕ × ℕ := fun m ↦ (m.factorization q, ordCompl[q] m)
    have hf_inj : Set.InjOn f (S (insert q P)) := by
      intro m₁ _ m₂ _ hfm
      calc m₁ = q ^ (f m₁).1 * (f m₁).2 := (Nat.ordProj_mul_ordCompl_eq_self m₁ q).symm
        _ = q ^ (f m₂).1 * (f m₂).2 := by rw [hfm]
        _ = m₂ := Nat.ordProj_mul_ordCompl_eq_self m₂ q
    have hf_sub : (S (insert q P)).image f ⊆ Finset.range (H + 1) ×ˢ S P := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · have hlt : m.factorization q < m :=
          (Nat.lt_pow_self hq.one_lt).trans_le (Nat.le_of_dvd hm.1.1 (Nat.ordProj_dvd m q))
        exact Nat.lt_succ_of_le (hlt.le.trans hm.1.2)
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.ordCompl_pos q hm0).ne'
      · exact (Nat.div_le_self m _).trans hm.1.2
      · intro p hp
        have hpdvd : p ∣ ordCompl[q] m := Nat.dvd_of_mem_primeFactors hp
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_m : p ∈ m.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_pr, hpdvd.trans (Nat.ordCompl_dvd m q), hm0⟩
        rcases Finset.mem_insert.mp (hm.2 hp_m) with rfl | hpP
        · exact False.elim (Nat.not_dvd_ordCompl hq hm0 hpdvd)
        · exact hpP
    have hg_mul : ∀ m ∈ S (insert q P), g m = w (f m).1 * g (f m).2 := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      have hnot_dvd : ¬ q ∣ (f m).2 := Nat.not_dvd_ordCompl hq hm0
      have hcop : Nat.Coprime (q ^ (f m).1) (f m).2 :=
        (hq.coprime_iff_not_dvd.mpr hnot_dvd).pow_left (f m).1
      have hm_eq : m = q ^ (f m).1 * (f m).2 := (Nat.ordProj_mul_ordCompl_eq_self m q).symm
      by_cases hk0 : (f m).1 = 0
      · have hm_eq' : m = (f m).2 := by
          conv_lhs => rw [hm_eq]
          rw [hk0, pow_zero, one_mul]
        dsimp only [g, w]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk0)), one_mul]
        exact congrArg
          (fun k : ℕ ↦
            1 / (((UniqueFactorizationMonoid.radical k : ℕ) : ℝ) * (k : ℝ) ^ σ))
          hm_eq'
      · have hrad_mul :
            UniqueFactorizationMonoid.radical m =
              UniqueFactorizationMonoid.radical (q ^ (f m).1) *
                UniqueFactorizationMonoid.radical (f m).2 := by
          conv_lhs => rw [hm_eq]
          exact UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp hcop)
        have hrad_q : UniqueFactorizationMonoid.radical (q ^ (f m).1) = q := by
          simpa using UniqueFactorizationMonoid.radical_pow_of_prime hq.prime hk0
        have hmrpow : (m : ℝ) ^ σ = ((q : ℝ) ^ σ) ^ (f m).1 * ((f m).2 : ℝ) ^ σ := by
          conv_lhs => rw [hm_eq]
          push_cast
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast ((q : ℝ) ^ σ), ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul (by positivity), mul_comm σ]
        dsimp only [g, w]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk0 h)), hrad_mul, hrad_q, Nat.cast_mul,
          hmrpow]
        ring
    have hw_sum :
        ∑ k ∈ Finset.range (H + 1), w k =
          1 + ∑ k ∈ Finset.Icc 1 H, 1 / ((q : ℝ) * ((q : ℝ) ^ σ) ^ k) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos H)]
      have hIco : Finset.Ico 1 (H + 1) = Finset.Icc 1 H := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      simp only [w, ↓reduceIte, hIco]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by
        rw [Finset.mem_Icc] at hk
        omega
      simp [hk0]
    have hsum_nn : 0 ≤ 1 + ∑ k ∈ Finset.Icc 1 H, 1 / ((q : ℝ) * ((q : ℝ) ^ σ) ^ k) := by
      have hterm : ∀ k ∈ Finset.Icc 1 H, (0 : ℝ) ≤ 1 / ((q : ℝ) * ((q : ℝ) ^ σ) ^ k) :=
        fun _ _ ↦ by positivity
      linarith [Finset.sum_nonneg hterm]
    calc ∑ m ∈ S (insert q P), g m
        = ∑ m ∈ S (insert q P), w (f m).1 * g (f m).2 := Finset.sum_congr rfl hg_mul
      _ = ∑ x ∈ (S (insert q P)).image f, w x.1 * g x.2 :=
          (Finset.sum_image (f := fun x : ℕ × ℕ ↦ w x.1 * g x.2) hf_inj).symm
      _ ≤ ∑ x ∈ Finset.range (H + 1) ×ˢ S P, w x.1 * g x.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun x _ _ ↦ by
            dsimp only [w, g]
            split_ifs <;> positivity
      _ = (∑ k ∈ Finset.range (H + 1), w k) * ∑ d ∈ S P, g d := by
          simp only [Finset.sum_product, ← Finset.sum_mul_sum]
      _ ≤ (1 + ∑ k ∈ Finset.Icc 1 H, 1 / ((q : ℝ) * ((q : ℝ) ^ σ) ^ k)) *
            ∏ p ∈ P, (1 + ∑ k ∈ Finset.Icc 1 H, 1 / ((p : ℝ) * ((p : ℝ) ^ σ) ^ k)) := by
          rw [hw_sum]
          exact mul_le_mul_of_nonneg_left (ih hP') hsum_nn

private lemma Nat.sum_inv_radical_mul_rpow_le_prod (x : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∑ m ∈ Finset.Icc 1 x,
        1 / (((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) * (m : ℝ) ^ σ) ≤
      ∏ p ∈ Nat.primesLE x, (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1))) := by
  have hsub : Finset.Icc 1 x ⊆
      (Finset.Icc 1 x).filter (fun m ↦ m.primeFactors ⊆ Nat.primesLE x) := by
    intro m hm
    rw [Finset.mem_filter]
    refine ⟨hm, fun p hp ↦ Nat.mem_primesLE.mpr ?_⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmx : m ≤ x := (Finset.mem_Icc.mp hm).2
    have hpm : p ≤ m := Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨hpm.trans hmx, Nat.prime_of_mem_primeFactors hp⟩
  have h1 :
      ∑ m ∈ Finset.Icc 1 x, 1 / (((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) * (m : ℝ) ^ σ) ≤
        ∑ m ∈ (Finset.Icc 1 x).filter (fun m ↦ m.primeFactors ⊆ Nat.primesLE x),
          1 / (((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) * (m : ℝ) ^ σ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have h2 := sum_inv_radical_mul_rpow_le_prod_sum (Nat.primesLE x)
    (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) x σ
  have h3 :
      ∏ p ∈ Nat.primesLE x, (1 + ∑ k ∈ Finset.Icc 1 x, 1 / ((p : ℝ) * ((p : ℝ) ^ σ) ^ k)) ≤
        ∏ p ∈ Nat.primesLE x, (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1))) := by
    refine Finset.prod_le_prod₀ (fun p _ ↦ ?_) (fun p hp ↦ ?_)
    · have hterm : ∀ k ∈ Finset.Icc 1 x, (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) ^ σ) ^ k) :=
        fun _ _ ↦ by positivity
      linarith [Finset.sum_nonneg hterm]
    · have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp
      have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_pr.one_lt
      have hpσ : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ
      have hr_lt : ((p : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpσ
      have hr_pos : 0 < ((p : ℝ) ^ σ)⁻¹ := by positivity
      have hgeom :
          ∑ k ∈ Finset.Icc 1 x, 1 / ((p : ℝ) * ((p : ℝ) ^ σ) ^ k) =
            1 / (p : ℝ) * ((p : ℝ) ^ σ)⁻¹ * ∑ j ∈ Finset.range x, (((p : ℝ) ^ σ)⁻¹) ^ j := by
        have hreindex :
            ∑ k ∈ Finset.Icc 1 x, 1 / ((p : ℝ) * ((p : ℝ) ^ σ) ^ k) =
              ∑ j ∈ Finset.range x, 1 / ((p : ℝ) * ((p : ℝ) ^ σ) ^ (j + 1)) := by
          have hIco : Finset.Ico (0 + 1) (x + 1) = Finset.Icc 1 x := by
            ext k
            simp only [Finset.mem_Ico, Finset.mem_Icc]
            omega
          rw [Finset.range_eq_Ico, ← hIco,
            Finset.sum_Ico_add' (fun k ↦ 1 / ((p : ℝ) * ((p : ℝ) ^ σ) ^ k)) 0 x 1]
        rw [hreindex, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ, one_div, mul_inv, mul_inv, inv_pow]
        ring
      have hsum_le :
          ∑ j ∈ Finset.range x, (((p : ℝ) ^ σ)⁻¹) ^ j ≤ 1 / (1 - ((p : ℝ) ^ σ)⁻¹) := by
        rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hr_lt).le
        linarith [pow_nonneg hr_pos.le x]
      have hmul_le :
          1 / (p : ℝ) * ((p : ℝ) ^ σ)⁻¹ * ∑ j ∈ Finset.range x, (((p : ℝ) ^ σ)⁻¹) ^ j ≤
            1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) := by
        calc 1 / (p : ℝ) * ((p : ℝ) ^ σ)⁻¹ * ∑ j ∈ Finset.range x, (((p : ℝ) ^ σ)⁻¹) ^ j
            ≤ 1 / (p : ℝ) * ((p : ℝ) ^ σ)⁻¹ * (1 / (1 - ((p : ℝ) ^ σ)⁻¹)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) := by
              have hp0 : (p : ℝ) ≠ 0 := by linarith
              have hpσ0 : (p : ℝ) ^ σ ≠ 0 := by positivity
              have hsub0 : (p : ℝ) ^ σ - 1 ≠ 0 := sub_ne_zero.mpr hpσ.ne'
              have hsub'0 : 1 - ((p : ℝ) ^ σ)⁻¹ ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
              field_simp
      linarith
  exact (h1.trans h2).trans h3

private lemma Nat.rpow_sub_one_ge_mul_log {p σ : ℝ} (hp : 0 < p) :
    σ * Real.log p ≤ p ^ σ - 1 := by
  have hexp : p ^ σ = Real.exp (σ * Real.log p) := by
    rw [Real.rpow_def_of_pos hp, mul_comm]
  linarith [Real.add_one_le_exp (σ * Real.log p)]

private lemma Nat.upper_part1_sum_le {x : ℕ} {σ z : ℝ} (hσ : 0 < σ) (_hz : 3 ≤ z)
    (hZ₀ : ((Nat.primesLE ⌊z⌋₊).card : ℝ) ≤ 2 * z / Real.log z) :
    ∑ p ∈ (Nat.primesLE x).filter (fun p : ℕ ↦ (p : ℝ) ≤ z),
        Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1))) ≤
      (2 * z / Real.log z) * Real.log (1 + 1 / (2 * (σ * Real.log 2))) := by
  let fLog : ℕ → ℝ := fun p ↦ Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)))
  let P₁ : Finset ℕ := (Nat.primesLE x).filter (fun p : ℕ ↦ (p : ℝ) ≤ z)
  have hterm : ∀ p ∈ P₁, fLog p ≤ Real.log (1 + 1 / (2 * (σ * Real.log 2))) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_pr := Nat.prime_of_mem_primesLE hp.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp_pr.two_le
    have hpσ_ge : σ * Real.log 2 ≤ (p : ℝ) ^ σ - 1 := by
      calc σ * Real.log 2
          ≤ σ * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hp2) hσ.le
        _ ≤ (p : ℝ) ^ σ - 1 := rpow_sub_one_ge_mul_log (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden_ge : 2 * (σ * Real.log 2) ≤ (p : ℝ) * ((p : ℝ) ^ σ - 1) :=
      mul_le_mul hp2 hpσ_ge (by positivity) (by linarith)
    refine Real.log_le_log ?_ ?_
    · have hden_pos : 0 < (p : ℝ) * ((p : ℝ) ^ σ - 1) := lt_of_lt_of_le (by positivity) hden_ge
      have hterm_nn : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) := div_nonneg one_pos.le hden_pos.le
      linarith
    · have hden1_pos : 0 < 2 * (σ * Real.log 2) := by positivity
      have hdiv : 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) ≤ 1 / (2 * (σ * Real.log 2)) :=
        one_div_le_one_div_of_le hden1_pos hden_ge
      linarith
  have hcard_le : (P₁.card : ℝ) ≤ 2 * z / Real.log z := by
    have hsub : P₁ ⊆ Nat.primesLE ⌊z⌋₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Nat.mem_primesLE]
      exact ⟨Nat.le_floor hp.2, Nat.prime_of_mem_primesLE hp.1⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hZ₀
  have hlog_nn : 0 ≤ Real.log (1 + 1 / (2 * (σ * Real.log 2))) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden_nn : 0 ≤ 2 * (σ * Real.log 2) := by positivity
    have hterm_nn : 0 ≤ 1 / (2 * (σ * Real.log 2)) := div_nonneg one_pos.le hden_nn
    exact Real.log_nonneg (by linarith)
  calc ∑ p ∈ P₁, fLog p
      ≤ ∑ _p ∈ P₁, Real.log (1 + 1 / (2 * (σ * Real.log 2))) := Finset.sum_le_sum hterm
    _ = (P₁.card : ℝ) * Real.log (1 + 1 / (2 * (σ * Real.log 2))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * z / Real.log z) * Real.log (1 + 1 / (2 * (σ * Real.log 2))) :=
        mul_le_mul_of_nonneg_right hcard_le hlog_nn

private lemma Nat.upper_part2_sum_le {x : ℕ} {σ z t₁ δ : ℝ} (hσ : 0 < σ) (hz : 2 ≤ z)
    (hδ : 0 ≤ 1 + δ)
    (hA₀ : ∀ t ∈ Set.Icc z (min t₁ (x : ℝ)), Chebyshev.theta t ≤ (1 + δ) * t) :
    ∑ p ∈ (Nat.primesLE x).filter (fun p : ℕ ↦ z < (p : ℝ) ∧ (p : ℝ) ≤ t₁),
        Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1))) ≤
      (1 + δ) * (1 / Real.log z + 1 / (Real.log z) ^ 2) / σ := by
  let fLog : ℕ → ℝ := fun p ↦ Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)))
  let P₂ : Finset ℕ := (Nat.primesLE x).filter (fun p : ℕ ↦ z < (p : ℝ) ∧ (p : ℝ) ≤ t₁)
  have hsub : P₂ ⊆ (Finset.Ioc ⌊z⌋₊ ⌊min t₁ (x : ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp with ⟨hp_le, hp_gt, hp_t₁⟩
    rw [Nat.mem_primesLE] at hp_le
    refine ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hp_gt, Nat.le_floor ?_⟩, hp_le.2⟩
    exact le_min hp_t₁ (Nat.cast_le.mpr hp_le.1)
  have hterm : ∀ p ∈ P₂, fLog p ≤ 1 / (σ * ((p : ℝ) * Real.log (p : ℝ))) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_pr := Nat.prime_of_mem_primesLE hp.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp_pr.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hpσ_ge : σ * Real.log (p : ℝ) ≤ (p : ℝ) ^ σ - 1 := rpow_sub_one_ge_mul_log hp0
    have hden_ge : σ * ((p : ℝ) * Real.log (p : ℝ)) ≤ (p : ℝ) * ((p : ℝ) ^ σ - 1) := by
      calc σ * ((p : ℝ) * Real.log (p : ℝ))
          = (p : ℝ) * (σ * Real.log (p : ℝ)) := by ring
        _ ≤ (p : ℝ) * ((p : ℝ) ^ σ - 1) := mul_le_mul_of_nonneg_left hpσ_ge hp0.le
    have hden_pos : 0 < σ * ((p : ℝ) * Real.log (p : ℝ)) := by positivity
    have hu_pos : 0 < 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) := by
      have : 0 < (p : ℝ) * ((p : ℝ) ^ σ - 1) := lt_of_lt_of_le hden_pos hden_ge
      positivity
    have hlog_le : fLog p ≤ 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) := by
      dsimp only [fLog]
      linarith [Real.log_le_sub_one_of_pos
        (show 0 < 1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) by linarith)]
    have hinv_le : 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) ≤
        1 / (σ * ((p : ℝ) * Real.log (p : ℝ))) :=
      one_div_le_one_div_of_le hden_pos hden_ge
    exact hlog_le.trans hinv_le
  have hP2_le := Finset.sum_le_sum hterm
  have hAbel_range :
      (∑ p ∈ P₂, 1 / (σ * ((p : ℝ) * Real.log (p : ℝ)))) ≤
        (1 / σ) *
          ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊min t₁ (x : ℝ)⌋₊).filter Nat.Prime,
            1 / ((p : ℝ) * Real.log (p : ℝ)) := by
    have heq : ∑ p ∈ P₂, 1 / (σ * ((p : ℝ) * Real.log (p : ℝ))) =
        (1 / σ) * ∑ p ∈ P₂, 1 / ((p : ℝ) * Real.log (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ by
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      positivity
  by_cases hzt : z ≤ min t₁ (x : ℝ)
  · have hAb := sum_Ioc_prime_inv_mul_log_le hz hzt hδ hA₀
    calc ∑ p ∈ P₂, fLog p
        ≤ (1 / σ) *
            ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊min t₁ (x : ℝ)⌋₊).filter Nat.Prime,
              1 / ((p : ℝ) * Real.log (p : ℝ)) := hP2_le.trans hAbel_range
      _ ≤ (1 / σ) * ((1 + δ) * (1 / Real.log z + 1 / (Real.log z) ^ 2)) :=
          mul_le_mul_of_nonneg_left hAb (by positivity)
      _ = (1 + δ) * (1 / Real.log z + 1 / (Real.log z) ^ 2) / σ := by ring
  · push Not at hzt
    have hP2_empty : P₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpx : (p : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp.1)
      have hpm : (p : ℝ) ≤ min t₁ (x : ℝ) := le_min hp.2.2 hpx
      linarith
    have hsum_zero : ∑ p ∈ P₂, fLog p = 0 := by rw [hP2_empty]; exact Finset.sum_empty
    rw [hsum_zero]
    have hlz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
    positivity

private lemma Nat.upper_part3_sum_le {x : ℕ} (hx : 1 ≤ x) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∑ p ∈ (Nat.primesLE x).filter (fun p : ℕ ↦ Real.exp (1 / σ) < (p : ℝ)),
        Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1))) ≤
      2 * Real.log 4 * ((x : ℝ) ^ (-σ) + ((1 + σ) / σ) * Real.exp (-1)) * σ := by
  let t₁ : ℝ := Real.exp (1 / σ)
  let fLog : ℕ → ℝ := fun p ↦ Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)))
  let P₃ : Finset ℕ := (Nat.primesLE x).filter (fun p : ℕ ↦ t₁ < (p : ℝ))
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  by_cases htx : t₁ ≤ (x : ℝ)
  · have hsub : P₃ ⊆ (Finset.Ioc ⌊t₁⌋₊ ⌊(x : ℝ)⌋₊).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp with ⟨hp_le, hp_gt⟩
      rw [Nat.mem_primesLE] at hp_le
      refine ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr hp_gt, ?_⟩, hp_le.2⟩
      rw [Nat.floor_natCast]
      exact hp_le.1
    have hterm : ∀ p ∈ P₃, fLog p ≤ 2 * σ * (Real.log (p : ℝ) / (p : ℝ) ^ (1 + σ)) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp_pr := Nat.prime_of_mem_primesLE hp.1
      have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hp_gt : t₁ < (p : ℝ) := hp.2
      have hpσ_ge : Real.exp 1 ≤ (p : ℝ) ^ σ := by
        have ht1σ : Real.exp 1 = t₁ ^ σ := by
          dsimp only [t₁]
          rw [← Real.exp_mul]
          congr 1
          field_simp
        rw [ht1σ]
        exact Real.rpow_le_rpow (Real.exp_pos _).le hp_gt.le hσ.le
      have he1_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpσ2 : (1 / 2 : ℝ) * (p : ℝ) ^ σ ≤ (p : ℝ) ^ σ - 1 := by linarith
      have hpσ_pos : 0 < (p : ℝ) ^ σ - 1 := by linarith
      have hlogp_ge : 1 / σ ≤ Real.log (p : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hp_gt.le
        simpa [t₁] using this
      have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hlogp_ge
      have hlog_le : fLog p ≤ 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) := by
        dsimp only [fLog]
        linarith [Real.log_le_sub_one_of_pos
          (show 0 < 1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) by positivity)]
      have hp_pow : (p : ℝ) ^ (1 + σ) = (p : ℝ) * (p : ℝ) ^ σ := by
        rw [Real.rpow_add hp0, Real.rpow_one]
      have hstep1 : 1 / ((p : ℝ) * ((p : ℝ) ^ σ - 1)) ≤ 2 / (p : ℝ) ^ (1 + σ) := by
        rw [hp_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hstep2 : 2 / (p : ℝ) ^ (1 + σ) ≤
          2 * σ * (Real.log (p : ℝ) / (p : ℝ) ^ (1 + σ)) := by
        have h1 : 1 ≤ σ * Real.log (p : ℝ) := by
          calc 1 = σ * (1 / σ) := by field_simp
            _ ≤ σ * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left hlogp_ge hσ.le
        calc 2 / (p : ℝ) ^ (1 + σ)
            = 2 * 1 / (p : ℝ) ^ (1 + σ) := by ring
          _ ≤ 2 * (σ * Real.log (p : ℝ)) / (p : ℝ) ^ (1 + σ) := by gcongr
          _ = 2 * σ * (Real.log (p : ℝ) / (p : ℝ) ^ (1 + σ)) := by ring
      exact hlog_le.trans (hstep1.trans hstep2)
    have ht₁2 : 2 ≤ t₁ := by
      have h1 : 1 ≤ 1 / σ := (one_le_div hσ).mpr hσ1
      have : Real.exp 1 ≤ t₁ := Real.exp_le_exp.mpr h1
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hAb := sum_Ioc_prime_log_div_rpow_le ht₁2 htx hσ
    have ht1_rpow : t₁ ^ (-σ) = Real.exp (-1) := by
      dsimp only [t₁]
      rw [← Real.exp_mul]
      congr 1
      field_simp
    calc ∑ p ∈ P₃, fLog p
        ≤ ∑ p ∈ P₃, 2 * σ * (Real.log (p : ℝ) / (p : ℝ) ^ (1 + σ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * σ * ∑ p ∈ P₃, Real.log (p : ℝ) / (p : ℝ) ^ (1 + σ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * σ *
            ∑ p ∈ (Finset.Ioc ⌊t₁⌋₊ ⌊(x : ℝ)⌋₊).filter Nat.Prime,
              Real.log (p : ℝ) / (p : ℝ) ^ (1 + σ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ by
            have hp_pr := (Finset.mem_filter.mp hp).2
            have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
            positivity
      _ ≤ 2 * σ * (Real.log 4 * ((x : ℝ) ^ (-σ) + ((1 + σ) / σ) * t₁ ^ (-σ))) :=
          mul_le_mul_of_nonneg_left hAb (by positivity)
      _ = 2 * Real.log 4 * ((x : ℝ) ^ (-σ) + ((1 + σ) / σ) * Real.exp (-1)) * σ := by
          rw [ht1_rpow]
          ring
  · push Not at htx
    have hP3_empty : P₃ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpx : (p : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp.1)
      exact (htx.trans_le hp.2.le).not_ge hpx
    have hsum_zero : ∑ p ∈ P₃, fLog p = 0 := by rw [hP3_empty]; exact Finset.sum_empty
    rw [hsum_zero]
    have hx_nn : 0 ≤ (x : ℝ) ^ (-σ) := Real.rpow_nonneg hx_pos.le _
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h1σ_nn : 0 ≤ (1 + σ) / σ := by positivity
    have hexp_nn : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
    exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg hx_nn (mul_nonneg h1σ_nn hexp_nn)))
      hσ.le

/-- Asymptotic upper bound: for every $\varepsilon > 0$, eventually
$\log(\mathrm{sumDivRadical}(x) / x) / \sqrt{8 \log x / \log \log x} \le 1 + \varepsilon$. -/
theorem Nat.eventually_log_sumDivRadical_div_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      Real.log (sumDivRadical x / (x : ℝ)) /
          Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) ≤
        1 + ε := by
  set δ : ℝ := min (ε / 4) (1 / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ4 : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨A₀, hA₀3, hA₀⟩ := exists_theta_bounds hδ
  obtain ⟨Z₀, hZ₀3, hZ₀⟩ := exists_card_primesLE_floor_le
  let σfn : ℕ → ℝ := fun x ↦
    Real.sqrt (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))))
  let zfn : ℕ → ℝ := fun x ↦
    1 / (σfn x * (Real.log (1 / σfn x)) ^ 2)
  let t₁fn : ℕ → ℝ := fun x ↦ Real.exp (1 / σfn x)
  let Lfn : ℕ → ℝ := fun x ↦
    Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))
  have hl₁_top : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl₂_top : Tendsto (fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl₁_top
  have hL_top : Tendsto Lfn atTop atTop := tendsto_sqrt_mul_log_div_log_log (by norm_num)
  have hσ_pos : ∀ᶠ x : ℕ in atTop, 0 < σfn x := by
    filter_upwards [hl₂_top.eventually_gt_atTop 0, hl₁_top.eventually_gt_atTop 0] with x h2 h1
    dsimp only [σfn]
    exact Real.sqrt_pos.mpr (_root_.div_pos (by norm_num) (mul_pos h1 h2))
  have hσ_tend : Tendsto σfn atTop (𝓝 0) := by
    have hprod_top : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ) * Real.log (Real.log (x : ℝ)))
        atTop atTop := hl₁_top.atTop_mul_atTop₀ hl₂_top
    have hzero : Tendsto (fun x : ℕ ↦ 2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hprod_top
    have hsqrt : Tendsto (fun x : ℕ ↦
        Real.sqrt (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))))) atTop (𝓝 0) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hzero).trans (by simp)
    exact hsqrt
  have hinvσ_top : Tendsto (fun x : ℕ ↦ 1 / σfn x) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp ?_).congr fun x ↦ (one_div (σfn x)).symm
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hσ_tend
      (hσ_pos.mono fun _ h ↦ Set.mem_Ioi.mpr h)
  have hlog_invσ_div :
      Tendsto (fun x : ℕ ↦ Real.log (1 / σfn x) / Real.log (Real.log (x : ℝ)))
        atTop (𝓝 (1 / 2)) := by
    have hzero_l3 : Tendsto
        (fun x : ℕ ↦ Real.log (Real.log (Real.log (x : ℝ)) / 2) / Real.log (Real.log (x : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ Real.log (u / 2) / u) atTop (𝓝 0) := by
        have hlo := (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero
        have h2 := (hlo.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).div_const 2
        refine (h2.congr' ?_).trans (by simp)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        simp only [Function.comp_apply, id_eq]
        ring
      exact h1.comp hl₂_top
    have heq :
        (fun x : ℕ ↦ Real.log (1 / σfn x) / Real.log (Real.log (x : ℝ))) =ᶠ[atTop]
          (fun x : ℕ ↦ (1 / 2 : ℝ) +
            (1 / 2 : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)) / 2) /
              Real.log (Real.log (x : ℝ)))) := by
      filter_upwards [hl₁_top.eventually_gt_atTop 0, hl₂_top.eventually_gt_atTop 0] with x h1 h2
      have hinvσ_eq :
          1 / σfn x = Real.sqrt (Real.log (x : ℝ) * (Real.log (Real.log (x : ℝ)) / 2)) := by
        dsimp only [σfn]
        rw [one_div, ← Real.sqrt_inv, inv_div]
        congr 1; field_simp
      rw [hinvσ_eq, Real.log_sqrt (by positivity), Real.log_mul h1.ne' (by positivity)]
      field_simp
    refine Tendsto.congr' heq.symm ?_
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds).mul hzero_l3)
  have hz_top : Tendsto zfn atTop atTop := by
    have hpow : Tendsto (fun u : ℝ ↦ (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
      have hlo : (fun u : ℝ ↦ (Real.log u) ^ (2 : ℝ)) =o[atTop] (fun u : ℝ ↦ u ^ (1 : ℝ)) :=
        isLittleO_log_rpow_rpow_atTop 2 zero_lt_one
      refine hlo.tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      simp only [Real.rpow_two, Real.rpow_one]
    have hz_pos : ∀ᶠ x : ℕ in atTop, 0 < zfn x := by
      filter_upwards [hσ_pos, hinvσ_top.eventually_gt_atTop 1] with x hσx hinv1
      have hl : 0 < Real.log (1 / σfn x) := Real.log_pos hinv1
      dsimp only [zfn]
      positivity
    have hz_inv : Tendsto (fun x : ℕ ↦ (zfn x)⁻¹) atTop (𝓝 0) := by
      refine (hpow.comp hinvσ_top).congr' ?_
      filter_upwards [hσ_pos] with x hσx
      dsimp only [zfn, Function.comp_apply]
      field_simp
    refine (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_inv
        (hz_pos.mono fun _ h ↦ Set.mem_Ioi.mpr (inv_pos.mpr h)))).congr' ?_
    filter_upwards with x
    simp [Function.comp_apply]
  have hlogz_div :
      Tendsto (fun x : ℕ ↦ Real.log (zfn x) / Real.log (1 / σfn x)) atTop (𝓝 1) := by
    have hlog_u_div :
        Tendsto (fun u : ℝ ↦ Real.log (u / (Real.log u) ^ 2) / Real.log u) atTop (𝓝 1) := by
      have h0 : Tendsto (fun u : ℝ ↦ 2 * (Real.log (Real.log u) / Real.log u)) atTop (𝓝 0) := by
        have h := (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h
      have heq : (fun u : ℝ ↦ Real.log (u / (Real.log u) ^ 2) / Real.log u) =ᶠ[atTop]
          (fun u : ℝ ↦ 1 - 2 * (Real.log (Real.log u) / Real.log u)) := by
        filter_upwards [eventually_gt_atTop (Real.exp 1)] with u hu
        have hu0 : 0 < u := (Real.exp_pos 1).trans hu
        have hlu : 1 < Real.log u := by simpa using Real.log_lt_log (Real.exp_pos 1) hu
        rw [Real.log_div hu0.ne' (pow_ne_zero 2 (by linarith)), Real.log_pow]
        field_simp
        ring
      refine Tendsto.congr' heq.symm ?_
      simpa using tendsto_const_nhds.sub h0
    refine (hlog_u_div.comp hinvσ_top).congr' ?_
    filter_upwards [hσ_pos] with x hσx
    simp only [zfn, Function.comp_apply, one_div]
    ring_nf
  have hlogz_div_l2 :
      Tendsto (fun x : ℕ ↦ Real.log (zfn x) / Real.log (Real.log (x : ℝ))) atTop (𝓝 (1 / 2)) := by
    have hmul := hlogz_div.mul hlog_invσ_div
    refine (hmul.congr' ?_).trans (by rw [one_mul])
    filter_upwards [hinvσ_top.eventually_gt_atTop 1, hl₂_top.eventually_gt_atTop 0] with x hinv1 h2
    have hl1 : Real.log (1 / σfn x) ≠ 0 := (Real.log_pos hinv1).ne'
    change (Real.log (zfn x) / Real.log (1 / σfn x)) *
        (Real.log (1 / σfn x) / Real.log (Real.log (x : ℝ))) =
      Real.log (zfn x) / Real.log (Real.log (x : ℝ))
    field_simp
  have hS1_o :
      Tendsto (fun x : ℕ ↦
        (2 * zfn x / Real.log (zfn x)) * Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) /
          Lfn x) atTop (𝓝 0) := by
    have hlog_bound : ∀ᶠ x : ℕ in atTop,
        Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) ≤ 2 * Real.log (1 / σfn x) := by
      filter_upwards [hσ_pos,
        hinvσ_top.eventually_ge_atTop (max 4 (1 / Real.log 2))] with x hσx hinv
      have hinv4 : 4 ≤ 1 / σfn x := (le_max_left _ _).trans hinv
      have hinvl2 : 1 / Real.log 2 ≤ 1 / σfn x := (le_max_right _ _).trans hinv
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hle1 : 1 / (2 * (σfn x * Real.log 2)) ≤ (1 / σfn x) ^ 2 / 2 := by
        rw [show 1 / (2 * (σfn x * Real.log 2)) = (1 / σfn x) * (1 / Real.log 2) / 2 by ring]
        gcongr
        rw [sq]
        exact mul_le_mul_of_nonneg_left hinvl2 (by positivity)
      have hle2 : 1 + 1 / (2 * (σfn x * Real.log 2)) ≤ (1 / σfn x) ^ 2 := by
        have : 1 ≤ (1 / σfn x) ^ 2 / 2 := by nlinarith
        linarith
      calc Real.log (1 + 1 / (2 * (σfn x * Real.log 2)))
          ≤ Real.log ((1 / σfn x) ^ 2) := Real.log_le_log (by positivity) hle2
        _ = 2 * Real.log (1 / σfn x) := by rw [Real.log_pow]; norm_num
    have hmain : Tendsto (fun x : ℕ ↦ 8 / Real.log (1 / σfn x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hinvσ_top)
    refine squeeze_zero' ?_ ?_ hmain
    · filter_upwards [hz_top.eventually_ge_atTop 2, hσ_pos, hL_top.eventually_gt_atTop 0] with
        x hz2 hσx hLx
      have hlogz_pos : 0 < Real.log (zfn x) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hden_nn : 0 ≤ 2 * (σfn x * Real.log 2) := by positivity
      have hterm_nn : 0 ≤ 1 / (2 * (σfn x * Real.log 2)) := div_nonneg one_pos.le hden_nn
      have hlog1_nn : 0 ≤ Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) :=
        Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [hlog_bound, hz_top.eventually_ge_atTop 2, hσ_pos,
        hl₁_top.eventually_gt_atTop 0, hl₂_top.eventually_ge_atTop 2,
        hinvσ_top.eventually_gt_atTop 1,
        hlogz_div.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 3 / 2))] with
        x hlb hz2 hσx hl1 hl2 hinv1 hlzd
      have hl2_pos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
      have hlogz_pos : 0 < Real.log (zfn x) := Real.log_pos (by linarith)
      have hlog_inv_pos : 0 < Real.log (1 / σfn x) := Real.log_pos hinv1
      have hLx_pos : 0 < Lfn x := Real.sqrt_pos.mpr (_root_.div_pos (by positivity) hl2_pos)
      have hL_eq : Lfn x = 2 * (σfn x * Real.log (x : ℝ)) := by
        dsimp only [Lfn, σfn]
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hlog1 : Real.log (x : ℝ) = Real.sqrt ((Real.log (x : ℝ)) ^ 2) :=
          (Real.sqrt_sq hl1.le).symm
        calc Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))
            = Real.sqrt (4 * (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) *
                (Real.log (x : ℝ)) ^ 2)) := by
              congr 1
              field_simp
              ring
          _ = Real.sqrt 4 * Real.sqrt (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) *
                (Real.log (x : ℝ)) ^ 2) := Real.sqrt_mul (by norm_num) _
          _ = 2 * (Real.sqrt (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ)))) *
                Real.sqrt ((Real.log (x : ℝ)) ^ 2)) := by
              rw [← h4, Real.sqrt_mul (by positivity)]
          _ = 2 * (Real.sqrt (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ)))) *
                Real.log (x : ℝ)) := by rw [← hlog1]
      have hlogz_ge : 1 / 2 * Real.log (1 / σfn x) ≤ Real.log (zfn x) :=
        (le_div_iff₀ hlog_inv_pos).mp hlzd.1.le
      have hmul_div : 2 * zfn x / Real.log (zfn x) *
          Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) / Lfn x ≤
          (2 * zfn x / (1 / 2 * Real.log (1 / σfn x))) * (2 * Real.log (1 / σfn x)) / Lfn x := by
        have hlog1_nn : 0 ≤ Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) := by
          have hden_nn : 0 ≤ 2 * (σfn x * Real.log 2) := by positivity
          have hterm_nn : 0 ≤ 1 / (2 * (σfn x * Real.log 2)) := div_nonneg one_pos.le hden_nn
          exact Real.log_nonneg (by linarith)
        have hdiv1 : 2 * zfn x / Real.log (zfn x) ≤ 2 * zfn x / (1 / 2 * Real.log (1 / σfn x)) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hlogz_ge
        have hmul1 : 2 * zfn x / Real.log (zfn x) * Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) ≤
            (2 * zfn x / (1 / 2 * Real.log (1 / σfn x))) * (2 * Real.log (1 / σfn x)) :=
          mul_le_mul hdiv1 hlb hlog1_nn (by positivity)
        exact div_le_div_of_nonneg_right hmul1 hLx_pos.le
      have hsimpl : (2 * zfn x / (1 / 2 * Real.log (1 / σfn x))) *
          (2 * Real.log (1 / σfn x)) / Lfn x = 8 * zfn x / Lfn x := by
        field_simp
        ring
      have hz_L : 8 * zfn x / Lfn x =
          4 / (Real.log (x : ℝ) * σfn x ^ 2 * (Real.log (1 / σfn x)) ^ 2) := by
        dsimp only [zfn]
        rw [hL_eq]
        field_simp
        ring
      have hσ_sq : Real.log (x : ℝ) * σfn x ^ 2 = 2 / Real.log (Real.log (x : ℝ)) := by
        dsimp only [σfn]
        rw [Real.sq_sqrt (by positivity)]
        field_simp
      have hstep : 4 / (Real.log (x : ℝ) * σfn x ^ 2 * (Real.log (1 / σfn x)) ^ 2) =
          2 * (Real.log (Real.log (x : ℝ)) / Real.log (1 / σfn x)) / Real.log (1 / σfn x) := by
        rw [hσ_sq]
        field_simp
        ring
      have hl2_le : Real.log (Real.log (x : ℝ)) ≤ 4 * Real.log (1 / σfn x) := by
        have hinvσ_eq :
            1 / σfn x = Real.sqrt (Real.log (x : ℝ) * (Real.log (Real.log (x : ℝ)) / 2)) := by
          dsimp only [σfn]
          rw [one_div, ← Real.sqrt_inv, inv_div]
          congr 1; field_simp
        have hl3_nn : 0 ≤ Real.log (Real.log (Real.log (x : ℝ)) / 2) :=
          Real.log_nonneg (by linarith)
        rw [hinvσ_eq, Real.log_sqrt (by positivity), Real.log_mul hl1.ne' (by positivity)]
        linarith
      calc 2 * zfn x / Real.log (zfn x) *
            Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) / Lfn x
          ≤ 2 * (Real.log (Real.log (x : ℝ)) / Real.log (1 / σfn x)) /
              Real.log (1 / σfn x) := by
            linarith [hmul_div, hsimpl, hz_L, hstep]
        _ ≤ 2 * 4 / Real.log (1 / σfn x) := by
            gcongr
            exact (div_le_iff₀ hlog_inv_pos).mpr hl2_le
        _ = 8 / Real.log (1 / σfn x) := by ring
  have hS3_o :
      Tendsto (fun x : ℕ ↦
        (2 * Real.log 4 * ((x : ℝ) ^ (-σfn x) + ((1 + σfn x) / σfn x) * Real.exp (-1)) *
          σfn x) / Lfn x) atTop (𝓝 0) := by
    let B₃ : ℝ := 2 * Real.log 4 * (1 + 2 * Real.exp (-1))
    have hB₃ : 0 ≤ B₃ := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity
    have hmain : Tendsto (fun x : ℕ ↦ B₃ / Lfn x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL_top
    refine squeeze_zero' ?_ ?_ hmain
    · filter_upwards [hσ_pos, hL_top.eventually_gt_atTop 0] with x hσx hLx
      have hx_nn : 0 ≤ (x : ℝ) ^ (-σfn x) := Real.rpow_nonneg (Nat.cast_nonneg x) _
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity
    · filter_upwards [eventually_ge_atTop 1, hσ_pos,
        hσ_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1),
        hL_top.eventually_gt_atTop 0] with x hx1 hσx hσ1 hLx
      have hx_ge : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr hx1
      have hx_rpow : (x : ℝ) ^ (-σfn x) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx_ge (by linarith)
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have he1 : ((1 + σfn x) / σfn x) * Real.exp (-1) * σfn x =
          (1 + σfn x) * Real.exp (-1) := by
        field_simp
      have hnum_le : 2 * Real.log 4 * ((x : ℝ) ^ (-σfn x) +
            ((1 + σfn x) / σfn x) * Real.exp (-1)) * σfn x ≤ B₃ := by
        calc 2 * Real.log 4 * ((x : ℝ) ^ (-σfn x) +
              ((1 + σfn x) / σfn x) * Real.exp (-1)) * σfn x
            = 2 * Real.log 4 * ((x : ℝ) ^ (-σfn x) * σfn x +
                ((1 + σfn x) / σfn x) * Real.exp (-1) * σfn x) := by ring
          _ ≤ 2 * Real.log 4 * (1 * 1 + (1 + 1) * Real.exp (-1)) := by
                rw [he1]
                gcongr
          _ = B₃ := by dsimp only [B₃]; ring
      exact div_le_div_of_nonneg_right hnum_le hLx.le
  have hS2_ratio :
      Tendsto (fun x : ℕ ↦
        (1 + δ) * (1 / Real.log (zfn x) + 1 / (Real.log (zfn x)) ^ 2) / (σfn x * Lfn x))
        atTop (𝓝 ((1 + δ) / 2)) := by
    have hinv_z : Tendsto (fun x : ℕ ↦ 1 / Real.log (zfn x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hz_top)
    have hden_eq :
        (fun x : ℕ ↦ σfn x * Lfn x) =ᶠ[atTop]
          (fun x : ℕ ↦ 4 / Real.log (Real.log (x : ℝ))) := by
      filter_upwards [hl₁_top.eventually_gt_atTop 0, hl₂_top.eventually_gt_atTop 0] with x hl1 hl2
      dsimp only [σfn, Lfn]
      rw [← Real.sqrt_mul (by positivity)]
      have hprod : (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ)))) *
          (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) =
          (4 / Real.log (Real.log (x : ℝ))) ^ 2 := by
        field_simp
        ring
      rw [hprod, Real.sqrt_sq (by positivity)]
    have hlog_ratio :
        Tendsto (fun x : ℕ ↦ Real.log (Real.log (x : ℝ)) / Real.log (zfn x)) atTop (𝓝 2) := by
      have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
      simpa using hlogz_div_l2.inv₀ hne
    have hfactor :
        Tendsto (fun x : ℕ ↦ (1 + δ) / 4 * (1 + 1 / Real.log (zfn x))) atTop (𝓝 ((1 + δ) / 4)) := by
      have h := (tendsto_const_nhds (x := (1 + δ) / 4)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_z)
      simpa using h
    have hlim :
        Tendsto (fun x : ℕ ↦
          ((1 + δ) / 4 * (1 + 1 / Real.log (zfn x))) *
            (Real.log (Real.log (x : ℝ)) / Real.log (zfn x))) atTop (𝓝 ((1 + δ) / 4 * 2)) :=
      hfactor.mul hlog_ratio
    have heq :
        (fun x : ℕ ↦
          (1 + δ) * (1 / Real.log (zfn x) + 1 / (Real.log (zfn x)) ^ 2) / (σfn x * Lfn x)) =ᶠ[atTop]
        (fun x : ℕ ↦
          ((1 + δ) / 4 * (1 + 1 / Real.log (zfn x))) *
            (Real.log (Real.log (x : ℝ)) / Real.log (zfn x))) := by
      filter_upwards [hden_eq, hz_top.eventually_gt_atTop 1, hl₂_top.eventually_gt_atTop 0] with
        x hden hz1 hl2
      have hlz : Real.log (zfn x) ≠ 0 := (Real.log_pos hz1).ne'
      rw [hden]
      field_simp
    refine (hlim.congr' heq.symm).trans ?_
    rw [show (1 + δ) / 4 * 2 = (1 + δ) / 2 by ring]
  filter_upwards [eventually_ge_atTop 16, hσ_pos, hl₁_top.eventually_gt_atTop 0,
    hl₂_top.eventually_gt_atTop 0, hz_top.eventually_ge_atTop Z₀, hz_top.eventually_ge_atTop A₀,
    hinvσ_top.eventually_ge_atTop 4,
    hS1_o.eventually_le_const (by positivity : (0 : ℝ) < ε / 4),
    hS3_o.eventually_le_const (by positivity : (0 : ℝ) < ε / 4),
    hS2_ratio.eventually_le_const (by linarith : (1 + δ) / 2 < (1 + δ) / 2 + ε / 4)] with
    x hx16 hσx hl1 hl2 hzZ₀ hzA₀ hinv4 hS1_bd hS3_bd hS2_bd
  have hx1 : 1 ≤ x := by omega
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx1
  have hz3 : 3 ≤ zfn x := hZ₀3.trans hzZ₀
  have hlogz_pos : 0 < Real.log (zfn x) := Real.log_pos (by linarith)
  have hσ_le1 : σfn x ≤ 1 := by
    have : (4 : ℝ) ≤ 1 / σfn x := hinv4
    rw [le_div_iff₀ hσx] at this
    linarith
  have ht1_gt_z : zfn x ≤ t₁fn x := by
    have hl_inv1 : 1 ≤ Real.log (1 / σfn x) := by
      have h4_gt_e : Real.exp 1 ≤ 4 := by
        linarith [Real.exp_one_lt_d9]
      simpa using Real.log_le_log (Real.exp_pos 1) (h4_gt_e.trans hinv4)
    have hz_le_inv : zfn x ≤ 1 / σfn x := by
      dsimp only [zfn]
      have hsq : 1 ≤ (Real.log (1 / σfn x)) ^ 2 := by nlinarith
      calc 1 / (σfn x * (Real.log (1 / σfn x)) ^ 2)
          ≤ 1 / (σfn x * 1) := by gcongr
        _ = 1 / σfn x := by ring
    exact hz_le_inv.trans (by linarith [Real.add_one_le_exp (1 / σfn x)])
  have hL_pos : 0 < Lfn x := Real.sqrt_pos.mpr (_root_.div_pos (by positivity) hl2)
  have hL_eq : Lfn x = 2 * (σfn x * Real.log (x : ℝ)) := by
    dsimp only [Lfn, σfn]
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog1 : Real.log (x : ℝ) = Real.sqrt ((Real.log (x : ℝ)) ^ 2) :=
      (Real.sqrt_sq hl1.le).symm
    calc Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))
        = Real.sqrt (4 * (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) *
            (Real.log (x : ℝ)) ^ 2)) := by
          congr 1
          field_simp
          ring
      _ = Real.sqrt 4 * Real.sqrt (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) *
            (Real.log (x : ℝ)) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = 2 * (Real.sqrt (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ)))) *
            Real.sqrt ((Real.log (x : ℝ)) ^ 2)) := by
          rw [← h4, Real.sqrt_mul (by positivity)]
      _ = 2 * (Real.sqrt (2 / (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ)))) *
            Real.log (x : ℝ)) := by rw [← hlog1]
  have hRankin := sumDivRadical_div_le_rankin x hx1 hσx.le
  have hEuler := sum_inv_radical_mul_rpow_le_prod x hσx
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE x, (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σfn x - 1))) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primesLE hp
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_pr.one_lt
    have hpσ : (1 : ℝ) < (p : ℝ) ^ σfn x := Real.one_lt_rpow hp1 hσx
    linarith [div_nonneg one_pos.le (mul_nonneg (Nat.cast_nonneg p) (sub_pos.mpr hpσ).le)]
  have hratio_pos : 0 < sumDivRadical x / (x : ℝ) := by
    linarith [one_le_sumDivRadical_div_natCast hx1]
  have hlog_le_prod :
      Real.log (sumDivRadical x / (x : ℝ)) ≤
        σfn x * Real.log (x : ℝ) +
          ∑ p ∈ Nat.primesLE x, Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σfn x - 1))) := by
    have hmul : sumDivRadical x / (x : ℝ) ≤
        (x : ℝ) ^ σfn x * ∏ p ∈ Nat.primesLE x, (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σfn x - 1))) :=
      hRankin.trans (mul_le_mul_of_nonneg_left hEuler (Real.rpow_nonneg hx_pos.le _))
    have hlog := Real.log_le_log hratio_pos hmul
    rw [Real.log_mul (Real.rpow_pos_of_pos hx_pos _).ne' hprod_pos.ne',
      Real.log_rpow hx_pos, Real.log_prod] at hlog
    · exact hlog
    · intro p hp
      have hp_pr := Nat.prime_of_mem_primesLE hp
      have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_pr.one_lt
      have hpσ : (1 : ℝ) < (p : ℝ) ^ σfn x := Real.one_lt_rpow hp1 hσx
      linarith [div_nonneg one_pos.le (mul_nonneg (Nat.cast_nonneg p) (sub_pos.mpr hpσ).le)]
  let fLog : ℕ → ℝ := fun p ↦ Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) ^ σfn x - 1)))
  let P₁ : Finset ℕ := (Nat.primesLE x).filter (fun p : ℕ ↦ (p : ℝ) ≤ zfn x)
  let P₂ : Finset ℕ := (Nat.primesLE x).filter (fun p : ℕ ↦ zfn x < (p : ℝ) ∧ (p : ℝ) ≤ t₁fn x)
  let P₃ : Finset ℕ := (Nat.primesLE x).filter (fun p : ℕ ↦ t₁fn x < (p : ℝ))
  have hP_split : ∑ p ∈ Nat.primesLE x, fLog p ≤
      (∑ p ∈ P₁, fLog p) + (∑ p ∈ P₂, fLog p) + (∑ p ∈ P₃, fLog p) := by
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Nat.primesLE x)
      (fun p : ℕ ↦ (p : ℝ) ≤ zfn x) fLog).symm
    have hP23 : (Nat.primesLE x).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ zfn x) = P₂ ∪ P₃ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, P₂, P₃, not_le]
      constructor
      · rintro ⟨hp, hgt⟩
        rcases le_or_gt (p : ℝ) (t₁fn x) with hle | hgt2
        · exact Or.inl ⟨hp, hgt, hle⟩
        · exact Or.inr ⟨hp, hgt2⟩
      · rintro (⟨hp, hgt, _⟩ | ⟨hp, hgt2⟩)
        · exact ⟨hp, hgt⟩
        · exact ⟨hp, ht1_gt_z.trans_lt hgt2⟩
    have hdisj : Disjoint P₂ P₃ := by
      rw [Finset.disjoint_left]
      intro p hp2 hp3
      rw [Finset.mem_filter] at hp2 hp3
      linarith
    rw [hsplit1, hP23, Finset.sum_union hdisj, ← add_assoc]
  have hS1_sum : ∑ p ∈ P₁, fLog p ≤
      (2 * zfn x / Real.log (zfn x)) * Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) :=
    upper_part1_sum_le hσx hz3 (hZ₀ (zfn x) hzZ₀)
  have hS2_sum : ∑ p ∈ P₂, fLog p ≤
      (1 + δ) * (1 / Real.log (zfn x) + 1 / (Real.log (zfn x)) ^ 2) / σfn x :=
    upper_part2_sum_le hσx (by linarith) (by linarith)
      (fun t ht ↦ (hA₀ t (hzA₀.trans ht.1)).2)
  have hS3_sum : ∑ p ∈ P₃, fLog p ≤
      2 * Real.log 4 * ((x : ℝ) ^ (-σfn x) + ((1 + σfn x) / σfn x) * Real.exp (-1)) * σfn x :=
    upper_part3_sum_le hx1 hσx hσ_le1
  have hlog_total :
      Real.log (sumDivRadical x / (x : ℝ)) ≤
        (1 / 2 : ℝ) * Lfn x +
          (2 * zfn x / Real.log (zfn x)) * Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) +
          (1 + δ) * (1 / Real.log (zfn x) + 1 / (Real.log (zfn x)) ^ 2) / σfn x +
          2 * Real.log 4 * ((x : ℝ) ^ (-σfn x) +
            ((1 + σfn x) / σfn x) * Real.exp (-1)) * σfn x := by
    have hhalf : σfn x * Real.log (x : ℝ) = (1 / 2 : ℝ) * Lfn x := by
      rw [hL_eq]; ring
    linarith [hlog_le_prod, hP_split, hS1_sum, hS2_sum, hS3_sum]
  have hdiv_L := div_le_div_of_nonneg_right hlog_total hL_pos.le
  have hdiv_eq :
      ((1 / 2 : ℝ) * Lfn x +
          (2 * zfn x / Real.log (zfn x)) * Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) +
          (1 + δ) * (1 / Real.log (zfn x) + 1 / (Real.log (zfn x)) ^ 2) / σfn x +
          2 * Real.log 4 * ((x : ℝ) ^ (-σfn x) +
            ((1 + σfn x) / σfn x) * Real.exp (-1)) * σfn x) / Lfn x =
        (1 / 2 : ℝ) +
          (2 * zfn x / Real.log (zfn x)) * Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) / Lfn x +
          (1 + δ) * (1 / Real.log (zfn x) + 1 / (Real.log (zfn x)) ^ 2) / (σfn x * Lfn x) +
          (2 * Real.log 4 * ((x : ℝ) ^ (-σfn x) +
            ((1 + σfn x) / σfn x) * Real.exp (-1)) * σfn x) / Lfn x := by
    field_simp
  have hsum4 :
      (1 / 2 : ℝ) +
          (2 * zfn x / Real.log (zfn x)) * Real.log (1 + 1 / (2 * (σfn x * Real.log 2))) / Lfn x +
          (1 + δ) * (1 / Real.log (zfn x) + 1 / (Real.log (zfn x)) ^ 2) / (σfn x * Lfn x) +
          (2 * Real.log 4 * ((x : ℝ) ^ (-σfn x) +
            ((1 + σfn x) / σfn x) * Real.exp (-1)) * σfn x) / Lfn x ≤
        (1 / 2 : ℝ) + ε / 4 + ((1 + δ) / 2 + ε / 4) + ε / 4 := by
    linarith [hS1_bd, hS2_bd, hS3_bd]
  linarith [hdiv_L, hdiv_eq, hsum4]




end Papers.arxiv_2401_10497

end
