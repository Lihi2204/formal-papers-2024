module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Pelekis, "A binomial random
   multigraph", arXiv:2401.00543 (v1), https://arxiv.org/abs/2401.00543. Original paper copyright
   (c) 2023 Christos Pelekis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00543.Monotonicity

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Binomial.StochasticOrder

/-!
# Simplicity Threshold in Complete Uniform Binomial Random Multigraphs

This module formalizes the simplicity threshold results and supporting binomial and shadow estimates
from Christos Pelekis, *A binomial random multigraph* (`arXiv:2401.00543v1`):

- **Binomial upper-tail lower bound**: for fixed `k ≥ 3`, `ε ∈ (0, 1]`, and `c > 0`, if
  `m n ≥ c * n ^ (k - 2)` eventually and `p n ≈ n ^ (-(k - 1 - ε))`, then eventually
  `Bin(m n, p n).real (Set.Ici 2) ≥ n ^ (-(2 - ε))`, proved uniformly without the false
  Kaas–Buhrman median step at `ε = 1, c ≥ 1` (paired with the concrete counterexample
  `bin_ineq_kaas_buhrman_counterexample`).
- **Uniform heavy-pair lower bound on shadows**: for fixed `k ≥ 3`, there exist `c₁, c₂ > 0` and
  `N₀` such that every `𝒟 ∈ (HypergraphM.completeUniform n k _).shadow` has at least
  `c₂ * n ^ 2` pairs `e : EdgePair n` with multiplicity `≥ c₁ * n ^ (k - 2)`.
- **Independent binomial product law on `2`-uniform hypergraphs**: `binomialMultigraph q 𝒟`
  equals `Measure.pi (fun e ↦ Bin(𝒟.multiplicity e.toFinset, q))`, yielding the second-moment
  upper bound on `Pr(G(n, q; 𝒟).IsSimple)`.
- **Simplicity threshold**: `Pr(G(n, p n; binom([n], k)).IsSimple) → 1` when `p n ≪ n ^ (-k)`
  and `→ 0` when `p n ≫ n ^ (-(k - 1))`, proved in the supercritical regime by clamping
  `q n = min (p n) (n ^ (-(k - 2)))` without the false `ε`-gap claim (paired with the concrete
  counterexample `simpleThreshold_proof_eps_counterexample`).

## Main declarations

- `binomial_real_Ici_two_ge_of_mul_le`, `binomial_real_Ici_two_ge_of_le`,
  `binomial_real_Ici_two_ge`, `bin_ineq_kaas_buhrman_counterexample`.
- `multiPairs`, `heavyPairs`, `HypergraphM.sum_multiplicity_eq_card_of_isUniform_two`,
  `HypergraphM.multiplicity_le_subsetDeg_of_mem_shadow`, `card_heavyPairs_ge`.
- `HypergraphM.binomialMultigraph_eq_pi_binomial_of_isUniform_two`.
- `tendsto_binomialMultigraph_completeUniform_isSimple_one`,
  `tendsto_binomialMultigraph_completeUniform_isSimple_zero`,
  `simpleThreshold_proof_eps_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2401.00543v1`):
  - `\label{bin_ineq}` (Lemma 6.1, `main.tex:731-758`): `binomial_real_Ici_two_ge_of_le`,
    `binomial_real_Ici_two_ge`, `bin_ineq_kaas_buhrman_counterexample`.
  - Heavy-pair shadow lower bound (`main.tex:769-790`): `multiPairs`, `heavyPairs`,
    `card_heavyPairs_ge`.
  - `\label{thm:simple0}` (Theorem 1.4, `main.tex:314-326, 794-855`):
    `tendsto_binomialMultigraph_completeUniform_isSimple_one`,
    `tendsto_binomialMultigraph_completeUniform_isSimple_zero`,
    `simpleThreshold_proof_eps_counterexample`.

## Formalization notes

See `Papers/arxiv_2401_00543/README.md` (`## Formalization Notes`) for notes on the
Kaas–Buhrman median step at `ε = 1, c ≥ 1` in `\label{bin_ineq}` (`main.tex:751`) and the
`ε`-gap step in the proof of `\label{thm:simple0}` (`main.tex:829`), refuted by
`bin_ineq_kaas_buhrman_counterexample` and `simpleThreshold_proof_eps_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

namespace Papers.arxiv_2401_00543

/-! ### 1. Binomial upper-tail lower bound and Kaas–Buhrman counterexample -/

private lemma one_sub_pow_ge_half_of_mul_le (m : ℕ) (q : I) (hmq : (m : ℝ) * (q : ℝ) ≤ 1 / 2) :
    1 / 2 ≤ (1 - (q : ℝ)) ^ (m - 2) := by
  have h1q0 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  have h1q1 : 1 - (q : ℝ) ≤ 1 := sub_le_self 1 q.2.1
  have hbern : 1 - (m : ℝ) * (q : ℝ) ≤ (1 - (q : ℝ)) ^ m := by
    simpa [sub_eq_add_neg] using
      one_add_mul_le_pow (a := -(q : ℝ)) (by linarith [q.2.2]) m
  have hpow : (1 - (q : ℝ)) ^ m ≤ (1 - (q : ℝ)) ^ (m - 2) :=
    pow_le_pow_of_le_one h1q0 h1q1 (Nat.sub_le m 2)
  linarith

private lemma choose_two_ge_sq_div_four {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ 2 / 4 ≤ (m.choose 2 : ℝ) := by
  have hnat : m ^ 2 ≤ 4 * m.choose 2 := by
    rw [Nat.choose_two_right]
    have hd : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
    have hmul : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' hd
    have hpred : m ≤ 2 * (m - 1) := by omega
    nlinarith
  have hreal : (m : ℝ) ^ 2 ≤ 4 * (m.choose 2 : ℝ) := by exact_mod_cast hnat
  linarith

private lemma binomial_real_Ici_two_mono_trials {m₀ m : ℕ} (hm : m₀ ≤ m) (q : I) :
    (ProbabilityTheory.binomial m₀ q).real (Set.Ici 2) ≤
      (ProbabilityTheory.binomial m q).real (Set.Ici 2) := by
  have hcompl : ∀ n : ℕ,
      (ProbabilityTheory.binomial n q).real (Set.Ici 2) =
        1 - cdf Bin(ℝ, n, q) (1 : ℝ) := fun n ↦ by
    rw [Measure.cdf_map_natCast _ zero_le_one, Nat.floor_one,
      show Set.Ici (2 : ℕ) = (Set.Iic 1)ᶜ by ext k; simp; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  rw [hcompl m₀, hcompl m]
  linarith [TauCeti.Probability.cdf_map_cast_binomial_le_of_le_trials hm q (1 : ℝ)]

/-- Quantitative binomial upper-tail lower bound: whenever `2 ≤ m₀ ≤ m` and `m₀ * q ≤ 1 / 2`,
`Pr(Bin(m, q) ≥ 2) ≥ (m₀ * q) ^ 2 / 8`. -/
theorem binomial_real_Ici_two_ge_of_mul_le {m₀ m : ℕ} (hm0 : 2 ≤ m₀) (hm : m₀ ≤ m) (q : I)
    (hmq : (m₀ : ℝ) * (q : ℝ) ≤ 1 / 2) :
    ((m₀ : ℝ) * (q : ℝ)) ^ 2 / 8 ≤ (ProbabilityTheory.binomial m q).real (Set.Ici 2) := by
  have hmono_trials := binomial_real_Ici_two_mono_trials hm q
  have hsing_le : (ProbabilityTheory.binomial m₀ q).real {2} ≤
      (ProbabilityTheory.binomial m₀ q).real (Set.Ici 2) :=
    measureReal_mono (Set.singleton_subset_iff.mpr (by simp))
  rw [ProbabilityTheory.binomial_real_singleton] at hsing_le
  have hch := choose_two_ge_sq_div_four hm0
  have htail := one_sub_pow_ge_half_of_mul_le m₀ q hmq
  have hq2 : 0 ≤ (q : ℝ) ^ 2 := sq_nonneg _
  have hchoose_nn : 0 ≤ (m₀.choose 2 : ℝ) := Nat.cast_nonneg _
  have hcalc : ((m₀ : ℝ) * (q : ℝ)) ^ 2 / 8 ≤
      (m₀.choose 2 : ℝ) * (q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ (m₀ - 2) := by
    calc ((m₀ : ℝ) * (q : ℝ)) ^ 2 / 8
        = ((m₀ : ℝ) ^ 2 / 4) * (q : ℝ) ^ 2 * (1 / 2) := by ring
      _ ≤ (m₀.choose 2 : ℝ) * (q : ℝ) ^ 2 * (1 / 2) := by gcongr
      _ ≤ (m₀.choose 2 : ℝ) * (q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ (m₀ - 2) := by
          exact mul_le_mul_of_nonneg_left htail (mul_nonneg hchoose_nn hq2)
  exact hcalc.trans (hsing_le.trans hmono_trials)

/-- General binomial upper-tail lower bound for any `k ≥ 3`, `ε ∈ (0, 1]`, `c > 0`, and
sequences `m n ≥ c * n ^ (k - 2)` and `p n ≥ 1 / n ^ (k - 1 - ε)` eventually. -/
theorem binomial_real_Ici_two_ge_of_le {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {c : ℝ} (hc : 0 < c) {m : ℕ → ℕ}
    (hm : ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ^ (k - 2) ≤ (m n : ℝ))
    {p : ℕ → I}
    (hp : ∀ᶠ (n : ℕ) in atTop, 1 / (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ (p n : ℝ)) :
    ∀ᶠ (n : ℕ) in atTop,
      1 / (n : ℝ) ^ ((2 : ℝ) - ε) ≤ (ProbabilityTheory.binomial (m n) (p n)).real (Set.Ici 2) := by
  let c' : ℝ := min c (1 / 2)
  have hc'pos : 0 < c' := lt_min hc (by norm_num)
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'half : c' ≤ 1 / 2 := min_le_right _ _
  let m₀ : ℕ → ℕ := fun n ↦ Nat.floor (c' * (n : ℝ) ^ (k - 2))
  let q₀ : ℕ → I := fun n ↦ Set.projIcc 0 1 zero_le_one (1 / (n : ℝ) ^ ((k : ℝ) - 1 - ε))
  have hk2_pos : 0 < k - 2 := by omega
  have hgrow : Tendsto (fun n : ℕ ↦ c' * (n : ℝ) ^ (k - 2)) atTop atTop :=
    Tendsto.const_mul_atTop hc'pos
      ((tendsto_pow_atTop hk2_pos.ne').comp tendsto_natCast_atTop_atTop)
  have hge2 : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ≤ c' * (n : ℝ) ^ (k - 2) :=
    hgrow.eventually_ge_atTop 2
  have hε_grow : Tendsto (fun n : ℕ ↦ (c' ^ 2 / 32) * (n : ℝ) ^ ε) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop hε0).comp tendsto_natCast_atTop_atTop)
  have hrpow_ge : ∀ᶠ (n : ℕ) in atTop, 1 ≤ (c' ^ 2 / 32) * (n : ℝ) ^ ε :=
    hε_grow.eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (1 : ℕ), hm, hp, hge2, hrpow_ge] with
      n hn1 hmn hpn hn_two hrpow
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hexp_nn : 0 ≤ (k : ℝ) - 1 - ε := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpow_ge1 : 1 ≤ (n : ℝ) ^ ((k : ℝ) - 1 - ε) := Real.one_le_rpow hn_one hexp_nn
  have hq0_mem : 1 / (n : ℝ) ^ ((k : ℝ) - 1 - ε) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ hpow_ge1 (by positivity)⟩
  have hq0_coe : (q₀ n : ℝ) = 1 / (n : ℝ) ^ ((k : ℝ) - 1 - ε) := by
    change (Set.projIcc 0 1 zero_le_one (1 / (n : ℝ) ^ ((k : ℝ) - 1 - ε)) : ℝ) = _
    rw [Set.projIcc_of_mem zero_le_one hq0_mem]
  have hq0_le : q₀ n ≤ p n := by
    change (q₀ n : ℝ) ≤ (p n : ℝ)
    rw [hq0_coe]
    exact hpn
  have hm0_ge2 : 2 ≤ m₀ n := Nat.le_floor hn_two
  have hm0_le_real : (m₀ n : ℝ) ≤ c' * (n : ℝ) ^ (k - 2) :=
    Nat.floor_le (by positivity)
  have hm0_le_m : m₀ n ≤ m n := by
    have hm_real : (m₀ n : ℝ) ≤ (m n : ℝ) :=
      hm0_le_real.trans ((mul_le_mul_of_nonneg_right hc'c (by positivity)).trans hmn)
    exact Nat.cast_le.mp hm_real
  have hcast_k2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  have hnpow_eq : (n : ℝ) ^ (k - 2) = (n : ℝ) ^ ((k : ℝ) - 2) := by
    rw [← Real.rpow_natCast, hcast_k2]
  have hmul_le_half : (m₀ n : ℝ) * (q₀ n : ℝ) ≤ 1 / 2 := by
    have hε_le1 : (n : ℝ) ^ (ε - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_one (by linarith)
    rw [hq0_coe, mul_one_div]
    calc (m₀ n : ℝ) / (n : ℝ) ^ ((k : ℝ) - 1 - ε)
        ≤ c' * (n : ℝ) ^ ((k : ℝ) - 2) / (n : ℝ) ^ ((k : ℝ) - 1 - ε) := by
            gcongr; exact (by rw [← hnpow_eq]; exact hm0_le_real)
      _ = c' * (n : ℝ) ^ (ε - 1) := by
            rw [mul_div_assoc, ← Real.rpow_sub hn_pos]
            congr 2; ring
      _ ≤ c' * 1 := mul_le_mul_of_nonneg_left hε_le1 hc'pos.le
      _ ≤ 1 / 2 := by linarith
  have hm0_lower : c' / 2 * (n : ℝ) ^ (k - 2) ≤ (m₀ n : ℝ) := by
    have hlt : c' * (n : ℝ) ^ (k - 2) - 1 < (m₀ n : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hbase := binomial_real_Ici_two_ge_of_mul_le hm0_ge2 hm0_le_m (q₀ n) hmul_le_half
  have hprob_mono := ProbabilityTheory.binomial_real_Ici_mono_prob (m n) hq0_le 2
  have hlower : (c' ^ 2 / 32) * (n : ℝ) ^ (2 * ε - 2) ≤ ((m₀ n : ℝ) * (q₀ n : ℝ)) ^ 2 / 8 := by
    have hprod_lb : c' / 2 * (n : ℝ) ^ (ε - 1) ≤ (m₀ n : ℝ) * (q₀ n : ℝ) := by
      calc c' / 2 * (n : ℝ) ^ (ε - 1)
          = c' / 2 * (n : ℝ) ^ ((k : ℝ) - 2) / (n : ℝ) ^ ((k : ℝ) - 1 - ε) := by
              rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; ring
        _ ≤ (m₀ n : ℝ) / (n : ℝ) ^ ((k : ℝ) - 1 - ε) := by
              gcongr; exact (by rw [← hnpow_eq]; exact hm0_lower)
        _ = (m₀ n : ℝ) * (q₀ n : ℝ) := by rw [hq0_coe, mul_one_div]
    have hsq_lb : (c' / 2 * (n : ℝ) ^ (ε - 1)) ^ 2 / 8 ≤ ((m₀ n : ℝ) * (q₀ n : ℝ)) ^ 2 / 8 := by
      gcongr
    refine le_trans ?_ hsq_lb
    have hpow2 : ((n : ℝ) ^ (ε - 1)) ^ 2 = (n : ℝ) ^ (2 * ε - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [mul_pow, hpow2]
    ring_nf; rfl
  have hfinal : 1 / (n : ℝ) ^ ((2 : ℝ) - ε) ≤ (c' ^ 2 / 32) * (n : ℝ) ^ (2 * ε - 2) := by
    have hrhs : (c' ^ 2 / 32) * (n : ℝ) ^ (2 * ε - 2) =
        ((c' ^ 2 / 32) * (n : ℝ) ^ ε) * (n : ℝ) ^ (ε - 2) := by
      rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
    have hlhs : 1 / (n : ℝ) ^ ((2 : ℝ) - ε) = 1 * (n : ℝ) ^ (ε - 2) := by
      rw [one_mul, one_div, ← Real.rpow_neg hn_pos.le]; congr 1; ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hn_pos.le _)
  exact hfinal.trans (hlower.trans (hbase.trans hprob_mono))

/-- Binomial upper-tail lower bound for `Bin(m n, n ^ (-(k - 1 - ε)))`:
for `k ≥ 3`, `ε ∈ (0, 1]`, `c > 0`, and `m n ≥ c * n ^ (k - 2)` eventually,
`Pr(Bin(m n, p n) ≥ 2) ≥ 1 / n ^ (2 - ε)` eventually. -/
theorem binomial_real_Ici_two_ge {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {c : ℝ} (hc : 0 < c) {m : ℕ → ℕ}
    (hm : ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ^ (k - 2) ≤ (m n : ℝ)) :
    ∀ᶠ (n : ℕ) in atTop,
      1 / (n : ℝ) ^ ((2 : ℝ) - ε) ≤
        (ProbabilityTheory.binomial (m n)
          (Set.projIcc 0 1 zero_le_one (1 / (n : ℝ) ^ ((k : ℝ) - 1 - ε)))).real (Set.Ici 2) := by
  refine binomial_real_Ici_two_ge_of_le hk hε0 hε1 hc hm ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hexp_nn : 0 ≤ (k : ℝ) - 1 - ε := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hmem : 1 / (n : ℝ) ^ ((k : ℝ) - 1 - ε) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (Real.one_le_rpow hn_one hexp_nn) (by positivity)⟩
  change _ ≤ (Set.projIcc 0 1 zero_le_one (1 / (n : ℝ) ^ ((k : ℝ) - 1 - ε)) : ℝ)
  rw [Set.projIcc_of_mem zero_le_one hmem]

/-- Counterexample refuting the Kaas–Buhrman median step for `Bin(n^(k-2), n^(-(k-2))) ≥ 2` at
`n = 3, k = 3`: `Bin(3, 1 / 3).real (Set.Ici 2) = 7 / 27 < 1 / 2`. -/
theorem bin_ineq_kaas_buhrman_counterexample :
    (ProbabilityTheory.binomial 3 ⟨1 / 3, by norm_num, by norm_num⟩).real (Set.Ici 2) = 7 / 27 ∧
      (ProbabilityTheory.binomial 3 ⟨1 / 3, by norm_num, by norm_num⟩).real (Set.Ici 2) <
        1 / 2 := by
  let p : I := ⟨1 / 3, by norm_num, by norm_num⟩
  have hcompl : (ProbabilityTheory.binomial 3 p).real (Set.Ici 2) =
      1 - (ProbabilityTheory.binomial 3 p).real (Set.Iic 1) := by
    rw [show Set.Ici (2 : ℕ) = (Set.Iic 1)ᶜ by ext k; simp; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hIic1 : (Set.Iic (1 : ℕ) : Set ℕ) = {0} ∪ {1} := by
    ext k; simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]; omega
  have hdisj : Disjoint ({0} : Set ℕ) {1} := by simp
  have hsum : (ProbabilityTheory.binomial 3 p).real (Set.Iic 1) =
      (ProbabilityTheory.binomial 3 p).real {0} + (ProbabilityTheory.binomial 3 p).real {1} := by
    rw [hIic1, measureReal_union hdisj MeasurableSet.of_discrete]
  have h0 : (ProbabilityTheory.binomial 3 p).real {0} = 8 / 27 := by
    rw [ProbabilityTheory.binomial_real_singleton]
    norm_num [p]
  have h1 : (ProbabilityTheory.binomial 3 p).real {1} = 12 / 27 := by
    rw [ProbabilityTheory.binomial_real_singleton]
    norm_num [p]
  have hval : (ProbabilityTheory.binomial 3 p).real (Set.Ici 2) = 7 / 27 := by
    linarith [hcompl, hsum, h0, h1]
  exact ⟨hval, by linarith⟩

/-! ### 2. Doubleton multiplicity lower bound on shadows -/

/-- Pairs `e : EdgePair n` appearing with multiplicity at least `2` in `𝒟`. -/
def multiPairs {n : ℕ} (𝒟 : HypergraphM n) : Finset (EdgePair n) :=
  Finset.univ.filter fun e ↦ 2 ≤ 𝒟.multiplicity e.toFinset

/-- Definitional unfolding of `multiPairs`. -/
lemma multiPairs_def {n : ℕ} (𝒟 : HypergraphM n) :
    multiPairs 𝒟 = Finset.univ.filter fun e ↦ 2 ≤ 𝒟.multiplicity e.toFinset := by
  unfold multiPairs; rfl

/-- Membership characterization for `multiPairs`. -/
@[simp, grind =] lemma mem_multiPairs {n : ℕ} (𝒟 : HypergraphM n) (e : EdgePair n) :
    e ∈ multiPairs 𝒟 ↔ 2 ≤ 𝒟.multiplicity e.toFinset := by
  simp [multiPairs_def]

/-- Pairs `e : EdgePair n` appearing with multiplicity at least `c * n ^ (k - 2)` in `𝒟`. -/
noncomputable def heavyPairs (n k : ℕ) (c : ℝ) (𝒟 : HypergraphM n) : Finset (EdgePair n) :=
  Finset.univ.filter fun e ↦ Nat.ceil (c * (n : ℝ) ^ (k - 2)) ≤ 𝒟.multiplicity e.toFinset

/-- Definitional unfolding of `heavyPairs`. -/
lemma heavyPairs_def (n k : ℕ) (c : ℝ) (𝒟 : HypergraphM n) :
    heavyPairs n k c 𝒟 =
      Finset.univ.filter fun e ↦ Nat.ceil (c * (n : ℝ) ^ (k - 2)) ≤ 𝒟.multiplicity e.toFinset := by
  unfold heavyPairs; rfl

/-- Membership characterization for `heavyPairs`. -/
@[simp, grind =] lemma mem_heavyPairs (n k : ℕ) (c : ℝ) (𝒟 : HypergraphM n) (e : EdgePair n) :
    e ∈ heavyPairs n k c 𝒟 ↔ c * (n : ℝ) ^ (k - 2) ≤ (𝒟.multiplicity e.toFinset : ℝ) := by
  simp [heavyPairs_def, Nat.ceil_le]

namespace HypergraphM

/-- For a `2`-uniform hypergraph `𝒟`, the sum of pair multiplicities equals `𝒟.card`. -/
lemma sum_multiplicity_eq_card_of_isUniform_two {n : ℕ} {𝒟 : HypergraphM n}
    (h𝒟 : 𝒟.IsUniform 2) :
    ∑ e : EdgePair n, 𝒟.multiplicity e.toFinset = 𝒟.card := by
  classical
  rcases 𝒟 with ⟨E, hE⟩
  rw [isUniform_iff] at h𝒟
  simp only [multiplicity_def, card_def] at h𝒟 ⊢
  induction E using Multiset.induction with
  | empty => simp
  | cons H E ih =>
    have hH2 : H.card = 2 := h𝒟 H (Multiset.mem_cons_self _ _)
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have hE2 : ∀ H' ∈ E, H'.card = 2 := fun H' hH' ↦ h𝒟 H' (Multiset.mem_cons_of_mem hH')
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hH2
    let e₀ : EdgePair n := EdgePair.mk' huv
    have he₀ : e₀.toFinset = ({u, v} : Finset (Fin n)) := EdgePair.toFinset_mk' huv
    simp_rw [Multiset.count_cons]
    rw [Finset.sum_add_distrib, ih hE' hE2, Multiset.card_cons]
    congr 1
    rw [Finset.sum_eq_single e₀]
    · simp [he₀]
    · intro e _ hne
      have hneq : e.toFinset ≠ e₀.toFinset := fun h ↦ hne (EdgePair.toFinset_injective h)
      rw [← he₀]
      simp [hneq]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Every `𝒟 ∈ ℋ.shadow` has pair multiplicities bounded by the corresponding pair degrees
`ℋ.subsetDeg`. -/
lemma multiplicity_le_subsetDeg_of_mem_shadow {n : ℕ} {ℋ 𝒟 : HypergraphM n}
    (h𝒟 : 𝒟 ∈ ℋ.shadow) (e : EdgePair n) :
    𝒟.multiplicity e.toFinset ≤ ℋ.subsetDeg e.toFinset := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Multiset.induction generalizing 𝒟 with
  | empty =>
    have heq : (⟨0, hE⟩ : HypergraphM n) = empty n := rfl
    rw [heq, shadow_empty, Multiset.mem_singleton] at h𝒟
    subst h𝒟
    simp [multiplicity_def, subsetDeg_def]
  | cons H E ih =>
    have hH : 2 ≤ H.card := hE H (Multiset.mem_cons_self _ _)
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have h1 : (⟨H ::ₘ E, hE⟩ : HypergraphM n) = (⟨E, hE'⟩ : HypergraphM n).cons H hH := rfl
    rw [h1, shadow_cons, Multiset.mem_bind] at h𝒟
    rcases h𝒟 with ⟨e', he', h𝒟'⟩
    rw [Multiset.mem_map] at h𝒟'
    rcases h𝒟' with ⟨𝒟₀, h𝒟₀, rfl⟩
    have hih := ih hE' h𝒟₀
    rw [multiplicity_def, cons_edges, Multiset.count_cons, ← multiplicity_def,
      h1, subsetDeg_def, cons_edges, Multiset.filter_cons]
    have hdeg : (Multiset.filter (fun H_1 ↦ e.toFinset ⊆ H_1) E).card =
        (⟨E, hE'⟩ : HypergraphM n).subsetDeg e.toFinset := rfl
    by_cases heq : e.toFinset = e'.toFinset
    · have hsub : e.toFinset ⊆ H := heq ▸ (mem_doubletons H e').mp he'
      rw [show (if e.toFinset = e'.toFinset then 1 else 0) = 1 by simp [heq],
        show (if e.toFinset ⊆ H then {H} else (0 : Multiset (Finset (Fin n)))) = {H} by
          simp [hsub],
        Multiset.singleton_add, Multiset.card_cons, hdeg]
      exact Nat.add_le_add_right hih 1
    · rw [show (if e.toFinset = e'.toFinset then 1 else 0) = 0 by simp [heq], add_zero]
      by_cases hsub : e.toFinset ⊆ H
      · rw [show (if e.toFinset ⊆ H then {H} else (0 : Multiset (Finset (Fin n)))) = {H} by
            simp [hsub],
          Multiset.singleton_add, Multiset.card_cons, hdeg]
        exact Nat.le_succ_of_le hih
      · rw [show (if e.toFinset ⊆ H then {H} else (0 : Multiset (Finset (Fin n)))) = 0 by
            simp [hsub],
          zero_add, hdeg]
        exact hih

end HypergraphM

private lemma descFactorial_le_pow (m r : ℕ) : m.descFactorial r ≤ m ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le m r) ih

private lemma pow_le_two_pow_mul_descFactorial_self {n k : ℕ} (hn : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * n.descFactorial k := by
  have hprod_le : (∏ _ ∈ Finset.range k, n) ≤ ∏ i ∈ Finset.range k, (2 * (n - i)) := by
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    omega
  have hdesc : ∏ i ∈ Finset.range k, (n - i) = n.descFactorial k := by
    clear hn hprod_le
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
  simpa [Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib, hdesc] using hprod_le

/-- Uniform lower bound on the number of heavy pairs across all shadows `𝒟 ∈ 𝒮(binom([n], k))`:
for fixed `k ≥ 3`, there exist constants `c₁, c₂ > 0` and `N₀` such that for all `n ≥ N₀` and
every `𝒟 ∈ (HypergraphM.completeUniform n k _).shadow`, at least `c₂ * n ^ 2` pairs
`e : EdgePair n` satisfy `𝒟.multiplicity e.toFinset ≥ c₁ * n ^ (k - 2)`. -/
theorem card_heavyPairs_ge {k : ℕ} (hk : 3 ≤ k) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ 𝒟 ∈ (HypergraphM.completeUniform n k (by omega)).shadow,
        c₂ * (n : ℝ) ^ 2 ≤ ((heavyPairs n k c₁ 𝒟).card : ℝ) := by
  classical
  let D : ℝ := ((2 ^ k * k.factorial : ℕ) : ℝ)
  have hDpos : 0 < D := by
    dsimp [D]
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.factorial_pos k)
  let c : ℝ := 1 / (2 * D)
  have hcpos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hcpos, c, hcpos, 2 * k, fun n hn 𝒟 h𝒟 ↦ ?_⟩
  have hnk : (n : ℝ) ^ k / D ≤ (n.choose k : ℝ) := by
    have hnat : n ^ k ≤ (2 ^ k * k.factorial) * n.choose k := by
      rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact pow_le_two_pow_mul_descFactorial_self hn
    have hreal : (n : ℝ) ^ k ≤ D * (n.choose k : ℝ) := by dsimp [D]; exact_mod_cast hnat
    rw [div_le_iff₀ hDpos]; linarith
  have hsum : (∑ e : EdgePair n, (𝒟.multiplicity e.toFinset : ℝ)) = (n.choose k : ℝ) := by
    have hnat : ∑ e : EdgePair n, 𝒟.multiplicity e.toFinset = n.choose k := by
      rw [HypergraphM.sum_multiplicity_eq_card_of_isUniform_two
          (HypergraphM.isUniform_of_mem_shadow h𝒟),
        HypergraphM.card_of_mem_shadow h𝒟, HypergraphM.card_completeUniform]
    exact_mod_cast hnat
  have hmult_le : ∀ e : EdgePair n, (𝒟.multiplicity e.toFinset : ℝ) ≤ (n : ℝ) ^ (k - 2) := by
    intro e
    have h1 := HypergraphM.multiplicity_le_subsetDeg_of_mem_shadow h𝒟 e
    rw [HypergraphM.subsetDeg_completeUniform_pair (by omega) e] at h1
    have h2 : (n - 2).choose (k - 2) ≤ n ^ (k - 2) :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (k - 2))).trans <|
        (Nat.descFactorial_eq_factorial_mul_choose _ _).symm.le.trans <|
          (descFactorial_le_pow (n - 2) (k - 2)).trans (Nat.pow_le_pow_left (Nat.sub_le n 2) _)
    exact_mod_cast h1.trans h2
  let F : Finset (EdgePair n) := heavyPairs n k c 𝒟
  have hsplit : ∑ e : EdgePair n, (𝒟.multiplicity e.toFinset : ℝ) =
      (∑ e ∈ F, (𝒟.multiplicity e.toFinset : ℝ)) +
        ∑ e ∈ Finset.univ \ F, (𝒟.multiplicity e.toFinset : ℝ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ F), add_comm]
  have hF_ub : ∑ e ∈ F, (𝒟.multiplicity e.toFinset : ℝ) ≤ (F.card : ℝ) * (n : ℝ) ^ (k - 2) :=
    (Finset.sum_le_sum fun e _ ↦ hmult_le e).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hFc_ub : ∑ e ∈ Finset.univ \ F, (𝒟.multiplicity e.toFinset : ℝ) ≤
      (n : ℝ) ^ 2 * (c * (n : ℝ) ^ (k - 2)) := by
    have hterm : ∀ e ∈ Finset.univ \ F,
        (𝒟.multiplicity e.toFinset : ℝ) ≤ c * (n : ℝ) ^ (k - 2) := fun e he ↦ by
      have hnot : e ∉ F := (Finset.mem_sdiff.mp he).2
      rw [show F = heavyPairs n k c 𝒟 from rfl, mem_heavyPairs] at hnot
      exact (lt_of_not_ge hnot).le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard : (Finset.univ \ F).card ≤ n ^ 2 := by
      have h1 : (Finset.univ \ F).card ≤ Fintype.card (EdgePair n) := Finset.card_le_univ _
      rw [card_edgePair, Nat.choose_two_right] at h1
      exact h1.trans ((Nat.div_le_self _ 2).trans (by nlinarith [Nat.sub_le n 1]))
    exact_mod_cast hcard
  have hpow_split : (n : ℝ) ^ k = (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) := by
    rw [← pow_add, show 2 + (k - 2) = k by omega]
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ (k - 2) := by
    have hn_pos : 0 < n := by omega
    positivity
  have hineq : (n : ℝ) ^ k / D ≤
      (F.card : ℝ) * (n : ℝ) ^ (k - 2) + (n : ℝ) ^ 2 * (c * (n : ℝ) ^ (k - 2)) := by
    linarith [hnk, hsum, hsplit, hF_ub, hFc_ub]
  have hineq2 : c * (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) ≤ (F.card : ℝ) * (n : ℝ) ^ (k - 2) := by
    have heq1 : (n : ℝ) ^ k / D - (n : ℝ) ^ 2 * (c * (n : ℝ) ^ (k - 2)) =
        c * (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) := by
      rw [hpow_split]; dsimp [c]; field_simp [hDpos.ne']; ring
    linarith [hineq]
  exact le_of_mul_le_mul_right hineq2 hnk_pos

/-! ### 3. Independent binomial coordinate law on `2`-uniform hypergraphs -/

namespace HypergraphM

private lemma multigraphConv_pairTrialLaw_singleton' {n : ℕ} (p : I) (e₀ : EdgePair n)
    (μ : Measure (Multigraph n)) (G : Multigraph n) :
    multigraphConv (pairTrialLaw p e₀) μ {G} =
      ENNReal.ofReal (1 - (p : ℝ)) * μ {G} +
        if 1 ≤ G e₀ then ENNReal.ofReal (p : ℝ) * μ {G - Multigraph.singleEdge e₀} else 0 := by
  rw [multigraphConv_def, pairTrialLaw_def, Measure.add_prod,
    Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.dirac_prod, Measure.map_add _ _ Measurable.of_discrete,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton G),
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton G),
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have h1 :
      Prod.mk (Multigraph.empty n) ⁻¹' ((fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ⁻¹' {G}) =
        {G} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by ext e; simpa using congrFun h e, fun h ↦ by subst h; ext e; simp⟩
  have h2 :
      Prod.mk (Multigraph.singleEdge e₀) ⁻¹'
          ((fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ⁻¹' {G}) =
        if 1 ≤ G e₀ then {G - Multigraph.singleEdge e₀} else ∅ := by
    split_ifs with hG
    · ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hy ↦ by subst hy; ext e; simp, fun hy ↦ ?_⟩
      subst hy; ext e
      by_cases he : e = e₀
      · subst he; simp only [Pi.add_apply, Multigraph.singleEdge_apply, ↓reduceIte, Pi.sub_apply]
        omega
      · simp [he]
    · ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hy
      have h0 : (Multigraph.singleEdge e₀ + y) e₀ = G e₀ := congrFun hy e₀
      simp only [Pi.add_apply, Multigraph.singleEdge_apply, ↓reduceIte] at h0
      omega
  rw [h1, h2]
  split_ifs with hG <;> simp

private lemma binomial_succ_singleton_rec (m : ℕ) (q : I) (k : ℕ) :
    ENNReal.ofReal (1 - (q : ℝ)) * ProbabilityTheory.binomial m q {k} +
        (if 1 ≤ k then ENNReal.ofReal (q : ℝ) * ProbabilityTheory.binomial m q {k - 1} else 0) =
      ProbabilityTheory.binomial (m + 1) q {k} := by
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have h1q0 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  cases k with
  | zero =>
    split_ifs with h0
    · omega
    · simp only [add_zero, ProbabilityTheory.binomial_singleton, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      rw [← ENNReal.ofReal_mul h1q0, pow_succ']
  | succ k =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
      ProbabilityTheory.binomial_singleton]
    rw [← ENNReal.ofReal_mul h1q0, ← ENNReal.ofReal_mul hq0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    by_cases hk : k ≤ m
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · simp [Nat.choose_self, pow_succ']
      · have h1 : m - k = (m - (k + 1)) + 1 := by omega
        have h2 : m + 1 - (k + 1) = m - k := by omega
        have h3 : (1 - (q : ℝ)) * (↑(m.choose (k + 1)) * (q : ℝ) ^ (k + 1) *
            (1 - (q : ℝ)) ^ (m - (k + 1))) =
            ↑(m.choose (k + 1)) * (q : ℝ) ^ (k + 1) * (1 - (q : ℝ)) ^ (m - k) := by
          rw [h1, pow_succ']; ring
        have h4 : (q : ℝ) * (↑(m.choose k) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (m - k)) =
            ↑(m.choose k) * (q : ℝ) ^ (k + 1) * (1 - (q : ℝ)) ^ (m - k) := by
          rw [pow_succ']; ring
        rw [h3, h4, h2, Nat.choose_succ_succ m k, Nat.cast_add]
        ring
    · have hc1 : m.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc3 : (m + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2, hc3]

private lemma hyperedgeTrialLaw_toFinset_eq_pairTrialLaw {n : ℕ} (q : I) (e : EdgePair n) :
    hyperedgeTrialLaw q e.toFinset = pairTrialLaw q e := by
  have he : 2 ≤ e.toFinset.card := by rw [e.card_toFinset]
  rw [hyperedgeTrialLaw_eq_avg_pairTrialLaw q he]
  have hdbl : doubletons e.toFinset = {e} := by
    ext e'
    simp only [mem_doubletons, Finset.mem_singleton]
    refine ⟨fun hsub ↦ EdgePair.toFinset_injective (Finset.eq_of_subset_of_card_le hsub
      (by simp)), fun h ↦ h ▸ Finset.Subset.refl _⟩
  rw [hdbl]; simp

/-- For any `2`-uniform hypergraph `𝒟 : HypergraphM n` and `q : I`, `G ~ G(n, q; 𝒟)` has the
exact product distribution `Measure.pi (fun e ↦ Bin(𝒟.multiplicity e.toFinset, q))` across
distinct vertex pairs `e : EdgePair n`. -/
theorem binomialMultigraph_eq_pi_binomial_of_isUniform_two {n : ℕ} (q : I) {𝒟 : HypergraphM n}
    (h𝒟 : 𝒟.IsUniform 2) :
    binomialMultigraph q 𝒟 =
      Measure.pi (fun e : EdgePair n ↦
        ProbabilityTheory.binomial (𝒟.multiplicity e.toFinset) q) := by
  classical
  apply Measure.ext_of_singleton
  intro G
  rw [Measure.pi_singleton]
  rcases 𝒟 with ⟨E, hE⟩
  rw [isUniform_iff] at h𝒟
  dsimp only at h𝒟
  induction E using Multiset.induction generalizing G with
  | empty =>
    have heq : (⟨0, hE⟩ : HypergraphM n) = empty n := rfl
    rw [heq, binomialMultigraph_empty, Measure.dirac_apply' _ (MeasurableSet.singleton G),
      Set.indicator, Pi.one_apply]
    have hm0 : ∀ e : EdgePair n, (empty n).multiplicity e.toFinset = 0 := fun _ ↦ rfl
    simp_rw [hm0, ProbabilityTheory.binomial_zero,
      Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.indicator, Pi.one_apply]
    by_cases hG : G = Multigraph.empty n
    · subst hG
      simp [Multigraph.empty_def]
    · have hne : ∃ e : EdgePair n, 0 ≠ G e := by
        by_contra hall
        push Not at hall
        exact hG (funext fun e ↦ (hall e).symm)
      obtain ⟨e, he⟩ := hne
      have hnot : ¬ Multigraph.empty n = G := fun h ↦ hG h.symm
      simp only [Set.mem_singleton_iff, hnot, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])).symm
  | cons H E ih =>
    have hH2 : H.card = 2 := h𝒟 H (Multiset.mem_cons_self _ _)
    have hH : 2 ≤ H.card := by omega
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have hE2 : ∀ H' ∈ E, H'.card = 2 := fun H' hH' ↦ h𝒟 H' (Multiset.mem_cons_of_mem hH')
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hH2
    let e₀ : EdgePair n := EdgePair.mk' huv
    have he₀ : e₀.toFinset = ({u, v} : Finset (Fin n)) := EdgePair.toFinset_mk' huv
    let 𝒟₀ : HypergraphM n := ⟨E, hE'⟩
    have h1 : (⟨({u, v} : Finset (Fin n)) ::ₘ E, hE⟩ : HypergraphM n) =
        𝒟₀.cons e₀.toFinset (by rw [e₀.card_toFinset]) := by
      ext; simp [𝒟₀, he₀]
    rw [h1, binomialMultigraph_cons, hyperedgeTrialLaw_toFinset_eq_pairTrialLaw,
      multigraphConv_pairTrialLaw_singleton', ih G hE' hE2,
      ih (G - Multigraph.singleEdge e₀) hE' hE2]
    have hprod_sub :
        (∏ e : EdgePair n,
          ProbabilityTheory.binomial (𝒟₀.multiplicity e.toFinset) q
            {(G - Multigraph.singleEdge e₀) e}) =
        (∏ e ∈ Finset.univ.erase e₀,
          ProbabilityTheory.binomial (𝒟₀.multiplicity e.toFinset) q {G e}) *
          ProbabilityTheory.binomial (𝒟₀.multiplicity e₀.toFinset) q {G e₀ - 1} := by
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ e₀)]
      congr 1
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
        simp [Pi.sub_apply, hne]
      · simp [Pi.sub_apply]
    have hprod_G :
        (∏ e : EdgePair n,
          ProbabilityTheory.binomial (𝒟₀.multiplicity e.toFinset) q {G e}) =
        (∏ e ∈ Finset.univ.erase e₀,
          ProbabilityTheory.binomial (𝒟₀.multiplicity e.toFinset) q {G e}) *
          ProbabilityTheory.binomial (𝒟₀.multiplicity e₀.toFinset) q {G e₀} :=
      (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ e₀)).symm
    rw [hprod_G, hprod_sub]
    let rest : ℝ≥0∞ := ∏ e ∈ Finset.univ.erase e₀,
      ProbabilityTheory.binomial (𝒟₀.multiplicity e.toFinset) q {G e}
    change ENNReal.ofReal (1 - (q : ℝ)) * (rest * _) +
        (if 1 ≤ G e₀ then ENNReal.ofReal (q : ℝ) * (rest * _) else 0) = _
    have hfactor :
        ENNReal.ofReal (1 - (q : ℝ)) *
            (rest * ProbabilityTheory.binomial (𝒟₀.multiplicity e₀.toFinset) q {G e₀}) +
          (if 1 ≤ G e₀ then
            ENNReal.ofReal (q : ℝ) *
              (rest * ProbabilityTheory.binomial (𝒟₀.multiplicity e₀.toFinset) q {G e₀ - 1})
          else 0) =
        rest * (ENNReal.ofReal (1 - (q : ℝ)) *
            ProbabilityTheory.binomial (𝒟₀.multiplicity e₀.toFinset) q {G e₀} +
          if 1 ≤ G e₀ then
            ENNReal.ofReal (q : ℝ) *
              ProbabilityTheory.binomial (𝒟₀.multiplicity e₀.toFinset) q {G e₀ - 1}
          else 0) := by
      split_ifs <;> ring
    rw [hfactor, binomial_succ_singleton_rec]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ e₀)]
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
      have hneq : e.toFinset ≠ e₀.toFinset := fun h ↦ hne (EdgePair.toFinset_injective h)
      simp only [multiplicity_def, cons_edges, Multiset.count_cons_of_ne hneq]
    · simp only [multiplicity_def, cons_edges, Multiset.count_cons_self]

end HypergraphM

private lemma binomialMultigraph_real_isSimple_le_inv_sum {n : ℕ} (q : I) {𝒟 : HypergraphM n}
    (h𝒟 : 𝒟.IsUniform 2)
    (hpos : 0 < ∑ e : EdgePair n,
      (ProbabilityTheory.binomial (𝒟.multiplicity e.toFinset) q).real (Set.Ici 2)) :
    (HypergraphM.binomialMultigraph q 𝒟).real {G | G.IsSimple} ≤
      (∑ e : EdgePair n,
        (ProbabilityTheory.binomial (𝒟.multiplicity e.toFinset) q).real (Set.Ici 2))⁻¹ := by
  let ν : EdgePair n → Measure ℕ :=
    fun e ↦ ProbabilityTheory.binomial (𝒟.multiplicity e.toFinset) q
  let μ : Measure (Multigraph n) := Measure.pi ν
  have hμ : HypergraphM.binomialMultigraph q 𝒟 = μ :=
    HypergraphM.binomialMultigraph_eq_pi_binomial_of_isUniform_two q h𝒟
  let ind : ℕ → ℝ := fun k ↦ if 2 ≤ k then 1 else 0
  let Y : Multigraph n → ℝ := fun G ↦ ∑ e : EdgePair n, ind (G e)
  have hY_zero : {G : Multigraph n | G.IsSimple} = {G : Multigraph n | Y G = 0} := by
    ext G
    simp only [Set.mem_ofPred_eq, Multigraph.isSimple_iff]
    have hnn : ∀ e : EdgePair n, 0 ≤ ind (G e) := fun e ↦ by
      dsimp [ind]; split_ifs <;> norm_num
    rw [show Y G = 0 ↔ ∀ e ∈ Finset.univ, ind (G e) = 0 from
      Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hnn e]
    refine ⟨fun h e _ ↦ ?_, fun h e ↦ ?_⟩
    · have h1 : G e ≤ 1 := h e
      dsimp [ind]; split_ifs with h2 <;> [omega; rfl]
    · have h0 := h e (Finset.mem_univ e)
      dsimp [ind] at h0; split_ifs at h0 with h2 <;> [norm_num at h0; omega]
  have hind_mem : ∀ e : EdgePair n, MemLp ind 2 (ν e) := fun e ↦ by
    refine memLp_of_bounded (μ := ν e) (a := 0) (b := 1) (ae_of_all _ fun k ↦ ?_)
      (Measurable.of_discrete (α := ℕ)).aestronglyMeasurable 2
    dsimp [ind]; split_ifs <;> simp
  have hind_int : ∀ e : EdgePair n, ∫ k, ind k ∂(ν e) = (ν e).real (Set.Ici 2) := fun e ↦ by
    have heq : ind = (Set.Ici (2 : ℕ)).indicator 1 := by
      ext k; by_cases hk : 2 ≤ k <;> simp [ind, hk]
    rw [heq, integral_indicator_one MeasurableSet.of_discrete]
  have hY_int : ∫ G, Y G ∂μ = ∑ e : EdgePair n, (ν e).real (Set.Ici 2) := by
    change ∫ G, ∑ e : EdgePair n, (ind ∘ Function.eval e) G ∂Measure.pi ν = _
    rw [integral_finsetSum _ fun e _ ↦
      ((hind_mem e).comp_measurePreserving (measurePreserving_eval ν e)).integrable one_le_two]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change ∫ a, ind (Function.eval e a) ∂Measure.pi ν = (ν e).real (Set.Ici 2)
    rw [← integral_map Measurable.of_discrete.aemeasurable
        (Measurable.of_discrete (α := ℕ)).aestronglyMeasurable,
      (measurePreserving_eval ν e).map_eq, hind_int e]
  have hsum_fn : Y = ∑ e : EdgePair n, fun G : Multigraph n ↦ ind (G e) := by
    ext G; simp [Y]
  have hY_var : Var[Y; μ] ≤ ∫ G, Y G ∂μ := by
    rw [hsum_fn, show μ = Measure.pi ν from rfl, ProbabilityTheory.variance_sum_pi hind_mem,
      ← hsum_fn, hY_int]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    refine (ProbabilityTheory.variance_le_expectation_sq
      (Measurable.of_discrete (α := ℕ)).aestronglyMeasurable).trans_eq ?_
    have hsq : (fun k : ℕ ↦ (ind k) ^ 2) = ind := by
      ext k; dsimp [ind]; split_ifs <;> norm_num
    change ∫ k, (ind k) ^ 2 ∂(ν e) = (ν e).real (Set.Ici 2)
    rw [hsq, hind_int e]
  have hY_mem : MemLp Y 2 μ := by
    rw [hsum_fn]
    exact memLp_finsetSum' Finset.univ fun e _ ↦
      (hind_mem e).comp_measurePreserving (measurePreserving_eval ν e)
  have hY_nn : 0 ≤ᵐ[μ] Y := ae_of_all _ fun G ↦ Finset.sum_nonneg fun e _ ↦ by
    dsimp [ind]; split_ifs <;> norm_num
  rw [hμ, hY_zero]
  have hcheb := ProbabilityTheory.measureReal_eq_zero_le_variance_div_sq hY_mem hY_nn
    (hY_int ▸ hpos)
  have hle : Var[Y; μ] / (∫ G, Y G ∂μ) ^ 2 ≤ (∫ G, Y G ∂μ)⁻¹ := by
    have hint_pos : 0 < ∫ G, Y G ∂μ := hY_int ▸ hpos
    rw [div_le_iff₀ (sq_pos_of_pos hint_pos), sq, ← mul_assoc, inv_mul_cancel₀ hint_pos.ne',
      one_mul]
    exact hY_var
  exact hcheb.trans (hle.trans_eq (by rw [hY_int]))

/-! ### 4. Simplicity threshold theorem and `ε`-gap counterexample -/

/-- Subcritical simplicity threshold: if `k ≥ 3` and `p n ≪ n ^ (-k)`, then
`Pr(G(n, p n; binom([n], k)).IsSimple) → 1`. -/
theorem tendsto_binomialMultigraph_completeUniform_isSimple_one {k : ℕ} (hk : 3 ≤ k)
    (p : ℕ → I)
    (hsmall : AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ)) (fun n ↦ 1 / (n : ℝ) ^ k)) :
    Tendsto (fun n ↦
      (HypergraphM.binomialMultigraph (p n) (HypergraphM.completeUniform n k (by omega))).real
        {G | G.IsSimple}) atTop (𝓝 1) := by
  let ℋ : (n : ℕ) → HypergraphM n := fun n ↦ HypergraphM.completeUniform n k (by omega)
  have hprod : Tendsto (fun n ↦ ((ℋ n).card : ℝ) * (p n : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (p n : ℝ) * (n : ℝ) ^ k) atTop (𝓝 0) :=
      (ProbabilityTheory.asymptoticallyMuchSmaller_iff.mp hsmall).2.congr fun n ↦ by
        rw [one_div, div_inv_eq_mul]
    refine squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (p n).2.1) (fun n ↦ ?_) hmul
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (p n).2.1
    rw [HypergraphM.card_completeUniform]
    have hnat : n.choose k ≤ n ^ k :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans <|
        (Nat.descFactorial_eq_factorial_mul_choose n k).symm.le.trans
          (descFactorial_le_pow n k)
    exact_mod_cast hnat
  have hempty_one : Tendsto (fun n ↦
      (HypergraphM.binomialMultigraph (p n) (ℋ n)).real {G | G.IsEmpty}) atTop (𝓝 1) := by
    simp_rw [HypergraphM.binomialMultigraph_real_isEmpty]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using tendsto_const_nhds (x := (1 : ℝ)).sub hprod)
      tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
    · simpa [sub_eq_add_neg] using
        one_add_mul_le_pow (a := -(p n : ℝ)) (by linarith [(p n).2.2]) (ℋ n).card
    · exact pow_le_one₀ (sub_nonneg.mpr (p n).2.2) (sub_le_self 1 (p n).2.1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hempty_one tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ measureReal_le_one)
  refine measureReal_mono fun G hG e ↦ ?_
  rw [(Multigraph.isEmpty_iff G).mp hG e]
  exact Nat.zero_le 1

private lemma binomialMultigraph_real_anti_prob_of_isMonotoneDecreasing {n : ℕ} {p₁ p₂ : I}
    (hp : p₁ ≤ p₂) (ℋ : HypergraphM n) {P : Set (Multigraph n)}
    (hP : Multigraph.IsMonotoneDecreasing P) :
    (HypergraphM.binomialMultigraph p₂ ℋ).real P ≤
      (HypergraphM.binomialMultigraph p₁ ℋ).real P := by
  have hmono_compl : Multigraph.IsMonotoneIncreasing Pᶜ :=
    (Multigraph.isMonotoneDecreasing_iff_compl P).mp hP
  have hle := HypergraphM.binomialMultigraph_real_mono_prob hp ℋ hmono_compl
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hle
  linarith

/-- Supercritical simplicity threshold: if `k ≥ 3` and `p n ≫ n ^ (-(k - 1))`, then
`Pr(G(n, p n; binom([n], k)).IsSimple) → 0`. -/
theorem tendsto_binomialMultigraph_completeUniform_isSimple_zero {k : ℕ} (hk : 3 ≤ k)
    (p : ℕ → I)
    (hlarge : AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ))
      (fun n ↦ 1 / (n : ℝ) ^ (k - 1))) :
    Tendsto (fun n ↦
      (HypergraphM.binomialMultigraph (p n) (HypergraphM.completeUniform n k (by omega))).real
        {G | G.IsSimple}) atTop (𝓝 0) := by
  have hp : ∀ᶠ n in atTop, 0 < (p n : ℝ) :=
    (ProbabilityTheory.asymptoticallyMuchLarger_iff.mp hlarge).1.mono fun n hn ↦
      lt_of_le_of_ne (p n).2.1 (Ne.symm hn)
  let ℋ : (n : ℕ) → HypergraphM n := fun n ↦ HypergraphM.completeUniform n k (by omega)
  let q : ℕ → I := fun n ↦ ⟨min (p n : ℝ) (1 / (n : ℝ) ^ (k - 2)),
    le_min (p n).2.1 (by positivity), (min_le_left _ _).trans (p n).2.2⟩
  have hq_le_p : ∀ n, q n ≤ p n := fun n ↦ Subtype.coe_le_coe.mp (min_le_left _ _)
  have hsimple_dec : ∀ n, Multigraph.IsMonotoneDecreasing {G : Multigraph n | G.IsSimple} :=
    fun n _ _ hle hG e ↦ (hle e).trans (hG e)
  obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hheavy⟩ := card_heavyPairs_ge hk
  let c' : ℝ := min c₁ (1 / 2)
  have hc'pos : 0 < c' := lt_min hc₁ (by norm_num)
  have hc'c₁ : c' ≤ c₁ := min_le_left _ _
  have hc'half : c' ≤ 1 / 2 := min_le_right _ _
  let m₀ : ℕ → ℕ := fun n ↦ Nat.floor (c' * (n : ℝ) ^ (k - 2))
  let A : ℕ → ℝ := fun n ↦ (c₂ * c' ^ 2 / 32) * ((n : ℝ) ^ (k - 1) * (q n : ℝ)) ^ 2
  have hk2_pos : 0 < k - 2 := by omega
  have hgrow : Tendsto (fun n : ℕ ↦ c' * (n : ℝ) ^ (k - 2)) atTop atTop :=
    Tendsto.const_mul_atTop hc'pos
      ((tendsto_pow_atTop hk2_pos.ne').comp tendsto_natCast_atTop_atTop)
  have hge2 : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ≤ c' * (n : ℝ) ^ (k - 2) :=
    hgrow.eventually_ge_atTop 2
  have hp_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k - 1) * (p n : ℝ)) atTop atTop := by
    have hpos_gam : ∀ᶠ (n : ℕ) in atTop, 0 < 1 / (n : ℝ) ^ (k - 1) :=
      (eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦ by
        have hn : (0 : ℝ) < n := by exact_mod_cast hn1
        positivity
    exact (hlarge.tendsto_inv_div_atTop hpos_gam hp).congr fun n ↦ by
      rw [one_div, div_inv_eq_mul, mul_comm]
  have hq_mul : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k - 1) * (q n : ℝ)) atTop atTop := by
    have heq : (fun n : ℕ ↦ min ((n : ℝ) ^ (k - 1) * (p n : ℝ)) (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (k - 1) * (q n : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hpow_nn : 0 ≤ (n : ℝ) ^ (k - 1) := by positivity
      change min _ _ = (n : ℝ) ^ (k - 1) * min (p n : ℝ) (1 / (n : ℝ) ^ (k - 2))
      rw [mul_min_of_nonneg _ _ hpow_nn]
      congr 1
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ', mul_one_div,
        mul_div_cancel_right₀ _ (pow_ne_zero _ hn_pos.ne')]
    refine (tendsto_atTop.mpr fun b ↦ ?_).congr' heq
    filter_upwards [hp_mul.eventually_ge_atTop b,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n h1 h2
    exact le_min h1 h2
  have hA_top : Tendsto A atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hq_mul
  have hA_pos : ∀ᶠ n in atTop, 0 < A n := hA_top.eventually_gt_atTop 0
  have hinv_zero : Tendsto (fun n ↦ (A n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hA_top
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hinv_zero
  filter_upwards [eventually_ge_atTop (max N₀ 1), hge2, hA_pos] with n hn h2 hAn_pos
  have hnN : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm0_ge2 : 2 ≤ m₀ n := Nat.le_floor h2
  have hm0_ub : (m₀ n : ℝ) ≤ c' * (n : ℝ) ^ (k - 2) := Nat.floor_le (by positivity)
  have hm0_lb : c' / 2 * (n : ℝ) ^ (k - 2) ≤ (m₀ n : ℝ) := by
    have hlt : c' * (n : ℝ) ^ (k - 2) - 1 < (m₀ n : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hmq : (m₀ n : ℝ) * (q n : ℝ) ≤ 1 / 2 := by
    have hq_ub : (q n : ℝ) ≤ 1 / (n : ℝ) ^ (k - 2) := min_le_right _ _
    have hpow_pos : 0 < (n : ℝ) ^ (k - 2) := by positivity
    calc (m₀ n : ℝ) * (q n : ℝ)
        ≤ (c' * (n : ℝ) ^ (k - 2)) * (1 / (n : ℝ) ^ (k - 2)) :=
          mul_le_mul hm0_ub hq_ub (q n).2.1 (by positivity)
      _ = c' := by rw [mul_one_div, mul_div_cancel_right₀ _ hpow_pos.ne']
      _ ≤ 1 / 2 := hc'half
  have hshadow_bound : ∀ 𝒟 ∈ (ℋ n).shadow,
      (HypergraphM.binomialMultigraph (q n) 𝒟).real {G | G.IsSimple} ≤ (A n)⁻¹ := by
    intro 𝒟 h𝒟
    have h𝒟2 : 𝒟.IsUniform 2 := HypergraphM.isUniform_of_mem_shadow h𝒟
    have hsum_ge : A n ≤ ∑ e : EdgePair n,
        (ProbabilityTheory.binomial (𝒟.multiplicity e.toFinset) (q n)).real (Set.Ici 2) := by
      have hsub : ∑ e ∈ heavyPairs n k c₁ 𝒟,
          (ProbabilityTheory.binomial (𝒟.multiplicity e.toFinset) (q n)).real (Set.Ici 2) ≤
          ∑ e : EdgePair n,
          (ProbabilityTheory.binomial (𝒟.multiplicity e.toFinset) (q n)).real (Set.Ici 2) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
      have hterm : ∀ e ∈ heavyPairs n k c₁ 𝒟,
          c' ^ 2 / 32 * ((n : ℝ) ^ (k - 2) * (q n : ℝ)) ^ 2 ≤
            (ProbabilityTheory.binomial (𝒟.multiplicity e.toFinset) (q n)).real (Set.Ici 2) := by
        intro e he
        rw [mem_heavyPairs] at he
        have hm0_le : m₀ n ≤ 𝒟.multiplicity e.toFinset := by
          have hreal : (m₀ n : ℝ) ≤ (𝒟.multiplicity e.toFinset : ℝ) :=
            hm0_ub.trans ((mul_le_mul_of_nonneg_right hc'c₁ (by positivity)).trans he)
          exact Nat.cast_le.mp hreal
        have hbin := binomial_real_Ici_two_ge_of_mul_le hm0_ge2 hm0_le (q n) hmq
        refine le_trans ?_ hbin
        have hmul_lb : (c' / 2) * ((n : ℝ) ^ (k - 2) * (q n : ℝ)) ≤ (m₀ n : ℝ) * (q n : ℝ) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hm0_lb (q n).2.1
        have hsq : ((c' / 2) * ((n : ℝ) ^ (k - 2) * (q n : ℝ))) ^ 2 / 8 ≤
            ((m₀ n : ℝ) * (q n : ℝ)) ^ 2 / 8 := by
          gcongr; exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (q n).2.1)
        refine le_trans ?_ hsq
        rw [mul_pow]; ring_nf; rfl
      have hsum_lb : ((heavyPairs n k c₁ 𝒟).card : ℝ) *
          (c' ^ 2 / 32 * ((n : ℝ) ^ (k - 2) * (q n : ℝ)) ^ 2) ≤
          ∑ e ∈ heavyPairs n k c₁ 𝒟,
            (ProbabilityTheory.binomial (𝒟.multiplicity e.toFinset) (q n)).real (Set.Ici 2) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      have hcard_lb := hheavy n hnN 𝒟 h𝒟
      have hA_eq : A n = (c₂ * (n : ℝ) ^ 2) *
          (c' ^ 2 / 32 * ((n : ℝ) ^ (k - 2) * (q n : ℝ)) ^ 2) := by
        have hpow_k1 : (n : ℝ) ^ (k - 1) = (n : ℝ) * (n : ℝ) ^ (k - 2) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
        dsimp [A]; rw [hpow_k1]; ring
      have hcard_mul : A n ≤ ((heavyPairs n k c₁ 𝒟).card : ℝ) *
          (c' ^ 2 / 32 * ((n : ℝ) ^ (k - 2) * (q n : ℝ)) ^ 2) := by
        rw [hA_eq]
        exact mul_le_mul_of_nonneg_right hcard_lb (by positivity)
      exact hcard_mul.trans (hsum_lb.trans hsub)
    have hsum_pos : 0 < ∑ e : EdgePair n,
        (ProbabilityTheory.binomial (𝒟.multiplicity e.toFinset) (q n)).real (Set.Ici 2) :=
      lt_of_lt_of_le hAn_pos hsum_ge
    exact (binomialMultigraph_real_isSimple_le_inv_sum (q n) h𝒟2 hsum_pos).trans
      ((inv_le_inv₀ hsum_pos hAn_pos).mpr hsum_ge)
  have hp_le_q :
      (HypergraphM.binomialMultigraph (p n) (ℋ n)).real {G | G.IsSimple} ≤
        (HypergraphM.binomialMultigraph (q n) (ℋ n)).real {G | G.IsSimple} :=
    binomialMultigraph_real_anti_prob_of_isMonotoneDecreasing (hq_le_p n) (ℋ n) (hsimple_dec n)
  refine hp_le_q.trans ?_
  rw [HypergraphM.binomialMultigraph_real_apply_shadow_mixture]
  have hprod : ((ℋ n).edges.map fun H ↦ (H.card.choose 2 : ℝ)).prod = ((ℋ n).shadow.card : ℝ) := by
    rw [HypergraphM.card_shadow, Nat.cast_multiset_prod, Multiset.map_map]; rfl
  rw [hprod]
  have hsum_le : (((ℋ n).shadow.map fun 𝒟 ↦
      (HypergraphM.binomialMultigraph (q n) 𝒟).real {G | G.IsSimple})).sum ≤
      ((ℋ n).shadow.card : ℝ) * (A n)⁻¹ := by
    have hmap_le : ∀ M : Multiset (HypergraphM n), (∀ 𝒟 ∈ M, 𝒟 ∈ (ℋ n).shadow) →
        (M.map fun 𝒟 ↦ (HypergraphM.binomialMultigraph (q n) 𝒟).real {G | G.IsSimple}).sum ≤
          (M.card : ℝ) * (A n)⁻¹ := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp
      | cons 𝒟 M ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        have h1 := hshadow_bound 𝒟 (hM 𝒟 (Multiset.mem_cons_self _ _))
        have h2 := ih fun 𝒟' h𝒟' ↦ hM 𝒟' (Multiset.mem_cons_of_mem h𝒟')
        linarith
    exact hmap_le (ℋ n).shadow fun _ h ↦ h
  have hcard_pos : (0 : ℝ) < ((ℋ n).shadow.card : ℝ) := by
    exact_mod_cast HypergraphM.card_shadow_pos (ℋ n)
  calc (((ℋ n).shadow.card : ℝ))⁻¹ *
        ((ℋ n).shadow.map fun 𝒟 ↦
          (HypergraphM.binomialMultigraph (q n) 𝒟).real {G | G.IsSimple}).sum
      ≤ (((ℋ n).shadow.card : ℝ))⁻¹ * (((ℋ n).shadow.card : ℝ) * (A n)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    _ = (A n)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- Counterexample refuting the proof step claiming every `p n ≫ n ^ (-(k - 1))` with
`p n < n ^ (-(k - 2))` dominates `n ^ (-(k - 1 - ε))` for some `ε ∈ (0, 1)`:
taking `p n = min 1 (log (n + 2) / (n + 2) ^ (k - 1))` gives `p n ≫ n ^ (-(k - 1))` and
`p n < n ^ (-(k - 2))` eventually, yet `p n < n ^ (-(k - 1 - ε))` eventually for every
`ε ∈ (0, 1)`. -/
theorem simpleThreshold_proof_eps_counterexample {k : ℕ} (hk : 3 ≤ k) :
    let p : ℕ → ℝ := fun n ↦ min 1 (Real.log (n + 2 : ℝ) / (n + 2 : ℝ) ^ (k - 1))
    (∀ n, 0 < p n ∧ p n ≤ 1) ∧
      AsymptoticallyMuchLarger p (fun n ↦ 1 / (n : ℝ) ^ (k - 1)) ∧
      (∀ᶠ n in atTop, p n < 1 / (n : ℝ) ^ (k - 2)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ᶠ n in atTop, p n < 1 / (n : ℝ) ^ ((k : ℝ) - 1 - ε)) := by
  intro p
  have hlog_pos : ∀ n : ℕ, 0 < Real.log (n + 2 : ℝ) := fun n ↦
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
  have hpow_pos : ∀ n : ℕ, 0 < (n + 2 : ℝ) ^ (k - 1) := fun n ↦ by positivity
  have hbounds : ∀ n : ℕ, 0 < p n ∧ p n ≤ 1 := fun n ↦
    ⟨lt_min one_pos (div_pos (hlog_pos n) (hpow_pos n)), min_le_left _ _⟩
  have hle_div : ∀ n : ℕ, p n ≤ Real.log (n + 2 : ℝ) / (n + 2 : ℝ) ^ (k - 1) :=
    fun n ↦ min_le_right _ _
  have hp_eq : ∀ n : ℕ, p n = Real.log (n + 2 : ℝ) / (n + 2 : ℝ) ^ (k - 1) := fun n ↦ by
    apply min_eq_right
    have hlog_le : Real.log (n + 2 : ℝ) ≤ (n + 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hn2_ge1 : (1 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 1 ≤ n + 2)
    have hn2_le : (n + 2 : ℝ) ≤ (n + 2 : ℝ) ^ (k - 1) := by
      simpa using pow_le_pow_right₀ hn2_ge1 (by omega : 1 ≤ k - 1)
    rw [div_le_one (hpow_pos n)]
    linarith
  have hlarge : AsymptoticallyMuchLarger p (fun n ↦ 1 / (n : ℝ) ^ (k - 1)) := by
    rw [ProbabilityTheory.asymptoticallyMuchLarger_iff]
    refine ⟨Eventually.of_forall fun n ↦ (hbounds n).1.ne', ?_⟩
    have hratio : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ) / (n : ℝ)) ^ (k - 1) / Real.log (n + 2 : ℝ))
        atTop (𝓝 0) := by
      have hdiv1 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have hadd : (fun n : ℕ ↦ (1 : ℝ) + 2 / (n : ℝ)) =ᶠ[atTop]
            fun n : ℕ ↦ (n + 2 : ℝ) / (n : ℝ) :=
          (eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦ by
            have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp
        have h2n : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa using h2n.congr' hadd
      have hpow1 : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ) / (n : ℝ)) ^ (k - 1)) atTop (𝓝 1) := by
        simpa using hdiv1.pow (k - 1)
      have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using hpow1.div_atTop hlog_top
    refine hratio.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦ ?_)
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hlog_ne : Real.log (n + 2 : ℝ) ≠ 0 := (hlog_pos n).ne'
    have hpow_ne : (n + 2 : ℝ) ^ (k - 1) ≠ 0 := (hpow_pos n).ne'
    dsimp only
    rw [hp_eq n, div_pow]
    field_simp
  have hlt_k2 : ∀ᶠ n in atTop, p n < 1 / (n : ℝ) ^ (k - 2) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) := by
      have hlo : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero
      exact hlo.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlog_div.eventually (gt_mem_nhds one_pos)] with
        n hn1 hlt1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpow_k2 : 0 < (n : ℝ) ^ (k - 2) := by positivity
    refine (lt_div_iff₀ hpow_k2).mpr ?_
    rw [hp_eq n]
    have hle_ratio : (n : ℝ) ^ (k - 2) ≤ (n + 2 : ℝ) ^ (k - 2) :=
      pow_le_pow_left₀ hn_pos.le (by linarith) _
    calc (Real.log (n + 2 : ℝ) / (n + 2 : ℝ) ^ (k - 1)) * (n : ℝ) ^ (k - 2)
        ≤ (Real.log (n + 2 : ℝ) / (n + 2 : ℝ) ^ (k - 1)) * (n + 2 : ℝ) ^ (k - 2) :=
          mul_le_mul_of_nonneg_left hle_ratio (div_pos (hlog_pos n) (hpow_pos n)).le
      _ = Real.log (n + 2 : ℝ) / (n + 2 : ℝ) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
          field_simp
      _ < 1 := hlt1
  have hlt_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ n in atTop, p n < 1 / (n : ℝ) ^ ((k : ℝ) - 1 - ε) := by
    intro ε hε0 hε1
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 2 : ℝ) ^ ε) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hε0).tendsto_div_nhds_zero.comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlog_div.eventually (gt_mem_nhds one_pos)] with
        n hn1 hlt1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn2_pos : (0 : ℝ) < n + 2 := by positivity
    have hpow_eps_pos : 0 < (n : ℝ) ^ ((k : ℝ) - 1 - ε) := by positivity
    refine (lt_div_iff₀ hpow_eps_pos).mpr ?_
    have hexp_nn : 0 ≤ (k : ℝ) - 1 - ε := by
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hle_rpow : (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ (n + 2 : ℝ) ^ ((k : ℝ) - 1 - ε) :=
      Real.rpow_le_rpow hn_pos.le (by linarith) hexp_nn
    have hcast_k1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
    calc p n * (n : ℝ) ^ ((k : ℝ) - 1 - ε)
        ≤ (Real.log (n + 2 : ℝ) / (n + 2 : ℝ) ^ (k - 1)) * (n : ℝ) ^ ((k : ℝ) - 1 - ε) :=
          mul_le_mul_of_nonneg_right (hle_div n) hpow_eps_pos.le
      _ ≤ (Real.log (n + 2 : ℝ) / (n + 2 : ℝ) ^ (k - 1)) * (n + 2 : ℝ) ^ ((k : ℝ) - 1 - ε) :=
          mul_le_mul_of_nonneg_left hle_rpow (div_pos (hlog_pos n) (hpow_pos n)).le
      _ = Real.log (n + 2 : ℝ) / (n + 2 : ℝ) ^ ε := by
          have hpow_eq : (n + 2 : ℝ) ^ (k - 1) =
              (n + 2 : ℝ) ^ ε * (n + 2 : ℝ) ^ ((k : ℝ) - 1 - ε) := by
            calc (n + 2 : ℝ) ^ (k - 1)
                = (n + 2 : ℝ) ^ (ε + ((k : ℝ) - 1 - ε)) := by
                    rw [← Real.rpow_natCast (n + 2 : ℝ) (k - 1), hcast_k1]; congr 1; ring
              _ = (n + 2 : ℝ) ^ ε * (n + 2 : ℝ) ^ ((k : ℝ) - 1 - ε) :=
                    Real.rpow_add hn2_pos _ _
          rw [hpow_eq, div_mul_eq_mul_div,
            mul_div_mul_right _ _ (Real.rpow_pos_of_pos hn2_pos _).ne']
      _ < 1 := hlt1
  exact ⟨hbounds, hlarge, hlt_k2, hlt_eps⟩

end Papers.arxiv_2401_00543
