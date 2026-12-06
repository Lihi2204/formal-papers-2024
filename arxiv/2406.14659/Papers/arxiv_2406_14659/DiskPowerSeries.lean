module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.PiTopology

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Open-Unit-Disk Evaluation of Formal Power Series and Termwise Differentiation on `ℍ`

This module provides analytic bridges between formal power series `P : PowerSeries ℂ` with
polynomially bounded coefficients and their open-unit-disk evaluations
`evalPS P s = ∑' n, coeff n P * s ^ n` (`‖s‖ < 1`), including multiplicativity over Cauchy
products, infinite `q`-Pochhammer products, and termwise normalized differentiation
`D = (2πi)⁻¹ d/dz` of `q`-series on `ℍ`.

## Main declarations

- `evalPS`, `DiskSummable`, `diskSummable_of_isBigO_pow`: open-unit-disk evaluation and polynomial
  coefficient growth criterion for absolute summability.
- `diskSummable_mul`, `evalPS_mul`, `diskSummable_pow`, `evalPS_pow`,
  `diskSummable_one_add_smul_X_pow`, `evalPS_one_add_smul_X_pow`,
  `diskSummable_and_evalPS_tprod`: ring-homomorphism properties of `evalPS` on products, powers,
  and convergent infinite products `∏' m, (1 + c m • X ^ d m)`.
- `tsum_pnat_eq_tsum_of_zero`, `normalizedDerivOfComplex_tsum_cexp`,
  `normalizedDerivOfComplex_pnat_tsum`: termwise `D`-differentiation of `q`-series on `ℍ`.

## Source correspondence

- Supporting analytic infrastructure for `arXiv:2406.14659`, Sections 2–3.
-/

public section

open UpperHalfPlane hiding I
open Real Complex Filter Topology Asymptotics Derivative
open scoped Manifold

namespace Papers.arxiv_2406_14659

/-- Open-unit-disk evaluation `∑' n, coeff n P * s ^ n` of a formal power series
`P : PowerSeries ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def evalPS (P : PowerSeries ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, PowerSeries.coeff n P * s ^ n

theorem evalPS_def (P : PowerSeries ℂ) (s : ℂ) :
    evalPS P s = ∑' n : ℕ, PowerSeries.coeff n P * s ^ n := by rfl

/-- Absolute summability of `P : PowerSeries ℂ` at every `s : ℂ` with `‖s‖ < 1`. -/
@[nolint defsWithUnderscore]
def DiskSummable (P : PowerSeries ℂ) : Prop :=
  ∀ s : ℂ, ‖s‖ < 1 → Summable fun n : ℕ ↦ ‖PowerSeries.coeff n P * s ^ n‖

theorem diskSummable_def (P : PowerSeries ℂ) :
    DiskSummable P ↔ ∀ s : ℂ, ‖s‖ < 1 → Summable fun n : ℕ ↦ ‖PowerSeries.coeff n P * s ^ n‖ := by
  rfl

/-- Polynomial growth of coefficients implies `DiskSummable`. -/
theorem diskSummable_of_isBigO_pow {P : PowerSeries ℂ} {l : ℕ}
    (hP : (fun n : ℕ ↦ PowerSeries.coeff n P) =O[atTop] fun n : ℕ ↦ (n ^ l : ℝ)) :
    DiskSummable P := fun s hs ↦ by
  have hsO : (fun n : ℕ ↦ s ^ n) =O[atTop] fun n : ℕ ↦ ‖s‖ ^ n :=
    IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by simp)
  exact summable_of_isBigO_nat
    (summable_pow_mul_geometric_of_norm_lt_one l (r := ‖s‖) (by simpa using hs))
    (by simpa [norm_mul, norm_pow] using (hP.mul hsO).norm_left)

/-- Cauchy product preserves `DiskSummable`. -/
theorem diskSummable_mul {A B : PowerSeries ℂ} (hA : DiskSummable A)
    (hB : DiskSummable B) : DiskSummable (A * B) := fun s hs ↦ by
  have hm := summable_norm_sum_mul_antidiagonal_of_summable_norm (hA s hs).norm (hB s hs).norm
  refine hm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun p _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hp', pow_add]
  have heq : PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B * (s ^ p.1 * s ^ p.2) =
      (PowerSeries.coeff p.1 A * s ^ p.1) * (PowerSeries.coeff p.2 B * s ^ p.2) := by ring
  rw [heq, norm_mul]

/-- Multiplicativity of `evalPS` on Cauchy products inside the open unit disk. -/
theorem evalPS_mul {A B : PowerSeries ℂ} (hA : DiskSummable A) (hB : DiskSummable B)
    {s : ℂ} (hs : ‖s‖ < 1) : evalPS (A * B) s = evalPS A s * evalPS B s := by
  rw [evalPS, evalPS, evalPS,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hA s hs) (hB s hs)]
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hp', pow_add]; ring

/-- Natural powers preserve `DiskSummable`. -/
theorem diskSummable_pow {A : PowerSeries ℂ} (hA : DiskSummable A) (k : ℕ) :
    DiskSummable (A ^ k) := by
  induction k with
  | zero =>
    intro s _
    refine (hasSum_ite_eq 0 (1 : ℝ)).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    by_cases hn0 : n = 0 <;> simp [hn0]
  | succ k ih => rw [pow_succ]; exact diskSummable_mul ih hA

/-- Power compatibility of `evalPS` inside the open unit disk. -/
theorem evalPS_pow {A : PowerSeries ℂ} (hA : DiskSummable A) (k : ℕ) {s : ℂ}
    (hs : ‖s‖ < 1) : evalPS (A ^ k) s = evalPS A s ^ k := by
  induction k with
  | zero => simp [evalPS]
  | succ k ih => rw [pow_succ, pow_succ, evalPS_mul (diskSummable_pow hA k) hA hs, ih]

/-- Binomial factors `1 + c • X ^ d` are `DiskSummable`. -/
theorem diskSummable_one_add_smul_X_pow (c : ℂ) (d : ℕ) :
    DiskSummable (1 + c • (PowerSeries.X : PowerSeries ℂ) ^ d) := fun s _ ↦ by
  refine ((hasSum_ite_eq 0 (1 : ℝ)).summable.add
    (hasSum_ite_eq d ‖c * s ^ d‖).summable).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hn0 : n = 0 <;> simp [hn0]
  · by_cases hnd : n = d <;> simp [hnd]

/-- Evaluation of `1 + c • X ^ d` at `s : ℂ`. -/
theorem evalPS_one_add_smul_X_pow (c : ℂ) (d : ℕ) (s : ℂ) :
    evalPS (1 + c • (PowerSeries.X : PowerSeries ℂ) ^ d) s = 1 + c * s ^ d := by
  have hsum : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n (1 + c • (PowerSeries.X : PowerSeries ℂ) ^ d) * s ^ n)
      (1 + c * s ^ d) := by
    convert (hasSum_ite_eq 0 (1 : ℂ)).add (hasSum_ite_eq d (c * s ^ d)) using 1
    funext n
    rw [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, add_mul]
    congr 1
    · by_cases hn0 : n = 0 <;> simp [hn0]
    · by_cases hnd : n = d <;> simp [hnd]
  exact hsum.tsum_eq

private lemma norm_coeff_prod_mul_pow_le (c : ℕ → ℂ) (d : ℕ → ℕ) {r : ℝ} (hr : 0 ≤ r) (M : ℕ) :
    ∀ n : ℕ, ‖PowerSeries.coeff n (∏ m ∈ Finset.range M,
      (1 + c m • (PowerSeries.X : PowerSeries ℂ) ^ d m))‖ * r ^ n ≤
      ∏ m ∈ Finset.range M, (1 + ‖c m‖ * r ^ d m) := by
  induction M with
  | zero => intro n; simp only [Finset.prod_range_zero]; by_cases hn0 : n = 0 <;> simp [hn0]
  | succ M ih =>
    intro n
    set P := ∏ m ∈ Finset.range M, (1 + c m • (PowerSeries.X : PowerSeries ℂ) ^ d m)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hcoeff : PowerSeries.coeff n (P * (1 + c M • (PowerSeries.X : PowerSeries ℂ) ^ d M)) =
        PowerSeries.coeff n P + if d M ≤ n then c M * PowerSeries.coeff (n - d M) P else 0 := by
      rw [mul_add, mul_one, map_add, PowerSeries.smul_eq_C_mul, ← mul_assoc,
        mul_comm P (PowerSeries.C (c M)), PowerSeries.coeff_mul_X_pow']
      split_ifs <;> simp [PowerSeries.coeff_C_mul]
    change ‖PowerSeries.coeff n (P * (1 + c M • (PowerSeries.X : PowerSeries ℂ) ^ d M))‖ *
        r ^ n ≤ _
    rw [hcoeff]
    have htri : ‖PowerSeries.coeff n P +
          (if d M ≤ n then c M * PowerSeries.coeff (n - d M) P else 0)‖ * r ^ n ≤
        ‖PowerSeries.coeff n P‖ * r ^ n +
          ‖if d M ≤ n then c M * PowerSeries.coeff (n - d M) P else 0‖ * r ^ n := by
      calc _ ≤ (‖PowerSeries.coeff n P‖ +
              ‖if d M ≤ n then c M * PowerSeries.coeff (n - d M) P else 0‖) * r ^ n :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)
        _ = _ := add_mul _ _ _
    have hterm2 : ‖if d M ≤ n then c M * PowerSeries.coeff (n - d M) P else 0‖ * r ^ n ≤
        (∏ m ∈ Finset.range M, (1 + ‖c m‖ * r ^ d m)) * (‖c M‖ * r ^ d M) := by
      split_ifs with hd
      · have hexp : r ^ n = r ^ d M * r ^ (n - d M) := by rw [← pow_add, Nat.add_sub_cancel' hd]
        rw [norm_mul, hexp]
        calc ‖c M‖ * ‖PowerSeries.coeff (n - d M) P‖ * (r ^ d M * r ^ (n - d M))
            = (‖PowerSeries.coeff (n - d M) P‖ * r ^ (n - d M)) * (‖c M‖ * r ^ d M) := by ring
          _ ≤ (∏ m ∈ Finset.range M, (1 + ‖c m‖ * r ^ d m)) * (‖c M‖ * r ^ d M) :=
              mul_le_mul_of_nonneg_right (ih (n - d M)) (by positivity)
      · rw [norm_zero, zero_mul]
        exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    rw [mul_add, mul_one]
    exact htri.trans (add_le_add (ih n) hterm2)

open scoped PowerSeries.WithPiTopology in
/-- Infinite products `∏' m, (1 + c m • X ^ d m)` with `‖c m‖ ≤ 1` and `m + 1 ≤ d m` are
`DiskSummable` and evaluate pointwise to `∏' m, (1 + c m * s ^ d m)` on `‖s‖ < 1`. -/
theorem diskSummable_and_evalPS_tprod (c : ℕ → ℂ) (d : ℕ → ℕ)
    (hc : ∀ m, ‖c m‖ ≤ 1) (hd : ∀ m, m + 1 ≤ d m) :
    DiskSummable (∏' m : ℕ, (1 + c m • (PowerSeries.X : PowerSeries ℂ) ^ d m)) ∧
      ∀ s : ℂ, ‖s‖ < 1 →
        evalPS (∏' m : ℕ, (1 + c m • (PowerSeries.X : PowerSeries ℂ) ^ d m)) s =
          ∏' m : ℕ, (1 + c m * s ^ d m) := by
  let f : ℕ → PowerSeries ℂ := fun m ↦ 1 + c m • (PowerSeries.X : PowerSeries ℂ) ^ d m
  have hf_dvd : ∀ k m : ℕ, m ∉ Finset.range k →
      (PowerSeries.X : PowerSeries ℂ) ^ (k + 1) ∣ f m - 1 := fun k m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm
    simp only [f, add_sub_cancel_left, PowerSeries.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := hd m; omega)) _
  have hprod_ps := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun k ↦ Finset.range k) hf_dvd
  have hcoeff_eq : ∀ n M : ℕ, n < M →
      PowerSeries.coeff n (∏ m ∈ Finset.range M, f m) = PowerSeries.coeff n (∏' m : ℕ, f m) := by
    intro n M hnM
    have hdvd : (PowerSeries.X : PowerSeries ℂ) ^ (n + 1) ∣
        (∏' m : ℕ, f m) - ∏ m ∈ Finset.range M, f m := by
      rw [hprod_ps.tprod_eq, PowerSeries.X_pow_dvd_iff]; intro k hk
      rw [map_sub, sub_eq_zero, PowerSeries.coeff_mk]
      exact (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
        (Finset.range_mono (by omega : k ≤ M)) fun m hm ↦ by
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hm
          exact (pow_dvd_pow _ (by omega)).trans
            (hf_dvd k m (by rw [Finset.mem_range]; omega))).symm
    have hc0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_self n)
    rw [map_sub, sub_eq_zero] at hc0; exact hc0.symm
  have hmain : ∀ s : ℂ, ‖s‖ < 1 →
      Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (∏' m : ℕ, f m) * s ^ n‖) ∧
      evalPS (∏' m : ℕ, f m) s = ∏' m : ℕ, (1 + c m * s ^ d m) := by
    intro s hs
    set r : ℝ := max (1 / 2) ((‖s‖ + 1) / 2)
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hsr : ‖s‖ < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
    have hsum_r : Summable fun m : ℕ ↦ ‖c m‖ * r ^ d m := by
      refine (summable_geometric_of_lt_one hr0.le hr1).of_nonneg_of_le
        (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) fun m ↦ ?_
      calc ‖c m‖ * r ^ d m ≤ 1 * r ^ d m := mul_le_mul_of_nonneg_right (hc m) (pow_nonneg hr0.le _)
        _ ≤ r ^ m := by
          rw [one_mul]; exact pow_le_pow_of_le_one hr0.le hr1.le (by have := hd m; omega)
    have hmult_r : Multipliable fun m : ℕ ↦ 1 + ‖c m‖ * r ^ d m :=
      multipliable_one_add_of_summable (hsum_r.congr fun m ↦
        (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))).symm)
    set C : ℝ := ∏' m : ℕ, (1 + ‖c m‖ * r ^ d m)
    have hmono : ∀ M K : ℕ, ∏ m ∈ Finset.range M, (1 + ‖c m‖ * r ^ d m) ≤
        ∏ m ∈ Finset.range (M + K), (1 + ‖c m‖ * r ^ d m) := by
      intro M K
      induction K with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, Finset.prod_range_succ]
        exact ih.trans (le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (by linarith [mul_nonneg (norm_nonneg (c (M + k))) (pow_nonneg hr0.le (d (M + k)))]))
    have hC_bound : ∀ M n : ℕ,
        ‖PowerSeries.coeff n (∏ m ∈ Finset.range M, f m)‖ * r ^ n ≤ C := by
      intro M n
      have htend : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range (N + M), (1 + ‖c m‖ * r ^ d m))
          atTop (𝓝 C) :=
        hmult_r.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat M)
      exact (norm_coeff_prod_mul_pow_le c d hr0.le M n).trans
        (ge_of_tendsto' htend fun N ↦ by simpa [add_comm M] using hmono M N)
    set ρ : ℝ := ‖s‖ / r
    have hρ0 : 0 ≤ ρ := div_nonneg (norm_nonneg s) hr0.le
    have hρ1 : ρ < 1 := (div_lt_one hr0).mpr hsr
    have hbound_n : ∀ n : ℕ, ‖PowerSeries.coeff n (∏' m : ℕ, f m) * s ^ n‖ ≤ C * ρ ^ n := by
      intro n
      rw [← hcoeff_eq n (n + 1) (Nat.lt_succ_self n), norm_mul, norm_pow,
        show ρ ^ n = ‖s‖ ^ n / r ^ n by rw [div_pow]]
      have h1 := hC_bound (n + 1) n
      rw [← le_div_iff₀ (pow_pos hr0 n)] at h1
      calc ‖PowerSeries.coeff n (∏ m ∈ Finset.range (n + 1), f m)‖ * ‖s‖ ^ n
          ≤ (C / r ^ n) * ‖s‖ ^ n := mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg s) n)
        _ = C * (‖s‖ ^ n / r ^ n) := by ring
    have hsum_geom : Summable fun n : ℕ ↦ C * ρ ^ n :=
      (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
    have hds_P : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (∏' m : ℕ, f m) * s ^ n‖) :=
      hsum_geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_n
    refine ⟨hds_P, ?_⟩
    have hprod_ds : ∀ M : ℕ, DiskSummable (∏ m ∈ Finset.range M, f m) := by
      intro M; induction M with
      | zero => simpa using diskSummable_pow (diskSummable_one_add_smul_X_pow 0 1) 0
      | succ K ihK =>
        rw [Finset.prod_range_succ]
        exact diskSummable_mul ihK (diskSummable_one_add_smul_X_pow (c K) (d K))
    have hprod_eval : ∀ M : ℕ,
        evalPS (∏ m ∈ Finset.range M, f m) s = ∏ m ∈ Finset.range M, (1 + c m * s ^ d m) := by
      intro M; induction M with
      | zero => simp [evalPS]
      | succ M ihM =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ,
          evalPS_mul (hprod_ds M) (diskSummable_one_add_smul_X_pow (c M) (d M)) hs, ihM,
          evalPS_one_add_smul_X_pow (c M) (d M) s]
    have htend1 : Tendsto (fun M : ℕ ↦ evalPS (∏ m ∈ Finset.range M, f m) s) atTop
        (𝓝 (evalPS (∏' m : ℕ, f m) s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hC0 : 0 ≤ C := tprod_nonneg fun _ ↦ by positivity
      have htail : Tendsto (fun M : ℕ ↦ (2 * C * (1 - ρ)⁻¹) * ρ ^ M) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (2 * C * (1 - ρ)⁻¹)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) ε hε
      refine ⟨N, fun M hM ↦ ?_⟩
      rw [Complex.dist_eq, norm_sub_rev, evalPS, evalPS,
        ← hds_P.of_norm.tsum_sub ((hprod_ds M s hs).of_norm)]
      let g : ℕ → ℝ := fun n ↦
        ‖PowerSeries.coeff n (∏' m : ℕ, f m) * s ^ n -
          PowerSeries.coeff n (∏ m ∈ Finset.range M, f m) * s ^ n‖
      have hg_sum : Summable g := (hds_P.add (hprod_ds M s hs)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ norm_sub_le _ _
      have hg_le : ∀ k : ℕ, g (M + k) ≤ (2 * C * ρ ^ M) * ρ ^ k := by
        intro k
        have h2 : ‖PowerSeries.coeff (M + k) (∏ m ∈ Finset.range M, f m) * s ^ (M + k)‖ ≤
            C * ρ ^ (M + k) := by
          rw [norm_mul, norm_pow,
            show ρ ^ (M + k) = ‖s‖ ^ (M + k) / r ^ (M + k) by rw [div_pow]]
          have hb := hC_bound M (M + k)
          rw [← le_div_iff₀ (pow_pos hr0 (M + k))] at hb
          calc ‖PowerSeries.coeff (M + k) (∏ m ∈ Finset.range M, f m)‖ * ‖s‖ ^ (M + k)
              ≤ (C / r ^ (M + k)) * ‖s‖ ^ (M + k) :=
                mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg s) _)
            _ = C * (‖s‖ ^ (M + k) / r ^ (M + k)) := by ring
        calc g (M + k) ≤ ‖PowerSeries.coeff (M + k) (∏' m : ℕ, f m) * s ^ (M + k)‖ +
              ‖PowerSeries.coeff (M + k) (∏ m ∈ Finset.range M, f m) * s ^ (M + k)‖ :=
              norm_sub_le _ _
          _ ≤ C * ρ ^ (M + k) + C * ρ ^ (M + k) := add_le_add (hbound_n (M + k)) h2
          _ = (2 * C * ρ ^ M) * ρ ^ k := by rw [pow_add]; ring
      have htsum_eq : ∑' n : ℕ, g n = ∑' k : ℕ, g (M + k) := by
        rw [← hg_sum.sum_add_tsum_nat_add M, Finset.sum_eq_zero (fun n hn ↦ by
          simp [g, hcoeff_eq n M (Finset.mem_range.mp hn)]), zero_add]
        refine tsum_congr fun k ↦ ?_
        rw [add_comm]
      have hgeom : HasSum (fun k : ℕ ↦ (2 * C * ρ ^ M) * ρ ^ k)
          ((2 * C * (1 - ρ)⁻¹) * ρ ^ M) := by
        convert (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (2 * C * ρ ^ M) using 1
        ring
      have hcomp : Summable (fun k : ℕ ↦ g (M + k)) :=
        (hg_sum.comp_injective (add_left_injective M)).congr fun k ↦ by simp [add_comm]
      have hle_tail : ‖∑' n : ℕ, (PowerSeries.coeff n (∏' m : ℕ, f m) * s ^ n -
          PowerSeries.coeff n (∏ m ∈ Finset.range M, f m) * s ^ n)‖ ≤
          (2 * C * (1 - ρ)⁻¹) * ρ ^ M := by
        refine (norm_tsum_le_tsum_norm hg_sum).trans ?_
        rw [htsum_eq, ← hgeom.tsum_eq]
        exact hcomp.tsum_le_tsum hg_le hgeom.summable
      have hN_M := hN M hM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_M
      exact hle_tail.trans_lt hN_M
    have hsum_s : Summable fun m : ℕ ↦ ‖c m * s ^ d m‖ := by
      refine (summable_geometric_of_lt_one (norm_nonneg s) hs).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [norm_mul, norm_pow]
      calc ‖c m‖ * ‖s‖ ^ d m ≤ 1 * ‖s‖ ^ d m :=
            mul_le_mul_of_nonneg_right (hc m) (pow_nonneg (norm_nonneg s) _)
        _ ≤ ‖s‖ ^ m := by
            rw [one_mul]; exact pow_le_pow_of_le_one (norm_nonneg s) hs.le (by have := hd m; omega)
    have htend2 : Tendsto (fun M : ℕ ↦ ∏ m ∈ Finset.range M, (1 + c m * s ^ d m)) atTop
        (𝓝 (∏' m : ℕ, (1 + c m * s ^ d m))) :=
      (multipliable_one_add_of_summable hsum_s).hasProd.tendsto_prod_nat
    exact tendsto_nhds_unique htend1 (htend2.congr fun M ↦ (hprod_eval M).symm)
  exact ⟨fun s hs ↦ (hmain s hs).1, fun s hs ↦ (hmain s hs).2⟩

/-- Reindex a `ℕ+`-indexed infinite sum to `ℕ` by setting the `0`-th term to `0`. -/
theorem tsum_pnat_eq_tsum_of_zero {g : ℕ → ℂ} (hg0 : g 0 = 0) (hg : Summable g) :
    (∑' n : ℕ+, g n) = ∑' n : ℕ, g n := by
  have h1 : (∑' n : ℕ, g n) = g 0 + ∑' n : ℕ, g (n + 1) := hg.tsum_eq_zero_add
  have h2 : (∑' n : ℕ+, g n) = ∑' n : ℕ, g (n + 1) := tsum_pnat_eq_tsum_succ
  rw [h1, hg0, zero_add, h2]

/-- Termwise normalized derivative `D` of a `ℕ`-indexed `q`-series on `ℍ`. -/
theorem normalizedDerivOfComplex_tsum_cexp {c : ℕ → ℂ} {l : ℕ}
    (hc : c =O[atTop] fun n : ℕ ↦ (n ^ l : ℝ)) (z : ℍ) :
    D (fun w : ℍ ↦ ∑' n : ℕ, c n * Complex.exp (2 * Real.pi * Complex.I * w) ^ n) z =
      ∑' n : ℕ, c n * n * Complex.exp (2 * Real.pi * Complex.I * z) ^ n := by
  set r : ℝ := z.im / 2
  have hr : 0 < r := half_pos z.im_pos
  let U : Set ℂ := Metric.ball (z : ℂ) r
  have hzU : (z : ℂ) ∈ U := Metric.mem_ball_self hr
  let g : ℕ → ℂ → ℂ := fun n w ↦ c n * Complex.exp (2 * Real.pi * Complex.I * w) ^ n
  let g' : ℕ → ℂ → ℂ := fun n w ↦ c n * (2 * Real.pi * Complex.I * n) *
    Complex.exp (2 * Real.pi * Complex.I * w) ^ n
  have hg : ∀ n : ℕ, ∀ w ∈ U, HasDerivAt (g n) (g' n w) w := by
    intro n w _
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w))
        (Complex.exp (2 * Real.pi * Complex.I * w) * (2 * Real.pi * Complex.I)) w :=
      ((hasDerivAt_id w).const_mul (2 * Real.pi * Complex.I)).cexp.congr_deriv (by simp)
    refine ((h1.pow n).const_mul (c n)).congr_deriv ?_
    rcases n with _ | n
    · simp [g']
    · simp [g', pow_succ]; ring
  set q₀ : ℝ := Real.exp (-2 * Real.pi * r)
  have hq₀0 : 0 ≤ q₀ := (Real.exp_pos _).le
  have hq₀1 : ‖q₀‖ < 1 := by
    rw [Real.norm_of_nonneg hq₀0]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let u : ℕ → ℝ := fun n ↦ ‖c n‖ * (2 * Real.pi * (n + 1)) * q₀ ^ n
  have hu_sum : Summable u := by
    have hO : (fun n : ℕ ↦ ‖c n‖ * (2 * Real.pi * (n + 1))) =O[atTop]
        fun n : ℕ ↦ (n ^ (l + 1) : ℝ) := by
      have h1 : (fun n : ℕ ↦ 2 * Real.pi * ((n : ℝ) + 1)) =O[atTop] fun n : ℕ ↦ (n ^ 1 : ℝ) := by
        refine IsBigO.of_bound (4 * Real.pi) ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        rw [Real.norm_of_nonneg (by positivity), pow_one, Real.norm_of_nonneg (by positivity)]
        nlinarith [Real.pi_pos]
      simpa [pow_add, mul_assoc] using hc.norm_left.mul h1
    exact summable_of_isBigO_nat (summable_pow_mul_geometric_of_norm_lt_one (l + 1) hq₀1)
      (by simpa [u, mul_assoc] using hO.mul (isBigO_refl (fun n : ℕ ↦ q₀ ^ n) atTop))
  have hqle_ball : ∀ w ∈ U, ‖Complex.exp (2 * Real.pi * Complex.I * w)‖ ≤ q₀ := by
    intro w hw
    have hwim : r ≤ w.im := by
      have h1 : ‖w - (z : ℂ)‖ < r := by simpa [U, Metric.mem_ball, Complex.dist_eq] using hw
      have hdist : |w.im - z.im| < r := by
        simpa using (Complex.abs_im_le_norm (w - (z : ℂ))).trans_lt h1
      rw [abs_lt] at hdist
      have hz2 : z.im = 2 * r := by dsimp [r]; ring
      linarith [hdist.1]
    rw [Complex.norm_exp, show (2 * Real.pi * Complex.I * w).re = -2 * Real.pi * w.im by
      simp [Complex.mul_re], Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have hu : ∀ n : ℕ, ∀ w ∈ U, ‖g' n w‖ ≤ u n := by
    intro n w hw
    simp only [g', u, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity)) (norm_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) (hqle_ball w hw) n)
      (by positivity) (by positivity)
  have hsum_z : Summable fun n : ℕ ↦ g n (z : ℂ) := by
    refine hu_sum.of_norm_bounded fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ 2 * Real.pi * (n + 1) := by
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith
    simp only [g, u, norm_mul, norm_pow]
    calc ‖c n‖ * ‖Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))‖ ^ n
        ≤ ‖c n‖ * q₀ ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hqle_ball z hzU) n) (norm_nonneg _)
      _ ≤ ‖c n‖ * (2 * Real.pi * (n + 1)) * q₀ ^ n := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hq₀0 n) hn1)
            (norm_nonneg _)
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball (z : ℂ) r).isPreconnected hg hu hzU hsum_z hzU
  have heq_nhds : (fun w : ℂ ↦ (fun x : ℍ ↦ ∑' n : ℕ, c n *
      Complex.exp (2 * Real.pi * Complex.I * x) ^ n) (ofComplex w)) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ ↦ ∑' n : ℕ, g n w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with w hw
    simp [g, ofComplex_apply_of_im_pos hw]
  have hderiv' : deriv (fun w : ℂ ↦ (fun x : ℍ ↦ ∑' n : ℕ, c n *
      Complex.exp (2 * Real.pi * Complex.I * x) ^ n) (ofComplex w)) (z : ℂ) =
      ∑' n : ℕ, g' n (z : ℂ) := (hderiv.congr_of_eventuallyEq heq_nhds).deriv
  rw [normalizedDerivOfComplex]
  change (2 * Real.pi * Complex.I)⁻¹ * deriv (fun w : ℂ ↦ (fun x : ℍ ↦ ∑' n : ℕ, c n *
      Complex.exp (2 * Real.pi * Complex.I * x) ^ n) (ofComplex w)) (z : ℂ) = _
  rw [hderiv', ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  simp only [g']; field_simp

/-- Termwise normalized derivative `D` of a `ℕ+`-indexed `q`-series on `ℍ`. -/
theorem normalizedDerivOfComplex_pnat_tsum {c : ℕ+ → ℂ} {l : ℕ}
    (hc : (fun n : ℕ ↦ match n with | 0 => 0 | k + 1 => c ⟨k + 1, Nat.succ_pos k⟩) =O[atTop]
      fun n : ℕ ↦ (n ^ l : ℝ)) (z : ℍ) :
    D (fun w : ℍ ↦ ∑' n : ℕ+, c n * Complex.exp (2 * Real.pi * Complex.I * w) ^ (n : ℕ)) z =
      ∑' n : ℕ+, (n : ℂ) * c n * Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) := by
  let c₀ : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | k + 1 => c ⟨k + 1, Nat.succ_pos k⟩
  have hc₀ : ∀ n : ℕ+, c₀ n = c n := by
    rintro ⟨_ | k, hk⟩
    · exact absurd hk (lt_irrefl 0)
    · rfl
  have hq_lt : ∀ w : ℍ, ‖Complex.exp (2 * Real.pi * Complex.I * w)‖ < 1 := fun w ↦ by
    rw [Complex.norm_exp, show (2 * Real.pi * Complex.I * (w : ℂ)).re = -2 * Real.pi * w.im by
      simp [Complex.mul_re], Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos, w.im_pos]
  have hq_O : ∀ w : ℍ, (fun n : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * w) ^ n) =O[atTop]
      fun n : ℕ ↦ ‖Complex.exp (2 * Real.pi * Complex.I * w)‖ ^ n := fun w ↦
    IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by simp)
  have hsum0 : ∀ w : ℍ,
      Summable fun n : ℕ ↦ c₀ n * Complex.exp (2 * Real.pi * Complex.I * w) ^ n := fun w ↦
    summable_of_isBigO_nat (summable_pow_mul_geometric_of_norm_lt_one l
      (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hq_lt w)) (hc.mul (hq_O w))
  have hsum1 : Summable fun n : ℕ ↦ c₀ n * n * Complex.exp (2 * Real.pi * Complex.I * z) ^ n := by
    have hcn : (fun n : ℕ ↦ c₀ n * (n : ℂ)) =O[atTop] fun n : ℕ ↦ (n ^ (l + 1) : ℝ) := by
      obtain ⟨K, hK⟩ := hc.bound
      refine IsBigO.of_bound K ?_
      filter_upwards [hK] with n hn
      simp only [norm_mul, Complex.norm_natCast,
        Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _)] at hn ⊢
      rw [pow_succ]
      calc ‖c₀ n‖ * (n : ℝ) ≤ (K * (n : ℝ) ^ l) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n)
        _ = K * ((n : ℝ) ^ l * (n : ℝ)) := by ring
    exact summable_of_isBigO_nat (summable_pow_mul_geometric_of_norm_lt_one (l + 1)
      (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hq_lt z)) (hcn.mul (hq_O z))
  have heq : (fun w : ℍ ↦ ∑' n : ℕ+, c n * Complex.exp (2 * Real.pi * Complex.I * w) ^ (n : ℕ)) =
      fun w : ℍ ↦ ∑' n : ℕ, c₀ n * Complex.exp (2 * Real.pi * Complex.I * w) ^ n := by
    ext w
    have h1 : (∑' n : ℕ+, c n * Complex.exp (2 * Real.pi * Complex.I * w) ^ (n : ℕ)) =
        ∑' n : ℕ+, c₀ n * Complex.exp (2 * Real.pi * Complex.I * w) ^ (n : ℕ) :=
      tsum_congr fun n ↦ by rw [hc₀ n]
    exact h1.trans (tsum_pnat_eq_tsum_of_zero
      (g := fun n ↦ c₀ n * Complex.exp (2 * Real.pi * Complex.I * w) ^ n) (by simp [c₀]) (hsum0 w))
  have hderiv_rhs : (∑' n : ℕ, c₀ n * n * Complex.exp (2 * Real.pi * Complex.I * z) ^ n) =
      ∑' n : ℕ+, (n : ℂ) * c n * Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) := by
    rw [← tsum_pnat_eq_tsum_of_zero
      (g := fun n ↦ c₀ n * n * Complex.exp (2 * Real.pi * Complex.I * z) ^ n) (by simp [c₀]) hsum1]
    exact tsum_congr fun n ↦ by rw [hc₀ n]; ring
  rw [heq, normalizedDerivOfComplex_tsum_cexp hc z, hderiv_rhs]

end Papers.arxiv_2406_14659
