module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_10434.HallDiscrete

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Hall's Lemma and Auxiliary Kernel Integrals

This module derives the continuous Hall inequality and the explicit trigonometric integrals needed
for the Heinz-type estimate (Section 2, equations (2.3)--(2.5)) of Boyong Long, *"Some coefficient
estimates on complex valued kernel $\alpha$-harmonic mappings"* (`arXiv:2401.10434`), following
Section 4.4 of Duren, *Harmonic Mappings in the Plane*.

## Main declarations

- `hallJ`: the oscillation functional
  $J(\varphi) = \frac{1}{2\pi} \int_0^{2\pi}
  \sin^2((\theta(\psi+\varphi) - \theta(\psi-\varphi))/2)\,d\psi$.
- `hallJ_le_of_monotone`, `hallJ_le_of_antitone`: rational approximation from `hallDiscreteObj_le`
  giving $J(\varphi) \le \frac{9\varphi}{4\pi}$ for $\varphi \in [0, \pi/3]$ whenever $\theta$ is
  continuous and monotone (with $\theta(x+2\pi)=\theta(x)+2\pi$) or antitone (with
  $\theta(x+2\pi)=\theta(x)-2\pi$).
- `hallN`, `hallM`: the $\pi/3$-periodic even function $N(\varphi)$ and the nonnegative kernel
  $M(\varphi) = \cos^2 \varphi - N(\varphi)$ on $[0, \pi/2]$.
- `hallM_integral_eq`, `hall_integral_ineq_of_monotone`, `hall_integral_ineq_of_antitone`:
  equations (2.4) and (2.5).
- `hallM_cos_integral_zero`, `hallM_cos_integral_one`, `hallM_cos_integral_of_not_dvd`,
  `hallM_cos_integral_three_mul` (and corresponding `hallN` cosine integrals): exact Fourier cosine
  integrals against $M(\varphi)$ and $N(\varphi)$ on $[0, \pi/2]$.

## Source correspondence

- `hallJ` corresponds to the oscillation integral in Section 2 of `arXiv:2401.10434`.
- `hallN`, `hallM`, `hallM_integral_eq`, and `hall_integral_ineq_of_monotone` /
  `hall_integral_ineq_of_antitone` correspond to the definitions of $N(\varphi)$, $M(\varphi)$ and
  equations (2.3)--(2.5) in Section 2 of `arXiv:2401.10434` (citing Duren §4.4).

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2401_10434

/-! ### Continuous Hall Functional $J(\varphi)$ -/

/-- The continuous Hall oscillation functional
$J(\varphi) = (2\pi)^{-1}
\int_0^{2\pi} \sin^2((\theta(\psi+\varphi)-\theta(\psi-\varphi))/2)\,d\psi$. -/
def hallJ (θ : ℝ → ℝ) (φ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2

/-- Pointwise evaluation of `hallJ`. -/
@[simp, grind =]
lemma hallJ_apply (θ : ℝ → ℝ) (φ : ℝ) :
    hallJ θ φ =
      (2 * Real.pi)⁻¹ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2 := by
  rfl

/-- Function-level unfolding of `hallJ`. -/
lemma hallJ_def (θ : ℝ → ℝ) :
    hallJ θ = fun φ ↦
      (2 * Real.pi)⁻¹ *
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (Real.sin ((θ (ψ + φ) - θ (ψ - φ)) / 2)) ^ 2 := by
  rfl

/-- `hallJ θ φ` is nonnegative. -/
theorem hallJ_nonneg (θ : ℝ → ℝ) (φ : ℝ) : 0 ≤ hallJ θ φ := by
  rw [hallJ_apply]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg (by positivity) fun ψ _ ↦ sq_nonneg _

/-- `hallJ θ 0 = 0`. -/
theorem hallJ_zero (θ : ℝ → ℝ) : hallJ θ 0 = 0 := by
  simp [hallJ_apply]

/-- Negating `θ` leaves `hallJ θ φ` unchanged. -/
theorem hallJ_neg_fun (θ : ℝ → ℝ) (φ : ℝ) : hallJ (fun x ↦ -θ x) φ = hallJ θ φ := by
  simp only [hallJ_apply]
  congr 1
  refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
  have harg : (-θ (ψ + φ) - -θ (ψ - φ)) / 2 = -((θ (ψ + φ) - θ (ψ - φ)) / 2) := by ring
  rw [harg, Real.sin_neg, neg_sq]

/-- `hallJ θ` is continuous when `θ` is continuous. -/
theorem continuous_hallJ {θ : ℝ → ℝ} (hθ : Continuous θ) : Continuous (hallJ θ) := by
  rw [hallJ_def]
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
  have harg : Continuous (fun p : ℝ × ℝ ↦ (θ (p.2 + p.1) - θ (p.2 - p.1)) / 2) :=
    ((hθ.comp (continuous_snd.add continuous_fst)).sub
      (hθ.comp (continuous_snd.sub continuous_fst))).div_const 2
  exact (Real.continuous_sin.comp harg).pow 2

/-! ### Discrete-to-Continuous Hall Bound on $[0, \pi/3]$ -/

private lemma theta_add_nat_mul_two_pi {θ : ℝ → ℝ}
    (hθ_per : ∀ x, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi) (x : ℝ) (m : ℕ) :
    θ (x + (m : ℝ) * (2 * Real.pi)) = θ x + (m : ℝ) * (2 * Real.pi) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [show x + ((m : ℝ) + 1) * (2 * Real.pi) = x + (m : ℝ) * (2 * Real.pi) + 2 * Real.pi by ring,
      hθ_per, ih]
    ring

private lemma intervalIntegrable_and_integral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, intervalIntegral.integral_zero]
    exact ⟨intervalIntegrable_const, trivial⟩
  | insert i s hi ih =>
    have hmem : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hrest := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine ⟨?_, ?_⟩
    · have hsum_eq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
        ext x
        rw [Finset.sum_insert hi]
      rw [hsum_eq]
      exact hmem.add hrest.1
    · have hsum_eq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
        ext x
        rw [Finset.sum_insert hi]
      rw [hsum_eq, intervalIntegral.integral_add hmem hrest.1, hrest.2, Finset.sum_insert hi]

private lemma hallJ_le_rat {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (hθ_mono : Monotone θ)
    (hθ_per : ∀ x, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 3 * p ≤ q) :
    hallJ θ ((p : ℝ) * Real.pi / q) ≤ 9 * ((p : ℝ) * Real.pi / q) / (4 * Real.pi) := by
  have hq0 : 0 < q := by omega
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  let φ : ℝ := (p : ℝ) * Real.pi / q
  let δ : ℝ := 2 * Real.pi / q
  have hδ_pos : 0 < δ := by positivity
  let f : ℝ → ℝ := fun x ↦ (Real.sin ((θ (x + φ) - θ (x - φ)) / 2)) ^ 2
  have hf_cont : Continuous f := by
    have harg : Continuous (fun x ↦ (θ (x + φ) - θ (x - φ)) / 2) :=
      ((hθ_cont.comp (continuous_id.add continuous_const)).sub
        (hθ_cont.comp (continuous_id.sub continuous_const))).div_const 2
    exact (Real.continuous_sin.comp harg).pow 2
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ hf_cont.intervalIntegrable a b
  have hsum_int_δ := intervalIntegrable_and_integral_finset_sum Finset.univ
    (f := fun (j : Fin q) (ψ : ℝ) ↦ f (ψ + (j.1 : ℝ) * δ)) (a := 0) (b := δ)
    (fun j _ ↦ (hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 δ)
  have hsplit : ∫ ψ in (0 : ℝ)..(2 * Real.pi), f ψ =
      ∫ ψ in (0 : ℝ)..δ, ∑ j : Fin q, f (ψ + (j.1 : ℝ) * δ) := by
    have h2pi : (2 * Real.pi : ℝ) = (q : ℝ) * δ := by
      dsimp [δ]
      field_simp [hq_ne]
    have hsum_adj : ∑ j ∈ Finset.range q,
        ∫ ψ in (j : ℝ) * δ..(((j + 1 : ℕ) : ℝ) * δ), f ψ =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), f ψ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ) * δ) (n := q) (fun k _ ↦ hf_int _ _)
      simpa [h2pi] using h
    have hshift : ∀ j ∈ Finset.range q,
        ∫ ψ in (j : ℝ) * δ..(((j + 1 : ℕ) : ℝ) * δ), f ψ =
        ∫ ψ in (0 : ℝ)..δ, f (ψ + (j : ℝ) * δ) := by
      intro j _
      rw [intervalIntegral.integral_comp_add_right f ((j : ℝ) * δ)]
      congr 1
      · ring
      · push_cast; ring
    rw [← hsum_adj, Finset.sum_congr rfl hshift, hsum_int_δ.2,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ ψ in (0 : ℝ)..δ, f (ψ + (k : ℝ) * δ)) q]
  have hpoint : ∀ ψ : ℝ, ∑ j : Fin q, f (ψ + (j.1 : ℝ) * δ) ≤ 9 * (p : ℝ) / 4 := by
    intro ψ
    let a : Fin q → ℝ := fun i ↦
      θ (ψ - φ + ((i.1 + 1 : ℕ) : ℝ) * δ) - θ (ψ - φ + (i.1 : ℝ) * δ)
    have ha_nonneg : ∀ i : Fin q, 0 ≤ a i := by
      intro i
      refine sub_nonneg.mpr (hθ_mono ?_)
      have hle : (i.1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i.1
      nlinarith
    have h_step : ∀ m : ℕ,
        a ⟨m % q, Nat.mod_lt m hq0⟩ =
          θ (ψ - φ + ((m + 1 : ℕ) : ℝ) * δ) - θ (ψ - φ + (m : ℝ) * δ) := by
      intro m
      have hm_nat : m = m % q + (m / q) * q := by
        have h := Nat.div_add_mod m q
        linarith [Nat.mul_comm q (m / q)]
      have hm1_nat : m + 1 = (m % q + 1) + (m / q) * q := by
        linarith
      have hm_eq : (m : ℝ) = ((m % q : ℕ) : ℝ) + ((m / q : ℕ) : ℝ) * q := by
        exact_mod_cast hm_nat
      have hm1_eq : ((m + 1 : ℕ) : ℝ) = ((m % q + 1 : ℕ) : ℝ) + ((m / q : ℕ) : ℝ) * q := by
        exact_mod_cast hm1_nat
      have hqδ : (q : ℝ) * δ = 2 * Real.pi := by dsimp [δ]; field_simp [hq_ne]
      have h1 : ψ - φ + ((m + 1 : ℕ) : ℝ) * δ =
          (ψ - φ + ((m % q + 1 : ℕ) : ℝ) * δ) + ((m / q : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [hm1_eq, ← hqδ]
        ring
      have h2 : ψ - φ + (m : ℝ) * δ =
          (ψ - φ + ((m % q : ℕ) : ℝ) * δ) + ((m / q : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [hm_eq, ← hqδ]
        ring
      rw [h1, h2, theta_add_nat_mul_two_pi hθ_per, theta_add_nat_mul_two_pi hθ_per]
      dsimp [a]
      ring
    have ha_sum : ∑ i : Fin q, a i = 2 * Real.pi := by
      have hrange : ∑ i : Fin q, a i =
          ∑ m ∈ Finset.range q,
            (θ (ψ - φ + ((m + 1 : ℕ) : ℝ) * δ) - θ (ψ - φ + (m : ℝ) * δ)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun m ↦
          θ (ψ - φ + ((m + 1 : ℕ) : ℝ) * δ) - θ (ψ - φ + (m : ℝ) * δ)) q]
      rw [hrange, Finset.sum_range_sub (fun m ↦ θ (ψ - φ + (m : ℝ) * δ)) q]
      have hqδ : (q : ℝ) * δ = 2 * Real.pi := by dsimp [δ]; field_simp [hq_ne]
      rw [hqδ, Nat.cast_zero, zero_mul, add_zero, hθ_per]
      ring
    have hblock : ∀ j : Fin q, circularBlockSum p q a j = θ (ψ + (j.1 : ℝ) * δ + φ) -
        θ (ψ + (j.1 : ℝ) * δ - φ) := by
      intro j
      rw [circularBlockSum_apply]
      have hcongr : ∑ r ∈ Finset.range p, a ⟨(j.1 + r) % q, Nat.mod_lt _ j.pos⟩ =
          ∑ r ∈ Finset.range p,
            (θ (ψ - φ + ((j.1 + r + 1 : ℕ) : ℝ) * δ) - θ (ψ - φ + ((j.1 + r : ℕ) : ℝ) * δ)) :=
        Finset.sum_congr rfl fun r _ ↦ h_step (j.1 + r)
      have htele : ∑ r ∈ Finset.range p,
            (θ (ψ - φ + ((j.1 + r + 1 : ℕ) : ℝ) * δ) - θ (ψ - φ + ((j.1 + r : ℕ) : ℝ) * δ)) =
          θ (ψ - φ + ((j.1 + p : ℕ) : ℝ) * δ) - θ (ψ - φ + (j.1 : ℝ) * δ) := by
        have h := Finset.sum_range_sub (fun r ↦ θ (ψ - φ + ((j.1 + r : ℕ) : ℝ) * δ)) p
        simpa [Nat.add_assoc] using h
      rw [hcongr, htele]
      have hpδ : (p : ℝ) * δ = 2 * φ := by dsimp [φ, δ]; ring
      have hhi : ψ - φ + ((j.1 + p : ℕ) : ℝ) * δ = ψ + (j.1 : ℝ) * δ + φ := by
        push_cast; linear_combination hpδ
      have hlo : ψ - φ + (j.1 : ℝ) * δ = ψ + (j.1 : ℝ) * δ - φ := by ring
      rw [hhi, hlo]
    have hobj : ∑ j : Fin q, f (ψ + (j.1 : ℝ) * δ) = hallDiscreteObj p q a := by
      rw [hallDiscreteObj_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f]
      rw [hblock j]
    rw [hobj]
    exact hallDiscreteObj_le hp hq ha_nonneg ha_sum
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ 9 * (p : ℝ) / 4) volume 0 δ :=
    intervalIntegrable_const
  have hmono_int : ∫ ψ in (0 : ℝ)..δ, ∑ j : Fin q, f (ψ + (j.1 : ℝ) * δ) ≤
      ∫ _ in (0 : ℝ)..δ, (9 * (p : ℝ) / 4) :=
    intervalIntegral.integral_mono_on hδ_pos.le hsum_int_δ.1 hint_const fun ψ _ ↦ hpoint ψ
  have hconst_val : ∫ _ in (0 : ℝ)..δ, (9 * (p : ℝ) / 4) = δ * (9 * (p : ℝ) / 4) := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hallJ_apply]
  change (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), f ψ ≤ 9 * φ / (4 * Real.pi)
  rw [hsplit]
  have hle : (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..δ, ∑ j : Fin q, f (ψ + (j.1 : ℝ) * δ) ≤
      (2 * Real.pi)⁻¹ * (δ * (9 * (p : ℝ) / 4)) := by
    gcongr
    exact hmono_int.trans_eq hconst_val
  refine hle.trans_eq ?_
  dsimp [δ, φ]
  field_simp [Real.pi_pos.ne', hq_ne]

/-- **Continuous Hall's Lemma (monotone case)**: If `θ : ℝ → ℝ` is continuous, monotone, and
satisfies `θ (x + 2π) = θ x + 2π`, then `hallJ θ φ ≤ 9 * φ / (4 * π)` for `φ ∈ [0, π/3]`. -/
theorem hallJ_le_of_monotone {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (hθ_mono : Monotone θ)
    (hθ_per : ∀ x, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi)
    {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 3)) :
    hallJ θ φ ≤ 9 * φ / (4 * Real.pi) := by
  rcases eq_or_lt_of_le hφ.1 with rfl | hφ_pos
  · rw [hallJ_zero]
    norm_num
  let q : ℕ → ℕ := fun n ↦ 3 * (n + 1)
  let p : ℕ → ℕ := fun n ↦ Nat.floor (φ / Real.pi * (q n : ℝ))
  let φ_seq : ℕ → ℝ := fun n ↦ (p n : ℝ) * Real.pi / (q n : ℝ)
  have hp_ge_one : ∀ᶠ n in atTop, 1 ≤ p n := by
    rw [eventually_atTop]
    refine ⟨Nat.ceil (Real.pi / φ), fun n hn ↦ ?_⟩
    have hn_real : Real.pi / φ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have hmul : (1 : ℝ) ≤ φ / Real.pi * (q n : ℝ) := by
      have h1 : 1 ≤ φ / Real.pi * (n : ℝ) := by
        calc (1 : ℝ) = (φ / Real.pi) * (Real.pi / φ) := by
              field_simp [hφ_pos.ne', Real.pi_pos.ne']
          _ ≤ (φ / Real.pi) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_real (by positivity)
      have h2 : (n : ℝ) ≤ (q n : ℝ) := by dsimp [q]; push_cast; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    exact Nat.le_floor (by exact_mod_cast hmul)
  have h3p_le_q : ∀ n : ℕ, 3 * p n ≤ q n := by
    intro n
    have hp_real : (p n : ℝ) ≤ φ / Real.pi * (q n : ℝ) :=
      Nat.floor_le (by positivity)
    have hle_n1 : φ / Real.pi * (q n : ℝ) ≤ (n + 1 : ℝ) := by
      have hdiv : φ / Real.pi ≤ 1 / 3 := by
        rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
        linarith [hφ.2]
      calc φ / Real.pi * (q n : ℝ) ≤ (1 / 3) * (q n : ℝ) := by gcongr
        _ = (n + 1 : ℝ) := by dsimp [q]; push_cast; ring
    have hp_nat : p n ≤ n + 1 := by exact_mod_cast hp_real.trans hle_n1
    dsimp [q]
    omega
  have hφ_tend : Tendsto φ_seq atTop (𝓝 φ) := by
    have hq_tend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b, fun n hn ↦ ?_⟩
      have hn_real : b ≤ (n : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)
      dsimp [q]
      push_cast
      linarith
    have hpi_div_q : Tendsto (fun n : ℕ ↦ Real.pi / (q n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hq_tend
    have hlo : Tendsto (fun n : ℕ ↦ φ - Real.pi / (q n : ℝ)) atTop (𝓝 φ) := by
      simpa using tendsto_const_nhds.sub hpi_div_q
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
    · intro n
      have hq_pos : (0 : ℝ) < (q n : ℝ) := by dsimp [q]; positivity
      have hlt := Nat.lt_floor_add_one (φ / Real.pi * (q n : ℝ))
      have h1 : φ / Real.pi * (q n : ℝ) - 1 < (p n : ℝ) := by dsimp [p]; linarith
      have h2 := mul_lt_mul_of_pos_right h1 (div_pos Real.pi_pos hq_pos)
      have hsimp : (φ / Real.pi * (q n : ℝ) - 1) * (Real.pi / (q n : ℝ)) =
          φ - Real.pi / (q n : ℝ) := by
        field_simp [Real.pi_pos.ne', hq_pos.ne']
      have hsimp2 : (p n : ℝ) * (Real.pi / (q n : ℝ)) = φ_seq n := by
        dsimp [φ_seq]; ring
      linarith
    · intro n
      have hq_pos : (0 : ℝ) < (q n : ℝ) := by dsimp [q]; positivity
      have hp_real : (p n : ℝ) ≤ φ / Real.pi * (q n : ℝ) := Nat.floor_le (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hp_real (div_nonneg Real.pi_pos.le hq_pos.le)
      have hsimp : φ / Real.pi * (q n : ℝ) * (Real.pi / (q n : ℝ)) = φ := by
        field_simp [Real.pi_pos.ne', hq_pos.ne']
      have hsimp2 : (p n : ℝ) * (Real.pi / (q n : ℝ)) = φ_seq n := by
        dsimp [φ_seq]; ring
      linarith
  have hev_le : ∀ᶠ n in atTop, hallJ θ (φ_seq n) ≤ 9 * φ_seq n / (4 * Real.pi) := by
    filter_upwards [hp_ge_one] with n hn
    exact hallJ_le_rat hθ_cont hθ_mono hθ_per hn (h3p_le_q n)
  have hJ_tend : Tendsto (fun n ↦ hallJ θ (φ_seq n)) atTop (𝓝 (hallJ θ φ)) :=
    (continuous_hallJ hθ_cont).continuousAt.tendsto.comp hφ_tend
  have hrhs_tend : Tendsto (fun n ↦ 9 * φ_seq n / (4 * Real.pi)) atTop
      (𝓝 (9 * φ / (4 * Real.pi))) :=
    (hφ_tend.const_mul 9).div_const (4 * Real.pi)
  exact le_of_tendsto_of_tendsto hJ_tend hrhs_tend hev_le

/-- **Continuous Hall's Lemma (antitone case)**: If `θ : ℝ → ℝ` is continuous, antitone, and
satisfies `θ (x + 2π) = θ x - 2π`, then `hallJ θ φ ≤ 9 * φ / (4 * π)` for `φ ∈ [0, π/3]`. -/
theorem hallJ_le_of_antitone {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (hθ_anti : Antitone θ)
    (hθ_per : ∀ x, θ (x + 2 * Real.pi) = θ x - 2 * Real.pi)
    {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 3)) :
    hallJ θ φ ≤ 9 * φ / (4 * Real.pi) := by
  rw [← hallJ_neg_fun]
  refine hallJ_le_of_monotone hθ_cont.neg hθ_anti.neg (fun x ↦ ?_) hφ
  simp only [Pi.neg_apply, hθ_per]
  ring

/-! ### Auxiliary Weight Functions $N(\varphi)$ and $M(\varphi)$ -/

/-- The $\pi/3$-periodic even function $N(\varphi)$ taking $\cos^2(\pi/3 + \varphi)$ on
$[0, \pi/3)$. -/
def hallN (φ : ℝ) : ℝ :=
  (Real.cos (Real.pi / 3 + toIcoMod (by positivity : 0 < Real.pi / 3) 0 φ)) ^ 2

/-- Pointwise evaluation of `hallN`. -/
@[simp, grind =]
lemma hallN_apply (φ : ℝ) :
    hallN φ =
      (Real.cos (Real.pi / 3 + toIcoMod (by positivity : 0 < Real.pi / 3) 0 φ)) ^ 2 := by
  rfl

/-- Function-level unfolding of `hallN`. -/
lemma hallN_def :
    hallN = fun φ ↦
      (Real.cos (Real.pi / 3 + toIcoMod (by positivity : 0 < Real.pi / 3) 0 φ)) ^ 2 := by
  rfl

/-- `hallN` is $\pi/3$-periodic. -/
theorem hallN_periodic : Function.Periodic hallN (Real.pi / 3) := by
  intro φ
  have hp : 0 < Real.pi / 3 := by positivity
  rw [hallN_apply, hallN_apply, toIcoMod_add_right hp]

/-- `hallN` is even. -/
theorem hallN_even : Function.Even hallN := by
  intro φ
  have hp : 0 < Real.pi / 3 := by positivity
  let r := toIcoMod hp 0 φ
  have hr_mem : r ∈ Set.Ico 0 (Real.pi / 3) := toIcoMod_mem_Ico' hp φ
  have hk_sub : φ - r = (toIcoDiv hp 0 φ : ℝ) * (Real.pi / 3) := by
    simp [r]
  have hk : φ = r + toIcoDiv hp 0 φ • (Real.pi / 3) := by
    rw [zsmul_eq_mul]
    linarith
  change (Real.cos (Real.pi / 3 + toIcoMod hp 0 (-φ))) ^ 2 = (Real.cos (Real.pi / 3 + r)) ^ 2
  rcases eq_or_lt_of_le hr_mem.1 with hr0 | hr_pos
  · have hφ_eq : -φ = 0 + (-toIcoDiv hp 0 φ) • (Real.pi / 3) := by
      nth_rw 1 [hk]
      rw [← hr0, zero_add, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    have hmod_neg : toIcoMod hp 0 (-φ) = 0 := by
      rw [hφ_eq, toIcoMod_add_zsmul hp, toIcoMod_eq_self hp]
      exact ⟨le_rfl, by simpa using hp⟩
    rw [hmod_neg, ← hr0]
  · have hpr_mem : Real.pi / 3 - r ∈ Set.Ico 0 (0 + Real.pi / 3) :=
      ⟨by linarith [hr_mem.2], by linarith [hr_pos]⟩
    have hφ_eq : -φ = (Real.pi / 3 - r) + (-toIcoDiv hp 0 φ - 1) • (Real.pi / 3) := by
      nth_rw 1 [hk]
      rw [zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    have hmod_neg : toIcoMod hp 0 (-φ) = Real.pi / 3 - r := by
      rw [hφ_eq, toIcoMod_add_zsmul hp, toIcoMod_eq_self hp]
      exact hpr_mem
    rw [hmod_neg]
    have hcos : Real.pi / 3 + (Real.pi / 3 - r) = Real.pi - (Real.pi / 3 + r) := by ring
    rw [hcos, Real.cos_pi_sub, neg_sq]

/-- On $[0, \pi/6]$, `hallN φ = cos (π / 3 + φ) ^ 2`. -/
theorem hallN_eq_on_Icc_pi_div_six {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 6)) :
    hallN φ = (Real.cos (Real.pi / 3 + φ)) ^ 2 := by
  have hp : 0 < Real.pi / 3 := by positivity
  have hmem : φ ∈ Set.Ico 0 (0 + Real.pi / 3) := ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
  rw [hallN_apply, (toIcoMod_eq_self hp).mpr hmem]

/-- On $[\pi/6, \pi/3]$, `hallN φ = cos (2 * π / 3 - φ) ^ 2`. -/
theorem hallN_eq_on_Icc_pi_div_three {φ : ℝ} (hφ : φ ∈ Set.Icc (Real.pi / 6) (Real.pi / 3)) :
    hallN φ = (Real.cos (2 * Real.pi / 3 - φ)) ^ 2 := by
  have hp : 0 < Real.pi / 3 := by positivity
  rw [hallN_apply]
  rcases eq_or_lt_of_le hφ.2 with rfl | hlt
  · have hmod : toIcoMod hp 0 (Real.pi / 3) = 0 := by
      have h1 : toIcoMod hp 0 (0 + Real.pi / 3) = toIcoMod hp 0 0 := toIcoMod_add_right hp 0 0
      have h2 : toIcoMod hp 0 0 = 0 := (toIcoMod_eq_self hp).mpr ⟨le_rfl, by simpa using hp⟩
      simpa using h1.trans h2
    rw [hmod, add_zero]
    ring_nf
  · have hmem : φ ∈ Set.Ico 0 (0 + Real.pi / 3) :=
      ⟨by linarith [hφ.1, Real.pi_pos], by simpa using hlt⟩
    rw [(toIcoMod_eq_self hp).mpr hmem]
    have hcos : Real.pi / 3 + φ = Real.pi - (2 * Real.pi / 3 - φ) := by ring
    rw [hcos, Real.cos_pi_sub, neg_sq]

/-- On $[\pi/3, \pi/2]$, `hallN φ = cos φ ^ 2`. -/
theorem hallN_eq_on_Icc_pi_div_three_pi_div_two {φ : ℝ}
    (hφ : φ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    hallN φ = (Real.cos φ) ^ 2 := by
  have hp : 0 < Real.pi / 3 := by positivity
  have hmem : φ - Real.pi / 3 ∈ Set.Ico 0 (0 + Real.pi / 3) :=
    ⟨sub_nonneg.mpr hφ.1, by linarith [hφ.2, Real.pi_pos]⟩
  have hmod : toIcoMod hp 0 φ = φ - Real.pi / 3 := by
    calc toIcoMod hp 0 φ = toIcoMod hp 0 ((φ - Real.pi / 3) + Real.pi / 3) := by ring_nf
      _ = toIcoMod hp 0 (φ - Real.pi / 3) := toIcoMod_add_right hp 0 _
      _ = φ - Real.pi / 3 := (toIcoMod_eq_self hp).mpr hmem
  rw [hallN_apply, hmod]
  ring_nf

/-- The nonnegative kernel $M(\varphi) = \cos^2 \varphi - N(\varphi)$. -/
def hallM (φ : ℝ) : ℝ :=
  (Real.cos φ) ^ 2 - hallN φ

/-- Pointwise evaluation of `hallM`. -/
@[simp, grind =]
lemma hallM_apply (φ : ℝ) : hallM φ = (Real.cos φ) ^ 2 - hallN φ := by rfl

/-- Function-level unfolding of `hallM`. -/
lemma hallM_def : hallM = fun φ ↦ (Real.cos φ) ^ 2 - hallN φ := by rfl

/-- On $[0, \pi/3]$, $M(\varphi) = \frac{\sqrt{3}}{2} \sin(2\varphi + \pi/3)$. -/
theorem hallM_eq_sin_on_Icc {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 3)) :
    hallM φ = (Real.sqrt 3 / 2) * Real.sin (2 * φ + Real.pi / 3) := by
  have hN : hallN φ = (Real.cos (Real.pi / 3 + φ)) ^ 2 := by
    rcases le_total φ (Real.pi / 6) with hle | hge
    · exact hallN_eq_on_Icc_pi_div_six ⟨hφ.1, hle⟩
    · rw [hallN_eq_on_Icc_pi_div_three ⟨hge, hφ.2⟩]
      rw [show Real.pi / 3 + φ = Real.pi - (2 * Real.pi / 3 - φ) by ring,
        Real.cos_pi_sub, neg_sq]
  rw [hallM_apply, hN]
  have hcos1 : (Real.cos φ) ^ 2 = (1 + Real.cos (2 * φ)) / 2 := by
    rw [Real.cos_sq]
    ring
  have hcos2 : (Real.cos (Real.pi / 3 + φ)) ^ 2 =
      (1 + Real.cos (2 * φ + 2 * Real.pi / 3)) / 2 := by
    rw [Real.cos_sq]
    ring_nf
  have hcos_exp : Real.cos (2 * φ + 2 * Real.pi / 3) =
      -(1 / 2) * Real.cos (2 * φ) - (Real.sqrt 3 / 2) * Real.sin (2 * φ) := by
    rw [Real.cos_add, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have hsin_exp : Real.sin (2 * φ + Real.pi / 3) =
      Real.sin (2 * φ) * (1 / 2) + Real.cos (2 * φ) * (Real.sqrt 3 / 2) := by
    rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  rw [hcos1, hcos2, hcos_exp, hsin_exp]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq3]

/-- On $[\pi/3, \pi/2]$, $M(\varphi) = 0$. -/
theorem hallM_eq_zero_of_mem_Icc {φ : ℝ} (hφ : φ ∈ Set.Icc (Real.pi / 3) (Real.pi / 2)) :
    hallM φ = 0 := by
  rw [hallM_apply, hallN_eq_on_Icc_pi_div_three_pi_div_two hφ, sub_self]

/-- On $[0, \pi/2]$, $M(\varphi) \ge 0$. -/
theorem hallM_nonneg_on_Icc {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) : 0 ≤ hallM φ := by
  rcases le_or_gt φ (Real.pi / 3) with hle | hgt
  · rw [hallM_eq_sin_on_Icc ⟨hφ.1, hle⟩]
    refine mul_nonneg (by positivity) ?_
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1, Real.pi_pos]) (by linarith)
  · rw [hallM_eq_zero_of_mem_Icc ⟨hgt.le, hφ.2⟩]

/-- `hallM` is continuous on $[0, \pi/2]$. -/
theorem continuousOn_hallM_Icc : ContinuousOn hallM (Set.Icc 0 (Real.pi / 2)) := by
  have hc1 : ContinuousOn hallM (Set.Icc 0 (Real.pi / 3)) := by
    have hcont : ContinuousOn (fun φ ↦ (Real.sqrt 3 / 2) * Real.sin (2 * φ + Real.pi / 3))
        (Set.Icc 0 (Real.pi / 3)) :=
      (continuous_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).add continuous_const))).continuousOn
    exact hcont.congr fun φ hφ ↦ hallM_eq_sin_on_Icc hφ
  have hc2 : ContinuousOn hallM (Set.Icc (Real.pi / 3) (Real.pi / 2)) :=
    continuousOn_const.congr fun φ hφ ↦ hallM_eq_zero_of_mem_Icc hφ
  have hunion : Set.Icc 0 (Real.pi / 3) ∪ Set.Icc (Real.pi / 3) (Real.pi / 2) =
      Set.Icc 0 (Real.pi / 2) :=
    Set.Icc_union_Icc_eq_Icc (by positivity) (by linarith [Real.pi_pos])
  rw [← hunion]
  exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc

/-! ### Exact Integrals (2.4), (2.5), and Fourier Cosine Integrals for (2.3) -/

private lemma intervalIntegrable_hallM_mul {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun φ ↦ hallM φ * g φ) volume 0 (Real.pi / 2) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by positivity)]
  exact continuousOn_hallM_Icc.mul hg.continuousOn

private lemma integral_hallM_mul_eq_Icc_pi_div_three {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * g φ =
      (Real.sqrt 3 / 2) * ∫ φ in (0 : ℝ)..(Real.pi / 3), Real.sin (2 * φ + Real.pi / 3) * g φ := by
  have hint1 : IntervalIntegrable (fun φ ↦ hallM φ * g φ) volume 0 (Real.pi / 3) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by positivity)]
    exact (continuousOn_hallM_Icc.mono
      (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))).mul hg.continuousOn
  have hint2 : IntervalIntegrable (fun φ ↦ hallM φ * g φ) volume (Real.pi / 3) (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact (continuousOn_hallM_Icc.mono
      (Set.Icc_subset_Icc_left (by positivity))).mul hg.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hzero : ∫ φ in (Real.pi / 3)..(Real.pi / 2), hallM φ * g φ = 0 := by
    rw [intervalIntegral.integral_congr (a := Real.pi / 3) (b := Real.pi / 2) (g := fun _ ↦ 0)]
    · simp
    · intro φ hφ
      dsimp only
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      rw [hallM_eq_zero_of_mem_Icc hφ, zero_mul]
  rw [hzero, add_zero, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
  rw [Set.uIcc_of_le (by positivity)] at hφ
  rw [hallM_eq_sin_on_Icc hφ]
  ring

/-- Integral of the kernel `hallM` on $[0, \pi/2]$:
$\frac{8}{\pi} \int_0^{\pi/2} M(\varphi)\,d\varphi = \frac{3\sqrt{3}}{\pi}$. -/
theorem hallM_integral_eq :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ = 3 * Real.sqrt 3 / Real.pi := by
  have h1 : ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ =
      (Real.sqrt 3 / 2) * ∫ φ in (0 : ℝ)..(Real.pi / 3), Real.sin (2 * φ + Real.pi / 3) := by
    simpa using integral_hallM_mul_eq_Icc_pi_div_three (g := fun _ ↦ 1) continuous_const
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 3),
      HasDerivAt (fun x ↦ -Real.cos (2 * x + Real.pi / 3) / 2)
        (Real.sin (2 * φ + Real.pi / 3)) φ := by
    intro φ _
    have hinner : HasDerivAt (fun x : ℝ ↦ 2 * x + Real.pi / 3) 2 φ := by
      simpa using ((hasDerivAt_id φ).const_mul 2).add_const (Real.pi / 3)
    have hd := ((Real.hasDerivAt_cos _).comp φ hinner).neg.div_const 2
    exact hd.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun φ ↦ Real.sin (2 * φ + Real.pi / 3))
      volume 0 (Real.pi / 3) :=
    (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable
      0 (Real.pi / 3)
  have hval : ∫ φ in (0 : ℝ)..(Real.pi / 3), Real.sin (2 * φ + Real.pi / 3) = 3 / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have harg1 : 2 * (Real.pi / 3) + Real.pi / 3 = Real.pi := by ring
    have harg0 : 2 * (0 : ℝ) + Real.pi / 3 = Real.pi / 3 := by ring
    rw [harg1, harg0, Real.cos_pi, Real.cos_pi_div_three]
    norm_num
  rw [h1, hval]
  field_simp [Real.pi_pos.ne']
  ring

private lemma integral_mul_sin_two_add_pi_div_three :
    ∫ φ in (0 : ℝ)..(Real.pi / 3), φ * Real.sin (2 * φ + Real.pi / 3) =
      Real.pi / 6 - Real.sqrt 3 / 8 := by
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 3),
      HasDerivAt (fun x ↦ Real.sin (2 * x + Real.pi / 3) / 4 -
          x * Real.cos (2 * x + Real.pi / 3) / 2)
        (φ * Real.sin (2 * φ + Real.pi / 3)) φ := by
    intro φ _
    have hinner : HasDerivAt (fun x : ℝ ↦ 2 * x + Real.pi / 3) 2 φ := by
      simpa using ((hasDerivAt_id φ).const_mul 2).add_const (Real.pi / 3)
    have h1 := ((Real.hasDerivAt_sin _).comp φ hinner).div_const 4
    have h2 := ((hasDerivAt_id φ).mul ((Real.hasDerivAt_cos _).comp φ hinner)).div_const 2
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [Function.comp_apply, id_eq]
    ring
  have hint : IntervalIntegrable (fun φ ↦ φ * Real.sin (2 * φ + Real.pi / 3))
      volume 0 (Real.pi / 3) :=
    (continuous_id.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable
      0 (Real.pi / 3)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have harg1 : 2 * (Real.pi / 3) + Real.pi / 3 = Real.pi := by ring
  have harg0 : 2 * (0 : ℝ) + Real.pi / 3 = Real.pi / 3 := by ring
  rw [harg1, harg0, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]
  ring

/-- Integrated Hall inequality for continuous monotone lifts satisfying
$\theta(x + 2\pi) = \theta(x) + 2\pi$:
$\frac{16}{\pi} \int_0^{\pi/2} M(\varphi) J(\varphi)\,d\varphi \le
\frac{3\sqrt{3}}{\pi} - \frac{27}{4\pi^2}$. -/
theorem hall_integral_ineq_of_monotone {θ : ℝ → ℝ} (hθ_cont : Continuous θ)
    (hθ_mono : Monotone θ) (hθ_per : ∀ x, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi) :
    (16 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * hallJ θ φ ≤
      3 * Real.sqrt 3 / Real.pi - 27 / (4 * Real.pi ^ 2) := by
  have hint1 : IntervalIntegrable (fun φ ↦ hallM φ * hallJ θ φ) volume 0 (Real.pi / 2) :=
    intervalIntegrable_hallM_mul (continuous_hallJ hθ_cont)
  have hg : Continuous (fun φ : ℝ ↦ 9 * φ / (4 * Real.pi)) :=
    (continuous_const.mul continuous_id).div_const _
  have hint2 : IntervalIntegrable (fun φ ↦ hallM φ * (9 * φ / (4 * Real.pi)))
      volume 0 (Real.pi / 2) :=
    intervalIntegrable_hallM_mul hg
  have hmono_int : ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * hallJ θ φ ≤
      ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * (9 * φ / (4 * Real.pi)) := by
    refine intervalIntegral.integral_mono_on (by positivity) hint1 hint2 fun φ hφ ↦ ?_
    rcases le_or_gt φ (Real.pi / 3) with hle | hgt
    · exact mul_le_mul_of_nonneg_left
        (hallJ_le_of_monotone hθ_cont hθ_mono hθ_per ⟨hφ.1, hle⟩) (hallM_nonneg_on_Icc hφ)
    · rw [hallM_eq_zero_of_mem_Icc ⟨hgt.le, hφ.2⟩, zero_mul, zero_mul]
  have hrhs_val : (16 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2),
        hallM φ * (9 * φ / (4 * Real.pi)) =
      3 * Real.sqrt 3 / Real.pi - 27 / (4 * Real.pi ^ 2) := by
    rw [integral_hallM_mul_eq_Icc_pi_div_three hg]
    have hpull : ∫ φ in (0 : ℝ)..(Real.pi / 3),
        Real.sin (2 * φ + Real.pi / 3) * (9 * φ / (4 * Real.pi)) =
        (9 / (4 * Real.pi)) * ∫ φ in (0 : ℝ)..(Real.pi / 3),
          φ * Real.sin (2 * φ + Real.pi / 3) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      ring
    rw [hpull, integral_mul_sin_two_add_pi_div_three]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.pi_pos.ne']
    nlinarith [hsq3]
  have hscaled : (16 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * hallJ θ φ ≤
      (16 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * (9 * φ / (4 * Real.pi)) :=
    mul_le_mul_of_nonneg_left hmono_int (by positivity)
  exact hscaled.trans_eq hrhs_val

/-- Integrated Hall inequality for continuous antitone lifts satisfying
$\theta(x + 2\pi) = \theta(x) - 2\pi$:
$\frac{16}{\pi} \int_0^{\pi/2} M(\varphi) J(\varphi)\,d\varphi \le
\frac{3\sqrt{3}}{\pi} - \frac{27}{4\pi^2}$. -/
theorem hall_integral_ineq_of_antitone {θ : ℝ → ℝ} (hθ_cont : Continuous θ)
    (hθ_anti : Antitone θ) (hθ_per : ∀ x, θ (x + 2 * Real.pi) = θ x - 2 * Real.pi) :
    (16 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * hallJ θ φ ≤
      3 * Real.sqrt 3 / Real.pi - 27 / (4 * Real.pi ^ 2) := by
  have heq : (fun φ ↦ hallM φ * hallJ θ φ) = fun φ ↦ hallM φ * hallJ (fun x ↦ -θ x) φ := by
    ext φ
    rw [hallJ_neg_fun]
  rw [heq]
  refine hall_integral_ineq_of_monotone hθ_cont.neg hθ_anti.neg fun x ↦ ?_
  simp only [hθ_per]
  ring

/-! ### Exact Fourier Cosine Integrals of $M(\varphi)$ and $N(\varphi)$ on $[0, \pi/2]$ -/

private lemma integral_sin_two_int_mul_add_pi_div_three (n : ℤ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 3), Real.sin (2 * (n : ℝ) * φ + Real.pi / 3) =
      if n = 0 then Real.pi * Real.sqrt 3 / 6
      else if n % 3 = 1 then 3 / (4 * (n : ℝ)) else 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, Real.sin_pi_div_three, ↓reduceIte]
    ring
  · have hn_cast : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
    have hn_real : 2 * (n : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hn_cast
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 3),
        HasDerivAt (fun x ↦ -Real.cos (2 * (n : ℝ) * x + Real.pi / 3) / (2 * (n : ℝ)))
          (Real.sin (2 * (n : ℝ) * φ + Real.pi / 3)) φ := by
      intro φ _
      have hinner : HasDerivAt (fun x : ℝ ↦ 2 * (n : ℝ) * x + Real.pi / 3) (2 * (n : ℝ)) φ := by
        simpa using ((hasDerivAt_id φ).const_mul (2 * (n : ℝ))).add_const (Real.pi / 3)
      have hd := ((Real.hasDerivAt_cos _).comp φ hinner).neg.div_const (2 * (n : ℝ))
      refine hd.congr_deriv ?_
      field_simp [hn_real]
    have hint : IntervalIntegrable (fun φ ↦ Real.sin (2 * (n : ℝ) * φ + Real.pi / 3))
        volume 0 (Real.pi / 3) :=
      (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable
        0 (Real.pi / 3)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    by_cases hmod1 : n % 3 = 1
    · simp only [hn0, hmod1, ↓reduceIte]
      have hn_decomp : n = 3 * (n / 3) + 1 := by omega
      have harg : 2 * (n : ℝ) * (Real.pi / 3) + Real.pi / 3 =
          Real.pi + ((n / 3 : ℤ) : ℝ) * (2 * Real.pi) := by
        nth_rw 1 [hn_decomp]
        push_cast
        ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi,
        show 2 * (n : ℝ) * 0 + Real.pi / 3 = Real.pi / 3 by ring, Real.cos_pi_div_three]
      ring
    · simp only [hn0, hmod1, ↓reduceIte]
      have hmod_cases : n % 3 = 0 ∨ n % 3 = 2 := by omega
      have hcos_eq : Real.cos (2 * (n : ℝ) * (Real.pi / 3) + Real.pi / 3) = 1 / 2 := by
        rcases hmod_cases with h0 | h2
        · have hn_decomp : n = 3 * (n / 3) := by omega
          have harg : 2 * (n : ℝ) * (Real.pi / 3) + Real.pi / 3 =
              Real.pi / 3 + ((n / 3 : ℤ) : ℝ) * (2 * Real.pi) := by
            nth_rw 1 [hn_decomp]
            push_cast
            ring
          rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_three]
        · have hn_decomp : n = 3 * (n / 3) + 2 := by omega
          have harg : 2 * (n : ℝ) * (Real.pi / 3) + Real.pi / 3 =
              (-Real.pi / 3) + ((n / 3 + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
            nth_rw 1 [hn_decomp]
            push_cast
            ring
          rw [harg, Real.cos_add_int_mul_two_pi, neg_div, Real.cos_neg, Real.cos_pi_div_three]
      rw [hcos_eq, show 2 * (n : ℝ) * 0 + Real.pi / 3 = Real.pi / 3 by ring, Real.cos_pi_div_three]
      ring

private lemma hallM_mul_cos_integral_eq (k : ℕ) :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * Real.cos (2 * (k : ℝ) * φ) =
      (2 * Real.sqrt 3 / Real.pi) *
        ((∫ φ in (0 : ℝ)..(Real.pi / 3),
            Real.sin (2 * (((k : ℤ) + 1 : ℤ) : ℝ) * φ + Real.pi / 3)) +
          ∫ φ in (0 : ℝ)..(Real.pi / 3),
            Real.sin (2 * ((1 - (k : ℤ) : ℤ) : ℝ) * φ + Real.pi / 3)) := by
  have hg : Continuous (fun φ : ℝ ↦ Real.cos (2 * (k : ℝ) * φ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [integral_hallM_mul_eq_Icc_pi_div_three hg]
  have hint1 : IntervalIntegrable
      (fun φ ↦ Real.sin (2 * (((k : ℤ) + 1 : ℤ) : ℝ) * φ + Real.pi / 3))
      volume 0 (Real.pi / 3) :=
    (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable
      0 (Real.pi / 3)
  have hint2 : IntervalIntegrable
      (fun φ ↦ Real.sin (2 * ((1 - (k : ℤ) : ℤ) : ℝ) * φ + Real.pi / 3))
      volume 0 (Real.pi / 3) :=
    (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable
      0 (Real.pi / 3)
  have hsum_int : ∫ φ in (0 : ℝ)..(Real.pi / 3),
        Real.sin (2 * φ + Real.pi / 3) * Real.cos (2 * (k : ℝ) * φ) =
      (1 / 2) * ((∫ φ in (0 : ℝ)..(Real.pi / 3),
          Real.sin (2 * (((k : ℤ) + 1 : ℤ) : ℝ) * φ + Real.pi / 3)) +
        ∫ φ in (0 : ℝ)..(Real.pi / 3),
          Real.sin (2 * ((1 - (k : ℤ) : ℤ) : ℝ) * φ + Real.pi / 3)) := by
    rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have htrig : ∀ a b : ℝ,
        2 * (Real.sin a * Real.cos b) = Real.sin (a + b) + Real.sin (a - b) := by
      intro a b
      rw [Real.sin_add, Real.sin_sub]
      ring
    have hadd : (2 * φ + Real.pi / 3) + 2 * (k : ℝ) * φ =
        2 * (((k : ℤ) + 1 : ℤ) : ℝ) * φ + Real.pi / 3 := by push_cast; ring
    have hsub : (2 * φ + Real.pi / 3) - 2 * (k : ℝ) * φ =
        2 * ((1 - (k : ℤ) : ℤ) : ℝ) * φ + Real.pi / 3 := by push_cast; ring
    have ht := htrig (2 * φ + Real.pi / 3) (2 * (k : ℝ) * φ)
    rw [hadd, hsub] at ht
    linarith
  rw [hsum_int]
  ring

/-- Fourier cosine integral of `hallM` at $k = 0$:
$\frac{8}{\pi} \int_0^{\pi/2} M(\varphi)\cos(0)\,d\varphi = \frac{3\sqrt{3}}{\pi}$. -/
theorem hallM_cos_integral_zero :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * Real.cos (2 * ((0 : ℕ) : ℝ) * φ) =
      3 * Real.sqrt 3 / Real.pi := by
  simpa using hallM_integral_eq

/-- Fourier cosine integral of `hallM` at $k = 1$:
$\frac{8}{\pi} \int_0^{\pi/2} M(\varphi)\cos(2\varphi)\,d\varphi = 1$. -/
theorem hallM_cos_integral_one :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * Real.cos (2 * φ) = 1 := by
  have h := hallM_mul_cos_integral_eq 1
  simp only [Nat.cast_one, mul_one] at h
  rw [h]
  have h2eq : ∫ φ in (0 : ℝ)..(Real.pi / 3),
      Real.sin (2 * (((1 : ℤ) + 1 : ℤ) : ℝ) * φ + Real.pi / 3) = 0 := by
    rw [integral_sin_two_int_mul_add_pi_div_three]
    split_ifs <;> first | rfl | omega
  have h0eq : ∫ φ in (0 : ℝ)..(Real.pi / 3),
      Real.sin (2 * ((1 - (1 : ℤ) : ℤ) : ℝ) * φ + Real.pi / 3) =
      Real.pi * Real.sqrt 3 / 6 := by
    rw [integral_sin_two_int_mul_add_pi_div_three]
    split_ifs <;> first | rfl | omega
  rw [h2eq, h0eq, zero_add]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp [Real.pi_pos.ne']
  nlinarith [hsq3]

/-- Fourier cosine integral of `hallM` for $k \ge 2$ with $3 \nmid k$:
$\frac{8}{\pi} \int_0^{\pi/2} M(\varphi)\cos(2k\varphi)\,d\varphi = 0$. -/
theorem hallM_cos_integral_of_not_dvd {k : ℕ} (hk : 2 ≤ k) (hdvd : ¬ 3 ∣ k) :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * Real.cos (2 * (k : ℝ) * φ) = 0 := by
  rw [hallM_mul_cos_integral_eq k]
  have hk_mod : k % 3 ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  have h1 : ∫ φ in (0 : ℝ)..(Real.pi / 3),
      Real.sin (2 * (((k : ℤ) + 1 : ℤ) : ℝ) * φ + Real.pi / 3) = 0 := by
    rw [integral_sin_two_int_mul_add_pi_div_three]
    split_ifs <;> first | rfl | omega
  have h2 : ∫ φ in (0 : ℝ)..(Real.pi / 3),
      Real.sin (2 * ((1 - (k : ℤ) : ℤ) : ℝ) * φ + Real.pi / 3) = 0 := by
    rw [integral_sin_two_int_mul_add_pi_div_three]
    split_ifs <;> first | rfl | omega
  rw [h1, h2, add_zero, mul_zero]

/-- Fourier cosine integral of `hallM` for $k = 3m$ ($m \ge 1$):
$\frac{8}{\pi} \int_0^{\pi/2} M(\varphi)\cos(6m\varphi)\,d\varphi =
-\frac{3\sqrt{3}}{\pi(9m^2 - 1)}$. -/
theorem hallM_cos_integral_three_mul {m : ℕ} (hm : 1 ≤ m) :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2),
        hallM φ * Real.cos (2 * ((3 * m : ℕ) : ℝ) * φ) =
      -(3 * Real.sqrt 3 / (Real.pi * (9 * (m : ℝ) ^ 2 - 1))) := by
  rw [hallM_mul_cos_integral_eq (3 * m)]
  have h1 : ∫ φ in (0 : ℝ)..(Real.pi / 3),
      Real.sin (2 * ((((3 * m : ℕ) : ℤ) + 1 : ℤ) : ℝ) * φ + Real.pi / 3) =
      3 / (4 * (3 * (m : ℝ) + 1)) := by
    rw [integral_sin_two_int_mul_add_pi_div_three]
    split_ifs <;> first | omega | (push_cast; ring)
  have h2 : ∫ φ in (0 : ℝ)..(Real.pi / 3),
      Real.sin (2 * ((1 - ((3 * m : ℕ) : ℤ) : ℤ) : ℝ) * φ + Real.pi / 3) =
      3 / (4 * (1 - 3 * (m : ℝ))) := by
    rw [integral_sin_two_int_mul_add_pi_div_three]
    split_ifs <;> first | omega | (push_cast; ring)
  rw [h1, h2]
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hne1 : 3 * (m : ℝ) + 1 ≠ 0 := by linarith
  have hne2 : 1 - 3 * (m : ℝ) ≠ 0 := by linarith
  have hfact : 9 * (m : ℝ) ^ 2 - 1 = (3 * (m : ℝ) + 1) * (3 * (m : ℝ) - 1) := by ring
  rw [hfact]
  have hne3 : 3 * (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp [Real.pi_pos.ne', hne1, hne2, hne3]
  ring

private lemma cos_sq_mul_cos_integral (k : ℕ) :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos φ) ^ 2 * Real.cos (2 * (k : ℝ) * φ) =
      if k = 0 then 2 else if k = 1 then 1 else 0 := by
  have hint : ∀ (m : ℕ) (hm : m ≠ 0),
      ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (m : ℝ) * φ) = 0 := by
    intro m hm
    have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x ↦ Real.sin (2 * (m : ℝ) * x) / (2 * (m : ℝ)))
          (Real.cos (2 * (m : ℝ) * φ)) φ := by
      intro φ _
      have hd := ((Real.hasDerivAt_sin _).comp φ
        ((hasDerivAt_id φ).const_mul (2 * (m : ℝ)))).div_const (2 * (m : ℝ))
      refine hd.congr_deriv ?_
      dsimp only [Function.comp_apply, id_eq]
      field_simp [hm_ne]
    have hi : IntervalIntegrable (fun φ ↦ Real.cos (2 * (m : ℝ) * φ)) volume 0 (Real.pi / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable
        0 (Real.pi / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi,
      show 2 * (m : ℝ) * (Real.pi / 2) = (m : ℕ) * Real.pi by ring,
      mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, sub_self]
  have hi_cos_div : ∀ (m : ℕ) (d : ℝ),
      IntervalIntegrable (fun φ ↦ Real.cos (2 * (m : ℝ) * φ) / d) volume 0 (Real.pi / 2) :=
    fun m d ↦ ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).div_const d).intervalIntegrable 0 (Real.pi / 2)
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, ↓reduceIte]
    have hsq : (fun φ ↦ (Real.cos φ) ^ 2) = fun φ ↦ 1 / 2 + Real.cos (2 * (1 : ℕ) * φ) / 2 := by
      ext φ
      rw [Real.cos_sq]
      push_cast; ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 (Real.pi / 2) :=
      intervalIntegrable_const
    rw [hsq, intervalIntegral.integral_add hi1 (hi_cos_div 1 2)]
    have hdiv2 : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (1 : ℕ) * φ) / 2 = 0 := by
      rw [intervalIntegral.integral_div, hint 1 one_ne_zero, zero_div]
    rw [hdiv2, add_zero, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    field_simp [Real.pi_pos.ne']
    ring
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
      have hsq : (fun φ ↦ (Real.cos φ) ^ 2 * Real.cos (2 * φ)) =
          fun φ ↦ 1 / 4 + Real.cos (2 * (1 : ℕ) * φ) / 2 + Real.cos (2 * (2 : ℕ) * φ) / 4 := by
        ext φ
        have h1 : (Real.cos φ) ^ 2 = (1 + Real.cos (2 * φ)) / 2 := by rw [Real.cos_sq]; ring
        have h2 : (Real.cos (2 * φ)) ^ 2 = (1 + Real.cos (4 * φ)) / 2 := by
          rw [Real.cos_sq]; ring_nf
        rw [h1]
        push_cast
        linarith [h2]
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ)) volume 0 (Real.pi / 2) :=
        intervalIntegrable_const
      have hdiv2 : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (1 : ℕ) * φ) / 2 = 0 := by
        rw [intervalIntegral.integral_div, hint 1 one_ne_zero, zero_div]
      have hdiv4 : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (2 : ℕ) * φ) / 4 = 0 := by
        rw [intervalIntegral.integral_div, hint 2 (by norm_num), zero_div]
      rw [hsq, intervalIntegral.integral_add (hi1.add (hi_cos_div 1 2)) (hi_cos_div 2 4),
        intervalIntegral.integral_add hi1 (hi_cos_div 1 2),
        hdiv2, hdiv4, add_zero, add_zero, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      field_simp [Real.pi_pos.ne']
      ring
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
      simp only [hk0, hk1, ↓reduceIte]
      have htrig : (fun φ ↦ (Real.cos φ) ^ 2 * Real.cos (2 * ((m + 2 : ℕ) : ℝ) * φ)) =
          fun φ ↦ Real.cos (2 * ((m + 2 : ℕ) : ℝ) * φ) / 2 +
            Real.cos (2 * ((m + 3 : ℕ) : ℝ) * φ) / 4 +
            Real.cos (2 * ((m + 1 : ℕ) : ℝ) * φ) / 4 := by
        ext φ
        have h1 : (Real.cos φ) ^ 2 = (1 + Real.cos (2 * φ)) / 2 := by rw [Real.cos_sq]; ring
        have hprod : 2 * Real.cos (2 * φ) * Real.cos (2 * ((m + 2 : ℕ) : ℝ) * φ) =
            Real.cos (2 * ((m + 3 : ℕ) : ℝ) * φ) + Real.cos (2 * ((m + 1 : ℕ) : ℝ) * φ) := by
          have hadd := Real.cos_add (2 * ((m + 2 : ℕ) : ℝ) * φ) (2 * φ)
          have hsub := Real.cos_sub (2 * ((m + 2 : ℕ) : ℝ) * φ) (2 * φ)
          have ha : 2 * ((m + 2 : ℕ) : ℝ) * φ + 2 * φ = 2 * ((m + 3 : ℕ) : ℝ) * φ := by
            push_cast; ring
          have hb : 2 * ((m + 2 : ℕ) : ℝ) * φ - 2 * φ = 2 * ((m + 1 : ℕ) : ℝ) * φ := by
            push_cast; ring
          rw [ha] at hadd
          rw [hb] at hsub
          linarith
        rw [h1]
        linarith
      have hi1 := hi_cos_div (m + 2) 2
      have hi2 := hi_cos_div (m + 3) 4
      have hi3 := hi_cos_div (m + 1) 4
      rw [htrig, intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_div, intervalIntegral.integral_div,
        intervalIntegral.integral_div,
        hint (m + 2) (by omega), hint (m + 3) (by omega), hint (m + 1) (by omega)]
      norm_num

private lemma hallN_mul_cos_eq_sub (k : ℕ) :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallN φ * Real.cos (2 * (k : ℝ) * φ) =
      ((8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (Real.cos φ) ^ 2 * Real.cos (2 * (k : ℝ) * φ)) -
        ((8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallM φ * Real.cos (2 * (k : ℝ) * φ)) := by
  have hg : Continuous (fun φ : ℝ ↦ Real.cos (2 * (k : ℝ) * φ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hi1 : IntervalIntegrable (fun φ ↦ (Real.cos φ) ^ 2 * Real.cos (2 * (k : ℝ) * φ))
      volume 0 (Real.pi / 2) :=
    ((Real.continuous_cos.pow 2).mul hg).intervalIntegrable 0 (Real.pi / 2)
  have hi2 : IntervalIntegrable (fun φ ↦ hallM φ * Real.cos (2 * (k : ℝ) * φ))
      volume 0 (Real.pi / 2) :=
    intervalIntegrable_hallM_mul hg
  have hfun : (fun φ ↦ hallN φ * Real.cos (2 * (k : ℝ) * φ)) =
      fun φ ↦ (Real.cos φ) ^ 2 * Real.cos (2 * (k : ℝ) * φ) -
        hallM φ * Real.cos (2 * (k : ℝ) * φ) := by
    ext φ
    rw [hallM_apply]
    ring
  rw [hfun, intervalIntegral.integral_sub hi1 hi2]
  ring

/-- Integral of `hallN` on $[0, \pi/2]$:
$\frac{8}{\pi} \int_0^{\pi/2} N(\varphi)\,d\varphi = 2 - \frac{3\sqrt{3}}{\pi}$. -/
theorem hallN_integral_eq :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallN φ = 2 - 3 * Real.sqrt 3 / Real.pi := by
  have h := hallN_mul_cos_eq_sub 0
  have hc := cos_sq_mul_cos_integral 0
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, ↓reduceIte] at h hc
  rw [h, hc, hallM_integral_eq]

/-- Fourier cosine integral of `hallN` for $k \ge 1$ with $3 \nmid k$:
$\frac{8}{\pi} \int_0^{\pi/2} N(\varphi)\cos(2k\varphi)\,d\varphi = 0$. -/
theorem hallN_cos_integral_of_not_dvd {k : ℕ} (hk : 1 ≤ k) (hdvd : ¬ 3 ∣ k) :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2), hallN φ * Real.cos (2 * (k : ℝ) * φ) = 0 := by
  rw [hallN_mul_cos_eq_sub k, cos_sq_mul_cos_integral k]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
    rw [hallM_cos_integral_one, sub_self]
  · have hne0 : k ≠ 0 := by omega
    have hne1 : k ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceIte]
    rw [hallM_cos_integral_of_not_dvd hk2 hdvd, sub_self]

/-- Fourier cosine integral of `hallN` for $k = 3m$ ($m \ge 1$):
$\frac{8}{\pi} \int_0^{\pi/2} N(\varphi)\cos(6m\varphi)\,d\varphi =
\frac{3\sqrt{3}}{\pi(9m^2 - 1)}$. -/
theorem hallN_cos_integral_three_mul {m : ℕ} (hm : 1 ≤ m) :
    (8 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi / 2),
        hallN φ * Real.cos (2 * ((3 * m : ℕ) : ℝ) * φ) =
      3 * Real.sqrt 3 / (Real.pi * (9 * (m : ℝ) ^ 2 - 1)) := by
  rw [hallN_mul_cos_eq_sub (3 * m), cos_sq_mul_cos_integral (3 * m)]
  have hne0 : 3 * m ≠ 0 := by omega
  have hne1 : 3 * m ≠ 1 := by omega
  simp only [hne0, hne1, ↓reduceIte]
  rw [hallM_cos_integral_three_mul hm]
  ring

end Papers.arxiv_2401_10434
