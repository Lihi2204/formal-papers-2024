module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu,
   "Super-regular polytopes in cyclotomic hypercubes", arXiv:2410.14473 (arXiv:2410.14473v1),
   https://arxiv.org/abs/2410.14473. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2410_14473.IsoscelesTriangles

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Origin-to-Vertex Distances, Negligible Trace, and Near-Right Central Angles

Establishes concentration of normalized origin-to-vertex distances $\mathfrak{d}_{p,N}(0, \beta)$
near $1/2$, proves that for almost all vertices $\beta \in \mathcal{V}(p, N)$ the squared
cyclotomic distance $d(0, \beta)^2$ approaches $(p - 1) p^2 N^2$ while the trace contribution
$|\mathrm{Tr}(\beta)|$ is asymptotically negligible, and derives quantitative and asymptotic
near-orthogonality of the central angles $\widehat{\alpha O \beta}$ for
$\alpha \in \mathscr{B}(p, N)$ not too close to the origin.

## Main declarations

- `Papers.«arxiv-2410.14473».almost_all_vertices_dist_zero_near_half`: for $\eta \in (0, 1/2)$,
  odd prime $p$, and $N \ge 1$, at least a $1 - 22 / p^{1 - 2\eta}$ proportion of vertices
  $\beta \in \mathcal{V}(p, N)$ satisfy
  $\frac{1}{2} - p^{-\eta} \le \mathfrak{d}_{p,N}(0, \beta) \le \frac{1}{2}$.
- `Papers.«arxiv-2410.14473».almost_all_vertices_negligible_trace`: for $\eta \in (0, 1/2)$, odd
  prime $p$, and $N \ge 1$, at least a $1 - 22 / p^{1 - 2\eta}$ proportion of vertices
  $\beta \in \mathcal{V}(p, N)$ satisfy
  $1 - 4 p^{-\eta} \le d(0, \beta)^2 / ((p - 1) p^2 N^2) \le 1$ and
  $|\mathrm{Tr}(\beta)| \le 2 N p^{1 - \eta / 2}$.
- `Papers.«arxiv-2410.14473».card_filter_normalizedDist_sq_expansion_ge`: quantitative squared
  distance expansion $\mathfrak{d}_{p,N}(\alpha, \beta)^2 = \mathfrak{d}_{p,N}(0, \alpha)^2 +
  \frac{1}{4} + E''_\alpha(p^{-\eta})$ with $|E''_\alpha(p^{-\eta})| \le 4 p^{-\eta}$ for almost all
  vertices $\beta \in \mathcal{V}(p, N)$.
- `Papers.«arxiv-2410.14473».card_filter_abs_cos_centralAngle_le_explicit`,
  `Papers.«arxiv-2410.14473».card_filter_abs_cos_centralAngle_le`: quantitative near-orthogonality
  of central angles.
- `Papers.«arxiv-2410.14473».almost_all_angles_near_right`: almost all central angles
  $\widehat{\alpha O \beta}$ are close to right angles once
  $\mathfrak{d}_{p,N}(\alpha, 0) \ge f(p)$.

## Source correspondence

Formalizes Subsection 1.1 (Theorem 2, `\label{TheoremAngle}`) and Subsection 5.3
(`\label{eqDistanceOVInequalities}`, Remark 5.1 `\label{RemarkNeglijableTrace}`, `\label{eqdAab}`,
`\label{eqdAOb}`, and Theorem 7 `\label{TheoremRightAngles}`) of `arXiv:2410.14473v1`.
-/

public section

namespace Papers.arxiv_2410_14473

open scoped BigOperators

/-! ### Arithmetic, exponent, and Chebyshev helpers -/

private lemma odd_prime_three_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  obtain ⟨k, hk⟩ := hodd
  have := hp.two_le
  omega

private lemma three_le_prime_odd {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : Odd p := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · omega
  · exact hodd

private lemma filter_complement_ratio {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] (hS : 0 < (S.card : ℝ)) {c : ℝ}
    (hc : ((S.filter (fun x ↦ ¬ P x)).card : ℝ) / (S.card : ℝ) ≤ c) :
    1 - c ≤ ((S.filter P).card : ℝ) / (S.card : ℝ) := by
  have hadd :
      ((S.filter P).card : ℝ) + ((S.filter (fun x ↦ ¬ P x)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not P
  rw [le_div_iff₀ hS]
  have hmul : ((S.filter (fun x ↦ ¬ P x)).card : ℝ) ≤ c * (S.card : ℝ) :=
    (div_le_iff₀ hS).mp hc
  linarith

private lemma chebyshev_sq_filter_bound {α : Type*} (S : Finset α) (f : α → ℝ) (a r M : ℝ)
    (hS : 0 < (S.card : ℝ)) (ha : 0 < a) (hr : 0 < r)
    (hf : ∀ x ∈ S, 0 ≤ f x)
    (hM : (S.card : ℝ)⁻¹ * ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 ≤ M) :
    ((S.filter (fun x ↦ ¬ |f x - Real.sqrt a| ≤ r)).card : ℝ) / (S.card : ℝ) ≤
      M / (a * r ^ 2) := by
  set bad := S.filter (fun x ↦ ¬ |f x - Real.sqrt a| ≤ r)
  have hterm : ∀ x ∈ bad, a * r ^ 2 ≤ ((f x) ^ 2 - a) ^ 2 := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    have hnot : r < |f x - Real.sqrt a| := lt_of_not_ge hx.2
    have hfx : 0 ≤ f x := hf x hx.1
    have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
    have hfac : |f x - Real.sqrt a| * (f x + Real.sqrt a) = |(f x) ^ 2 - a| := by
      have hpos_sum : 0 ≤ f x + Real.sqrt a := by linarith [Real.sqrt_nonneg a]
      rw [← abs_of_nonneg hpos_sum, ← abs_mul]
      congr 1
      nlinarith [hsqa]
    have hlin : Real.sqrt a * r ≤ |(f x) ^ 2 - a| := by
      rw [← hfac]
      have hr1 : r ≤ |f x - Real.sqrt a| := hnot.le
      have hr2 : Real.sqrt a ≤ f x + Real.sqrt a := by linarith
      calc Real.sqrt a * r
          ≤ Real.sqrt a * |f x - Real.sqrt a| := mul_le_mul_of_nonneg_left hr1 (Real.sqrt_nonneg a)
        _ ≤ (f x + Real.sqrt a) * |f x - Real.sqrt a| :=
            mul_le_mul_of_nonneg_right hr2 (abs_nonneg _)
        _ = |f x - Real.sqrt a| * (f x + Real.sqrt a) := by ring
    have hsq_le : (Real.sqrt a * r) ^ 2 ≤ ((f x) ^ 2 - a) ^ 2 := by
      rw [← sq_abs ((f x) ^ 2 - a)]
      exact sq_le_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg a) hr.le]) hlin
    calc a * r ^ 2 = (Real.sqrt a * r) ^ 2 := by rw [mul_pow, hsqa]
      _ ≤ ((f x) ^ 2 - a) ^ 2 := hsq_le
  have hsum : (bad.card : ℝ) * (a * r ^ 2) ≤ ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 := by
    calc (bad.card : ℝ) * (a * r ^ 2)
        = ∑ _x ∈ bad, (a * r ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, ((f x) ^ 2 - a) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hsum_le : ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 ≤ M * (S.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hM hS.le
    rw [mul_inv_cancel_left₀ hS.ne'] at h1
    linarith
  have hmul : (bad.card : ℝ) * (a * r ^ 2) ≤ M * (S.card : ℝ) := hsum.trans hsum_le
  have har : 0 < a * r ^ 2 := by positivity
  rw [div_le_div_iff₀ hS har]
  nlinarith

private lemma rpow_mul_neg_sq {p : ℕ} (hp : p.Prime) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    0 < (p : ℝ) ^ (-η) ∧
      0 < (p : ℝ) ^ (1 - 2 * η) ∧
      (p : ℝ) * ((p : ℝ) ^ (-η)) ^ 2 = (p : ℝ) ^ (1 - 2 * η) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hU : 1 < (p : ℝ) ^ η := Real.one_lt_rpow hp1 hη0
  have hU_pos : 0 < (p : ℝ) ^ (-η) := by
    rw [Real.rpow_neg hp_pos.le]
    exact inv_pos.mpr (zero_lt_one.trans hU)
  have hpow1 : 1 < (p : ℝ) ^ (1 - 2 * η) := Real.one_lt_rpow hp1 (by linarith)
  have hpow_pos : 0 < (p : ℝ) ^ (1 - 2 * η) := zero_lt_one.trans hpow1
  have heq : (p : ℝ) * ((p : ℝ) ^ (-η)) ^ 2 = (p : ℝ) ^ (1 - 2 * η) := by
    calc (p : ℝ) * ((p : ℝ) ^ (-η)) ^ 2
        = (p : ℝ) ^ (1 : ℝ) * ((p : ℝ) ^ (-η) * (p : ℝ) ^ (-η)) := by
          rw [Real.rpow_one, sq]
      _ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-η + -η) := by rw [← Real.rpow_add hp_pos]
      _ = (p : ℝ) ^ ((1 : ℝ) + (-η + -η)) := by rw [← Real.rpow_add hp_pos]
      _ = (p : ℝ) ^ (1 - 2 * η) := by ring_nf
  exact ⟨hU_pos, hpow_pos, heq⟩

private lemma rpow_neg_le_div_inv {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k) {c : ℝ}
    (hc : 0 < c) (hbound : (c⁻¹) ^ k ≤ (p : ℝ)) :
    (p : ℝ) ^ (-(1 / (k : ℝ))) ≤ c := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpow_eq : ((p : ℝ) ^ (1 / (k : ℝ))) ^ k = (p : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    have hmul : (1 / (k : ℝ)) * (k : ℝ) = 1 := by field_simp [hk_pos.ne']
    rw [hmul, Real.rpow_one]
  have hbase : c⁻¹ ≤ (p : ℝ) ^ (1 / (k : ℝ)) := by
    rw [← hpow_eq] at hbound
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hp_pos.le _) hk_ne).mp hbound
  have h1k : 0 < (p : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hp_pos _
  rw [Real.rpow_neg hp_pos.le, inv_le_comm₀ h1k hc]
  exact hbase

/-! ### Origin-to-vertex distance concentration and negligible trace -/

private lemma secondMomentToVertices_zero_add_sq_le {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {N : ℕ} (hN : 1 ≤ N) :
    ((cyclotomicVertices p N).card : ℝ)⁻¹ *
        ∑ β ∈ cyclotomicVertices p N, ((normalizedDist hp N 0 β) ^ 2 - 1 / 4) ^ 2 ≤
      1 / (4 * (p : ℝ) ^ 2) := by
  let V := cyclotomicVertices p N
  let A₀ := avgSqDistToVertices hp N 0
  have hcard_ne : (V.card : ℝ) ≠ 0 := by
    rw [card_cyclotomicVertices hp hN]; positivity
  have hsum_zero : ∑ β ∈ V, ((normalizedDist hp N 0 β) ^ 2 - A₀) = 0 := by
    have hAdef : A₀ = (V.card : ℝ)⁻¹ * ∑ β ∈ V, (normalizedDist hp N 0 β) ^ 2 :=
      avgSqDistToVertices_def hp N 0
    have hmul : ∑ β ∈ V, (normalizedDist hp N 0 β) ^ 2 = (V.card : ℝ) * A₀ := by
      rw [hAdef, mul_inv_cancel_left₀ hcard_ne]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hmul, sub_self]
  have hvar_split :
      (V.card : ℝ)⁻¹ * ∑ β ∈ V, ((normalizedDist hp N 0 β) ^ 2 - 1 / 4) ^ 2 =
        secondMomentToVertices hp N 0 + (A₀ - 1 / 4) ^ 2 := by
    have hexp : ∀ β : cyclotomicSubfield p,
        ((normalizedDist hp N 0 β) ^ 2 - 1 / 4) ^ 2 =
          ((normalizedDist hp N 0 β) ^ 2 - A₀) ^ 2 +
            2 * (A₀ - 1 / 4) * ((normalizedDist hp N 0 β) ^ 2 - A₀) + (A₀ - 1 / 4) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hsum_zero, mul_zero, add_zero]
    rw [mul_add, ← secondMomentToVertices_def hp N 0]
    field_simp [hcard_ne]
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast odd_prime_three_le hp hodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hE0 : (euclideanNorm hp 0) ^ 2 = 0 := by
    rw [euclideanNorm_sq]; simp
  have hT0 : (Algebra.trace ℚ (cyclotomicSubfield p) 0 : ℝ) = 0 := by
    rw [map_zero, Rat.cast_zero]
  have hD4 : (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 4 =
      16 * (N : ℝ) ^ 4 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, show (Real.sqrt ((p : ℝ) - 1)) ^ 4 =
      ((Real.sqrt ((p : ℝ) - 1)) ^ 2) ^ 2 by ring, Real.sq_sqrt hp1_pos.le]
    ring
  have hM0 : secondMomentToVertices hp N 0 =
      ((p : ℝ) ^ 4 - (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (p : ℝ) + 2) /
        (8 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2) := by
    rw [secondMomentToVertices_eq hp hN 0, hE0, hT0, hD4]
    field_simp [hN_pos.ne', hp_pos.ne', hp1_pos.ne']
    ring
  have hA0 : A₀ - 1 / 4 = -((p : ℝ) + 1) / (4 * (p : ℝ) ^ 2) := by
    dsimp [A₀]
    rw [avgSqDistToVertices_eq hp hN 0, normalizedDist_self]
    field_simp [hp_pos.ne']
    ring
  rw [hvar_split, hM0, hA0]
  have hden : 0 < 16 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2 := by positivity
  rw [← sub_nonneg]
  have hid :
      1 / (4 * (p : ℝ) ^ 2) -
          (((p : ℝ) ^ 4 - (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (p : ℝ) + 2) /
            (8 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2) +
            (-((p : ℝ) + 1) / (4 * (p : ℝ) ^ 2)) ^ 2) =
        ((p : ℝ) ^ 4 - 6 * (p : ℝ) ^ 3 + 12 * (p : ℝ) ^ 2 - 2 * (p : ℝ) - 5) /
          (16 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
    ring
  rw [hid]
  refine div_nonneg ?_ hden.le
  set q : ℝ := (p : ℝ) - 3
  have hq : 0 ≤ q := by linarith
  have hpoly : (p : ℝ) ^ 4 - 6 * (p : ℝ) ^ 3 + 12 * (p : ℝ) ^ 2 - 2 * (p : ℝ) - 5 =
      q ^ 4 + 6 * q ^ 3 + 12 * q ^ 2 + 16 * q + 16 := by
    have hpq : (p : ℝ) = q + 3 := by ring
    rw [hpq]
    ring
  rw [hpoly]
  positivity

private lemma bad_zero_vertex_near_half_ratio_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N) :
    (((cyclotomicVertices p N).filter (fun β ↦
        ¬ (1 / 2 - (p : ℝ) ^ (-η) ≤ normalizedDist hp N 0 β ∧
          normalizedDist hp N 0 β ≤ 1 / 2))).card : ℝ) /
        ((cyclotomicVertices p N).card : ℝ) ≤ 22 / (p : ℝ) ^ (1 - 2 * η) := by
  have hV_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) := by
    rw [card_cyclotomicVertices hp hN]; positivity
  obtain ⟨hr_pos, hpow_pos, hr_eq⟩ := rpow_mul_neg_sq hp hη0 hη1
  have hcheb := chebyshev_sq_filter_bound (cyclotomicVertices p N) (normalizedDist hp N 0)
    (1 / 4) ((p : ℝ) ^ (-η)) (1 / (4 * (p : ℝ) ^ 2)) hV_pos (by norm_num) hr_pos
    (fun β _ ↦ normalizedDist_nonneg hp N 0 β) (secondMomentToVertices_zero_add_sq_le hp hodd hN)
  have heq :
      (cyclotomicVertices p N).filter (fun β ↦
        ¬ (1 / 2 - (p : ℝ) ^ (-η) ≤ normalizedDist hp N 0 β ∧
          normalizedDist hp N 0 β ≤ 1 / 2)) =
      (cyclotomicVertices p N).filter (fun β ↦
        ¬ |normalizedDist hp N 0 β - Real.sqrt (1 / 4 : ℝ)| ≤ (p : ℝ) ^ (-η)) := by
    ext β
    simp only [Finset.mem_filter, abs_sub_le_iff]
    have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    constructor
    · rintro ⟨hβ, hnot⟩
      refine ⟨hβ, fun h ↦ hnot ⟨by linarith [h.2], ?_⟩⟩
      exact normalizedDist_zero_le_half_of_mem_box hp N
        (cyclotomicVertices_subset_cyclotomicBox p N hβ)
    · rintro ⟨hβ, hnot⟩
      exact ⟨hβ, fun h ↦ hnot ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  rw [heq]
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast odd_prime_three_le hp hodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  calc (((cyclotomicVertices p N).filter (fun β ↦
          ¬ |normalizedDist hp N 0 β - Real.sqrt (1 / 4 : ℝ)| ≤ (p : ℝ) ^ (-η))).card : ℝ) /
          ((cyclotomicVertices p N).card : ℝ)
      ≤ (1 / (4 * (p : ℝ) ^ 2)) / ((1 / 4 : ℝ) * ((p : ℝ) ^ (-η)) ^ 2) := hcheb
    _ = 1 / ((p : ℝ) * (p : ℝ) ^ (1 - 2 * η)) := by
        rw [div_div, div_eq_div_iff (by positivity) (by positivity), ← hr_eq]
        ring
    _ ≤ 22 / (p : ℝ) ^ (1 - 2 * η) := by
        rw [div_le_div_iff₀ (by positivity) hpow_pos]
        nlinarith [hpow_pos]

/-- For any $\eta \in (0, 1/2)$, odd prime $p$, and $N \ge 1$, at least a
$1 - 22 / p^{1 - 2\eta}$ proportion of vertices $\beta \in \mathcal{V}(p, N)$ satisfy
$\frac{1}{2} - p^{-\eta} \le \mathfrak{d}_{p,N}(0, \beta) \le \frac{1}{2}$. -/
theorem almost_all_vertices_dist_zero_near_half {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N) :
    1 - 22 / (p : ℝ) ^ (1 - 2 * η) ≤
      (((cyclotomicVertices p N).filter (fun β ↦
        1 / 2 - (p : ℝ) ^ (-η) ≤ normalizedDist hp N 0 β ∧
          normalizedDist hp N 0 β ≤ 1 / 2)).card : ℝ) /
        ((cyclotomicVertices p N).card : ℝ) := by
  have hV_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) := by
    rw [card_cyclotomicVertices hp hN]; positivity
  exact filter_complement_ratio (cyclotomicVertices p N)
    (fun β ↦ 1 / 2 - (p : ℝ) ^ (-η) ≤ normalizedDist hp N 0 β ∧
      normalizedDist hp N 0 β ≤ 1 / 2)
    hV_pos (bad_zero_vertex_near_half_ratio_le hη0 hη1 hp hodd hN)

private lemma cyclotomicDist_sq_zero_vertex_eq {p : ℕ} (hp : p.Prime) {N : ℕ}
    {β : cyclotomicSubfield p} (hβ : β ∈ cyclotomicVertices p N) :
    (cyclotomicDist hp 0 β) ^ 2 =
      (p : ℝ) ^ 2 * ((p : ℝ) - 1) * (N : ℝ) ^ 2 -
        ((p : ℝ) + 1) * (Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ) ^ 2 := by
  rw [mem_cyclotomicVertices_iff] at hβ
  rcases hβ with ⟨b, hb, rfl⟩
  have hE : (euclideanNorm hp (fromIntCoords p b)) ^ 2 = ((p : ℝ) - 1) * (N : ℝ) ^ 2 := by
    rw [euclideanNorm_sq]
    have hterm : ∀ j : Fin (p - 1),
        (coords hp (fromIntCoords p b) j : ℝ) ^ 2 = (N : ℝ) ^ 2 := fun j ↦ by
      rw [coords_fromIntCoords hp]
      rcases hb j with h | h <;> rw [h] <;> push_cast <;> ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hp.pos, Nat.cast_one]
  rw [cyclotomicDist_zero_left, cyclotomicNorm_sq_eq hp, hE]
  ring

/-- Negligibility of the trace contribution for origin-to-vertex distances: for any
$\eta \in (0, 1/2)$, odd prime $p$, and $N \ge 1$, at least a $1 - 22 / p^{1 - 2\eta}$ proportion
of vertices $\beta \in \mathcal{V}(p, N)$ satisfy
$1 - 4 p^{-\eta} \le d(0, \beta)^2 / ((p - 1) p^2 N^2) \le 1$ and
$|\mathrm{Tr}(\beta)| \le 2 N p^{1 - \eta / 2}$. -/
theorem almost_all_vertices_negligible_trace {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N) :
    1 - 22 / (p : ℝ) ^ (1 - 2 * η) ≤
      (((cyclotomicVertices p N).filter (fun β ↦
        1 - 4 * (p : ℝ) ^ (-η) ≤
            (cyclotomicDist hp 0 β) ^ 2 / (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) ∧
          (cyclotomicDist hp 0 β) ^ 2 / (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤ 1 ∧
          |(Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ)| ≤
            2 * (N : ℝ) * (p : ℝ) ^ (1 - η / 2))).card : ℝ) /
        ((cyclotomicVertices p N).card : ℝ) := by
  have hmain := almost_all_vertices_dist_zero_near_half hη0 hη1 hp hodd hN
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast odd_prime_three_le hp hodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hsub :
      (cyclotomicVertices p N).filter (fun β ↦
        1 / 2 - (p : ℝ) ^ (-η) ≤ normalizedDist hp N 0 β ∧
          normalizedDist hp N 0 β ≤ 1 / 2) ⊆
      (cyclotomicVertices p N).filter (fun β ↦
        1 - 4 * (p : ℝ) ^ (-η) ≤
            (cyclotomicDist hp 0 β) ^ 2 / (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) ∧
          (cyclotomicDist hp 0 β) ^ 2 / (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤ 1 ∧
          |(Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ)| ≤
            2 * (N : ℝ) * (p : ℝ) ^ (1 - η / 2)) := by
    intro β hβ
    rw [Finset.mem_filter] at hβ ⊢
    rcases hβ with ⟨hβV, hlo, hhi⟩
    refine ⟨hβV, ?_⟩
    have h4eq :
        (cyclotomicDist hp 0 β) ^ 2 / (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) =
          4 * (normalizedDist hp N 0 β) ^ 2 := by
      rw [normalizedDist_sq_eq hp N 0 β]
      field_simp [hp_pos.ne', hp1_pos.ne', hN_pos.ne']
    have h4lo : 1 - 4 * (p : ℝ) ^ (-η) ≤ 4 * (normalizedDist hp N 0 β) ^ 2 := by
      by_cases ht : 1 / 2 ≤ (p : ℝ) ^ (-η)
      · have hneg : 1 - 4 * (p : ℝ) ^ (-η) ≤ 0 := by linarith
        exact hneg.trans (by positivity)
      · push Not at ht
        have hsq : (1 / 2 - (p : ℝ) ^ (-η)) ^ 2 ≤ (normalizedDist hp N 0 β) ^ 2 := by
          nlinarith
        nlinarith [sq_nonneg ((p : ℝ) ^ (-η))]
    have h4hi : 4 * (normalizedDist hp N 0 β) ^ 2 ≤ 1 := by
      have hnn := normalizedDist_nonneg hp N 0 β
      nlinarith
    have htr_id :
        1 - (cyclotomicDist hp 0 β) ^ 2 / (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) =
          ((p : ℝ) + 1) * (Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ) ^ 2 /
            (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
      rw [cyclotomicDist_sq_zero_vertex_eq hp hβV]
      field_simp [hp_pos.ne', hp1_pos.ne', hN_pos.ne']
      ring
    have htr_sq1 :
        ((p : ℝ) + 1) * (Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ) ^ 2 ≤
          4 * (p : ℝ) ^ (-η) * (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
      have hle : ((p : ℝ) + 1) * (Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ) ^ 2 /
          (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤ 4 * (p : ℝ) ^ (-η) := by
        linarith [h4eq, h4lo, htr_id]
      exact (div_le_iff₀ (by positivity)).mp hle
    have htr_sq2 :
        (Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ) ^ 2 ≤
          4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * (p : ℝ) ^ (-η) := by
      have hp_pm : (p : ℝ) - 1 ≤ (p : ℝ) + 1 := by linarith
      have h1 :
          ((p : ℝ) - 1) * (Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ) ^ 2 ≤
            4 * (p : ℝ) ^ (-η) * (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
        calc ((p : ℝ) - 1) * (Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ) ^ 2
            ≤ ((p : ℝ) + 1) * (Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hp_pm (sq_nonneg _)
          _ ≤ 4 * (p : ℝ) ^ (-η) * (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) := htr_sq1
      have h2 :
          ((p : ℝ) - 1) * (Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ) ^ 2 ≤
            ((p : ℝ) - 1) * (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * (p : ℝ) ^ (-η)) := by
        nlinarith [h1]
      exact le_of_mul_le_mul_left h2 hp1_pos
    have hrpow_sq : (2 * (N : ℝ) * (p : ℝ) ^ (1 - η / 2)) ^ 2 =
        4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * (p : ℝ) ^ (-η) := by
      have hadd : (p : ℝ) ^ (1 - η / 2) * (p : ℝ) ^ (1 - η / 2) =
          (p : ℝ) ^ 2 * (p : ℝ) ^ (-η) := by
        rw [← Real.rpow_add hp_pos, show (1 - η / 2) + (1 - η / 2) = 2 + (-η) by ring,
          Real.rpow_add hp_pos, Real.rpow_two]
      calc (2 * (N : ℝ) * (p : ℝ) ^ (1 - η / 2)) ^ 2
          = 4 * (N : ℝ) ^ 2 * ((p : ℝ) ^ (1 - η / 2) * (p : ℝ) ^ (1 - η / 2)) := by ring
        _ = 4 * (N : ℝ) ^ 2 * ((p : ℝ) ^ 2 * (p : ℝ) ^ (-η)) := by rw [hadd]
        _ = 4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * (p : ℝ) ^ (-η) := by ring
    have htr_abs :
        |(Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ)| ≤
          2 * (N : ℝ) * (p : ℝ) ^ (1 - η / 2) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity :
        0 ≤ 2 * (N : ℝ) * (p : ℝ) ^ (1 - η / 2))]
      exact Real.sqrt_le_sqrt (hrpow_sq ▸ htr_sq2)
    exact ⟨h4eq ▸ h4lo, h4eq ▸ h4hi, htr_abs⟩
  have hcard_le :
      (((cyclotomicVertices p N).filter (fun β ↦
        1 / 2 - (p : ℝ) ^ (-η) ≤ normalizedDist hp N 0 β ∧
          normalizedDist hp N 0 β ≤ 1 / 2)).card : ℝ) /
        ((cyclotomicVertices p N).card : ℝ) ≤
      (((cyclotomicVertices p N).filter (fun β ↦
        1 - 4 * (p : ℝ) ^ (-η) ≤
            (cyclotomicDist hp 0 β) ^ 2 / (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) ∧
          (cyclotomicDist hp 0 β) ^ 2 / (((p : ℝ) - 1) * (p : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤ 1 ∧
          |(Algebra.trace ℚ (cyclotomicSubfield p) β : ℝ)| ≤
            2 * (N : ℝ) * (p : ℝ) ^ (1 - η / 2))).card : ℝ) /
        ((cyclotomicVertices p N).card : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  exact hmain.trans hcard_le

/-- Squared normalized distance expansion: for any $\eta \in (0, 1/2)$, odd
prime $p$, $N \ge 1$, and $\alpha \in \mathscr{B}(p, N)$, at least a $1 - 22 / p^{1 - 2\eta}$
proportion of vertices $\beta \in \mathcal{V}(p, N)$ satisfy
$|\mathfrak{d}_{p,N}(\alpha, \beta)^2 - (\mathfrak{d}_{p,N}(0, \alpha)^2 + 1 / 4)| \le
4 p^{-\eta}$. -/
theorem card_filter_normalizedDist_sq_expansion_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    1 - 22 / (p : ℝ) ^ (1 - 2 * η) ≤
      (((cyclotomicVertices p N).filter (fun β ↦
        |(normalizedDist hp N α β) ^ 2 - ((normalizedDist hp N 0 α) ^ 2 + 1 / 4)| ≤
          4 * (p : ℝ) ^ (-η))).card : ℝ) /
        ((cyclotomicVertices p N).card : ℝ) := by
  have hmain := card_filter_abs_normalizedDist_vertex_ge hη0 hη1 hN hp hodd hα
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast odd_prime_three_le hp hodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hAα_bounds := avgSqDistToVertices_bounds hp hodd hN hα
  have hAα_le : Real.sqrt (avgSqDistToVertices hp N α) ≤ 1 :=
    (Real.sqrt_le_sqrt hAα_bounds.2.2).trans (by norm_num)
  have hpow_inv : 1 / (p : ℝ) ≤ (p : ℝ) ^ (-η) := by
    rw [one_div, ← Real.rpow_neg_one, Real.rpow_le_rpow_left_iff (by linarith : (1 : ℝ) < p)]
    linarith
  have htail_le : 1 / (4 * (p : ℝ)) + 1 / (4 * (p : ℝ) ^ 2) ≤ (p : ℝ) ^ (-η) := by
    have h1 : 1 / (4 * (p : ℝ) ^ 2) ≤ 1 / (4 * (p : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h2 : 1 / (4 * (p : ℝ)) + 1 / (4 * (p : ℝ) ^ 2) ≤ 1 / (p : ℝ) := by
      have : 1 / (4 * (p : ℝ)) + 1 / (4 * (p : ℝ)) = 1 / (2 * (p : ℝ)) := by ring
      have hhalf : 1 / (2 * (p : ℝ)) ≤ 1 / (p : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    exact h2.trans hpow_inv
  have hsub :
      (cyclotomicVertices p N).filter (fun β ↦
        |normalizedDist hp N α β - Real.sqrt (avgSqDistToVertices hp N α)| ≤ (p : ℝ) ^ (-η)) ⊆
      (cyclotomicVertices p N).filter (fun β ↦
        |(normalizedDist hp N α β) ^ 2 - ((normalizedDist hp N 0 α) ^ 2 + 1 / 4)| ≤
          4 * (p : ℝ) ^ (-η)) := by
    intro β hβ
    rw [Finset.mem_filter] at hβ ⊢
    rcases hβ with ⟨hβV, h1⟩
    refine ⟨hβV, ?_⟩
    have hdαβ_le : normalizedDist hp N α β ≤ 1 :=
      normalizedDist_le_one_of_mem_box hp N hα (cyclotomicVertices_subset_cyclotomicBox p N hβV)
    have hE1 :
        |(normalizedDist hp N α β) ^ 2 - avgSqDistToVertices hp N α| ≤ 2 * (p : ℝ) ^ (-η) := by
      have hfac : (normalizedDist hp N α β) ^ 2 - avgSqDistToVertices hp N α =
          (normalizedDist hp N α β - Real.sqrt (avgSqDistToVertices hp N α)) *
            (normalizedDist hp N α β + Real.sqrt (avgSqDistToVertices hp N α)) := by
        have hs := Real.sq_sqrt (by linarith [hAα_bounds.1, hAα_bounds.2.1] :
          0 ≤ avgSqDistToVertices hp N α)
        nlinarith
      have hpos_α : 0 ≤ normalizedDist hp N α β + Real.sqrt (avgSqDistToVertices hp N α) := by
        linarith [normalizedDist_nonneg hp N α β, Real.sqrt_nonneg (avgSqDistToVertices hp N α)]
      rw [hfac, abs_mul, abs_of_nonneg hpos_α]
      have hsum2 : normalizedDist hp N α β + Real.sqrt (avgSqDistToVertices hp N α) ≤ 2 := by
        linarith
      calc |normalizedDist hp N α β - Real.sqrt (avgSqDistToVertices hp N α)| *
              (normalizedDist hp N α β + Real.sqrt (avgSqDistToVertices hp N α))
          ≤ (p : ℝ) ^ (-η) * 2 := mul_le_mul h1 hsum2 hpos_α (by positivity)
        _ = 2 * (p : ℝ) ^ (-η) := by ring
    have hA_diff :
        |avgSqDistToVertices hp N α - ((normalizedDist hp N 0 α) ^ 2 + 1 / 4)| =
          1 / (4 * (p : ℝ)) + 1 / (4 * (p : ℝ) ^ 2) := by
      rw [avgSqDistToVertices_eq hp hN α,
        show (normalizedDist hp N 0 α) ^ 2 + 1 / 4 - 1 / (4 * (p : ℝ)) - 1 / (4 * (p : ℝ) ^ 2) -
          ((normalizedDist hp N 0 α) ^ 2 + 1 / 4) =
          -(1 / (4 * (p : ℝ)) + 1 / (4 * (p : ℝ) ^ 2)) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    have htri := abs_sub_le ((normalizedDist hp N α β) ^ 2) (avgSqDistToVertices hp N α)
      ((normalizedDist hp N 0 α) ^ 2 + 1 / 4)
    have htp : 0 < (p : ℝ) ^ (-η) := Real.rpow_pos_of_pos hp_pos _
    linarith
  have hcard_le :
      (((cyclotomicVertices p N).filter (fun β ↦
        |normalizedDist hp N α β - Real.sqrt (avgSqDistToVertices hp N α)| ≤
          (p : ℝ) ^ (-η))).card : ℝ) / ((cyclotomicVertices p N).card : ℝ) ≤
      (((cyclotomicVertices p N).filter (fun β ↦
        |(normalizedDist hp N α β) ^ 2 - ((normalizedDist hp N 0 α) ^ 2 + 1 / 4)| ≤
          4 * (p : ℝ) ^ (-η))).card : ℝ) / ((cyclotomicVertices p N).card : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  exact hmain.trans hcard_le

/-! ### Quantitative and asymptotic near-orthogonality of central angles -/

private lemma cos_centralAngle_bound_of_good {η γ : ℝ} (hγ0 : 0 < γ)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N)
    {α β : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) (hβ : β ∈ cyclotomicVertices p N)
    (hα_lb : (p : ℝ) ^ (γ - η) ≤ normalizedDist hp N 0 α)
    (ht_lt : (p : ℝ) ^ (-η) < 1 / 32)
    (h1 : |normalizedDist hp N α β - Real.sqrt (avgSqDistToVertices hp N α)| ≤ (p : ℝ) ^ (-η))
    (h0 : |normalizedDist hp N 0 β - Real.sqrt (avgSqDistToVertices hp N 0)| ≤ (p : ℝ) ^ (-η)) :
    |Real.cos (centralAngle hp α β)| ≤ 16 * (p : ℝ) ^ (-γ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpg_pos : 0 < (p : ℝ) ^ (-γ) := by
    rw [Real.rpow_neg hp_pos.le]
    exact inv_pos.mpr (zero_lt_one.trans (Real.one_lt_rpow hp1 hγ0))
  have hga_pos : 0 < (p : ℝ) ^ (γ - η) := Real.rpow_pos_of_pos hp_pos _
  have hα_ne : α ≠ 0 := by
    intro h0_eq
    subst h0_eq
    rw [normalizedDist_self] at hα_lb
    linarith
  have hβ_ne : β ≠ 0 := fun h0_eq ↦ zero_not_mem_cyclotomicVertices hp hN (h0_eq ▸ hβ)
  rw [cos_centralAngle_eq_normalizedDist hp hN hα_ne hβ_ne]
  have hAα_eq := avgSqDistToVertices_eq hp hN α
  have hA0_eq := avgSqDistToVertices_eq hp hN 0
  rw [normalizedDist_self, zero_pow (by norm_num), zero_add] at hA0_eq
  have hdiff_A : (normalizedDist hp N 0 α) ^ 2 =
      avgSqDistToVertices hp N α - avgSqDistToVertices hp N 0 := by
    linarith [hAα_eq, hA0_eq]
  have hnum_eq :
      (normalizedDist hp N 0 α) ^ 2 + (normalizedDist hp N 0 β) ^ 2 -
          (normalizedDist hp N α β) ^ 2 =
        ((normalizedDist hp N 0 β) ^ 2 - avgSqDistToVertices hp N 0) -
          ((normalizedDist hp N α β) ^ 2 - avgSqDistToVertices hp N α) := by
    linarith
  have hAα_bounds := avgSqDistToVertices_bounds hp hodd hN hα
  have hA0_bounds := avgSqDistToVertices_bounds hp hodd hN (zero_mem_cyclotomicBox p N)
  have hAα_le : Real.sqrt (avgSqDistToVertices hp N α) ≤ 1 :=
    (Real.sqrt_le_sqrt hAα_bounds.2.2).trans (by norm_num)
  have hA0_le : Real.sqrt (avgSqDistToVertices hp N 0) ≤ 1 / 2 := by
    have hA0_q : avgSqDistToVertices hp N 0 ≤ 1 / 4 := by
      have : 0 ≤ 1 / (4 * (p : ℝ)) := by positivity
      have : 0 ≤ 1 / (4 * (p : ℝ) ^ 2) := by positivity
      linarith
    exact (Real.sqrt_le_sqrt hA0_q).trans (by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hd0β_le : normalizedDist hp N 0 β ≤ 1 / 2 :=
    normalizedDist_zero_le_half_of_mem_box hp N (cyclotomicVertices_subset_cyclotomicBox p N hβ)
  have hdαβ_le : normalizedDist hp N α β ≤ 1 :=
    normalizedDist_le_one_of_mem_box hp N hα (cyclotomicVertices_subset_cyclotomicBox p N hβ)
  have hsq0_le : |(normalizedDist hp N 0 β) ^ 2 - avgSqDistToVertices hp N 0| ≤ (p : ℝ) ^ (-η) := by
    have hfac : (normalizedDist hp N 0 β) ^ 2 - avgSqDistToVertices hp N 0 =
        (normalizedDist hp N 0 β - Real.sqrt (avgSqDistToVertices hp N 0)) *
          (normalizedDist hp N 0 β + Real.sqrt (avgSqDistToVertices hp N 0)) := by
      have hs := Real.sq_sqrt (by linarith [hA0_bounds.1, hA0_bounds.2.1] :
        0 ≤ avgSqDistToVertices hp N 0)
      nlinarith
    have hpos_0 : 0 ≤ normalizedDist hp N 0 β + Real.sqrt (avgSqDistToVertices hp N 0) := by
      linarith [normalizedDist_nonneg hp N 0 β, Real.sqrt_nonneg (avgSqDistToVertices hp N 0)]
    rw [hfac, abs_mul, abs_of_nonneg hpos_0]
    have hsum1 : normalizedDist hp N 0 β + Real.sqrt (avgSqDistToVertices hp N 0) ≤ 1 := by linarith
    calc |normalizedDist hp N 0 β - Real.sqrt (avgSqDistToVertices hp N 0)| *
            (normalizedDist hp N 0 β + Real.sqrt (avgSqDistToVertices hp N 0))
        ≤ (p : ℝ) ^ (-η) * 1 := mul_le_mul h0 hsum1 hpos_0 (by positivity)
      _ = (p : ℝ) ^ (-η) := mul_one _
  have hsqα_le :
      |(normalizedDist hp N α β) ^ 2 - avgSqDistToVertices hp N α| ≤ 2 * (p : ℝ) ^ (-η) := by
    have hfac : (normalizedDist hp N α β) ^ 2 - avgSqDistToVertices hp N α =
        (normalizedDist hp N α β - Real.sqrt (avgSqDistToVertices hp N α)) *
          (normalizedDist hp N α β + Real.sqrt (avgSqDistToVertices hp N α)) := by
      have hs := Real.sq_sqrt (by linarith [hAα_bounds.1, hAα_bounds.2.1] :
        0 ≤ avgSqDistToVertices hp N α)
      nlinarith
    have hpos_α : 0 ≤ normalizedDist hp N α β + Real.sqrt (avgSqDistToVertices hp N α) := by
      linarith [normalizedDist_nonneg hp N α β, Real.sqrt_nonneg (avgSqDistToVertices hp N α)]
    rw [hfac, abs_mul, abs_of_nonneg hpos_α]
    have hsum2 : normalizedDist hp N α β + Real.sqrt (avgSqDistToVertices hp N α) ≤ 2 := by
      linarith
    calc |normalizedDist hp N α β - Real.sqrt (avgSqDistToVertices hp N α)| *
            (normalizedDist hp N α β + Real.sqrt (avgSqDistToVertices hp N α))
        ≤ (p : ℝ) ^ (-η) * 2 := mul_le_mul h1 hsum2 hpos_α (by positivity)
      _ = 2 * (p : ℝ) ^ (-η) := by ring
  have hnum_le :
      |(normalizedDist hp N 0 α) ^ 2 + (normalizedDist hp N 0 β) ^ 2 -
          (normalizedDist hp N α β) ^ 2| ≤ 3 * (p : ℝ) ^ (-η) := by
    rw [hnum_eq]
    exact (abs_sub _ _).trans (by linarith)
  have hA0_ge : 1 / 3 ≤ Real.sqrt (avgSqDistToVertices hp N 0) := by
    have h536 : 1 / 9 ≤ avgSqDistToVertices hp N 0 := by linarith [hA0_bounds.1, hA0_bounds.2.1]
    calc (1 / 3 : ℝ) = Real.sqrt ((1 / 3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (avgSqDistToVertices hp N 0) := Real.sqrt_le_sqrt (by linarith)
  have hd0β_ge : 1 / 4 ≤ normalizedDist hp N 0 β := by
    have hsub := (abs_sub_le_iff.mp h0).2
    linarith
  have hden_ge : 1 / 2 * (p : ℝ) ^ (γ - η) ≤
      2 * normalizedDist hp N 0 α * normalizedDist hp N 0 β := by
    nlinarith
  have hden_pos : 0 < 2 * normalizedDist hp N 0 α * normalizedDist hp N 0 β := by
    linarith [show 0 < 1 / 2 * (p : ℝ) ^ (γ - η) by positivity]
  have hdiv_eq : 3 * (p : ℝ) ^ (-η) / (1 / 2 * (p : ℝ) ^ (γ - η)) = 6 * (p : ℝ) ^ (-γ) := by
    have hadd : (p : ℝ) ^ (γ - η) * (p : ℝ) ^ (-γ) = (p : ℝ) ^ (-η) := by
      rw [← Real.rpow_add hp_pos]
      ring_nf
    rw [div_eq_iff (by positivity), ← hadd]
    ring
  rw [abs_div, abs_of_pos hden_pos]
  calc |(normalizedDist hp N 0 α) ^ 2 + (normalizedDist hp N 0 β) ^ 2 -
          (normalizedDist hp N α β) ^ 2| / (2 * normalizedDist hp N 0 α * normalizedDist hp N 0 β)
      ≤ 3 * (p : ℝ) ^ (-η) / (1 / 2 * (p : ℝ) ^ (γ - η)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 6 * (p : ℝ) ^ (-γ) := hdiv_eq
    _ ≤ 16 * (p : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right (by norm_num) hpg_pos.le

/-- Explicit quantitative near-orthogonality of central angles with $C_3 = 16$ and $C_4 = 44$:
for any $\eta \in (0, 1/2)$, odd prime $p \ge 2^{1/\eta}$,
$\gamma \in (0, \eta - \log 2 / \log p]$, $N \ge 1$, and $\alpha \in \mathscr{B}(p, N)$ with
$\mathfrak{d}_{p,N}(0, \alpha) \ge p^{\gamma - \eta}$, at least a $1 - 44 / p^{1 - 2\eta}$
proportion of vertices $\beta \in \mathcal{V}(p, N)$ satisfy
$|\cos(\widehat{\alpha O \beta})| \le 16 p^{-\gamma}$. -/
theorem card_filter_abs_cos_centralAngle_le_explicit {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hp_ge : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ η - Real.log 2 / Real.log (p : ℝ))
    {N : ℕ} (hN : 1 ≤ N) {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N)
    (hα_lb : (p : ℝ) ^ (γ - η) ≤ normalizedDist hp N 0 α) :
    1 - 44 / (p : ℝ) ^ (1 - 2 * η) ≤
      (((cyclotomicVertices p N).filter (fun β ↦
        |Real.cos (centralAngle hp α β)| ≤ 16 * (p : ℝ) ^ (-γ))).card : ℝ) /
        ((cyclotomicVertices p N).card : ℝ) := by
  have h1η : 0 < 1 / η := one_div_pos.mpr hη0
  have hp1 : (1 : ℝ) < (p : ℝ) := lt_of_lt_of_le (Real.one_lt_rpow one_lt_two h1η) hp_ge
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have h2_le_pow : 2 ≤ (p : ℝ) ^ (η - γ) := by
    have h1 : Real.log 2 / Real.log (p : ℝ) ≤ η - γ := by linarith
    have h2 : Real.log 2 ≤ (η - γ) * Real.log (p : ℝ) := (div_le_iff₀ hlog_pos).mp h1
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log two_pos, mul_comm, ← Real.rpow_def_of_pos hp_pos] at h3
    exact h3
  have hV_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) := by
    rw [card_cyclotomicVertices hp hN]; positivity
  by_cases ht : 1 / 32 ≤ (p : ℝ) ^ (-η)
  · have h1_le : 1 ≤ 16 * (p : ℝ) ^ (-γ) := by
      have hpow_eq : (p : ℝ) ^ (η - γ) * (p : ℝ) ^ (-η) = (p : ℝ) ^ (-γ) := by
        rw [← Real.rpow_add hp_pos]
        ring_nf
      have h2t : 2 * (p : ℝ) ^ (-η) ≤ (p : ℝ) ^ (-γ) := by
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_right h2_le_pow (Real.rpow_nonneg hp_pos.le _)
      linarith
    have hfil :
        (cyclotomicVertices p N).filter (fun β ↦
          |Real.cos (centralAngle hp α β)| ≤ 16 * (p : ℝ) ^ (-γ)) = cyclotomicVertices p N := by
      rw [Finset.filter_eq_self]
      intro β _
      exact (abs_cos_centralAngle_le_one hp α β).trans h1_le
    rw [hfil, div_self hV_pos.ne']
    have hnonneg : 0 ≤ 44 / (p : ℝ) ^ (1 - 2 * η) := by positivity
    linarith
  · push Not at ht
    have hbad1 := card_filter_not_abs_normalizedDist_vertex_le hη0 hη1 hN hp hodd hα
    have hbad0 := card_filter_not_abs_normalizedDist_vertex_le hη0 hη1 hN hp hodd
      (zero_mem_cyclotomicBox p N)
    let V := cyclotomicVertices p N
    let B1 := V.filter (fun β ↦
      ¬ |normalizedDist hp N α β - Real.sqrt (avgSqDistToVertices hp N α)| ≤ (p : ℝ) ^ (-η))
    let B0 := V.filter (fun β ↦
      ¬ |normalizedDist hp N 0 β - Real.sqrt (avgSqDistToVertices hp N 0)| ≤ (p : ℝ) ^ (-η))
    let Bad := V.filter (fun β ↦ ¬ |Real.cos (centralAngle hp α β)| ≤ 16 * (p : ℝ) ^ (-γ))
    have hsub : Bad ⊆ B1 ∪ B0 := by
      intro β hβ
      have hβ' : β ∈ V ∧ ¬ |Real.cos (centralAngle hp α β)| ≤ 16 * (p : ℝ) ^ (-γ) :=
        Finset.mem_filter.mp hβ
      by_cases hg1 : |normalizedDist hp N α β - Real.sqrt (avgSqDistToVertices hp N α)| ≤
          (p : ℝ) ^ (-η)
      · by_cases hg0 : |normalizedDist hp N 0 β - Real.sqrt (avgSqDistToVertices hp N 0)| ≤
            (p : ℝ) ^ (-η)
        · exact False.elim (hβ'.2
            (cos_centralAngle_bound_of_good hγ0 hp hodd hN hα hβ'.1 hα_lb ht hg1 hg0))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hβ'.1, hg0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hβ'.1, hg1⟩)
    have hcard_bad : (Bad.card : ℝ) ≤ (B1.card : ℝ) + (B0.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B0)
    have hratio_bad : (Bad.card : ℝ) / (V.card : ℝ) ≤ 44 / (p : ℝ) ^ (1 - 2 * η) := by
      calc (Bad.card : ℝ) / (V.card : ℝ)
          ≤ ((B1.card : ℝ) + (B0.card : ℝ)) / (V.card : ℝ) :=
            div_le_div_of_nonneg_right hcard_bad hV_pos.le
        _ = (B1.card : ℝ) / (V.card : ℝ) + (B0.card : ℝ) / (V.card : ℝ) := add_div _ _ _
        _ ≤ 22 / (p : ℝ) ^ (1 - 2 * η) + 22 / (p : ℝ) ^ (1 - 2 * η) := add_le_add hbad1 hbad0
        _ = 44 / (p : ℝ) ^ (1 - 2 * η) := by ring
    exact filter_complement_ratio V
      (fun β ↦ |Real.cos (centralAngle hp α β)| ≤ 16 * (p : ℝ) ^ (-γ)) hV_pos hratio_bad

/-- Quantitative near-orthogonality of central angles: there exist
absolute constants $C_3, C_4 > 0$ such that for any $\eta \in (0, 1/2)$, odd prime
$p \ge 2^{1/\eta}$, $\gamma \in (0, \eta - \log 2 / \log p]$, $N \ge 1$, and
$\alpha \in \mathscr{B}(p, N)$ with $\mathfrak{d}_{p,N}(0, \alpha) \ge p^{\gamma - \eta}$, at least
a $1 - C_4 / p^{1 - 2\eta}$ proportion of vertices $\beta \in \mathcal{V}(p, N)$ satisfy
$|\cos(\widehat{\alpha O \beta})| \le C_3 p^{-\gamma}$. -/
theorem card_filter_abs_cos_centralAngle_le :
    ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧
      ∀ {η : ℝ}, 0 < η → η < 1 / 2 →
        ∀ {p : ℕ} (hp : p.Prime), Odd p → (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) →
          ∀ {γ : ℝ}, 0 < γ → γ ≤ η - Real.log 2 / Real.log (p : ℝ) →
            ∀ {N : ℕ}, 1 ≤ N →
              ∀ {α : cyclotomicSubfield p}, α ∈ cyclotomicBox p N →
                (p : ℝ) ^ (γ - η) ≤ normalizedDist hp N 0 α →
                  1 - C₄ / (p : ℝ) ^ (1 - 2 * η) ≤
                    (((cyclotomicVertices p N).filter (fun β ↦
                      |Real.cos (centralAngle hp α β)| ≤ C₃ * (p : ℝ) ^ (-γ))).card : ℝ) /
                      ((cyclotomicVertices p N).card : ℝ) :=
  ⟨16, 44, by norm_num, by norm_num,
    fun {_} hη0 hη1 {_} hp hodd hp_ge {_} hγ0 hγ1 {_} hN {_} hα hα_lb ↦
      card_filter_abs_cos_centralAngle_le_explicit hη0 hη1 hp hodd hp_ge hγ0 hγ1 hN hα hα_lb⟩

/-- Almost all central angles $\widehat{\alpha O \beta}$ with $\beta \in \mathcal{V}(p, N)$ are
near $\pi / 2$ provided $\alpha \in \mathscr{B}(p, N)$ satisfies
$\mathfrak{d}_{p,N}(\alpha, 0) \ge f(p)$ for a positive function $f(p) \le 1/2$ tending to $0$ as
$p \to \infty$. -/
theorem almost_all_angles_near_right {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, p₀.Prime ∧ ∃ f : ℕ → ℝ,
      (∀ p, 0 < f p) ∧ (∀ p, f p ≤ 1 / 2) ∧ Filter.Tendsto f Filter.atTop (nhds 0) ∧
        ∀ {p : ℕ} (hp : p.Prime), p₀ ≤ p → ∀ {N : ℕ}, 1 ≤ N →
          ∀ {α : cyclotomicSubfield p}, α ∈ cyclotomicBox p N →
            f p ≤ normalizedDist hp N α 0 →
              1 - ε ≤
                (((cyclotomicVertices p N).filter (fun β ↦
                  |Real.cos (centralAngle hp α β)| ≤ ε)).card : ℝ) /
                  ((cyclotomicVertices p N).card : ℝ) := by
  obtain ⟨C₃, C₄, hC₃, hC₄, hRA⟩ := card_filter_abs_cos_centralAngle_le
  let f : ℕ → ℝ := fun p ↦ if p = 0 then 1 / 2 else min (1 / 2) ((p : ℝ) ^ (-(1 / 6 : ℝ)))
  let M : ℕ := max 67 (max (Nat.ceil ((C₃ / ε) ^ 6)) (Nat.ceil ((C₄ / ε) ^ 3)))
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes M
  refine ⟨p₀, hp₀_prime, f, ?_, ?_, ?_, fun {p} hp hp_ge {N} hN {α} hα hα_lb ↦ ?_⟩
  · intro p
    dsimp only [f]
    split_ifs with hp0
    · norm_num
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
      exact lt_min (by norm_num) (Real.rpow_pos_of_pos hp_pos _)
  · intro p
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  · have ht1 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(1 / 6 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have ht2 : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-(1 / 6 : ℝ))) Filter.atTop (nhds 0) :=
      ht1.comp tendsto_natCast_atTop_atTop
    have ht_min : Filter.Tendsto (fun p : ℕ ↦ min (1 / 2) ((p : ℝ) ^ (-(1 / 6 : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa [min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        (tendsto_const_nhds (x := (1 / 2 : ℝ))).min ht2
    refine ht_min.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with p hp1
    have hp0 : p ≠ 0 := by omega
    simp [f, hp0]
  · have hM_le : M ≤ p := hp₀_ge.trans hp_ge
    have hp67_nat : 67 ≤ p := (le_max_left _ _).trans hM_le
    have hodd : Odd p := three_le_prime_odd hp (by omega)
    have hp64 : (64 : ℝ) ≤ (p : ℝ) := by
      have hp67 : (67 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp67_nat
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpow2 : (2 : ℝ) ^ (1 / (1 / 3 : ℝ)) ≤ (p : ℝ) := by
      rw [show (1 / (1 / 3 : ℝ)) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      linarith
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    have h64_log : 6 * Real.log 2 ≤ Real.log (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (6 : ℕ) ≤ (p : ℝ) := by linarith
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow, Nat.cast_ofNat] at h2
    have hγ1 : (1 / 6 : ℝ) ≤ 1 / 3 - Real.log 2 / Real.log (p : ℝ) := by
      have : Real.log 2 / Real.log (p : ℝ) ≤ 1 / 6 := by
        rw [div_le_iff₀ hlog_pos]
        linarith
      linarith
    have hfp : (p : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 / 2 := by
      rw [show -(1 / 6 : ℝ) = -(1 / ((6 : ℕ) : ℝ)) by norm_num]
      exact rpow_neg_le_div_inv hp 6 (by norm_num) (by norm_num) (by linarith)
    have hα_lb' : (p : ℝ) ^ ((1 / 6 : ℝ) - (1 / 3 : ℝ)) ≤ normalizedDist hp N 0 α := by
      have hf_eq : f p = (p : ℝ) ^ (-(1 / 6 : ℝ)) := by
        have hp_ne0 : p ≠ 0 := hp.ne_zero
        simp only [f, hp_ne0, ↓reduceIte]
        exact min_eq_right hfp
      rw [show (1 / 6 : ℝ) - (1 / 3 : ℝ) = -(1 / 6 : ℝ) by norm_num, ← hf_eq,
        normalizedDist_comm]
      exact hα_lb
    have hRA_p := hRA (η := 1 / 3) (by norm_num) (by norm_num) hp hodd hpow2
      (γ := 1 / 6) (by norm_num) hγ1 hN hα hα_lb'
    have hC₃_le : C₃ * (p : ℝ) ^ (-(1 / 6 : ℝ)) ≤ ε := by
      have hp_c3 : ((C₃ / ε) ^ 6 : ℝ) ≤ (p : ℝ) := by
        have hnat : Nat.ceil ((C₃ / ε) ^ 6) ≤ p :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      have hr : (p : ℝ) ^ (-(1 / 6 : ℝ)) ≤ ε / C₃ := by
        rw [show -(1 / 6 : ℝ) = -(1 / ((6 : ℕ) : ℝ)) by norm_num]
        exact rpow_neg_le_div_inv hp 6 (by norm_num) (by positivity)
          (by simpa [inv_div] using hp_c3)
      calc C₃ * (p : ℝ) ^ (-(1 / 6 : ℝ)) ≤ C₃ * (ε / C₃) :=
            mul_le_mul_of_nonneg_left hr hC₃.le
        _ = ε := mul_div_cancel₀ ε hC₃.ne'
    have hC₄_le : C₄ / (p : ℝ) ^ (1 - 2 * (1 / 3 : ℝ)) ≤ ε := by
      have hp_c4 : ((C₄ / ε) ^ 3 : ℝ) ≤ (p : ℝ) := by
        have hnat : Nat.ceil ((C₄ / ε) ^ 3) ≤ p :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hM_le
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      have hr : (p : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ε / C₄ := by
        rw [show -(1 / 3 : ℝ) = -(1 / ((3 : ℕ) : ℝ)) by norm_num]
        exact rpow_neg_le_div_inv hp 3 (by norm_num) (by positivity)
          (by simpa [inv_div] using hp_c4)
      rw [show 1 - 2 * (1 / 3 : ℝ) = 1 / 3 by norm_num, div_eq_mul_inv,
        ← Real.rpow_neg hp_pos.le]
      calc C₄ * (p : ℝ) ^ (-(1 / 3 : ℝ)) ≤ C₄ * (ε / C₄) :=
            mul_le_mul_of_nonneg_left hr hC₄.le
        _ = ε := mul_div_cancel₀ ε hC₄.ne'
    have hsub :
        (cyclotomicVertices p N).filter (fun β ↦
          |Real.cos (centralAngle hp α β)| ≤ C₃ * (p : ℝ) ^ (-(1 / 6 : ℝ))) ⊆
        (cyclotomicVertices p N).filter (fun β ↦
          |Real.cos (centralAngle hp α β)| ≤ ε) := by
      intro β hβ
      rw [Finset.mem_filter] at hβ ⊢
      exact ⟨hβ.1, hβ.2.trans hC₃_le⟩
    have hcard_le :
        (((cyclotomicVertices p N).filter (fun β ↦
          |Real.cos (centralAngle hp α β)| ≤ C₃ * (p : ℝ) ^ (-(1 / 6 : ℝ)))).card : ℝ) /
          ((cyclotomicVertices p N).card : ℝ) ≤
        (((cyclotomicVertices p N).filter (fun β ↦
          |Real.cos (centralAngle hp α β)| ≤ ε)).card : ℝ) /
          ((cyclotomicVertices p N).card : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    linarith

end Papers.arxiv_2410_14473
