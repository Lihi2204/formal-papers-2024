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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_14473.PointToVertexMoments

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point-to-Vertex Distance Concentration and Almost Isosceles Triangles

Establishes uniform bounds on the average squared normalized distance $A_{p,N}(\alpha, \mathcal{V})$
from an arbitrary point $\alpha \in \mathscr{B}(p, N)$ to the hypercube vertices
$\mathcal{V}(p, N)$, proves concentration of $\mathfrak{d}_{p,N}(\alpha, x)$ in
$[\sqrt{A_{p,N}(\alpha, \mathcal{V})} - p^{-\eta}, \sqrt{A_{p,N}(\alpha, \mathcal{V})} + p^{-\eta}]$
via the second moment bound $M_{p,N}(\alpha, \mathcal{V}) \le 3 / p$, and deduces that almost all
triangles $(\beta_1, \alpha, \beta_2)$ with $\beta_1, \beta_2 \in \mathcal{V}(p, N)$ and
$\alpha \in \mathscr{B}(p, N)$ are almost isosceles.

## Main declarations

- `Papers.«arxiv-2410.14473».avgSqDistToVertices_bounds`: uniform bounds
  $\frac{5}{36} \le \frac{1}{4}(1 - \frac{1}{p} - \frac{1}{p^2}) \le A_{p,N}(\alpha, \mathcal{V})
  \le 1$.
- `Papers.«arxiv-2410.14473».sum_sq_normalizedDist_sub_avg_subset_le`,
  `Papers.«arxiv-2410.14473».card_filter_outlier_normalizedDist_vertex_lt`,
  `Papers.«arxiv-2410.14473».card_filter_not_abs_normalizedDist_vertex_le`: restricted second-moment
  and Chebyshev outlier bounds for point-to-vertex distances.
- `Papers.«arxiv-2410.14473».card_filter_abs_normalizedDist_vertex_ge`,
  `Papers.«arxiv-2410.14473».card_filter_normalizedDist_vertex_ge`: concentration of
  point-to-vertex normalized distances around $\sqrt{A_{p,N}(\alpha, \mathcal{V})}$.
- `Papers.«arxiv-2410.14473».card_filter_abs_isosceles_triangles_ge`,
  `Papers.«arxiv-2410.14473».card_filter_isosceles_triangles_ge`: quantitative proportion of pairs
  $(\beta_1, \beta_2) \in \mathcal{V}(p, N)^2$ with both lateral lengths within $1 / p^\eta$ of
  $\sqrt{A_{p,N}(\alpha, \mathcal{V})}$.
- `Papers.«arxiv-2410.14473».almost_all_triangles_almost_isosceles`: for every $\varepsilon > 0$,
  there exists a prime $p_0$ such that for all primes $p \ge p_0$, all $N \ge 1$, and all
  $\alpha \in \mathscr{B}(p, N)$, at least a $1 - \varepsilon$ proportion of triangles
  $(\beta_1, \alpha, \beta_2)$ satisfy
  $|\mathfrak{d}_{p,N}(\alpha, \beta_1) - \mathfrak{d}_{p,N}(\alpha, \beta_2)| \le \varepsilon$.

## Source correspondence

Formalizes Subsection 1.1 (Theorem 1, `\label{TheoremIsosceles}`), Subsection 5.1
(`\label{eqBoundAverage}`, `\label{eqMlb1}`, `\label{eqMlb2}`, and Theorem 5, `\label{Theorem4}`),
and Subsection 5.2 (`\label{SectionIsosceles}` and Theorem 6, `\label{TheoremIsoscelesTriangles}`)
of `arXiv:2410.14473v1`.
-/

public section

namespace Papers.arxiv_2410_14473

open scoped BigOperators

/-! ### Arithmetic, exponent, and Chebyshev concentration helpers -/

private lemma odd_prime_three_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  obtain ⟨k, hk⟩ := hodd
  have := hp.two_le
  omega

private lemma three_le_prime_odd {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : Odd p := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · omega
  · exact hodd

private lemma one_sub_inv_sub_inv_sq_ge {p : ℕ} (hp3 : 3 ≤ p) :
    5 / 9 ≤ 1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have h1 : 1 / (p : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2 : 1 / (p : ℝ) ^ 2 ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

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

private lemma one_div_rpow_eq_rpow_neg {p : ℕ} (hp : p.Prime) (η : ℝ) :
    1 / (p : ℝ) ^ η = (p : ℝ) ^ (-η) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [one_div, Real.rpow_neg hp_pos.le]

/-! ### Point-to-vertex average bounds and concentration (Subsection 5.1) -/

/-- Uniform bounds on the average squared normalized distance from any
$\alpha \in \mathscr{B}(p, N)$ to the vertices $\mathcal{V}(p, N)$:
$\frac{5}{36} \le \frac{1}{4}(1 - \frac{1}{p} - \frac{1}{p^2}) \le A_{p,N}(\alpha, \mathcal{V})
\le 1$. -/
theorem avgSqDistToVertices_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    5 / 36 ≤ (1 / 4 : ℝ) * (1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) ∧
      (1 / 4 : ℝ) * (1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) ≤ avgSqDistToVertices hp N α ∧
      avgSqDistToVertices hp N α ≤ 1 := by
  have hp3 : 3 ≤ p := odd_prime_three_le hp hodd
  have h59 := one_sub_inv_sub_inv_sq_ge hp3
  have hlo : 5 / 36 ≤ (1 / 4 : ℝ) * (1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) := by linarith
  have heq := avgSqDistToVertices_eq hp hN α
  have hform : (1 / 4 : ℝ) * (1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) =
      1 / 4 - 1 / (4 * (p : ℝ)) - 1 / (4 * (p : ℝ) ^ 2) := by ring
  have hmid : (1 / 4 : ℝ) * (1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) ≤ avgSqDistToVertices hp N α := by
    rw [heq, hform]
    linarith [sq_nonneg (normalizedDist hp N 0 α)]
  have hhalf := normalizedDist_zero_le_half_of_mem_box hp N hα
  have hnn := normalizedDist_nonneg hp N 0 α
  have hsq : (normalizedDist hp N 0 α) ^ 2 ≤ 1 / 4 := by nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hhi : avgSqDistToVertices hp N α ≤ 1 := by
    rw [heq]
    have h1 : 0 ≤ 1 / (4 * (p : ℝ)) := by positivity
    have h2 : 0 ≤ 1 / (4 * (p : ℝ) ^ 2) := by positivity
    linarith
  exact ⟨hlo, hmid, hhi⟩

/-- Second-moment lower bound restricted to an arbitrary subset of vertices: for any odd prime $p$,
$N \ge 1$, $\alpha \in \mathscr{B}(p, N)$, and subset $U \subseteq \mathcal{V}(p, N)$, the
restricted average of squared deviations satisfies
$\frac{1}{\#\mathcal{V}} \sum_{x \in U} (\mathfrak{d}_{p,N}(\alpha, x)^2 -
A_{p,N}(\alpha, \mathcal{V}))^2 \le \frac{3}{p}$. -/
theorem sum_sq_normalizedDist_sub_avg_subset_le {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {N : ℕ} (hN : 1 ≤ N) {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N)
    {U : Finset (cyclotomicSubfield p)} (hU : U ⊆ cyclotomicVertices p N) :
    ((cyclotomicVertices p N).card : ℝ)⁻¹ *
        ∑ x ∈ U, ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 ≤
      3 / (p : ℝ) := by
  have hsub :
      ∑ x ∈ U, ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 ≤
        ∑ x ∈ cyclotomicVertices p N,
          ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ ↦ sq_nonneg _
  calc ((cyclotomicVertices p N).card : ℝ)⁻¹ *
          ∑ x ∈ U, ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2
      ≤ ((cyclotomicVertices p N).card : ℝ)⁻¹ *
          ∑ x ∈ cyclotomicVertices p N,
            ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 :=
        mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = secondMomentToVertices hp N α := (secondMomentToVertices_def hp N α).symm
    _ ≤ 3 / (p : ℝ) := (secondMomentToVertices_le hp hodd hN hα).2

/-- Quantitative Chebyshev upper bound on the proportion of outlier vertices
$\mathcal{U}_{p,N}(U) = \{x \in \mathcal{V}(p, N) :
|\mathfrak{d}_{p,N}(\alpha, x) - \sqrt{A_{p,N}(\alpha, \mathcal{V})}| \ge 1 / U\}$ for any
parameter $U > 0$: the proportion of vertices outside the open radius $1 / U$ (and a fortiori
outside the closed radius $1 / U$) is strictly less than $22 U^2 / p$. -/
theorem card_filter_outlier_normalizedDist_vertex_lt {U : ℝ} (hU : 0 < U)
    {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    (((cyclotomicVertices p N).filter (fun x ↦
        1 / U ≤ |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)|)).card : ℝ) /
      ((cyclotomicVertices p N).card : ℝ) < 22 * (U ^ 2 / (p : ℝ)) := by
  set outlier := (cyclotomicVertices p N).filter (fun x ↦
    1 / U ≤ |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)|)
  have hV_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) := by
    rw [card_cyclotomicVertices hp hN]; positivity
  obtain ⟨hlo1, hlo2, _⟩ := avgSqDistToVertices_bounds hp hodd hN hα
  have hA : 5 / 36 ≤ avgSqDistToVertices hp N α := hlo1.trans hlo2
  have hA_pos : 0 < avgSqDistToVertices hp N α := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hterm : ∀ x ∈ outlier, avgSqDistToVertices hp N α * (1 / U ^ 2) ≤
      ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    have hfx : 0 ≤ normalizedDist hp N α x := normalizedDist_nonneg hp N α x
    have hsqa : (Real.sqrt (avgSqDistToVertices hp N α)) ^ 2 = avgSqDistToVertices hp N α :=
      Real.sq_sqrt hA_pos.le
    have hpos_sum : 0 ≤ normalizedDist hp N α x + Real.sqrt (avgSqDistToVertices hp N α) := by
      linarith [Real.sqrt_nonneg (avgSqDistToVertices hp N α)]
    have hfac :
        |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| *
          (normalizedDist hp N α x + Real.sqrt (avgSqDistToVertices hp N α)) =
          |(normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α| := by
      rw [← abs_of_nonneg hpos_sum, ← abs_mul]
      congr 1
      nlinarith [hsqa]
    have hlin :
        Real.sqrt (avgSqDistToVertices hp N α) * (1 / U) ≤
          |(normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α| := by
      rw [← hfac]
      calc Real.sqrt (avgSqDistToVertices hp N α) * (1 / U)
          ≤ Real.sqrt (avgSqDistToVertices hp N α) *
              |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| :=
            mul_le_mul_of_nonneg_left hx.2 (Real.sqrt_nonneg _)
        _ ≤ (normalizedDist hp N α x + Real.sqrt (avgSqDistToVertices hp N α)) *
              |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ = |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| *
              (normalizedDist hp N α x + Real.sqrt (avgSqDistToVertices hp N α)) := by ring
    have hsq_le :
        (Real.sqrt (avgSqDistToVertices hp N α) * (1 / U)) ^ 2 ≤
          ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 := by
      rw [← sq_abs ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α)]
      have hprod_nn : 0 ≤ Real.sqrt (avgSqDistToVertices hp N α) * (1 / U) := by positivity
      exact sq_le_sq' (by linarith [abs_nonneg ((normalizedDist hp N α x) ^ 2 -
        avgSqDistToVertices hp N α)]) hlin
    calc avgSqDistToVertices hp N α * (1 / U ^ 2)
        = (Real.sqrt (avgSqDistToVertices hp N α) * (1 / U)) ^ 2 := by
          rw [mul_pow, hsqa, one_div_pow]
      _ ≤ ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 := hsq_le
  have hsum_ge :
      ((cyclotomicVertices p N).card : ℝ)⁻¹ *
        ((outlier.card : ℝ) * (avgSqDistToVertices hp N α * (1 / U ^ 2))) ≤
      3 / (p : ℝ) := by
    have hsum : (outlier.card : ℝ) * (avgSqDistToVertices hp N α * (1 / U ^ 2)) ≤
        ∑ x ∈ outlier, ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 := by
      calc (outlier.card : ℝ) * (avgSqDistToVertices hp N α * (1 / U ^ 2))
          = ∑ _x ∈ outlier, (avgSqDistToVertices hp N α * (1 / U ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ outlier,
              ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 :=
            Finset.sum_le_sum hterm
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
      (sum_sq_normalizedDist_sub_avg_subset_le hp hodd hN hα (Finset.filter_subset _ _))
  have hratio_le :
      (outlier.card : ℝ) / ((cyclotomicVertices p N).card : ℝ) ≤
        (108 / 5 : ℝ) * (U ^ 2 / (p : ℝ)) := by
    have h1 :
        ((outlier.card : ℝ) / ((cyclotomicVertices p N).card : ℝ)) * (5 / 36 * (1 / U ^ 2)) ≤
          3 / (p : ℝ) := by
      calc ((outlier.card : ℝ) / ((cyclotomicVertices p N).card : ℝ)) * (5 / 36 * (1 / U ^ 2))
          ≤ ((outlier.card : ℝ) / ((cyclotomicVertices p N).card : ℝ)) *
              (avgSqDistToVertices hp N α * (1 / U ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity)
        _ = ((cyclotomicVertices p N).card : ℝ)⁻¹ *
              ((outlier.card : ℝ) * (avgSqDistToVertices hp N α * (1 / U ^ 2))) := by ring
        _ ≤ 3 / (p : ℝ) := hsum_ge
    have h2 : 0 < (5 / 36 : ℝ) * (1 / U ^ 2) := by positivity
    rw [← le_div_iff₀ h2] at h1
    refine h1.trans_eq ?_
    field_simp [hp_pos.ne', hU.ne']
    ring
  have hstrict : (108 / 5 : ℝ) * (U ^ 2 / (p : ℝ)) < 22 * (U ^ 2 / (p : ℝ)) :=
    mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact lt_of_le_of_lt hratio_le hstrict

/-- Upper bound on the exceptional proportion of vertices outside radius $p^{-\eta}$ around
$\sqrt{A_{p,N}(\alpha, \mathcal{V})}$: for $\eta \in (0, 1/2)$, $N \ge 1$, odd prime $p$, and
$\alpha \in \mathscr{B}(p, N)$, the complementary proportion is at most $22 / p^{1 - 2\eta}$. -/
theorem card_filter_not_abs_normalizedDist_vertex_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    (((cyclotomicVertices p N).filter (fun x ↦
        ¬ |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| ≤
          (p : ℝ) ^ (-η))).card : ℝ) / ((cyclotomicVertices p N).card : ℝ) ≤
      22 / (p : ℝ) ^ (1 - 2 * η) := by
  have hV_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) := by
    rw [card_cyclotomicVertices hp hN]; positivity
  obtain ⟨hlo1, hlo2, _⟩ := avgSqDistToVertices_bounds hp hodd hN hα
  have hA : 5 / 36 ≤ avgSqDistToVertices hp N α := hlo1.trans hlo2
  have hA_pos : 0 < avgSqDistToVertices hp N α := by linarith
  obtain ⟨hr_pos, hpow_pos, hr_eq⟩ := rpow_mul_neg_sq hp hη0 hη1
  have hM : ((cyclotomicVertices p N).card : ℝ)⁻¹ *
      ∑ x ∈ cyclotomicVertices p N,
        ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 ≤ 3 / (p : ℝ) := by
    rw [← secondMomentToVertices_def hp N α]
    exact (secondMomentToVertices_le hp hodd hN hα).2
  have hcheb := chebyshev_sq_filter_bound (cyclotomicVertices p N) (normalizedDist hp N α)
    (avgSqDistToVertices hp N α) ((p : ℝ) ^ (-η)) (3 / (p : ℝ)) hV_pos hA_pos hr_pos
    (fun x _ ↦ normalizedDist_nonneg hp N α x) hM
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hden : (5 / 36 : ℝ) * ((p : ℝ) ^ (-η)) ^ 2 ≤
      avgSqDistToVertices hp N α * ((p : ℝ) ^ (-η)) ^ 2 :=
    mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  have hden_pos : 0 < (5 / 36 : ℝ) * ((p : ℝ) ^ (-η)) ^ 2 := by positivity
  calc (((cyclotomicVertices p N).filter (fun x ↦
          ¬ |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-η))).card : ℝ) / ((cyclotomicVertices p N).card : ℝ)
      ≤ (3 / (p : ℝ)) / (avgSqDistToVertices hp N α * ((p : ℝ) ^ (-η)) ^ 2) := hcheb
    _ ≤ (3 / (p : ℝ)) / ((5 / 36 : ℝ) * ((p : ℝ) ^ (-η)) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden
    _ = (108 / 5 : ℝ) / (p : ℝ) ^ (1 - 2 * η) := by
        rw [div_div, div_eq_div_iff (by positivity) hpow_pos.ne', ← hr_eq]
        ring
    _ ≤ 22 / (p : ℝ) ^ (1 - 2 * η) := by
        exact div_le_div_of_nonneg_right (by norm_num) hpow_pos.le

/-- Concentration of point-to-vertex normalized distances around
$\sqrt{A_{p,N}(\alpha, \mathcal{V})}$ in absolute-value form: for any $\eta \in (0, 1/2)$,
$N \ge 1$, odd prime $p$, and $\alpha \in \mathscr{B}(p, N)$, at least a
$1 - 22 / p^{1 - 2\eta}$ proportion of vertices $x \in \mathcal{V}(p, N)$ satisfy
$|\mathfrak{d}_{p,N}(\alpha, x) - \sqrt{A_{p,N}(\alpha, \mathcal{V})}| \le p^{-\eta}$. -/
theorem card_filter_abs_normalizedDist_vertex_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    1 - 22 / (p : ℝ) ^ (1 - 2 * η) ≤
      (((cyclotomicVertices p N).filter (fun x ↦
        |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| ≤
          (p : ℝ) ^ (-η))).card : ℝ) /
        ((cyclotomicVertices p N).card : ℝ) := by
  have hV_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) := by
    rw [card_cyclotomicVertices hp hN]; positivity
  exact filter_complement_ratio (cyclotomicVertices p N)
    (fun x ↦ |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| ≤ (p : ℝ) ^ (-η))
    hV_pos (card_filter_not_abs_normalizedDist_vertex_le hη0 hη1 hN hp hodd hα)

/-- Concentration of point-to-vertex normalized distances around
$\sqrt{A_{p,N}(\alpha, \mathcal{V})}$: for any $\eta \in (0, 1/2)$, $N \ge 1$, odd
prime $p$, and $\alpha \in \mathscr{B}(p, N)$, at least a $1 - 22 / p^{1 - 2\eta}$ proportion of
vertices $x \in \mathcal{V}(p, N)$ satisfy
$\sqrt{A_{p,N}(\alpha, \mathcal{V})} - 1 / p^\eta \le \mathfrak{d}_{p,N}(\alpha, x) \le
\sqrt{A_{p,N}(\alpha, \mathcal{V})} + 1 / p^\eta$. -/
theorem card_filter_normalizedDist_vertex_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    1 - 22 / (p : ℝ) ^ (1 - 2 * η) ≤
      (((cyclotomicVertices p N).filter (fun x ↦
        Real.sqrt (avgSqDistToVertices hp N α) - 1 / (p : ℝ) ^ η ≤ normalizedDist hp N α x ∧
          normalizedDist hp N α x ≤
            Real.sqrt (avgSqDistToVertices hp N α) + 1 / (p : ℝ) ^ η)).card : ℝ) /
        ((cyclotomicVertices p N).card : ℝ) := by
  have hpow := one_div_rpow_eq_rpow_neg hp η
  have heq :
      (cyclotomicVertices p N).filter (fun x ↦
        |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| ≤ (p : ℝ) ^ (-η)) =
      (cyclotomicVertices p N).filter (fun x ↦
        Real.sqrt (avgSqDistToVertices hp N α) - 1 / (p : ℝ) ^ η ≤ normalizedDist hp N α x ∧
          normalizedDist hp N α x ≤
            Real.sqrt (avgSqDistToVertices hp N α) + 1 / (p : ℝ) ^ η) := by
    ext x
    simp only [Finset.mem_filter, abs_sub_le_iff, hpow]
    constructor <;> rintro ⟨hx, h1, h2⟩ <;> exact ⟨hx, by linarith, by linarith⟩
  rw [← heq]
  exact card_filter_abs_normalizedDist_vertex_ge hη0 hη1 hN hp hodd hα

/-! ### Almost all triangles with base vertices in $\mathcal{V}(p, N)$ are almost isosceles -/

/-- Quantitative concentration of lateral pairs in absolute-value form: for any $\eta \in (0, 1/2)$,
$N \ge 1$, odd prime $p$, and $\alpha \in \mathscr{B}(p, N)$, at least a
$1 - 44 / p^{1 - 2\eta}$ proportion of pairs $(\beta_1, \beta_2) \in \mathcal{V}(p, N)^2$ have
both distances $\mathfrak{d}_{p,N}(\alpha, \beta_1)$ and $\mathfrak{d}_{p,N}(\alpha, \beta_2)$
within $p^{-\eta}$ of $\sqrt{A_{p,N}(\alpha, \mathcal{V})}$. -/
theorem card_filter_abs_isosceles_triangles_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    1 - 44 / (p : ℝ) ^ (1 - 2 * η) ≤
      ((((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).filter (fun β ↦
        |normalizedDist hp N α β.1 - Real.sqrt (avgSqDistToVertices hp N α)| ≤ (p : ℝ) ^ (-η) ∧
          |normalizedDist hp N α β.2 - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-η))).card : ℝ) /
        (((cyclotomicVertices p N).card : ℝ) ^ 2) := by
  let S := (cyclotomicVertices p N).filter (fun x ↦
    |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| ≤ (p : ℝ) ^ (-η))
  have hprod :
      ((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).filter (fun β ↦
        |normalizedDist hp N α β.1 - Real.sqrt (avgSqDistToVertices hp N α)| ≤ (p : ℝ) ^ (-η) ∧
          |normalizedDist hp N α β.2 - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-η)) = S ×ˢ S := by
    ext ⟨x, y⟩
    simp only [S, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hprod, Finset.card_product, Nat.cast_mul, ← sq, ← div_pow]
  set r : ℝ := (S.card : ℝ) / ((cyclotomicVertices p N).card : ℝ)
  set t : ℝ := 22 / (p : ℝ) ^ (1 - 2 * η)
  have hr : 1 - t ≤ r := card_filter_abs_normalizedDist_vertex_ge hη0 hη1 hN hp hodd hα
  have h2t : 44 / (p : ℝ) ^ (1 - 2 * η) = 2 * t := by dsimp [t]; ring
  rw [h2t]
  by_cases ht : 1 ≤ t
  · have hneg : 1 - 2 * t ≤ 0 := by linarith
    exact hneg.trans (sq_nonneg r)
  · push Not at ht
    have h1t : 0 ≤ 1 - t := by linarith
    have hsq1 : (1 - t) ^ 2 ≤ r ^ 2 := by nlinarith
    have hsq2 : 1 - 2 * t ≤ (1 - t) ^ 2 := by nlinarith [sq_nonneg t]
    exact hsq2.trans hsq1

/-- Quantitative concentration of lateral pairs in interval form: for any
$\eta \in (0, 1/2)$, $N \ge 1$, odd prime $p$, and $\alpha \in \mathscr{B}(p, N)$, at least a
$1 - 44 / p^{1 - 2\eta}$ proportion of pairs $(\beta_1, \beta_2) \in \mathcal{V}(p, N)^2$ have
both $\mathfrak{d}_{p,N}(\alpha, \beta_1)$ and $\mathfrak{d}_{p,N}(\alpha, \beta_2)$ in
$[\sqrt{A_{p,N}(\alpha, \mathcal{V})} - 1 / p^\eta,
\sqrt{A_{p,N}(\alpha, \mathcal{V})} + 1 / p^\eta]$. -/
theorem card_filter_isosceles_triangles_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    1 - 44 / (p : ℝ) ^ (1 - 2 * η) ≤
      ((((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).filter (fun β ↦
        (Real.sqrt (avgSqDistToVertices hp N α) - 1 / (p : ℝ) ^ η ≤ normalizedDist hp N α β.1 ∧
          normalizedDist hp N α β.1 ≤
            Real.sqrt (avgSqDistToVertices hp N α) + 1 / (p : ℝ) ^ η) ∧
        (Real.sqrt (avgSqDistToVertices hp N α) - 1 / (p : ℝ) ^ η ≤ normalizedDist hp N α β.2 ∧
          normalizedDist hp N α β.2 ≤
            Real.sqrt (avgSqDistToVertices hp N α) + 1 / (p : ℝ) ^ η))).card : ℝ) /
        (((cyclotomicVertices p N).card : ℝ) ^ 2) := by
  have hpow := one_div_rpow_eq_rpow_neg hp η
  have heq :
      ((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).filter (fun β ↦
        |normalizedDist hp N α β.1 - Real.sqrt (avgSqDistToVertices hp N α)| ≤ (p : ℝ) ^ (-η) ∧
          |normalizedDist hp N α β.2 - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-η)) =
      ((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).filter (fun β ↦
        (Real.sqrt (avgSqDistToVertices hp N α) - 1 / (p : ℝ) ^ η ≤ normalizedDist hp N α β.1 ∧
          normalizedDist hp N α β.1 ≤
            Real.sqrt (avgSqDistToVertices hp N α) + 1 / (p : ℝ) ^ η) ∧
        (Real.sqrt (avgSqDistToVertices hp N α) - 1 / (p : ℝ) ^ η ≤ normalizedDist hp N α β.2 ∧
          normalizedDist hp N α β.2 ≤
            Real.sqrt (avgSqDistToVertices hp N α) + 1 / (p : ℝ) ^ η)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, abs_sub_le_iff, hpow]
    constructor
    · rintro ⟨hxy, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      exact ⟨hxy, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hxy, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      exact ⟨hxy, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [← heq]
  exact card_filter_abs_isosceles_triangles_ge hη0 hη1 hN hp hodd hα

/-- Almost all triangles $(\beta_1, \alpha, \beta_2)$ with $\beta_1, \beta_2 \in \mathcal{V}(p, N)$
and $\alpha \in \mathscr{B}(p, N)$ are almost isosceles: for every $\varepsilon > 0$,
there exists a prime $p_0$ such that for all primes $p \ge p_0$, all $N \ge 1$, and all
$\alpha \in \mathscr{B}(p, N)$, at least a $1 - \varepsilon$ proportion of pairs
$(\beta_1, \beta_2) \in \mathcal{V}(p, N)^2$ satisfy
$|\mathfrak{d}_{p,N}(\alpha, \beta_1) - \mathfrak{d}_{p,N}(\alpha, \beta_2)| \le \varepsilon$. -/
theorem almost_all_triangles_almost_isosceles {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, p₀.Prime ∧
      ∀ {p : ℕ} (hp : p.Prime), p₀ ≤ p → ∀ {N : ℕ}, 1 ≤ N →
        ∀ {α : cyclotomicSubfield p}, α ∈ cyclotomicBox p N →
          1 - ε ≤
            ((((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).filter (fun β ↦
              |normalizedDist hp N α β.1 - normalizedDist hp N α β.2| ≤ ε)).card : ℝ) /
              (((cyclotomicVertices p N).card : ℝ) ^ 2) := by
  let M : ℕ := max 3 (Nat.ceil (max ((2 / ε) ^ 4) ((44 / ε) ^ 2)))
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes M
  refine ⟨p₀, hp₀_prime, fun {p} hp hp_ge {N} hN {α} hα ↦ ?_⟩
  have hM_le : M ≤ p := hp₀_ge.trans hp_ge
  have hp3 : 3 ≤ p := (le_max_left _ _).trans hM_le
  have hodd : Odd p := three_le_prime_odd hp hp3
  have hp_ceil : max ((2 / ε) ^ 4) ((44 / ε) ^ 2) ≤ (p : ℝ) := by
    have hle : Nat.ceil (max ((2 / ε) ^ 4) ((44 / ε) ^ 2)) ≤ p :=
      (le_max_right _ _).trans hM_le
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have h1 : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε / 2 := by
    rw [show -(1 / 4 : ℝ) = -(1 / ((4 : ℕ) : ℝ)) by norm_num]
    exact rpow_neg_le_div_inv hp 4 (by norm_num) (by positivity)
      (by simpa [inv_div] using (le_max_left _ _).trans hp_ceil)
  have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε / 44 := by
    rw [show -(1 / 2 : ℝ) = -(1 / ((2 : ℕ) : ℝ)) by norm_num]
    exact rpow_neg_le_div_inv hp 2 (by norm_num) (by positivity)
      (by simpa [inv_div] using (le_max_right _ _).trans hp_ceil)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h44 : 44 / (p : ℝ) ^ (1 - 2 * (1 / 4 : ℝ)) ≤ ε := by
    rw [show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num,
      div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]
    linarith
  have hthm := card_filter_abs_isosceles_triangles_ge (η := 1 / 4) (by norm_num) (by norm_num)
    hN hp hodd hα
  have hsub :
      ((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).filter (fun β ↦
        |normalizedDist hp N α β.1 - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-(1 / 4 : ℝ)) ∧
          |normalizedDist hp N α β.2 - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-(1 / 4 : ℝ))) ⊆
      ((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).filter (fun β ↦
        |normalizedDist hp N α β.1 - normalizedDist hp N α β.2| ≤ ε) := by
    intro β hβ
    rw [Finset.mem_filter] at hβ ⊢
    refine ⟨hβ.1, ?_⟩
    have htri := abs_sub_le (normalizedDist hp N α β.1)
      (Real.sqrt (avgSqDistToVertices hp N α)) (normalizedDist hp N α β.2)
    rw [abs_sub_comm (Real.sqrt (avgSqDistToVertices hp N α)) (normalizedDist hp N α β.2)] at htri
    linarith [hβ.2.1, hβ.2.2]
  have hcard_le :
      ((((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).filter (fun β ↦
        |normalizedDist hp N α β.1 - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-(1 / 4 : ℝ)) ∧
          |normalizedDist hp N α β.2 - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-(1 / 4 : ℝ)))).card : ℝ) /
        (((cyclotomicVertices p N).card : ℝ) ^ 2) ≤
      ((((cyclotomicVertices p N) ×ˢ (cyclotomicVertices p N)).filter (fun β ↦
        |normalizedDist hp N α β.1 - normalizedDist hp N α β.2| ≤ ε)).card : ℝ) /
        (((cyclotomicVertices p N).card : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  linarith

end Papers.arxiv_2410_14473
