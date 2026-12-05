module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_1$", arXiv:2401.05677v1, https://arxiv.org/abs/2401.05677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2401_05677.Defs
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Difference, Differential, and Summation Formulas for Discrete Appell Functions

Forward-difference formulas, iterated derivative formulas (including counterexamples and sharp
repairs for iterated Euler operators), weighted derivative formulas, and finite and infinite
summation formulas for the discrete Appell functions $\mathcal{F}_1^{(1)}$ and
$\mathcal{F}_1^{(2)}$.

## Main declarations

- Symmetry: `discreteAppell1_swap`, `discreteAppell2_swap`.
- Complex negative binomial series: `hasSum_one_sub_cpow_neg`.
- Forward-difference formulas for $\mathcal{F}_1^{(1)}$ via `_root_.fwdDiff (1 : ℂ)`:
  `discreteAppell1_fwdDiff1_iter`, `discreteAppell1_fwdDiff2_iter`.
- Iterated Euler operator counterexamples and sharp derivative repairs for $\mathcal{F}_1^{(1)}$
  and $\mathcal{F}_1^{(2)}$: `discreteAppell1_theta_iter_counterexample`,
  `discreteAppell1_phi_iter_counterexample`, `discreteAppell1_iteratedDeriv_{x,y}`,
  `discreteAppell1_{x,y}_pow_iteratedDeriv_{x,y}`, `discreteAppell1_{theta,phi}_one`, and the
  analogous `discreteAppell2_*` theorems.
- Weighted derivative formulas shifting $b_1, b_2, a, c$: `discreteAppell1_deriv_pow_*`,
  `discreteAppell2_deriv_pow_*`.
- Finite binomial and infinite summation formulas: `discreteAppell1_finite_sum_{b1,b2}`,
  `discreteAppell1_inf_sum_{a,b1,b2}{,_tsum}`, `discreteAppell2_finite_sum_{b1,b2}`,
  `discreteAppell2_inf_sum_{a,b1,b2}{,_tsum}`.

## Source correspondence

Corresponds to Ravi Dwivedi and Vivek Sahai, *On the discrete analogues of Appell function $F_1$*
(`arXiv:2401.05677v1`), `main.tex`:
- Section 4 (`main.tex:422–524`): forward-difference formulas eqs. (4.1)–(4.2) (`main.tex:426–429`),
  iterated Euler/derivative formulas eqs. (4.3)–(4.4) (`main.tex:436–439`), and six weighted
  derivative formulas eqs. (4.7)–(4.12) (`main.tex:485–496`, proof `main.tex:498–523`).
- Section 5 (`main.tex:525–580`): Theorem 5.1 finite and infinite summation formulas
  eqs. (5.1)–(5.5) (`main.tex:527–543`).
- Section 7.2 (`main.tex:844–889`, compiled formulas `main.tex:872–889`): differential formulas
  for $\mathcal{F}_1^{(2)}$.
- Section 7.3 (`main.tex:890–902`): Theorem 7.1 finite and infinite summation formulas for
  $\mathcal{F}_1^{(2)}$.

## Formalization notes

All identities are proved in the terminating discrete regime (`t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`,
`k₁, k₂ ≥ 1` and `t = N : ℕ`, `k ≥ 1`) per `Papers/arxiv_2401_05677/README.md`
(`## Formalization Notes`, item 1). The literal iterated Euler formulas $(\theta)^r, (\phi)^r$ fail
for $r \ge 2$ and are refuted and sharply repaired via $x^r \partial_x^r, y^r \partial_y^r$ and
$r = 1$ (item 2).
-/

open scoped BigOperators
open Filter Topology

namespace Papers.arxiv_2401_05677

public section

/-! ### Symmetry and shared algebraic / analytic helpers -/

/-- Exchanging `(b₁, t₁, k₁, x)` and `(b₂, t₂, k₂, y)` leaves `\mathcal{F}_1^{(1)}` invariant. -/
theorem discreteAppell1_swap (a b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      discreteAppell1 a b₂ b₁ c t₂ t₁ k₂ k₁ y x := by
  rw [discreteAppell1_def, discreteAppell1_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  congr 1; funext p
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, discreteAppell1Term_def,
    add_comm p.2 p.1]
  ring

/-- Exchanging `(b₁, x)` and `(b₂, y)` leaves `\mathcal{F}_1^{(2)}` invariant. -/
theorem discreteAppell2_swap (a b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ c t k x y =
      discreteAppell2 a b₂ b₁ c t k y x := by
  rw [discreteAppell2_def, discreteAppell2_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  congr 1; funext p
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, discreteAppell2Term_def,
    add_comm p.2 p.1]
  ring

private lemma nonNegPole_of_sub_nat {c : ℂ} {r : ℕ} (hc : NonNegPole (c - r)) :
    NonNegPole c := by
  simpa [sub_add_cancel] using nonNegPole_add_nat hc r

private lemma nonNegPole_ne_zero {c : ℂ} (hc : NonNegPole c) : c ≠ 0 := by
  simpa [pochhammer_one] using pochhammer_ne_zero hc 1

private lemma nonNegPole_add_ne_zero {c : ℂ} (hc : NonNegPole c) (n : ℕ) :
    c + (n : ℂ) ≠ 0 := by
  simpa [pochhammer_one] using pochhammer_ne_zero (nonNegPole_add_nat hc n) 1

private lemma pochhammer_add_comm_mul (u : ℂ) (m r : ℕ) :
    pochhammer u m * pochhammer (u + m) r = pochhammer u r * pochhammer (u + r) m := by
  rw [← pochhammer_add, ← pochhammer_add_comm]

private lemma pochhammer_sub_div_eq {c : ℂ} {r : ℕ} (hc : NonNegPole (c - r)) (k : ℕ) :
    (-1 : ℂ) ^ r * pochhammer (1 - (c + (k : ℂ))) r / pochhammer c k =
      (-1 : ℂ) ^ r * pochhammer (1 - c) r / pochhammer (c - r) k := by
  have h1 : pochhammer c k ≠ 0 := pochhammer_ne_zero (nonNegPole_of_sub_nat hc) k
  have h2 : pochhammer (c - r) k ≠ 0 := pochhammer_ne_zero hc k
  have href1 : (-1 : ℂ) ^ r * pochhammer (1 - (c + (k : ℂ))) r =
      pochhammer (c - (r : ℂ) + (k : ℂ)) r := by
    rw [pochhammer_reflect (c - (r : ℂ) + (k : ℂ)) r]; congr 2; ring
  have href2 : (-1 : ℂ) ^ r * pochhammer (1 - c) r = pochhammer (c - (r : ℂ)) r := by
    rw [pochhammer_reflect (c - (r : ℂ)) r]; congr 2; ring
  rw [href1, href2]
  field_simp [h1, h2]
  have hadd := pochhammer_add_comm_mul (c - (r : ℂ)) k r
  rw [show c - (r : ℂ) + (r : ℂ) = c by ring] at hadd
  linear_combination hadd

private lemma pochhammer_add_one_eq_add_mul (b : ℂ) (m : ℕ) :
    pochhammer (b + 1) (m + 1) =
      pochhammer b (m + 1) + ((m + 1 : ℕ) : ℂ) * pochhammer (b + 1) m := by
  rw [pochhammer_succ_left b m, pochhammer_succ_right (b + 1) m]; push_cast; ring

private lemma fwdDiff_neg_one_pow_pochhammer (m : ℕ) (t : ℂ) :
    (-1 : ℂ) ^ (m + 1) * pochhammer (-(t + 1)) (m + 1) -
      (-1 : ℂ) ^ (m + 1) * pochhammer (-t) (m + 1) =
        ((m + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ m * pochhammer (-t) m := by
  have h1 : -(t + 1) + 1 = -t := by ring
  rw [pochhammer_succ_left (-(t + 1)) m, h1, pochhammer_succ_right (-t) m, pow_succ]
  push_cast; ring

private lemma iteratedDeriv_pow_eq (r m : ℕ) (x : ℂ) :
    iteratedDeriv r (fun u : ℂ => u ^ m) x =
      if r ≤ m then (m.factorial : ℂ) / ((m - r).factorial : ℂ) * x ^ (m - r) else 0 := by
  induction r generalizing x with
  | zero => simp [Nat.factorial_ne_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv r (fun u : ℂ => u ^ m) =
      fun u => if r ≤ m then
        (m.factorial : ℂ) / ((m - r).factorial : ℂ) * u ^ (m - r) else 0 from funext ih]
    by_cases h : r + 1 ≤ m
    · have hr : r ≤ m := Nat.le_of_succ_le h
      simp only [h, hr, ↓reduceIte]
      rw [deriv_const_mul_field, deriv_pow_field]
      have hsub : m - r = (m - (r + 1)) + 1 := by omega
      have hfac : ((m - r).factorial : ℂ) =
          ((m - r : ℕ) : ℂ) * ((m - (r + 1)).factorial : ℂ) := by
        conv_lhs => rw [hsub]; rw [Nat.factorial_succ, Nat.cast_mul, ← hsub]
      have hpos : ((m - r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac0 : ((m - (r + 1)).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show m - r - 1 = m - (r + 1) by omega, hfac]
      field_simp [hpos, hfac0]
    · simp only [h, ↓reduceIte]
      by_cases hr : r ≤ m
      · simp only [hr, show m - r = 0 by omega, ↓reduceIte, pow_zero, mul_one, deriv_const]
      · simp only [hr, ↓reduceIte, deriv_const]

private lemma contDiffAt_cpow_const_slitPlane {x : ℂ} (hx : x ∈ Complex.slitPlane) (α : ℂ)
    (n : ℕ) : ContDiffAt ℂ n (fun u : ℂ => u ^ α) x :=
  ((differentiableOn_id.cpow_const (fun _ hu => hu)).analyticAt
    (Complex.isOpen_slitPlane.mem_nhds hx)).contDiffAt.of_le le_top

private lemma iteratedDeriv_cpow_add_sub_one (α : ℂ) (r : ℕ) {x : ℂ}
    (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ => u ^ (α + (r : ℂ) - 1)) x =
      pochhammer α r * x ^ (α - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have heq : deriv (fun u : ℂ => u ^ (α + ((r + 1 : ℕ) : ℂ) - 1)) =ᶠ[𝓝 x]
        fun u : ℂ => (α + (r : ℂ)) * u ^ (α + (r : ℂ) - 1) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with u hu
      rw [Complex.deriv_cpow_const hu,
        show α + ((r + 1 : ℕ) : ℂ) - 1 = α + (r : ℂ) by push_cast; ring]
    rw [heq.iteratedDeriv_eq, iteratedDeriv_const_mul_field, ih, pochhammer_succ_right]; ring

private lemma iteratedDeriv_cpow_sub_one (α : ℂ) (r : ℕ) {x : ℂ}
    (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ => u ^ (α - 1)) x =
      (-1 : ℂ) ^ r * pochhammer (1 - α) r * x ^ (α - (r : ℂ) - 1) := by
  have h1 : (fun u : ℂ => u ^ (α - 1)) = fun u : ℂ => u ^ ((α - (r : ℂ)) + (r : ℂ) - 1) := by
    funext u; congr 1; ring
  rw [h1, iteratedDeriv_cpow_add_sub_one (α - (r : ℂ)) r hx, pochhammer_reflect (α - (r : ℂ)) r,
    show 1 - (α - (r : ℂ)) - (r : ℂ) = 1 - α by ring]

private lemma iteratedDeriv_finset_sum_cpow_add {ι : Type*} (s : Finset ι) (A : ι → ℂ)
    (e : ι → ℕ) (α : ℂ) (r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ => ∑ i ∈ s, A i * u ^ (α + (e i : ℂ) + (r : ℂ) - 1)) x =
      x ^ (α - 1) * ∑ i ∈ s, A i * pochhammer (α + (e i : ℂ)) r * x ^ e i := by
  have hfun : (fun u : ℂ => ∑ i ∈ s, A i * u ^ (α + (e i : ℂ) + (r : ℂ) - 1)) =
      ∑ i ∈ s, fun u : ℂ => A i * u ^ (α + (e i : ℂ) + (r : ℂ) - 1) := by
    funext u; simp [Finset.sum_apply]
  rw [hfun, iteratedDeriv_sum (fun i _ =>
    contDiffAt_const.mul (contDiffAt_cpow_const_slitPlane hx _ r)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cpow_add_sub_one (α + (e i : ℂ)) r hx,
    show α + (e i : ℂ) - 1 = (α - 1) + (e i : ℂ) by ring,
    Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hx), Complex.cpow_natCast]
  ring

private lemma iteratedDeriv_finset_sum_cpow_sub {ι : Type*} (s : Finset ι) (A : ι → ℂ)
    (e : ι → ℕ) (α : ℂ) (r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ => ∑ i ∈ s, A i * u ^ (α + (e i : ℂ) - 1)) x =
      x ^ (α - (r : ℂ) - 1) *
        ∑ i ∈ s, A i * ((-1 : ℂ) ^ r * pochhammer (1 - (α + (e i : ℂ))) r) * x ^ e i := by
  have hfun : (fun u : ℂ => ∑ i ∈ s, A i * u ^ (α + (e i : ℂ) - 1)) =
      ∑ i ∈ s, fun u : ℂ => A i * u ^ (α + (e i : ℂ) - 1) := by
    funext u; simp [Finset.sum_apply]
  rw [hfun, iteratedDeriv_sum (fun i _ =>
    contDiffAt_const.mul (contDiffAt_cpow_const_slitPlane hx _ r)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cpow_sub_one (α + (e i : ℂ)) r hx,
    show α + (e i : ℂ) - (r : ℂ) - 1 = (α - (r : ℂ) - 1) + (e i : ℂ) by ring,
    Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hx), Complex.cpow_natCast]
  ring

private lemma sum_choose_succ_eq (r : ℕ) (A : ℕ → ℂ) :
    ∑ s ∈ Finset.range (r + 1), (Nat.choose r s : ℂ) * (A s + A (s + 1)) =
      ∑ s ∈ Finset.range (r + 2), (Nat.choose (r + 1) s : ℂ) * A s := by
  have hsplit : ∑ s ∈ Finset.range (r + 1), (Nat.choose r s : ℂ) * (A s + A (s + 1)) =
      (∑ s ∈ Finset.range (r + 1), (Nat.choose r s : ℂ) * A s) +
        ∑ s ∈ Finset.range (r + 1), (Nat.choose r s : ℂ) * A (s + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  rw [hsplit, Finset.sum_range_succ' (fun s => (Nat.choose r s : ℂ) * A s),
    Finset.sum_range_succ (fun s => (Nat.choose r s : ℂ) * A (s + 1)),
    Finset.sum_range_succ' (fun s => (Nat.choose (r + 1) s : ℂ) * A s),
    Finset.sum_range_succ (fun s => (Nat.choose (r + 1) (s + 1) : ℂ) * A (s + 1))]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
  have hmid :
      (∑ s ∈ Finset.range r, (Nat.choose r (s + 1) : ℂ) * A (s + 1)) +
        ∑ s ∈ Finset.range r, (Nat.choose r s : ℂ) * A (s + 1) =
      ∑ s ∈ Finset.range r, (Nat.choose (r + 1) (s + 1) : ℂ) * A (s + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]; ring
  linear_combination hmid

/-! ### Complex negative binomial series -/

private lemma descPochhammer_smeval_neg (a : ℂ) (r : ℕ) :
    (descPochhammer ℤ r).smeval (-a) = (-1 : ℂ) ^ r * pochhammer a r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ih, pochhammer_succ_right, pow_succ]
    ring

private lemma ring_choose_neg_eq (a : ℂ) (r : ℕ) :
    Ring.choose (-a) r = (-1 : ℂ) ^ r * pochhammer a r / (r.factorial : ℂ) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose (-a) r
  rw [nsmul_eq_mul, descPochhammer_smeval_neg] at h
  have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  exact (eq_div_iff hfac).mpr (by rw [mul_comm, ← h])

/-- Complex negative binomial series `(1 - z)^{-a} = \sum_{r = 0}^{\infty} ((a)_r / r!) z^r`
for `‖z‖ < 1`. -/
theorem hasSum_one_sub_cpow_neg (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun r : ℕ => pochhammer a r / (r.factorial : ℂ) * z ^ r) ((1 - z) ^ (-a)) := by
  have hmem : (-z) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hz
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum hmem
  rw [zero_add, show (1 + -z) ^ (-a) = (1 - z) ^ (-a) by rw [sub_eq_add_neg]] at hs
  refine hs.congr_fun fun r => ?_
  symm
  rw [binomialSeries_apply, List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ring_choose_neg_eq, neg_eq_neg_one_mul z, mul_pow]
  have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
  linear_combination (pochhammer a r / (r.factorial : ℂ) * z ^ r) * hsq

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ) - z ≠ 0 := by
  intro h; have hz1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [hz1, norm_one] at hz; exact lt_irrefl 1 hz

private lemma cpow_neg_add_nat {w : ℂ} (hw : w ≠ 0) (α : ℂ) (m : ℕ) :
    w ^ (-(α + (m : ℂ))) = w ^ (-α) * (w⁻¹) ^ m := by
  rw [show -(α + (m : ℂ)) = -α + -(m : ℂ) by ring, Complex.cpow_add _ _ hw,
    Complex.cpow_neg w (m : ℂ), Complex.cpow_natCast, inv_pow]

/-! ### Unified weighted finite Appell sums -/

private noncomputable def weightedAppellSum (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ)
    (a b₁ b₂ c x y : ℂ) : ℂ :=
  ∑ p ∈ B, pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2

private lemma discreteAppell1_eq_weighted_box (a b₁ b₂ c : ℂ)
    {N₁ N₂ M₁ M₂ k₁ k₂ : ℕ} (hM₁ : N₁ ≤ M₁) (hM₂ : N₂ ≤ M₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      weightedAppellSum (Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1))
        (fun p => (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂))
        a b₁ b₂ c x y := by
  rw [discreteAppell1_eq_finset_sum a b₁ b₂ c hM₁ hM₂ hk₁ hk₂ x y, weightedAppellSum]
  refine Finset.sum_congr rfl fun p _ => ?_; simp only [discreteAppell1Term_def]; ring

private lemma discreteAppell2_eq_weighted_box (a b₁ b₂ c : ℂ)
    {N M k : ℕ} (hM : N ≤ M) (hk : 0 < k) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ c (N : ℂ) k x y =
      weightedAppellSum (Finset.range (M + 1) ×ˢ Finset.range (M + 1))
        (fun p => (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k))
        a b₁ b₂ c x y := by
  rw [discreteAppell2_eq_finset_sum a b₁ b₂ c hM hk x y, weightedAppellSum]
  refine Finset.sum_congr rfl fun p _ => ?_; simp only [discreteAppell2Term_def]; ring

private lemma weightedAppellSum_iteratedDeriv_x (M₁ M₂ : ℕ) (W : ℕ × ℕ → ℂ)
    (a b₁ b₂ c : ℂ) (hc : NonNegPole c) (r : ℕ) (x y : ℂ) :
    iteratedDeriv r
      (fun u => weightedAppellSum (Finset.range (M₁ + r + 1) ×ˢ Finset.range M₂)
        W a b₁ b₂ c u y) x =
      (pochhammer a r * pochhammer b₁ r / pochhammer c r) *
        weightedAppellSum (Finset.range (M₁ + 1) ×ˢ Finset.range M₂)
          (fun p => W (r + p.1, p.2)) (a + r) (b₁ + r) b₂ (c + r) x y := by
  let B := Finset.range (M₁ + r + 1) ×ˢ Finset.range M₂
  let C : ℕ × ℕ → ℂ := fun p =>
    pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * y ^ p.2
  have hfun : (fun u => weightedAppellSum B W a b₁ b₂ c u y) =
      ∑ p ∈ B, fun u => C p * u ^ p.1 := by
    funext u; simp only [weightedAppellSum, Finset.sum_apply, C]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hfun, iteratedDeriv_sum (fun p _ => contDiffAt_const.mul (contDiffAt_id.pow p.1))]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_eq]
  rw [weightedAppellSum, Finset.sum_product, Finset.sum_product,
    show M₁ + r + 1 = r + (M₁ + 1) by omega, Finset.sum_range_add, Finset.mul_sum]
  have hhead : ∑ m ∈ Finset.range r, ∑ n ∈ Finset.range M₂,
      C (m, n) * (if r ≤ m then (m.factorial : ℂ) / ((m - r).factorial : ℂ) * x ^ (m - r) else 0) =
      0 := by
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n _ => ?_
    simp [not_le.mpr (Finset.mem_range.mp hm)]
  rw [hhead, zero_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.le_add_right r m, ↓reduceIte, Nat.add_sub_cancel_left, C]
  have hcr : pochhammer c r ≠ 0 := pochhammer_ne_zero hc r
  have hcrmn : pochhammer (c + r) (m + n) ≠ 0 :=
    pochhammer_ne_zero (nonNegPole_add_nat hc r) (m + n)
  have hfacrm : ((r + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [add_assoc r m n, pochhammer_add a r (m + n), pochhammer_add b₁ r m,
    pochhammer_add c r (m + n)]
  field_simp [hcr, hcrmn, hfacrm, hfacm, hfacn]

private lemma weightedAppellSum_add_one_b1 (M₁ M₂ : ℕ) (W : ℕ × ℕ → ℂ)
    (a b₁ b₂ c : ℂ) (hc : NonNegPole c) (x y : ℂ) :
    weightedAppellSum (Finset.range (M₁ + 1) ×ˢ Finset.range M₂) W a (b₁ + 1) b₂ c x y =
      weightedAppellSum (Finset.range (M₁ + 1) ×ˢ Finset.range M₂) W a b₁ b₂ c x y +
        (a * x / c) * weightedAppellSum (Finset.range M₁ ×ˢ Finset.range M₂)
          (fun p => W (p.1 + 1, p.2)) (a + 1) (b₁ + 1) b₂ (c + 1) x y := by
  have hc0 : c ≠ 0 := nonNegPole_ne_zero hc
  simp only [weightedAppellSum, Finset.sum_product]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  have h0 : ∑ n ∈ Finset.range M₂,
      pochhammer a (0 + n) * pochhammer (b₁ + 1) 0 * pochhammer b₂ n * W (0, n) /
        (pochhammer c (0 + n) * ((0 : ℕ).factorial : ℂ) * (n.factorial : ℂ)) * x ^ 0 * y ^ n =
      ∑ n ∈ Finset.range M₂,
      pochhammer a (0 + n) * pochhammer b₁ 0 * pochhammer b₂ n * W (0, n) /
        (pochhammer c (0 + n) * ((0 : ℕ).factorial : ℂ) * (n.factorial : ℂ)) * x ^ 0 * y ^ n := by
    refine Finset.sum_congr rfl fun n _ => by simp
  rw [h0, Finset.mul_sum]
  suffices hstep : ∑ m ∈ Finset.range M₁, ∑ n ∈ Finset.range M₂,
      pochhammer a (m + 1 + n) * pochhammer (b₁ + 1) (m + 1) * pochhammer b₂ n * W (m + 1, n) /
        (pochhammer c (m + 1 + n) * ((m + 1).factorial : ℂ) * (n.factorial : ℂ)) *
        x ^ (m + 1) * y ^ n =
      (∑ m ∈ Finset.range M₁, ∑ n ∈ Finset.range M₂,
        pochhammer a (m + 1 + n) * pochhammer b₁ (m + 1) * pochhammer b₂ n * W (m + 1, n) /
          (pochhammer c (m + 1 + n) * ((m + 1).factorial : ℂ) * (n.factorial : ℂ)) *
          x ^ (m + 1) * y ^ n) +
      ∑ m ∈ Finset.range M₁, (a * x / c) * ∑ n ∈ Finset.range M₂,
        pochhammer (a + 1) (m + n) * pochhammer (b₁ + 1) m * pochhammer b₂ n * W (m + 1, n) /
          (pochhammer (c + 1) (m + n) * (m.factorial : ℂ) * (n.factorial : ℂ)) *
          x ^ m * y ^ n by
    rw [hstep]; ring
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfacm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfacn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcmn : pochhammer (c + 1) (m + n) ≠ 0 := by
    simpa using pochhammer_ne_zero (nonNegPole_add_nat hc 1) (m + n)
  rw [pochhammer_add_one_eq_add_mul b₁ m, show m + 1 + n = (m + n) + 1 by omega,
    pochhammer_succ_left a (m + n), pochhammer_succ_left c (m + n),
    Nat.factorial_succ, Nat.cast_mul, pow_succ x m]
  field_simp [hc0, hm0, hfacm, hfacn, hcmn]

private lemma weightedAppellSum_deriv_pow_b1 (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ)
    (a b₁ b₂ c : ℂ) (r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r (fun u => u ^ (b₁ + (r : ℂ) - 1) * weightedAppellSum B W a b₁ b₂ c u y) x =
      x ^ (b₁ - 1) * pochhammer b₁ r * weightedAppellSum B W a (b₁ + r) b₂ c x y := by
  let A : ℕ × ℕ → ℂ := fun p =>
    pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * y ^ p.2
  have heq : (fun u => u ^ (b₁ + (r : ℂ) - 1) * weightedAppellSum B W a b₁ b₂ c u y) =ᶠ[𝓝 x]
      fun u => ∑ p ∈ B, A p * u ^ (b₁ + (p.1 : ℂ) + (r : ℂ) - 1) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with u hu
    rw [weightedAppellSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show b₁ + (p.1 : ℂ) + (r : ℂ) - 1 = (b₁ + (r : ℂ) - 1) + (p.1 : ℂ) by ring,
      Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hu), Complex.cpow_natCast]
    simp only [A]; ring
  rw [heq.iteratedDeriv_eq, iteratedDeriv_finset_sum_cpow_add B A Prod.fst b₁ r hx,
    weightedAppellSum, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hb := pochhammer_add_comm_mul b₁ p.1 r
  simp only [A]
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₂ p.2 * W p /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
    x ^ p.1 * y ^ p.2) * hb

private lemma weightedAppellSum_deriv_pow_a_x (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ)
    (a b₁ b₂ c : ℂ) (r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
      (fun u => u ^ (a + (r : ℂ) - 1) * weightedAppellSum B W a b₁ b₂ c u (u * y)) x =
      x ^ (a - 1) * pochhammer a r * weightedAppellSum B W (a + r) b₁ b₂ c x (x * y) := by
  let A : ℕ × ℕ → ℂ := fun p =>
    pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * y ^ p.2
  have heq : (fun u => u ^ (a + (r : ℂ) - 1) * weightedAppellSum B W a b₁ b₂ c u (u * y)) =ᶠ[𝓝 x]
      fun u => ∑ p ∈ B, A p * u ^ (a + ((p.1 + p.2 : ℕ) : ℂ) + (r : ℂ) - 1) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with u hu
    rw [weightedAppellSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show a + ((p.1 + p.2 : ℕ) : ℂ) + (r : ℂ) - 1 =
        (a + (r : ℂ) - 1) + ((p.1 + p.2 : ℕ) : ℂ) by ring,
      Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hu), Complex.cpow_natCast]
    simp only [A, mul_pow, pow_add]; ring
  rw [heq.iteratedDeriv_eq, iteratedDeriv_finset_sum_cpow_add B A (fun p => p.1 + p.2) a r hx,
    weightedAppellSum, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have ha := pochhammer_add_comm_mul a (p.1 + p.2) r
  simp only [A, mul_pow, pow_add]
  linear_combination (pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
    x ^ p.1 * x ^ p.2 * y ^ p.2) * ha

private lemma weightedAppellSum_deriv_pow_c_x (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ)
    (a b₁ b₂ c : ℂ) (r : ℕ) (hc : NonNegPole (c - r)) {x : ℂ} (hx : x ∈ Complex.slitPlane)
    (y : ℂ) :
    iteratedDeriv r
      (fun u => u ^ (c - 1) * weightedAppellSum B W a b₁ b₂ c u (u * y)) x =
      (-1 : ℂ) ^ r * pochhammer (1 - c) r * x ^ (c - (r : ℂ) - 1) *
        weightedAppellSum B W a b₁ b₂ (c - r) x (x * y) := by
  let A : ℕ × ℕ → ℂ := fun p =>
    pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * y ^ p.2
  have heq : (fun u => u ^ (c - 1) * weightedAppellSum B W a b₁ b₂ c u (u * y)) =ᶠ[𝓝 x]
      fun u => ∑ p ∈ B, A p * u ^ (c + ((p.1 + p.2 : ℕ) : ℂ) - 1) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with u hu
    rw [weightedAppellSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show c + ((p.1 + p.2 : ℕ) : ℂ) - 1 = (c - 1) + ((p.1 + p.2 : ℕ) : ℂ) by ring,
      Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hu), Complex.cpow_natCast]
    simp only [A, mul_pow, pow_add]; ring
  rw [heq.iteratedDeriv_eq, iteratedDeriv_finset_sum_cpow_sub B A (fun p => p.1 + p.2) c r hx,
    weightedAppellSum,
    show (-1 : ℂ) ^ r * pochhammer (1 - c) r * x ^ (c - (r : ℂ) - 1) *
      ∑ p ∈ B, pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
        (pochhammer (c - r) (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
        x ^ p.1 * (x * y) ^ p.2 =
      x ^ (c - (r : ℂ) - 1) * ((-1 : ℂ) ^ r * pochhammer (1 - c) r *
        ∑ p ∈ B, pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
          (pochhammer (c - r) (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * (x * y) ^ p.2) by ring]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hdiv := pochhammer_sub_div_eq hc (p.1 + p.2)
  simp only [A, mul_pow, pow_add]
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
    ((p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * x ^ p.2 * y ^ p.2) * hdiv

private lemma weightedAppellSum_inf_sum_a (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ)
    (a b₁ b₂ c x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ => pochhammer a r / (r.factorial : ℂ) * z ^ r *
        weightedAppellSum B W (a + r) b₁ b₂ c x y)
      ((1 - z) ^ (-a) * weightedAppellSum B W a b₁ b₂ c (x / (1 - z)) (y / (1 - z))) := by
  have h1z := one_sub_ne_zero_of_norm_lt_one hz
  let T : ℕ × ℕ → ℂ := fun p =>
    pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
  have hsum := hasSum_sum (s := B) fun p _ =>
    (hasSum_one_sub_cpow_neg (a + ((p.1 + p.2 : ℕ) : ℂ)) hz).mul_left (T p)
  have hS : ∑ p ∈ B, T p * (1 - z) ^ (-(a + ((p.1 + p.2 : ℕ) : ℂ))) =
      (1 - z) ^ (-a) * weightedAppellSum B W a b₁ b₂ c (x / (1 - z)) (y / (1 - z)) := by
    rw [weightedAppellSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cpow_neg_add_nat h1z a (p.1 + p.2), pow_add]; simp only [T, div_eq_mul_inv, mul_pow]; ring
  rw [hS] at hsum
  refine hsum.congr_fun fun r => ?_; symm
  rw [weightedAppellSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have ha := pochhammer_add_comm_mul a (p.1 + p.2) r
  simp only [T]
  linear_combination (pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
    x ^ p.1 * y ^ p.2 / (r.factorial : ℂ) * z ^ r) * ha

private lemma weightedAppellSum_inf_sum_b1 (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ)
    (a b₁ b₂ c x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ => pochhammer b₁ r / (r.factorial : ℂ) * z ^ r *
        weightedAppellSum B W a (b₁ + r) b₂ c x y)
      ((1 - z) ^ (-b₁) * weightedAppellSum B W a b₁ b₂ c (x / (1 - z)) y) := by
  have h1z := one_sub_ne_zero_of_norm_lt_one hz
  let T : ℕ × ℕ → ℂ := fun p =>
    pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 * W p /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
  have hsum := hasSum_sum (s := B) fun p _ =>
    (hasSum_one_sub_cpow_neg (b₁ + (p.1 : ℂ)) hz).mul_left (T p)
  have hS : ∑ p ∈ B, T p * (1 - z) ^ (-(b₁ + (p.1 : ℂ))) =
      (1 - z) ^ (-b₁) * weightedAppellSum B W a b₁ b₂ c (x / (1 - z)) y := by
    rw [weightedAppellSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cpow_neg_add_nat h1z b₁ p.1]; simp only [T, div_eq_mul_inv, mul_pow]; ring
  rw [hS] at hsum
  refine hsum.congr_fun fun r => ?_; symm
  rw [weightedAppellSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hb := pochhammer_add_comm_mul b₁ p.1 r
  simp only [T]
  linear_combination (pochhammer a (p.1 + p.2) * pochhammer b₂ p.2 * W p /
    (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
    x ^ p.1 * y ^ p.2 / (r.factorial : ℂ) * z ^ r) * hb

private lemma finite_sum_b1_of_step (F : ℂ → ℂ → ℂ → ℂ → ℂ) (k : ℕ) (x : ℂ)
    (hstep : ∀ a b c : ℂ, NonNegPole c → ∀ N : ℕ,
      F a (b + 1) c (N : ℂ) = F a b c (N : ℂ) +
        (a * (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k / c) * x *
          F (a + 1) (b + 1) (c + 1) ((N : ℂ) - (k : ℂ)))
    (a b c : ℂ) (hc : NonNegPole c) (r N : ℕ) :
    F a (b + r) c (N : ℂ) =
      ∑ s ∈ Finset.range (r + 1),
        (Nat.choose r s : ℂ) *
          (pochhammer a s * (-1 : ℂ) ^ (s * k) * pochhammer (-(N : ℂ)) (s * k) /
            pochhammer c s) *
          x ^ s * F (a + s) (b + s) (c + s) ((N : ℂ) - (s : ℂ) * (k : ℂ)) := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    rw [show b + ((r + 1 : ℕ) : ℂ) = (b + 1) + (r : ℂ) by push_cast; ring, ih (b + 1)]
    let A : ℕ → ℂ := fun s =>
      (pochhammer a s * (-1 : ℂ) ^ (s * k) * pochhammer (-(N : ℂ)) (s * k) /
        pochhammer c s) * x ^ s *
        F (a + s) (b + s) (c + s) ((N : ℂ) - (s : ℂ) * (k : ℂ))
    have hterm : ∀ s ∈ Finset.range (r + 1),
        (Nat.choose r s : ℂ) *
          (pochhammer a s * (-1 : ℂ) ^ (s * k) * pochhammer (-(N : ℂ)) (s * k) /
            pochhammer c s) * x ^ s *
          F (a + s) (b + 1 + s) (c + s) ((N : ℂ) - (s : ℂ) * (k : ℂ)) =
          (Nat.choose r s : ℂ) * (A s + A (s + 1)) := by
      intro s _
      by_cases hle : s * k ≤ N
      · set N' : ℕ := N - s * k
        have hN' : (N : ℂ) - (s : ℂ) * (k : ℂ) = (N' : ℂ) := by
          rw [Nat.cast_sub hle, Nat.cast_mul]
        rw [show b + 1 + (s : ℂ) = (b + (s : ℂ)) + 1 by ring, hN',
          hstep (a + s) (b + s) (c + s) (nonNegPole_add_nat hc s) N']
        have hcs_p : pochhammer c s ≠ 0 := pochhammer_ne_zero hc s
        have hcs0 : c + (s : ℂ) ≠ 0 := nonNegPole_add_ne_zero hc s
        have hN's : (N' : ℂ) - (k : ℂ) = (N : ℂ) - ((s + 1 : ℕ) : ℂ) * (k : ℂ) := by
          rw [← hN']; push_cast; ring
        have hpt : pochhammer (-(N : ℂ)) ((s + 1) * k) =
            pochhammer (-(N : ℂ)) (s * k) * pochhammer (-(N' : ℂ)) k := by
          rw [add_mul, one_mul, pochhammer_add]; congr 2; rw [← hN', Nat.cast_mul]; ring
        simp only [A]
        rw [hN', hN's, pochhammer_succ_right a s, pochhammer_succ_right c s, hpt,
          show a + (s : ℂ) + 1 = a + ((s + 1 : ℕ) : ℂ) by push_cast; ring,
          show b + (s : ℂ) + 1 = b + ((s + 1 : ℕ) : ℂ) by push_cast; ring,
          show c + (s : ℂ) + 1 = c + ((s + 1 : ℕ) : ℂ) by push_cast; ring,
          add_mul s 1 k, one_mul, pow_add, pow_succ x s]
        field_simp [hcs_p, hcs0]
      · have hlt : N < s * k := not_le.mp hle
        have hlt1 : N < (s + 1) * k :=
          lt_of_lt_of_le hlt (Nat.mul_le_mul_right k (Nat.le_succ s))
        simp [A, pochhammer_neg_nat_eq_zero hlt, pochhammer_neg_nat_eq_zero hlt1]
    rw [Finset.sum_congr rfl hterm, sum_choose_succ_eq r A]
    refine Finset.sum_congr rfl fun s _ => ?_; simp only [A]; ring

/-! ### Section 4: Difference and Differential Formulas for `\mathcal{F}_1^{(1)}` -/

private lemma discreteAppell1_fwdDiff1_one (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (N₁ N₂ k₂ : ℕ) (hk₂ : 0 < k₂) (x y : ℂ) :
    _root_.fwdDiff (1 : ℂ)
        (fun t₁ => discreteAppell1 a b₁ b₂ c t₁ (N₂ : ℂ) 1 k₂ x y) (N₁ : ℂ) =
      (a * b₁ * x / c) *
        discreteAppell1 (a + 1) (b₁ + 1) b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) 1 k₂ x y := by
  have hc0 : c ≠ 0 := nonNegPole_ne_zero hc
  dsimp only [_root_.fwdDiff]
  have hcast : (N₁ : ℂ) + 1 = ((N₁ + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast,
    discreteAppell1_eq_finset_sum a b₁ b₂ c (le_refl (N₁ + 1)) (le_refl N₂) Nat.one_pos hk₂ x y,
    discreteAppell1_eq_finset_sum a b₁ b₂ c (Nat.le_succ N₁) (le_refl N₂) Nat.one_pos hk₂ x y,
    discreteAppell1_eq_finset_sum (a + 1) (b₁ + 1) b₂ (c + 1)
      (le_refl N₁) (le_refl N₂) Nat.one_pos hk₂ x y,
    ← Finset.sum_sub_distrib, Finset.sum_product, Finset.sum_product, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_range_succ']
  have hzero : ∑ n ∈ Finset.range (N₂ + 1),
      (discreteAppell1Term a b₁ b₂ c ((N₁ + 1 : ℕ) : ℂ) (N₂ : ℂ) 1 k₂ x y (0, n) -
       discreteAppell1Term a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) 1 k₂ x y (0, n)) = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_; simp [discreteAppell1Term_def]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [discreteAppell1Term_def, mul_one]
  have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmfac0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnfac0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcmn0 : pochhammer (c + 1) (m + n) ≠ 0 := by
    simpa using pochhammer_ne_zero (nonNegPole_add_nat hc 1) (m + n)
  have hdiff := fwdDiff_neg_one_pow_pochhammer m (N₁ : ℂ)
  rw [← hcast, show m + 1 + n = (m + n) + 1 by omega, pochhammer_succ_left a (m + n),
    pochhammer_succ_left b₁ m, pochhammer_succ_left c (m + n),
    Nat.factorial_succ, Nat.cast_mul, pow_succ x m]
  field_simp [hc0, hm0, hmfac0, hnfac0, hcmn0]
  linear_combination
    (a * pochhammer (a + 1) (m + n) * b₁ * pochhammer (b₁ + 1) m * pochhammer b₂ n *
      pochhammer (-(N₂ : ℂ)) (n * k₂) * x ^ m * x * y ^ n) * hdiff

/-- Iterated forward difference in `t₁` for `\mathcal{F}_1^{(1)}` with `k₁ = 1`. -/
theorem discreteAppell1_fwdDiff1_iter (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N₁ N₂ k₂ : ℕ) (hk₂ : 0 < k₂) (x y : ℂ) :
    (_root_.fwdDiff (1 : ℂ))^[r]
        (fun t₁ => discreteAppell1 a b₁ b₂ c t₁ (N₂ : ℂ) 1 k₂ x y) (N₁ : ℂ) =
      (pochhammer a r * pochhammer b₁ r * x ^ r / pochhammer c r) *
        discreteAppell1 (a + r) (b₁ + r) b₂ (c + r) (N₁ : ℂ) (N₂ : ℂ) 1 k₂ x y := by
  induction r generalizing N₁ with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [_root_.fwdDiff]
    have hcast : (N₁ : ℂ) + 1 = ((N₁ + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast, ih (N₁ + 1), ih N₁, ← mul_sub, ← hcast]
    have h1 := discreteAppell1_fwdDiff1_one (a + r) (b₁ + r) b₂ (c + r)
      (nonNegPole_add_nat hc r) N₁ N₂ k₂ hk₂ x y
    dsimp only [_root_.fwdDiff] at h1
    rw [h1]
    have hcr : pochhammer c r ≠ 0 := pochhammer_ne_zero hc r
    have hcr1 : c + (r : ℂ) ≠ 0 := nonNegPole_add_ne_zero hc r
    rw [pochhammer_succ_right a r, pochhammer_succ_right b₁ r, pochhammer_succ_right c r,
      pow_succ x r, show a + (r : ℂ) + 1 = a + ((r + 1 : ℕ) : ℂ) by push_cast; ring,
      show b₁ + (r : ℂ) + 1 = b₁ + ((r + 1 : ℕ) : ℂ) by push_cast; ring,
      show c + (r : ℂ) + 1 = c + ((r + 1 : ℕ) : ℂ) by push_cast; ring]
    field_simp [hcr, hcr1]

/-- Iterated forward difference in `t₂` for `\mathcal{F}_1^{(1)}` with `k₂ = 1`. -/
theorem discreteAppell1_fwdDiff2_iter (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N₁ N₂ k₁ : ℕ) (hk₁ : 0 < k₁) (x y : ℂ) :
    (_root_.fwdDiff (1 : ℂ))^[r]
        (fun t₂ => discreteAppell1 a b₁ b₂ c (N₁ : ℂ) t₂ k₁ 1 x y) (N₂ : ℂ) =
      (pochhammer a r * pochhammer b₂ r * y ^ r / pochhammer c r) *
        discreteAppell1 (a + r) b₁ (b₂ + r) (c + r) (N₁ : ℂ) (N₂ : ℂ) k₁ 1 x y := by
  have hfun : (fun t₂ => discreteAppell1 a b₁ b₂ c (N₁ : ℂ) t₂ k₁ 1 x y) =
      fun t₂ => discreteAppell1 a b₂ b₁ c t₂ (N₁ : ℂ) 1 k₁ y x :=
    funext fun t₂ => discreteAppell1_swap a b₁ b₂ c (N₁ : ℂ) t₂ k₁ 1 x y
  rw [hfun, discreteAppell1_fwdDiff1_iter a b₂ b₁ c hc r N₂ N₁ k₁ hk₁ y x,
    discreteAppell1_swap (a + r) (b₂ + r) b₁ (c + r) (N₂ : ℂ) (N₁ : ℂ) 1 k₁ y x]

private lemma eulerOp_iter2_quad :
    eulerOp^[2] (fun u : ℂ => 1 + 2 * u + 2 * u ^ 2) (1 / 2 : ℂ) = 3 := by
  have hstep : eulerOp (fun u : ℂ => 1 + 2 * u + 2 * u ^ 2) = fun u => 2 * u + 4 * u ^ 2 := by
    funext u; rw [eulerOp_apply]
    have hd : HasDerivAt (fun u : ℂ => 1 + 2 * u + 2 * u ^ 2) (2 + 4 * u) u := by
      have h1 : HasDerivAt (fun u : ℂ => 1 + 2 * u) (0 + 2 * 1) u :=
        (hasDerivAt_const u (1 : ℂ)).add ((hasDerivAt_id u).const_mul (2 : ℂ))
      have h2 : HasDerivAt (fun u : ℂ => 2 * u ^ 2) (2 * ((2 : ℕ) * u ^ (2 - 1))) u :=
        (hasDerivAt_pow 2 u).const_mul (2 : ℂ)
      convert h1.add h2 using 1; push_cast; ring
    rw [hd.deriv]; ring
  rw [Function.iterate_succ_apply, Function.iterate_one, hstep, eulerOp_apply]
  have hd : HasDerivAt (fun u : ℂ => 2 * u + 4 * u ^ 2) 6 (1 / 2 : ℂ) := by
    have h1 : HasDerivAt (fun u : ℂ => 2 * u) (2 * 1) (1 / 2 : ℂ) :=
      (hasDerivAt_id (1 / 2 : ℂ)).const_mul (2 : ℂ)
    have h2 : HasDerivAt (fun u : ℂ => 4 * u ^ 2) (4 * ((2 : ℕ) * (1 / 2 : ℂ) ^ (2 - 1)))
        (1 / 2 : ℂ) :=
      (hasDerivAt_pow 2 (1 / 2 : ℂ)).const_mul (4 : ℂ)
    convert h1.add h2 using 1; norm_num
  rw [hd.deriv]; norm_num

/-- Counterexample to the literal `(\theta)^r` formula for `\mathcal{F}_1^{(1)}` at
`r = 2`, `a = b₁ = b₂ = c = 1`, `t₁ = 2`, `t₂ = 0`, `k₁ = k₂ = 1`, `x = 1/2`, `y = 0`:
both sides terminate (`t₁ - 2 = 0`), with `\theta^2(1 + 2 u + 2 u^2)|_{u=1/2} = 3 ≠ 1`. -/
theorem discreteAppell1_theta_iter_counterexample :
    eulerOp^[2]
      (fun u => discreteAppell1 1 1 1 1 (2 : ℂ) (0 : ℂ) 1 1 u 0) (1 / 2 : ℂ) ≠
      ((-1 : ℂ) ^ (2 * 1) * pochhammer 1 2 * pochhammer 1 2 *
        pochhammer (-(2 : ℂ)) (2 * 1) * (1 / 2 : ℂ) ^ 2 / pochhammer 1 2) *
        discreteAppell1 (1 + 2) (1 + 2) 1 (1 + 2) ((2 : ℂ) - 2 * 1) (0 : ℂ) 1 1 (1 / 2) 0 := by
  have hf : (fun u => discreteAppell1 1 1 1 1 (2 : ℂ) (0 : ℂ) 1 1 u 0) =
      fun u => 1 + 2 * u + 2 * u ^ 2 := by
    funext u
    have h20 := discreteAppell1_eq_finset_sum 1 1 1 1 (le_refl 2) (le_refl 0)
      Nat.one_pos Nat.one_pos u 0
    simp only [Nat.cast_ofNat, Nat.cast_zero] at h20
    rw [h20, Finset.sum_product]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      discreteAppell1Term_def, pochhammer_succ_right, pochhammer_zero,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, mul_one]
    ring
  have hrhs0 : discreteAppell1 (1 + 2) (1 + 2) 1 (1 + 2)
      ((2 : ℂ) - 2 * 1) (0 : ℂ) 1 1 (1 / 2) 0 = 1 := by
    rw [show (2 : ℂ) - 2 * 1 = 0 by norm_num]
    have h00 := discreteAppell1_eq_finset_sum (1 + 2) (1 + 2) 1 (1 + 2) (le_refl 0) (le_refl 0)
      Nat.one_pos Nat.one_pos (1 / 2) 0
    simp only [Nat.cast_zero] at h00
    rw [h00]; simp [discreteAppell1Term_def]
  rw [hf, eulerOp_iter2_quad, hrhs0]
  simp only [Nat.mul_one, pochhammer_succ_right, pochhammer_zero]; norm_num

/-- Counterexample to the literal `(\phi)^r` formula for `\mathcal{F}_1^{(1)}` at
`r = 2`, `a = b₁ = b₂ = c = 1`, `t₁ = 0`, `t₂ = 2`, `k₁ = k₂ = 1`, `x = 0`, `y = 1/2`. -/
theorem discreteAppell1_phi_iter_counterexample :
    eulerOp^[2]
      (fun v => discreteAppell1 1 1 1 1 (0 : ℂ) (2 : ℂ) 1 1 0 v) (1 / 2 : ℂ) ≠
      ((-1 : ℂ) ^ (2 * 1) * pochhammer 1 2 * pochhammer 1 2 *
        pochhammer (-(2 : ℂ)) (2 * 1) * (1 / 2 : ℂ) ^ 2 / pochhammer 1 2) *
        discreteAppell1 (1 + 2) 1 (1 + 2) (1 + 2) (0 : ℂ) ((2 : ℂ) - 2 * 1) 1 1 0 (1 / 2) := by
  have hfun : (fun v => discreteAppell1 1 1 1 1 (0 : ℂ) (2 : ℂ) 1 1 0 v) =
      fun v => discreteAppell1 1 1 1 1 (2 : ℂ) (0 : ℂ) 1 1 v 0 :=
    funext fun v => discreteAppell1_swap 1 1 1 1 (0 : ℂ) (2 : ℂ) 1 1 0 v
  rw [hfun, discreteAppell1_swap (1 + 2) 1 (1 + 2) (1 + 2) (0 : ℂ) ((2 : ℂ) - 2 * 1) 1 1 0 (1 / 2)]
  exact discreteAppell1_theta_iter_counterexample

/-- Sharp repair of the iterated `x`-derivative formula for `\mathcal{F}_1^{(1)}`:
`(\partial/\partial x)^r` (replacing the misprinted `\theta^r`). -/
theorem discreteAppell1_iteratedDeriv_x (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    iteratedDeriv r
      (fun u => discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * pochhammer a r * pochhammer b₁ r *
        pochhammer (-(N₁ : ℂ)) (r * k₁) / pochhammer c r) *
        discreteAppell1 (a + r) (b₁ + r) b₂ (c + r)
          ((N₁ : ℂ) - (r : ℂ) * (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  simp_rw [discreteAppell1_eq_weighted_box a b₁ b₂ c (Nat.le_add_right N₁ r) (le_refl N₂) hk₁ hk₂]
  rw [weightedAppellSum_iteratedDeriv_x N₁ (N₂ + 1) _ a b₁ b₂ c hc r x y]
  by_cases hle : r * k₁ ≤ N₁
  · set N₁' : ℕ := N₁ - r * k₁
    have hN₁' : (N₁ : ℂ) - (r : ℂ) * (k₁ : ℂ) = (N₁' : ℂ) := by
      rw [Nat.cast_sub hle, Nat.cast_mul]
    have hfac : ∀ S : ℂ, (-1 : ℂ) ^ (r * k₁) * pochhammer a r * pochhammer b₁ r *
        pochhammer (-(N₁ : ℂ)) (r * k₁) / pochhammer c r * S =
        (pochhammer a r * pochhammer b₁ r / pochhammer c r) *
        ((-1 : ℂ) ^ (r * k₁) * pochhammer (-(N₁ : ℂ)) (r * k₁) * S) := fun S => by ring
    rw [hN₁', discreteAppell1_eq_weighted_box (a + r) (b₁ + r) b₂ (c + r)
      (Nat.sub_le _ _) (le_refl N₂) hk₁ hk₂ x y, hfac]
    congr 1; simp only [weightedAppellSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ht : pochhammer (-(N₁ : ℂ)) ((r + p.1) * k₁) =
        pochhammer (-(N₁ : ℂ)) (r * k₁) * pochhammer (-(N₁' : ℂ)) (p.1 * k₁) := by
      rw [add_mul, pochhammer_add]; congr 2; rw [← hN₁', Nat.cast_mul]; ring
    rw [ht, add_mul r p.1 k₁, pow_add]; ring
  · have hlt : N₁ < r * k₁ := not_le.mp hle
    rw [pochhammer_neg_nat_eq_zero hlt, weightedAppellSum]
    simp only [mul_zero, zero_div, zero_mul]
    have hz : ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        pochhammer (a + r) (p.1 + p.2) * pochhammer (b₁ + r) p.1 * pochhammer b₂ p.2 *
          ((-1 : ℂ) ^ ((r + p.1) * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
            pochhammer (-(N₁ : ℂ)) ((r + p.1) * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂)) /
          (pochhammer (c + r) (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hltp : N₁ < (r + p.1) * k₁ :=
        lt_of_lt_of_le hlt (Nat.mul_le_mul_right k₁ (Nat.le_add_right r p.1))
      rw [pochhammer_neg_nat_eq_zero hltp]; ring
    rw [hz, mul_zero]

/-- Sharp repair of the iterated `y`-derivative formula for `\mathcal{F}_1^{(1)}`:
`(\partial/\partial y)^r` (replacing the misprinted `\phi^r`). -/
theorem discreteAppell1_iteratedDeriv_y (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    iteratedDeriv r
      (fun v => discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * pochhammer a r * pochhammer b₂ r *
        pochhammer (-(N₂ : ℂ)) (r * k₂) / pochhammer c r) *
        discreteAppell1 (a + r) b₁ (b₂ + r) (c + r)
          (N₁ : ℂ) ((N₂ : ℂ) - (r : ℂ) * (k₂ : ℂ)) k₁ k₂ x y := by
  have hfun : (fun v => discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v) =
      fun v => discreteAppell1 a b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v x :=
    funext fun v => discreteAppell1_swap a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v
  rw [hfun, discreteAppell1_iteratedDeriv_x a b₂ b₁ c hc r N₂ N₁ k₂ k₁ hk₂ hk₁ y x,
    discreteAppell1_swap (a + r) (b₂ + r) b₁ (c + r)
      ((N₂ : ℂ) - (r : ℂ) * (k₂ : ℂ)) (N₁ : ℂ) k₂ k₁ y x]

/-- Weighted iterated `x`-derivative `x^r (\partial/\partial x)^r \mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_x_pow_iteratedDeriv_x (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    x ^ r * iteratedDeriv r
      (fun u => discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y) x =
      ((-1 : ℂ) ^ (r * k₁) * pochhammer a r * pochhammer b₁ r *
        pochhammer (-(N₁ : ℂ)) (r * k₁) * x ^ r / pochhammer c r) *
        discreteAppell1 (a + r) (b₁ + r) b₂ (c + r)
          ((N₁ : ℂ) - (r : ℂ) * (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  rw [discreteAppell1_iteratedDeriv_x a b₁ b₂ c hc r N₁ N₂ k₁ k₂ hk₁ hk₂ x y]; ring

/-- Weighted iterated `y`-derivative `y^r (\partial/\partial y)^r \mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_y_pow_iteratedDeriv_y (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    y ^ r * iteratedDeriv r
      (fun v => discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v) y =
      ((-1 : ℂ) ^ (r * k₂) * pochhammer a r * pochhammer b₂ r *
        pochhammer (-(N₂ : ℂ)) (r * k₂) * y ^ r / pochhammer c r) *
        discreteAppell1 (a + r) b₁ (b₂ + r) (c + r)
          (N₁ : ℂ) ((N₂ : ℂ) - (r : ℂ) * (k₂ : ℂ)) k₁ k₂ x y := by
  rw [discreteAppell1_iteratedDeriv_y a b₁ b₂ c hc r N₁ N₂ k₁ k₂ hk₁ hk₂ x y]; ring

/-- First-order Euler operator `\theta \mathcal{F}_1^{(1)}` (`r = 1`). -/
theorem discreteAppell1_theta_one (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    eulerOp (fun u => discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y) x =
      ((-1 : ℂ) ^ k₁ * a * b₁ * pochhammer (-(N₁ : ℂ)) k₁ * x / c) *
        discreteAppell1 (a + 1) (b₁ + 1) b₂ (c + 1)
          ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  simpa [eulerOp_apply, iteratedDeriv_one] using
    discreteAppell1_x_pow_iteratedDeriv_x a b₁ b₂ c hc 1 N₁ N₂ k₁ k₂ hk₁ hk₂ x y

/-- First-order Euler operator `\phi \mathcal{F}_1^{(1)}` (`r = 1`). -/
theorem discreteAppell1_phi_one (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    eulerOp (fun v => discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v) y =
      ((-1 : ℂ) ^ k₂ * a * b₂ * pochhammer (-(N₂ : ℂ)) k₂ * y / c) *
        discreteAppell1 (a + 1) b₁ (b₂ + 1) (c + 1)
          (N₁ : ℂ) ((N₂ : ℂ) - (k₂ : ℂ)) k₁ k₂ x y := by
  simpa [eulerOp_apply, iteratedDeriv_one] using
    discreteAppell1_y_pow_iteratedDeriv_y a b₁ b₂ c hc 1 N₁ N₂ k₁ k₂ hk₁ hk₂ x y

/-- Weighted `x`-derivative shifting `b₁ ↦ b₁ + r` in `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_deriv_pow_b1 (a b₁ b₂ c : ℂ)
    (r N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
      (fun u => u ^ (b₁ + (r : ℂ) - 1) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u y) x =
      x ^ (b₁ - 1) * pochhammer b₁ r *
        discreteAppell1 a (b₁ + r) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  simp_rw [discreteAppell1_eq_weighted_box _ _ _ _ (le_refl N₁) (le_refl N₂) hk₁ hk₂]
  exact weightedAppellSum_deriv_pow_b1 _ _ a b₁ b₂ c r hx y

/-- Weighted `y`-derivative shifting `b₂ ↦ b₂ + r` in `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_deriv_pow_b2 (a b₁ b₂ c : ℂ)
    (r N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
      (fun v => v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v) y =
      y ^ (b₂ - 1) * pochhammer b₂ r *
        discreteAppell1 a b₁ (b₂ + r) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  have hfun : (fun v => v ^ (b₂ + (r : ℂ) - 1) *
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x v) =
      fun v => v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppell1 a b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v x :=
    funext fun v => by rw [discreteAppell1_swap]
  rw [hfun, discreteAppell1_deriv_pow_b1 a b₂ b₁ c r N₂ N₁ k₂ k₁ hk₂ hk₁ hy x,
    discreteAppell1_swap a (b₂ + r) b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ y x]

/-- Weighted `x`-derivative shifting `a ↦ a + r` in `\mathcal{F}_1^{(1)}(…, x, x y)`. -/
theorem discreteAppell1_deriv_pow_a_x (a b₁ b₂ c : ℂ)
    (r N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
      (fun u => u ^ (a + (r : ℂ) - 1) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u (u * y)) x =
      x ^ (a - 1) * pochhammer a r *
        discreteAppell1 (a + r) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (x * y) := by
  simp_rw [discreteAppell1_eq_weighted_box _ _ _ _ (le_refl N₁) (le_refl N₂) hk₁ hk₂]
  exact weightedAppellSum_deriv_pow_a_x _ _ a b₁ b₂ c r hx y

/-- Weighted `y`-derivative shifting `a ↦ a + r` in `\mathcal{F}_1^{(1)}(…, x y, y)`. -/
theorem discreteAppell1_deriv_pow_a_y (a b₁ b₂ c : ℂ)
    (r N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
      (fun v => v ^ (a + (r : ℂ) - 1) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x * v) v) y =
      y ^ (a - 1) * pochhammer a r *
        discreteAppell1 (a + r) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x * y) y := by
  have hfun : (fun v => v ^ (a + (r : ℂ) - 1) *
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x * v) v) =
      fun v => v ^ (a + (r : ℂ) - 1) *
        discreteAppell1 a b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v (v * x) :=
    funext fun v => by rw [discreteAppell1_swap, mul_comm x v]
  rw [hfun, discreteAppell1_deriv_pow_a_x a b₂ b₁ c r N₂ N₁ k₂ k₁ hk₂ hk₁ hy x,
    discreteAppell1_swap (a + r) b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ y (y * x), mul_comm y x]

/-- Weighted `x`-derivative shifting `c ↦ c - r` in `\mathcal{F}_1^{(1)}(…, x, x y)`. -/
theorem discreteAppell1_deriv_pow_c_x (a b₁ b₂ c : ℂ)
    (r N₁ N₂ k₁ k₂ : ℕ) (hc : NonNegPole (c - r)) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
      (fun u => u ^ (c - 1) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u (u * y)) x =
      (-1 : ℂ) ^ r * pochhammer (1 - c) r * x ^ (c - (r : ℂ) - 1) *
        discreteAppell1 a b₁ b₂ (c - r) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (x * y) := by
  simp_rw [discreteAppell1_eq_weighted_box _ _ _ _ (le_refl N₁) (le_refl N₂) hk₁ hk₂]
  exact weightedAppellSum_deriv_pow_c_x _ _ a b₁ b₂ c r hc hx y

/-- Weighted `y`-derivative shifting `c ↦ c - r` in `\mathcal{F}_1^{(1)}(…, x y, y)`. -/
theorem discreteAppell1_deriv_pow_c_y (a b₁ b₂ c : ℂ)
    (r N₁ N₂ k₁ k₂ : ℕ) (hc : NonNegPole (c - r)) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
      (fun v => v ^ (c - 1) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x * v) v) y =
      (-1 : ℂ) ^ r * y ^ (c - (r : ℂ) - 1) * pochhammer (1 - c) r *
        discreteAppell1 a b₁ b₂ (c - r) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x * y) y := by
  have hfun : (fun v => v ^ (c - 1) *
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x * v) v) =
      fun v => v ^ (c - 1) *
        discreteAppell1 a b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v (v * x) :=
    funext fun v => by rw [discreteAppell1_swap, mul_comm x v]
  rw [hfun, discreteAppell1_deriv_pow_c_x a b₂ b₁ c r N₂ N₁ k₂ k₁ hc hk₂ hk₁ hy x,
    discreteAppell1_swap a b₂ b₁ (c - r) (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ y (y * x), mul_comm y x]
  ring

/-! ### Section 7.2: Differential Formulas for `\mathcal{F}_1^{(2)}` -/

/-- Counterexample to the literal `(\theta)^r` formula for `\mathcal{F}_1^{(2)}` at
`r = 2`, `a = b₁ = b₂ = c = 1`, `t = 2`, `k = 1`, `x = 1/2`, `y = 0`:
both sides terminate (`t - 2 = 0`), with `\theta^2(1 + 2 u + 2 u^2)|_{u=1/2} = 3 ≠ 1`. -/
theorem discreteAppell2_theta_iter_counterexample :
    eulerOp^[2]
      (fun u => discreteAppell2 1 1 1 1 (2 : ℂ) 1 u 0) (1 / 2 : ℂ) ≠
      ((-1 : ℂ) ^ (2 * 1) * pochhammer 1 2 * pochhammer 1 2 *
        pochhammer (-(2 : ℂ)) (2 * 1) * (1 / 2 : ℂ) ^ 2 / pochhammer 1 2) *
        discreteAppell2 (1 + 2) (1 + 2) 1 (1 + 2) ((2 : ℂ) - 2 * 1) 1 (1 / 2) 0 := by
  have hf : (fun u => discreteAppell2 1 1 1 1 (2 : ℂ) 1 u 0) =
      fun u => 1 + 2 * u + 2 * u ^ 2 := by
    funext u
    have h2 := discreteAppell2_eq_finset_sum 1 1 1 1 (le_refl 2) Nat.one_pos u 0
    simp only [Nat.cast_ofNat] at h2
    rw [h2, Finset.sum_product]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      discreteAppell2Term_def, pochhammer_succ_right, pochhammer_zero,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, mul_zero, mul_one,
      zero_pow (by decide : 2 ≠ 0)]
    ring
  have hrhs0 : discreteAppell2 (1 + 2) (1 + 2) 1 (1 + 2) ((2 : ℂ) - 2 * 1) 1 (1 / 2) 0 = 1 := by
    rw [show (2 : ℂ) - 2 * 1 = 0 by norm_num]
    have h0 := discreteAppell2_eq_finset_sum (1 + 2) (1 + 2) 1 (1 + 2) (le_refl 0)
      Nat.one_pos (1 / 2) 0
    simp only [Nat.cast_zero] at h0
    rw [h0]; simp [discreteAppell2Term_def]
  rw [hf, eulerOp_iter2_quad, hrhs0]
  simp only [Nat.mul_one, pochhammer_succ_right, pochhammer_zero]; norm_num

/-- Counterexample to the literal `(\phi)^r` formula for `\mathcal{F}_1^{(2)}` at
`r = 2`, `a = b₁ = b₂ = c = 1`, `t = 2`, `k = 1`, `x = 0`, `y = 1/2`. -/
theorem discreteAppell2_phi_iter_counterexample :
    eulerOp^[2]
      (fun v => discreteAppell2 1 1 1 1 (2 : ℂ) 1 0 v) (1 / 2 : ℂ) ≠
      ((-1 : ℂ) ^ (2 * 1) * pochhammer 1 2 * pochhammer 1 2 *
        pochhammer (-(2 : ℂ)) (2 * 1) * (1 / 2 : ℂ) ^ 2 / pochhammer 1 2) *
        discreteAppell2 (1 + 2) 1 (1 + 2) (1 + 2) ((2 : ℂ) - 2 * 1) 1 0 (1 / 2) := by
  have hfun : (fun v => discreteAppell2 1 1 1 1 (2 : ℂ) 1 0 v) =
      fun v => discreteAppell2 1 1 1 1 (2 : ℂ) 1 v 0 :=
    funext fun v => discreteAppell2_swap 1 1 1 1 (2 : ℂ) 1 0 v
  rw [hfun, discreteAppell2_swap (1 + 2) 1 (1 + 2) (1 + 2) ((2 : ℂ) - 2 * 1) 1 0 (1 / 2)]
  exact discreteAppell2_theta_iter_counterexample

/-- Sharp repair of the iterated `x`-derivative formula for `\mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_iteratedDeriv_x (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N k : ℕ) (hk : 0 < k) (x y : ℂ) :
    iteratedDeriv r
      (fun u => discreteAppell2 a b₁ b₂ c (N : ℂ) k u y) x =
      ((-1 : ℂ) ^ (r * k) * pochhammer a r * pochhammer b₁ r *
        pochhammer (-(N : ℂ)) (r * k) / pochhammer c r) *
        discreteAppell2 (a + r) (b₁ + r) b₂ (c + r) ((N : ℂ) - (r : ℂ) * (k : ℂ)) k x y := by
  simp_rw [discreteAppell2_eq_weighted_box a b₁ b₂ c (Nat.le_add_right N r) hk]
  rw [weightedAppellSum_iteratedDeriv_x N (N + r + 1) _ a b₁ b₂ c hc r x y]
  by_cases hle : r * k ≤ N
  · set N' : ℕ := N - r * k
    have hN' : (N : ℂ) - (r : ℂ) * (k : ℂ) = (N' : ℂ) := by
      rw [Nat.cast_sub hle, Nat.cast_mul]
    have hfac : ∀ S : ℂ, (-1 : ℂ) ^ (r * k) * pochhammer a r * pochhammer b₁ r *
        pochhammer (-(N : ℂ)) (r * k) / pochhammer c r * S =
        (pochhammer a r * pochhammer b₁ r / pochhammer c r) *
        ((-1 : ℂ) ^ (r * k) * pochhammer (-(N : ℂ)) (r * k) * S) := fun S => by ring
    rw [hN', discreteAppell2_eq_weighted_box (a + r) (b₁ + r) b₂ (c + r)
      (le_trans (Nat.sub_le _ _) (Nat.le_add_right N r)) hk x y, hfac]
    congr 1; simp only [weightedAppellSum]
    have hsub :
        ∑ p ∈ Finset.range (N + r + 1) ×ˢ Finset.range (N + r + 1),
          pochhammer (a + r) (p.1 + p.2) * pochhammer (b₁ + r) p.1 * pochhammer b₂ p.2 *
            ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N' : ℂ)) ((p.1 + p.2) * k)) /
            (pochhammer (c + r) (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
            x ^ p.1 * y ^ p.2 =
        ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + r + 1),
          pochhammer (a + r) (p.1 + p.2) * pochhammer (b₁ + r) p.1 * pochhammer b₂ p.2 *
            ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N' : ℂ)) ((p.1 + p.2) * k)) /
            (pochhammer (c + r) (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
            x ^ p.1 * y ^ p.2 := by
      symm
      refine Finset.sum_subset
        (Finset.product_subset_product_left (Finset.range_mono (by omega))) fun p hp hnot => ?_
      simp only [Finset.mem_product, Finset.mem_range] at hp hnot
      have hltp : N' < (p.1 + p.2) * k := by
        have : N + 1 ≤ (p.1 + p.2) * k :=
          le_trans (by omega) (Nat.le_mul_of_pos_right _ hk)
        omega
      rw [pochhammer_neg_nat_eq_zero hltp]; ring
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmul : (r + p.1 + p.2) * k = r * k + (p.1 + p.2) * k := by ring
    have ht : pochhammer (-(N : ℂ)) ((r + p.1 + p.2) * k) =
        pochhammer (-(N : ℂ)) (r * k) * pochhammer (-(N' : ℂ)) ((p.1 + p.2) * k) := by
      rw [hmul, pochhammer_add]; congr 2; rw [← hN', Nat.cast_mul]; ring
    rw [ht, hmul, pow_add]; ring
  · have hlt : N < r * k := not_le.mp hle
    rw [pochhammer_neg_nat_eq_zero hlt, weightedAppellSum]
    simp only [mul_zero, zero_div, zero_mul]
    have hz : ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + r + 1),
        pochhammer (a + r) (p.1 + p.2) * pochhammer (b₁ + r) p.1 * pochhammer b₂ p.2 *
          ((-1 : ℂ) ^ ((r + p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((r + p.1 + p.2) * k)) /
          (pochhammer (c + r) (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hltp : N < (r + p.1 + p.2) * k :=
        lt_of_lt_of_le hlt (Nat.mul_le_mul_right k (by omega))
      rw [pochhammer_neg_nat_eq_zero hltp]; ring
    rw [hz, mul_zero]

/-- Sharp repair of the iterated `y`-derivative formula for `\mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_iteratedDeriv_y (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N k : ℕ) (hk : 0 < k) (x y : ℂ) :
    iteratedDeriv r
      (fun v => discreteAppell2 a b₁ b₂ c (N : ℂ) k x v) y =
      ((-1 : ℂ) ^ (r * k) * pochhammer a r * pochhammer b₂ r *
        pochhammer (-(N : ℂ)) (r * k) / pochhammer c r) *
        discreteAppell2 (a + r) b₁ (b₂ + r) (c + r) ((N : ℂ) - (r : ℂ) * (k : ℂ)) k x y := by
  have hfun : (fun v => discreteAppell2 a b₁ b₂ c (N : ℂ) k x v) =
      fun v => discreteAppell2 a b₂ b₁ c (N : ℂ) k v x :=
    funext fun v => discreteAppell2_swap a b₁ b₂ c (N : ℂ) k x v
  rw [hfun, discreteAppell2_iteratedDeriv_x a b₂ b₁ c hc r N k hk y x,
    discreteAppell2_swap (a + r) (b₂ + r) b₁ (c + r) ((N : ℂ) - (r : ℂ) * (k : ℂ)) k y x]

/-- Weighted iterated `x`-derivative `x^r (\partial/\partial x)^r \mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_x_pow_iteratedDeriv_x (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N k : ℕ) (hk : 0 < k) (x y : ℂ) :
    x ^ r * iteratedDeriv r
      (fun u => discreteAppell2 a b₁ b₂ c (N : ℂ) k u y) x =
      ((-1 : ℂ) ^ (r * k) * pochhammer a r * pochhammer b₁ r *
        pochhammer (-(N : ℂ)) (r * k) * x ^ r / pochhammer c r) *
        discreteAppell2 (a + r) (b₁ + r) b₂ (c + r) ((N : ℂ) - (r : ℂ) * (k : ℂ)) k x y := by
  rw [discreteAppell2_iteratedDeriv_x a b₁ b₂ c hc r N k hk x y]; ring

/-- Weighted iterated `y`-derivative `y^r (\partial/\partial y)^r \mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_y_pow_iteratedDeriv_y (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N k : ℕ) (hk : 0 < k) (x y : ℂ) :
    y ^ r * iteratedDeriv r
      (fun v => discreteAppell2 a b₁ b₂ c (N : ℂ) k x v) y =
      ((-1 : ℂ) ^ (r * k) * pochhammer a r * pochhammer b₂ r *
        pochhammer (-(N : ℂ)) (r * k) * y ^ r / pochhammer c r) *
        discreteAppell2 (a + r) b₁ (b₂ + r) (c + r) ((N : ℂ) - (r : ℂ) * (k : ℂ)) k x y := by
  rw [discreteAppell2_iteratedDeriv_y a b₁ b₂ c hc r N k hk x y]; ring

/-- First-order Euler operator `\theta \mathcal{F}_1^{(2)}` (`r = 1`). -/
theorem discreteAppell2_theta_one (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (N k : ℕ) (hk : 0 < k) (x y : ℂ) :
    eulerOp (fun u => discreteAppell2 a b₁ b₂ c (N : ℂ) k u y) x =
      ((-1 : ℂ) ^ k * a * b₁ * pochhammer (-(N : ℂ)) k * x / c) *
        discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  simpa [eulerOp_apply, iteratedDeriv_one] using
    discreteAppell2_x_pow_iteratedDeriv_x a b₁ b₂ c hc 1 N k hk x y

/-- First-order Euler operator `\phi \mathcal{F}_1^{(2)}` (`r = 1`). -/
theorem discreteAppell2_phi_one (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (N k : ℕ) (hk : 0 < k) (x y : ℂ) :
    eulerOp (fun v => discreteAppell2 a b₁ b₂ c (N : ℂ) k x v) y =
      ((-1 : ℂ) ^ k * a * b₂ * pochhammer (-(N : ℂ)) k * y / c) *
        discreteAppell2 (a + 1) b₁ (b₂ + 1) (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  simpa [eulerOp_apply, iteratedDeriv_one] using
    discreteAppell2_y_pow_iteratedDeriv_y a b₁ b₂ c hc 1 N k hk x y

/-- Weighted `x`-derivative shifting `b₁ ↦ b₁ + r` in `\mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_deriv_pow_b1 (a b₁ b₂ c : ℂ)
    (r N k : ℕ) (hk : 0 < k) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
      (fun u => u ^ (b₁ + (r : ℂ) - 1) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k u y) x =
      x ^ (b₁ - 1) * pochhammer b₁ r *
        discreteAppell2 a (b₁ + r) b₂ c (N : ℂ) k x y := by
  simp_rw [discreteAppell2_eq_weighted_box _ _ _ _ (le_refl N) hk]
  exact weightedAppellSum_deriv_pow_b1 _ _ a b₁ b₂ c r hx y

/-- Weighted `y`-derivative shifting `b₂ ↦ b₂ + r` in `\mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_deriv_pow_b2 (a b₁ b₂ c : ℂ)
    (r N k : ℕ) (hk : 0 < k) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
      (fun v => v ^ (b₂ + (r : ℂ) - 1) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k x v) y =
      y ^ (b₂ - 1) * pochhammer b₂ r *
        discreteAppell2 a b₁ (b₂ + r) c (N : ℂ) k x y := by
  have hfun : (fun v => v ^ (b₂ + (r : ℂ) - 1) *
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x v) =
      fun v => v ^ (b₂ + (r : ℂ) - 1) * discreteAppell2 a b₂ b₁ c (N : ℂ) k v x :=
    funext fun v => by rw [discreteAppell2_swap]
  rw [hfun, discreteAppell2_deriv_pow_b1 a b₂ b₁ c r N k hk hy x,
    discreteAppell2_swap a (b₂ + r) b₁ c (N : ℂ) k y x]

/-- Weighted `x`-derivative shifting `a ↦ a + r` in `\mathcal{F}_1^{(2)}(…, x, x y)`. -/
theorem discreteAppell2_deriv_pow_a_x (a b₁ b₂ c : ℂ)
    (r N k : ℕ) (hk : 0 < k) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
      (fun u => u ^ (a + (r : ℂ) - 1) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k u (u * y)) x =
      x ^ (a - 1) * pochhammer a r *
        discreteAppell2 (a + r) b₁ b₂ c (N : ℂ) k x (x * y) := by
  simp_rw [discreteAppell2_eq_weighted_box _ _ _ _ (le_refl N) hk]
  exact weightedAppellSum_deriv_pow_a_x _ _ a b₁ b₂ c r hx y

/-- Weighted `y`-derivative shifting `a ↦ a + r` in `\mathcal{F}_1^{(2)}(…, x y, y)`. -/
theorem discreteAppell2_deriv_pow_a_y (a b₁ b₂ c : ℂ)
    (r N k : ℕ) (hk : 0 < k) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
      (fun v => v ^ (a + (r : ℂ) - 1) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k (x * v) v) y =
      y ^ (a - 1) * pochhammer a r *
        discreteAppell2 (a + r) b₁ b₂ c (N : ℂ) k (x * y) y := by
  have hfun : (fun v => v ^ (a + (r : ℂ) - 1) *
      discreteAppell2 a b₁ b₂ c (N : ℂ) k (x * v) v) =
      fun v => v ^ (a + (r : ℂ) - 1) * discreteAppell2 a b₂ b₁ c (N : ℂ) k v (v * x) :=
    funext fun v => by rw [discreteAppell2_swap, mul_comm x v]
  rw [hfun, discreteAppell2_deriv_pow_a_x a b₂ b₁ c r N k hk hy x,
    discreteAppell2_swap (a + r) b₂ b₁ c (N : ℂ) k y (y * x), mul_comm y x]

/-- Weighted `x`-derivative shifting `c ↦ c - r` in `\mathcal{F}_1^{(2)}(…, x, x y)`. -/
theorem discreteAppell2_deriv_pow_c_x (a b₁ b₂ c : ℂ)
    (r N k : ℕ) (hc : NonNegPole (c - r)) (hk : 0 < k)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
      (fun u => u ^ (c - 1) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k u (u * y)) x =
      (-1 : ℂ) ^ r * pochhammer (1 - c) r * x ^ (c - (r : ℂ) - 1) *
        discreteAppell2 a b₁ b₂ (c - r) (N : ℂ) k x (x * y) := by
  simp_rw [discreteAppell2_eq_weighted_box _ _ _ _ (le_refl N) hk]
  exact weightedAppellSum_deriv_pow_c_x _ _ a b₁ b₂ c r hc hx y

/-- Weighted `y`-derivative shifting `c ↦ c - r` in `\mathcal{F}_1^{(2)}(…, x y, y)`. -/
theorem discreteAppell2_deriv_pow_c_y (a b₁ b₂ c : ℂ)
    (r N k : ℕ) (hc : NonNegPole (c - r)) (hk : 0 < k)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
      (fun v => v ^ (c - 1) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k (x * v) v) y =
      (-1 : ℂ) ^ r * y ^ (c - (r : ℂ) - 1) * pochhammer (1 - c) r *
        discreteAppell2 a b₁ b₂ (c - r) (N : ℂ) k (x * y) y := by
  have hfun : (fun v => v ^ (c - 1) *
      discreteAppell2 a b₁ b₂ c (N : ℂ) k (x * v) v) =
      fun v => v ^ (c - 1) * discreteAppell2 a b₂ b₁ c (N : ℂ) k v (v * x) :=
    funext fun v => by rw [discreteAppell2_swap, mul_comm x v]
  rw [hfun, discreteAppell2_deriv_pow_c_x a b₂ b₁ c r N k hc hk hy x,
    discreteAppell2_swap a b₂ b₁ (c - r) (N : ℂ) k y (y * x), mul_comm y x]
  ring

/-! ### Finite and Infinite Summation Formulas -/

private lemma discreteAppell1_add_one_b1 (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    discreteAppell1 a (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y +
        (a * (-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ / c) * x *
          discreteAppell1 (a + 1) (b₁ + 1) b₂ (c + 1)
            ((N₁ : ℂ) - (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y := by
  rw [discreteAppell1_eq_weighted_box a (b₁ + 1) b₂ c (le_refl N₁) (le_refl N₂) hk₁ hk₂ x y,
    discreteAppell1_eq_weighted_box a b₁ b₂ c (le_refl N₁) (le_refl N₂) hk₁ hk₂ x y,
    weightedAppellSum_add_one_b1 N₁ (N₂ + 1) _ a b₁ b₂ c hc x y]
  congr 1
  by_cases hle : k₁ ≤ N₁
  · set N₁' : ℕ := N₁ - k₁
    have hN₁' : (N₁ : ℂ) - (k₁ : ℂ) = (N₁' : ℂ) := by rw [Nat.cast_sub hle]
    have hfac : ∀ S : ℂ, a * (-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ / c * x * S =
        (a * x / c) * ((-1 : ℂ) ^ k₁ * pochhammer (-(N₁ : ℂ)) k₁ * S) := fun S => by ring
    rw [hN₁', discreteAppell1_eq_weighted_box (a + 1) (b₁ + 1) b₂ (c + 1)
      (by omega : N₁' ≤ N₁ - 1) (le_refl N₂) hk₁ hk₂ x y,
      show (N₁ - 1) + 1 = N₁ by omega, hfac]
    congr 1; simp only [weightedAppellSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmul : (p.1 + 1) * k₁ = k₁ + p.1 * k₁ := by ring
    have ht : pochhammer (-(N₁ : ℂ)) ((p.1 + 1) * k₁) =
        pochhammer (-(N₁ : ℂ)) k₁ * pochhammer (-(N₁' : ℂ)) (p.1 * k₁) := by
      rw [hmul, pochhammer_add]; congr 2; rw [← hN₁']; ring
    rw [ht, hmul, pow_add]; ring
  · have hlt : N₁ < k₁ := not_le.mp hle
    rw [pochhammer_neg_nat_eq_zero hlt, weightedAppellSum]
    simp only [mul_zero, zero_div, zero_mul]
    have hz : ∑ p ∈ Finset.range N₁ ×ˢ Finset.range (N₂ + 1),
        pochhammer (a + 1) (p.1 + p.2) * pochhammer (b₁ + 1) p.1 * pochhammer b₂ p.2 *
          ((-1 : ℂ) ^ ((p.1 + 1) * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
            pochhammer (-(N₁ : ℂ)) ((p.1 + 1) * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂)) /
          (pochhammer (c + 1) (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hltp : N₁ < (p.1 + 1) * k₁ :=
        lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left k₁ (Nat.succ_pos p.1))
      rw [pochhammer_neg_nat_eq_zero hltp]; ring
    rw [hz, mul_zero]

/-- Finite binomial summation formula shifting `b₁ ↦ b₁ + r` in `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_finite_sum_b1 (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    discreteAppell1 a (b₁ + r) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (Nat.choose r s : ℂ) *
          (pochhammer a s * (-1 : ℂ) ^ (s * k₁) * pochhammer (-(N₁ : ℂ)) (s * k₁) /
            pochhammer c s) *
          x ^ s *
          discreteAppell1 (a + s) (b₁ + s) b₂ (c + s)
            ((N₁ : ℂ) - (s : ℂ) * (k₁ : ℂ)) (N₂ : ℂ) k₁ k₂ x y :=
  finite_sum_b1_of_step
    (fun a b c t₁ => discreteAppell1 a b b₂ c t₁ (N₂ : ℂ) k₁ k₂ x y) k₁ x
    (fun a b c hc N => discreteAppell1_add_one_b1 a b b₂ c hc N N₂ k₁ k₂ hk₁ hk₂ x y)
    a b₁ c hc r N₁

/-- Finite binomial summation formula shifting `b₂ ↦ b₂ + r` in `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_finite_sum_b2 (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    discreteAppell1 a b₁ (b₂ + r) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      ∑ s ∈ Finset.range (r + 1),
        (Nat.choose r s : ℂ) *
          (pochhammer a s * (-1 : ℂ) ^ (s * k₂) * pochhammer (-(N₂ : ℂ)) (s * k₂) /
            pochhammer c s) *
          y ^ s *
          discreteAppell1 (a + s) b₁ (b₂ + s) (c + s)
            (N₁ : ℂ) ((N₂ : ℂ) - (s : ℂ) * (k₂ : ℂ)) k₁ k₂ x y := by
  rw [discreteAppell1_swap a b₁ (b₂ + r) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y,
    discreteAppell1_finite_sum_b1 a b₂ b₁ c hc r N₂ N₁ k₂ k₁ hk₂ hk₁ y x]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [discreteAppell1_swap (a + s) (b₂ + s) b₁ (c + s)
    ((N₂ : ℂ) - (s : ℂ) * (k₂ : ℂ)) (N₁ : ℂ) k₂ k₁ y x]

/-- Infinite summation formula in `a` for `\mathcal{F}_1^{(1)}` (`‖z‖ < 1`). -/
theorem discreteAppell1_inf_sum_a (a b₁ b₂ c : ℂ)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ => pochhammer a r / (r.factorial : ℂ) * z ^ r *
        discreteAppell1 (a + r) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y)
      ((1 - z) ^ (-a) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x / (1 - z)) (y / (1 - z))) := by
  simp_rw [discreteAppell1_eq_weighted_box _ _ _ _ (le_refl N₁) (le_refl N₂) hk₁ hk₂]
  exact weightedAppellSum_inf_sum_a _ _ a b₁ b₂ c x y hz

/-- `tsum` form of the infinite summation formula in `a` for `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_inf_sum_a_tsum (a b₁ b₂ c : ℂ)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' r : ℕ, pochhammer a r / (r.factorial : ℂ) * z ^ r *
        discreteAppell1 (a + r) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (1 - z) ^ (-a) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x / (1 - z)) (y / (1 - z)) :=
  (discreteAppell1_inf_sum_a a b₁ b₂ c N₁ N₂ k₁ k₂ hk₁ hk₂ x y hz).tsum_eq

/-- Infinite summation formula in `b₁` for `\mathcal{F}_1^{(1)}` (`‖z‖ < 1`). -/
theorem discreteAppell1_inf_sum_b1 (a b₁ b₂ c : ℂ)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ => pochhammer b₁ r / (r.factorial : ℂ) * z ^ r *
        discreteAppell1 a (b₁ + r) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y)
      ((1 - z) ^ (-b₁) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x / (1 - z)) y) := by
  simp_rw [discreteAppell1_eq_weighted_box _ _ _ _ (le_refl N₁) (le_refl N₂) hk₁ hk₂]
  exact weightedAppellSum_inf_sum_b1 _ _ a b₁ b₂ c x y hz

/-- `tsum` form of the infinite summation formula in `b₁` for `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_inf_sum_b1_tsum (a b₁ b₂ c : ℂ)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' r : ℕ, pochhammer b₁ r / (r.factorial : ℂ) * z ^ r *
        discreteAppell1 a (b₁ + r) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (1 - z) ^ (-b₁) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ (x / (1 - z)) y :=
  (discreteAppell1_inf_sum_b1 a b₁ b₂ c N₁ N₂ k₁ k₂ hk₁ hk₂ x y hz).tsum_eq

/-- Infinite summation formula in `b₂` for `\mathcal{F}_1^{(1)}` (`‖z‖ < 1`). -/
theorem discreteAppell1_inf_sum_b2 (a b₁ b₂ c : ℂ)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ => pochhammer b₂ r / (r.factorial : ℂ) * z ^ r *
        discreteAppell1 a b₁ (b₂ + r) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y)
      ((1 - z) ^ (-b₂) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (y / (1 - z))) := by
  have h := discreteAppell1_inf_sum_b1 a b₂ b₁ c N₂ N₁ k₂ k₁ hk₂ hk₁ y x hz
  rw [discreteAppell1_swap a b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ (y / (1 - z)) x] at h
  exact h.congr_fun fun r => by
    rw [discreteAppell1_swap a (b₂ + r) b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ y x]

/-- `tsum` form of the infinite summation formula in `b₂` for `\mathcal{F}_1^{(1)}`. -/
theorem discreteAppell1_inf_sum_b2_tsum (a b₁ b₂ c : ℂ)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' r : ℕ, pochhammer b₂ r / (r.factorial : ℂ) * z ^ r *
        discreteAppell1 a b₁ (b₂ + r) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (1 - z) ^ (-b₂) *
        discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (y / (1 - z)) :=
  (discreteAppell1_inf_sum_b2 a b₁ b₂ c N₁ N₂ k₁ k₂ hk₁ hk₂ x y hz).tsum_eq

private lemma discreteAppell2_add_one_b1 (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (N k : ℕ) (hk : 0 < k) (x y : ℂ) :
    discreteAppell2 a (b₁ + 1) b₂ c (N : ℂ) k x y =
      discreteAppell2 a b₁ b₂ c (N : ℂ) k x y +
        (a * (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k / c) * x *
          discreteAppell2 (a + 1) (b₁ + 1) b₂ (c + 1) ((N : ℂ) - (k : ℂ)) k x y := by
  rw [discreteAppell2_eq_weighted_box a (b₁ + 1) b₂ c (le_refl N) hk x y,
    discreteAppell2_eq_weighted_box a b₁ b₂ c (le_refl N) hk x y,
    weightedAppellSum_add_one_b1 N (N + 1) _ a b₁ b₂ c hc x y]
  congr 1
  by_cases hle : k ≤ N
  · set N' : ℕ := N - k
    have hN' : (N : ℂ) - (k : ℂ) = (N' : ℂ) := by rw [Nat.cast_sub hle]
    have hfac : ∀ S : ℂ, a * (-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k / c * x * S =
        (a * x / c) * ((-1 : ℂ) ^ k * pochhammer (-(N : ℂ)) k * S) := fun S => by ring
    rw [hN', discreteAppell2_eq_weighted_box (a + 1) (b₁ + 1) b₂ (c + 1) (Nat.sub_le N k) hk x y,
      hfac]
    congr 1; simp only [weightedAppellSum]
    have hsub :
        ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
          pochhammer (a + 1) (p.1 + p.2) * pochhammer (b₁ + 1) p.1 * pochhammer b₂ p.2 *
            ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N' : ℂ)) ((p.1 + p.2) * k)) /
            (pochhammer (c + 1) (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
            x ^ p.1 * y ^ p.2 =
        ∑ p ∈ Finset.range N ×ˢ Finset.range (N + 1),
          pochhammer (a + 1) (p.1 + p.2) * pochhammer (b₁ + 1) p.1 * pochhammer b₂ p.2 *
            ((-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N' : ℂ)) ((p.1 + p.2) * k)) /
            (pochhammer (c + 1) (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
            x ^ p.1 * y ^ p.2 := by
      symm
      refine Finset.sum_subset
        (Finset.product_subset_product_left (Finset.range_mono (Nat.le_succ N)))
        fun p hp hnot => ?_
      simp only [Finset.mem_product, Finset.mem_range] at hp hnot
      have hltp : N' < (p.1 + p.2) * k := by
        have : N ≤ (p.1 + p.2) * k := le_trans (by omega) (Nat.le_mul_of_pos_right _ hk)
        omega
      rw [pochhammer_neg_nat_eq_zero hltp]; ring
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmul : (p.1 + 1 + p.2) * k = k + (p.1 + p.2) * k := by ring
    have ht : pochhammer (-(N : ℂ)) ((p.1 + 1 + p.2) * k) =
        pochhammer (-(N : ℂ)) k * pochhammer (-(N' : ℂ)) ((p.1 + p.2) * k) := by
      rw [hmul, pochhammer_add]; congr 2; rw [← hN']; ring
    rw [ht, hmul, pow_add]; ring
  · have hlt : N < k := not_le.mp hle
    rw [pochhammer_neg_nat_eq_zero hlt, weightedAppellSum]
    simp only [mul_zero, zero_div, zero_mul]
    have hz : ∑ p ∈ Finset.range N ×ˢ Finset.range (N + 1),
        pochhammer (a + 1) (p.1 + p.2) * pochhammer (b₁ + 1) p.1 * pochhammer b₂ p.2 *
          ((-1 : ℂ) ^ ((p.1 + 1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + 1 + p.2) * k)) /
          (pochhammer (c + 1) (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hltp : N < (p.1 + 1 + p.2) * k :=
        lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left k (by omega))
      rw [pochhammer_neg_nat_eq_zero hltp]; ring
    rw [hz, mul_zero]

/-- Finite binomial summation formula shifting `b₁ ↦ b₁ + r` in `\mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_finite_sum_b1 (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N k : ℕ) (hk : 0 < k) (x y : ℂ) :
    discreteAppell2 a (b₁ + r) b₂ c (N : ℂ) k x y =
      ∑ s ∈ Finset.range (r + 1),
        (Nat.choose r s : ℂ) *
          (pochhammer a s * (-1 : ℂ) ^ (s * k) * pochhammer (-(N : ℂ)) (s * k) /
            pochhammer c s) *
          x ^ s *
          discreteAppell2 (a + s) (b₁ + s) b₂ (c + s)
            ((N : ℂ) - (s : ℂ) * (k : ℂ)) k x y :=
  finite_sum_b1_of_step
    (fun a b c t => discreteAppell2 a b b₂ c t k x y) k x
    (fun a b c hc N => discreteAppell2_add_one_b1 a b b₂ c hc N k hk x y)
    a b₁ c hc r N

/-- Finite binomial summation formula shifting `b₂ ↦ b₂ + r` in `\mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_finite_sum_b2 (a b₁ b₂ c : ℂ) (hc : NonNegPole c)
    (r N k : ℕ) (hk : 0 < k) (x y : ℂ) :
    discreteAppell2 a b₁ (b₂ + r) c (N : ℂ) k x y =
      ∑ s ∈ Finset.range (r + 1),
        (Nat.choose r s : ℂ) *
          (pochhammer a s * (-1 : ℂ) ^ (s * k) * pochhammer (-(N : ℂ)) (s * k) /
            pochhammer c s) *
          y ^ s *
          discreteAppell2 (a + s) b₁ (b₂ + s) (c + s)
            ((N : ℂ) - (s : ℂ) * (k : ℂ)) k x y := by
  rw [discreteAppell2_swap a b₁ (b₂ + r) c (N : ℂ) k x y,
    discreteAppell2_finite_sum_b1 a b₂ b₁ c hc r N k hk y x]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [discreteAppell2_swap (a + s) (b₂ + s) b₁ (c + s) ((N : ℂ) - (s : ℂ) * (k : ℂ)) k y x]

/-- Infinite summation formula in `a` for `\mathcal{F}_1^{(2)}` (`‖z‖ < 1`). -/
theorem discreteAppell2_inf_sum_a (a b₁ b₂ c : ℂ)
    (N k : ℕ) (hk : 0 < k) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ => pochhammer a r / (r.factorial : ℂ) * z ^ r *
        discreteAppell2 (a + r) b₁ b₂ c (N : ℂ) k x y)
      ((1 - z) ^ (-a) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k (x / (1 - z)) (y / (1 - z))) := by
  simp_rw [discreteAppell2_eq_weighted_box _ _ _ _ (le_refl N) hk]
  exact weightedAppellSum_inf_sum_a _ _ a b₁ b₂ c x y hz

/-- `tsum` form of the infinite summation formula in `a` for `\mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_inf_sum_a_tsum (a b₁ b₂ c : ℂ)
    (N k : ℕ) (hk : 0 < k) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' r : ℕ, pochhammer a r / (r.factorial : ℂ) * z ^ r *
        discreteAppell2 (a + r) b₁ b₂ c (N : ℂ) k x y =
      (1 - z) ^ (-a) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k (x / (1 - z)) (y / (1 - z)) :=
  (discreteAppell2_inf_sum_a a b₁ b₂ c N k hk x y hz).tsum_eq

/-- Infinite summation formula in `b₁` for `\mathcal{F}_1^{(2)}` (`‖z‖ < 1`). -/
theorem discreteAppell2_inf_sum_b1 (a b₁ b₂ c : ℂ)
    (N k : ℕ) (hk : 0 < k) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ => pochhammer b₁ r / (r.factorial : ℂ) * z ^ r *
        discreteAppell2 a (b₁ + r) b₂ c (N : ℂ) k x y)
      ((1 - z) ^ (-b₁) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k (x / (1 - z)) y) := by
  simp_rw [discreteAppell2_eq_weighted_box _ _ _ _ (le_refl N) hk]
  exact weightedAppellSum_inf_sum_b1 _ _ a b₁ b₂ c x y hz

/-- `tsum` form of the infinite summation formula in `b₁` for `\mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_inf_sum_b1_tsum (a b₁ b₂ c : ℂ)
    (N k : ℕ) (hk : 0 < k) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' r : ℕ, pochhammer b₁ r / (r.factorial : ℂ) * z ^ r *
        discreteAppell2 a (b₁ + r) b₂ c (N : ℂ) k x y =
      (1 - z) ^ (-b₁) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k (x / (1 - z)) y :=
  (discreteAppell2_inf_sum_b1 a b₁ b₂ c N k hk x y hz).tsum_eq

/-- Infinite summation formula in `b₂` for `\mathcal{F}_1^{(2)}` (`‖z‖ < 1`). -/
theorem discreteAppell2_inf_sum_b2 (a b₁ b₂ c : ℂ)
    (N k : ℕ) (hk : 0 < k) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun r : ℕ => pochhammer b₂ r / (r.factorial : ℂ) * z ^ r *
        discreteAppell2 a b₁ (b₂ + r) c (N : ℂ) k x y)
      ((1 - z) ^ (-b₂) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k x (y / (1 - z))) := by
  have h := discreteAppell2_inf_sum_b1 a b₂ b₁ c N k hk y x hz
  rw [discreteAppell2_swap a b₂ b₁ c (N : ℂ) k (y / (1 - z)) x] at h
  exact h.congr_fun fun r => by
    rw [discreteAppell2_swap a (b₂ + r) b₁ c (N : ℂ) k y x]

/-- `tsum` form of the infinite summation formula in `b₂` for `\mathcal{F}_1^{(2)}`. -/
theorem discreteAppell2_inf_sum_b2_tsum (a b₁ b₂ c : ℂ)
    (N k : ℕ) (hk : 0 < k) (x y : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' r : ℕ, pochhammer b₂ r / (r.factorial : ℂ) * z ^ r *
        discreteAppell2 a b₁ (b₂ + r) c (N : ℂ) k x y =
      (1 - z) ^ (-b₂) *
        discreteAppell2 a b₁ b₂ c (N : ℂ) k x (y / (1 - z)) :=
  (discreteAppell2_inf_sum_b2 a b₁ b₂ c N k hk x y hz).tsum_eq

end

end Papers.arxiv_2401_05677
