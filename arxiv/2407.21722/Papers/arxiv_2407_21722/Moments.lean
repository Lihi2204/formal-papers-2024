module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "Commutativity and spectral properties for a general class of
   Szasz-Mirakjan-Durrmeyer operators", arXiv:2407.21722, https://arxiv.org/abs/2407.21722.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21722.Derivatives

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Monomial Action, Full Poisson-Sum Moments, and Central Moment Decay for $S_{n,j}$

Explicit action of $\mathcal{D}_j^2$ and $(\mathcal{D}_j^2)^k$ on monomials $e_r(t) = t^r$ and
centered powers $(t - x)^r$, the full Poisson-sum moments $\widetilde{M}_{n,j,r}(x)$ and their
finite expansion in terms of $(\mathcal{D}_j^2)^k e_r$, comparison with $(S_{n,j} e_r)(x)$, and
the $O(n^{-\lfloor (r+1)/2 \rfloor})$ central moment decay bound on $[0, \infty)$.

## Main declarations

* `Papers.arxiv_2407_21722.diffOp2_pow`,
  `Papers.arxiv_2407_21722.iterate_diffOp2_pow`,
  `Papers.arxiv_2407_21722.iterate_diffOp2_sub_pow_eq_zero`: action and vanishing of
  $(\mathcal{D}_j^2)^k$ on monomials and centered powers.
* `Papers.arxiv_2407_21722.fullSzaszMoment`,
  `Papers.arxiv_2407_21722.fullSzaszMoment_eq_poly_sum`,
  `Papers.arxiv_2407_21722.fullSzaszMoment_eq_sum`: full Poisson-sum moments and their finite
  expansion in $(\mathcal{D}_j^2)^k e_r$.
* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_pow_sub_fullSzaszMoment`,
  `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_pow_sub_fullSzaszMoment_isLittleO`: exact
  finite boundary defect and $o(n^{-c})$ decay for $x > 0$.
* `Papers.arxiv_2407_21722.centralMoment_isBigO`,
  `Papers.arxiv_2407_21722.centralMoment_isBigO_rpow`: central moment decay bounds on
  $[0, \infty)$.

## Source correspondence

* Supports `main.tex` Section 5 (Theorem 6, Voronovskaja formula,
  Theorem 7, and `[Snj2, Theorem 25]` at L834–894).

## Formalization Notes

None in this module.
-/

public section

open Asymptotics Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2407_21722

section MonomialMoments

private lemma diffOp2_congr_Ici (j : ℤ) {f g : ℝ → ℝ} (hfg : EqOn f g (Ici 0)) {x : ℝ}
    (hx : 0 ≤ x) : diffOp2 j f x = diffOp2 j g x := by
  rw [diffOp2_apply, diffOp2_apply, derivWithin_congr hfg (hfg hx),
    iteratedDerivWithin_congr hfg hx]

private lemma iterate_diffOp2_congr_Ici (j : ℤ) (k : ℕ) {f g : ℝ → ℝ} (hfg : EqOn f g (Ici 0)) :
    EqOn ((diffOp2 j)^[k] f) ((diffOp2 j)^[k] g) (Ici 0) := by
  induction k generalizing f g with
  | zero => exact hfg
  | succ k ih =>
    intro x hx; rw [iterate_succ_apply, iterate_succ_apply]
    exact ih (fun y hy ↦ diffOp2_congr_Ici j hfg hy) hx

/-- Linearity of $(\mathcal{D}_j^2)^k$ on $[0, \infty)$ over finite linear combinations of smooth
functions. -/
theorem iterate_diffOp2_linear_comb {ι : Type*} (j : ℤ) (k : ℕ) (s : Finset ι)
    (c : ι → ℝ) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) {x : ℝ}
    (hx : 0 ≤ x) :
    (diffOp2 j)^[k] (fun t ↦ ∑ i ∈ s, c i * f i t) x =
      ∑ i ∈ s, c i * (diffOp2 j)^[k] (f i) x := by
  have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ ∑ i ∈ s, c i * f i t) :=
    ContDiff.sum fun i hi ↦ contDiff_const.mul (hf i hi)
  rw [iterate_diffOp2_eq_sum_Ici j k (hsum.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) hx]
  have hterm : ∀ i ∈ s, c i * (diffOp2 j)^[k] (f i) x =
      ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
        (∏ r ∈ Finset.range (k - a), ((k : ℝ) - j - r)) * x ^ a *
        (c i * iteratedDeriv (k + a) (f i) x) := fun i hi ↦ by
    rw [iterate_diffOp2_eq_sum_Ici j k
      ((hf i hi).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      ((hf i hi).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx]; ring
  calc _ = ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
          (∏ r ∈ Finset.range (k - a), ((k : ℝ) - j - r)) * x ^ a *
          ∑ i ∈ s, c i * iteratedDeriv (k + a) (f i) x := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hda : ∀ i ∈ s, ContDiffAt ℝ ((k + a : ℕ) : WithTop ℕ∞) (fun t ↦ c i * f i t) x :=
          fun i hi ↦ contDiffAt_const.mul
            ((hf i hi).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
          (hsum.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx,
          iteratedDeriv_fun_sum hda]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_const_mul_field]
    _ = ∑ i ∈ s, ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
          (∏ r ∈ Finset.range (k - a), ((k : ℝ) - j - r)) * x ^ a *
          (c i * iteratedDeriv (k + a) (f i) x) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ i ∈ s, c i * (diffOp2 j)^[k] (f i) x :=
        Finset.sum_congr rfl fun i hi ↦ (hterm i hi).symm

private lemma iterate_diffOp2_const_mul (j : ℤ) (k : ℕ) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {x : ℝ} (hx : 0 ≤ x) :
    (diffOp2 j)^[k] (fun t ↦ c * f t) x = c * (diffOp2 j)^[k] f x := by
  simpa using iterate_diffOp2_linear_comb j k {()} (fun _ ↦ c) (f := fun _ ↦ f) (fun _ _ ↦ hf) hx

/-- Action of $\mathcal{D}_j^2$ on a monomial $e_r(t) = t^r$ for $x \ge 0$:
$(\mathcal{D}_j^2 e_r)(x) = r(r - j) x^{r - 1}$ (and $0$ when $r = 0$). -/
theorem diffOp2_pow (j : ℤ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    diffOp2 j (fun t : ℝ ↦ t ^ r) x = (r : ℝ) * ((r : ℝ) - j) * x ^ (r - 1) := by
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t ^ r) := contDiff_id.pow r
  have h1 : iteratedDerivWithin 1 (fun t : ℝ ↦ t ^ r) (Ici 0) x = (r : ℝ) * x ^ (r - 1) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hpoly.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx, iteratedDeriv_pow]; simp
  have h2 : iteratedDerivWithin 2 (fun t : ℝ ↦ t ^ r) (Ici 0) x =
      (r : ℝ) * ((r : ℝ) - 1) * x ^ (r - 2) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hpoly.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx, iteratedDeriv_pow]
    rcases r with _ | _ | m <;> [simp; simp; (simp only [Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.add_sub_cancel]; push_cast; ring)]
  rw [diffOp2_apply, ← iteratedDerivWithin_one, h1, h2]
  rcases r with _ | _ | m
  · simp
  · simp
  · rw [show (m + 1 + 1) - 1 = (m + 1 + 1 - 2) + 1 by omega, pow_succ']; push_cast; ring

/-- Iterated action of $\mathcal{D}_j^2$ on a monomial $e_r(t) = t^r$ for $x \ge 0$:
$(\mathcal{D}_j^2)^k e_r(x) = \bigl(\prod_{b=0}^{k-1} (r - b)(r - b - j)\bigr) x^{r - k}$
(which equals $0$ when $k > r$). -/
theorem iterate_diffOp2_pow (j : ℤ) (k r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (diffOp2 j)^[k] (fun t : ℝ ↦ t ^ r) x =
      (∏ b ∈ Finset.range k, ((r : ℝ) - b) * ((r : ℝ) - b - j)) * x ^ (r - k) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    have hcon : EqOn (diffOp2 j (fun t : ℝ ↦ t ^ r))
        (fun t ↦ (r : ℝ) * ((r : ℝ) - j) * t ^ (r - 1)) (Ici 0) :=
      fun y hy ↦ diffOp2_pow j r hy
    rw [iterate_succ_apply, iterate_diffOp2_congr_Ici j k hcon hx,
      iterate_diffOp2_const_mul j k _ (f := fun t : ℝ ↦ t ^ (r - 1))
        (contDiff_id.pow (r - 1)) hx, ih (r - 1), Finset.prod_range_succ']
    rcases r with _ | m
    · simp
    · simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      have hprod : (∏ b ∈ Finset.range k, ((m : ℝ) - b) * ((m : ℝ) - b - j)) =
          ∏ b ∈ Finset.range k, ((m : ℝ) + 1 - (b + 1)) * ((m : ℝ) + 1 - (b + 1) - j) :=
        Finset.prod_congr rfl fun b _ ↦ by ring
      rw [hprod]; ring

/-- Vanishing of $(\mathcal{D}_j^2)^k e_r(x)$ on $[0, \infty)$ when $k > r$. -/
theorem iterate_diffOp2_pow_of_lt (j : ℤ) {k r : ℕ} (hkr : r < k) {x : ℝ} (hx : 0 ≤ x) :
    (diffOp2 j)^[k] (fun t : ℝ ↦ t ^ r) x = 0 := by
  rw [iterate_diffOp2_pow j k r hx,
    Finset.prod_eq_zero (Finset.mem_range.mpr hkr) (by ring), zero_mul]

/-- Vanishing of $(\mathcal{D}_j^2)^k ((t - x)^r)$ at $x \ge 0$ when $2k < r$
(compare Corollary 2). -/
theorem iterate_diffOp2_sub_pow_eq_zero (j : ℤ) {k r : ℕ} (hkr : 2 * k < r) {x : ℝ}
    (hx : 0 ≤ x) : (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ r) x = 0 := by
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (t - x) ^ r) :=
    (contDiff_id.sub contDiff_const).pow r
  rw [iterate_diffOp2_eq_sum_Ici j k (hpoly.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) hx]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hder : iteratedDerivWithin (k + i) (fun t : ℝ ↦ (t - x) ^ r) (Ici 0) x = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hpoly.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx,
      congrFun (iteratedDeriv_comp_sub_const (n := k + i) (f := fun u : ℝ ↦ u ^ r) (s := x)) x,
      iteratedDeriv_pow, sub_self, zero_pow (by omega), mul_zero]
  rw [hder, mul_zero]

/-- Full Poisson-sum polynomial moment:
$\widetilde{M}_{n,j,r}(x) := n^{-r} \sum_{k=0}^\infty s_{n,k}(x) \prod_{a=1}^r (k - j + a)$. -/
noncomputable def fullSzaszMoment (n : ℝ) (j : ℤ) (r : ℕ) (x : ℝ) : ℝ :=
  n ^ (-((r : ℤ))) *
    ∑' k : ℕ, MeasureTheory.szaszBasis n k x * ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a)

/-- Unapplied definition of `fullSzaszMoment`. -/
theorem fullSzaszMoment_def (n : ℝ) (j : ℤ) (r : ℕ) :
    fullSzaszMoment n j r = fun x ↦ n ^ (-((r : ℤ))) *
      ∑' k : ℕ, MeasureTheory.szaszBasis n k x * ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a) := by
  rfl

@[simp, grind =]
theorem fullSzaszMoment_apply (n : ℝ) (j : ℤ) (r : ℕ) (x : ℝ) :
    fullSzaszMoment n j r x = n ^ (-((r : ℤ))) *
      ∑' k : ℕ, MeasureTheory.szaszBasis n k x * ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a) := by
  rfl

private lemma poly_seq_bound (j : ℤ) (r : ℕ) :
    ∃ C ≥ 0, ∀ k : ℕ, |∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a)| ≤ C * ((2 : ℝ) ^ r) ^ k := by
  let B : ℝ := |(-j : ℝ)| + r + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg (-j : ℝ), Nat.cast_nonneg (α := ℝ) r]
  refine ⟨B ^ r, by positivity, fun k ↦ ?_⟩
  have hk2 : (k : ℝ) + B ≤ B * (2 : ℝ) ^ k := by
    have h2k : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    nlinarith
  calc |∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a)|
    _ = ∏ a ∈ Finset.Icc 1 r, |(k : ℝ) - j + a| := Finset.abs_prod _ _
    _ ≤ ∏ _a ∈ Finset.Icc 1 r, ((k : ℝ) + B) := by
        gcongr with a ha
        have har : (a : ℝ) ≤ r := Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2
        have hk0 : |(k : ℝ)| = k := abs_of_nonneg k.cast_nonneg
        have ha0 : |(a : ℝ)| = a := abs_of_nonneg a.cast_nonneg
        rw [show (k : ℝ) - j + a = k + ((-j : ℝ) + a) by ring]
        linarith [abs_add_le (k : ℝ) ((-j : ℝ) + a), abs_add_le (-j : ℝ) a]
    _ = ((k : ℝ) + B) ^ r := by simp
    _ ≤ (B * (2 : ℝ) ^ k) ^ r := pow_le_pow_left₀ (by positivity) hk2 r
    _ = B ^ r * ((2 : ℝ) ^ r) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k r]

private lemma summable_szaszBasis_mul_bound {n ρ C : ℝ} (hn : 0 ≤ n) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, |c k| ≤ C * ρ ^ k) (x : ℝ) :
    Summable fun k : ℕ ↦ MeasureTheory.szaszBasis n k x * c k := by
  refine Summable.of_norm_bounded (((MeasureTheory.summable_szaszBasis (n * ρ) |x|).mul_left
    (C * Real.exp (n * (|x| - x)) * Real.exp (n * (ρ - 1) * |x|)))) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, MeasureTheory.abs_szaszBasis_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_left (hc k) (mul_nonneg (Real.exp_pos _).le
    (MeasureTheory.szaszBasis_nonneg hn (abs_nonneg _) k))).trans_eq ?_
  simp only [MeasureTheory.szaszBasis_apply, mul_pow,
    show Real.exp (-(n * |x|)) = Real.exp (n * (ρ - 1) * |x|) * Real.exp (-(n * ρ * |x|)) by
      rw [← Real.exp_add]; congr 1; ring]
  ring

private lemma abs_szaszBasisZ_le_exp_ball {n x R : ℝ} (hn : 0 ≤ n) (hx : |x| ≤ R) (k : ℤ) :
    |szaszBasisZ n k x| ≤ Real.exp (2 * n * R) * szaszBasisZ n k R := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [szaszBasisZ_of_neg hk]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  simp only [szaszBasisZ_of_natCast, MeasureTheory.szaszBasis_apply, abs_mul, abs_div, abs_pow,
    abs_of_nonneg hn, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (by gcongr : (n * |x|) ^ m / (m.factorial : ℝ) ≤ (n * R) ^ m / _)
    ((Real.exp_le_exp.mpr (by have := (abs_le.mp hx).1; nlinarith)).trans_eq
      (Real.exp_add (2 * n * R) (-(n * R)))) (Real.exp_pos _).le (by positivity)).trans_eq
    (by ring)

private lemma hasDerivAt_szaszBasis_mul_bound {n ρ C : ℝ} (hn : 0 ≤ n) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C) {c : ℕ → ℝ} (hc : ∀ k : ℕ, |c k| ≤ C * ρ ^ k) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑' k : ℕ, MeasureTheory.szaszBasis n k y * c k)
      (∑' k : ℕ, deriv (MeasureTheory.szaszBasis n k) x * c k) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hu : ∀ k : ℕ, |C * ρ ^ k| ≤ C * ρ ^ k := fun k ↦ (abs_of_nonneg (by positivity)).le
  have hsm1 : Summable fun k : ℕ ↦ MeasureTheory.szaszBasis n k R * (C * ρ ^ k) :=
    summable_szaszBasis_mul_bound hn hu R
  have hsm2 : Summable fun k : ℕ ↦ szaszBasisZ n ((k : ℤ) - 1) R * (C * ρ ^ k) := by
    rw [← summable_nat_add_iff 1]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, szaszBasisZ_of_natCast]
    exact summable_szaszBasis_mul_bound hn (C := C * ρ)
      (fun m ↦ by simpa [pow_succ', mul_assoc] using hu (m + 1)) R
  refine hasDerivAt_tsum_of_isPreconnected ((hsm2.add hsm1).mul_left (n * Real.exp (2 * n * R)))
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun k y _ ↦ (((contDiff_szaszBasis n k).differentiable (by simp) y).hasDerivAt).mul_const _)
    (fun k y hy ↦ ?_) (Metric.mem_ball_self hR) (summable_szaszBasis_mul_bound hn hc 0)
    (by simp [R, dist_zero_right, Real.norm_eq_abs])
  have hyR : |y| ≤ R := le_of_lt (by simpa [dist_zero_right, Real.norm_eq_abs] using hy)
  have heq : MeasureTheory.szaszBasis n k = szaszBasisZ n k :=
    funext fun t ↦ (szaszBasisZ_of_natCast n k t).symm
  have hder : deriv (MeasureTheory.szaszBasis n k) y =
      n * (szaszBasisZ n ((k : ℤ) - 1) y - MeasureTheory.szaszBasis n k y) := by
    rw [heq, deriv_szaszBasisZ, szaszBasisZ_of_natCast]
  have hsub : |szaszBasisZ n ((k : ℤ) - 1) y - MeasureTheory.szaszBasis n k y| ≤
      Real.exp (2 * n * R) *
        (szaszBasisZ n ((k : ℤ) - 1) R + MeasureTheory.szaszBasis n k R) := by
    refine (abs_sub _ _).trans ?_; rw [mul_add]
    exact add_le_add (abs_szaszBasisZ_le_exp_ball hn hyR ((k : ℤ) - 1))
      (by simpa [szaszBasisZ_of_natCast] using abs_szaszBasisZ_le_exp_ball hn hyR k)
  rw [Real.norm_eq_abs, abs_mul, hder, abs_mul, abs_of_nonneg hn]
  have hnn : 0 ≤ Real.exp (2 * n * R) *
      (szaszBasisZ n ((k : ℤ) - 1) R + MeasureTheory.szaszBasis n k R) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (szaszBasisZ_nonneg hn hR.le ((k : ℤ) - 1))
      (MeasureTheory.szaszBasis_nonneg hn hR.le k))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hsub hn) (hc k) (abs_nonneg _)
    (mul_nonneg hn hnn)).trans_eq (by ring)

private lemma nat_mul_szaszBasis (n : ℝ) (k : ℕ) (x : ℝ) :
    (k : ℝ) * MeasureTheory.szaszBasis n k x =
      n * x * MeasureTheory.szaszBasis n k x + x * deriv (MeasureTheory.szaszBasis n k) x := by
  have heq : MeasureTheory.szaszBasis n k = szaszBasisZ n k :=
    funext fun t ↦ (szaszBasisZ_of_natCast n k t).symm
  rw [heq, deriv_szaszBasisZ, szaszBasisZ_of_natCast]
  rcases k with _ | m
  · simp; ring
  · rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, szaszBasisZ_of_natCast]
    have hshift := succ_mul_szaszBasis n m x; push_cast at hshift ⊢; linear_combination hshift

private lemma coeff_recurrence (j : ℤ) (r k : ℕ) (hk : 1 ≤ k) :
    (∏ b ∈ Finset.range k, ((r : ℝ) - b) * ((r : ℝ) - b - j)) +
      (k : ℝ) * (2 * (r : ℝ) + 2 - j - k) *
        (∏ b ∈ Finset.range (k - 1), ((r : ℝ) - b) * ((r : ℝ) - b - j)) =
      ∏ b ∈ Finset.range k, (((r + 1 : ℕ) : ℝ) - b) * (((r + 1 : ℕ) : ℝ) - b - j) := by
  let P : ℝ := ∏ b ∈ Finset.range (k - 1), ((r : ℝ) - b) * ((r : ℝ) - b - j)
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hL : (∏ b ∈ Finset.range k, ((r : ℝ) - b) * ((r : ℝ) - b - j)) =
      P * (((r : ℝ) - ((k - 1 : ℕ) : ℝ)) * ((r : ℝ) - ((k - 1 : ℕ) : ℝ) - j)) := by
    conv_lhs => rw [hk1, Finset.prod_range_succ]
  have hR : (∏ b ∈ Finset.range k,
      (((r + 1 : ℕ) : ℝ) - b) * (((r + 1 : ℕ) : ℝ) - b - j)) =
      P * ((((r + 1 : ℕ) : ℝ) - (0 : ℕ)) * (((r + 1 : ℕ) : ℝ) - (0 : ℕ) - j)) := by
    conv_lhs => rw [hk1, Finset.prod_range_succ']
    congr 1; exact Finset.prod_congr rfl fun b _ ↦ by push_cast; ring
  rw [hL, hR, show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub hk, Nat.cast_one]]
  change P * (((r : ℝ) - ((k : ℝ) - 1)) * ((r : ℝ) - ((k : ℝ) - 1) - j)) +
      (k : ℝ) * (2 * (r : ℝ) + 2 - j - k) * P =
    P * ((((r + 1 : ℕ) : ℝ) - (0 : ℕ)) * (((r + 1 : ℕ) : ℝ) - (0 : ℕ) - j))
  push_cast; ring

/-- Polynomial closed form of `fullSzaszMoment n j r x` for $0 < n$ and all $x \in \mathbb{R}$. -/
theorem fullSzaszMoment_eq_poly_sum {n : ℝ} (hn : 0 < n) (j : ℤ) (r : ℕ) (x : ℝ) :
    fullSzaszMoment n j r x = ∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
      (∏ b ∈ Finset.range k, ((r : ℝ) - b) * ((r : ℝ) - b - j)) * x ^ (r - k) := by
  induction r generalizing x with
  | zero => simp [fullSzaszMoment_apply, MeasureTheory.tsum_szaszBasis]
  | succ r ih =>
    let P : ℕ → ℝ := fun k ↦ ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a)
    let cf : ℕ → ℕ → ℝ := fun m k ↦ ∏ b ∈ Finset.range k, ((m : ℝ) - b) * ((m : ℝ) - b - j)
    let Q : ℝ → ℝ := fun y ↦ ∑ k ∈ Finset.range (r + 1),
      (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * cf r k * y ^ (r - k)
    rcases poly_seq_bound j r with ⟨C, hC, hc⟩
    have hP_sum (y : ℝ) : Summable fun k : ℕ ↦ MeasureTheory.szaszBasis n k y * P k :=
      summable_szaszBasis_mul_bound hn.le hc y
    have hd_sum : Summable fun k : ℕ ↦ deriv (MeasureTheory.szaszBasis n k) x * P k := by
      have heq : (fun k : ℕ ↦ deriv (MeasureTheory.szaszBasis n k) x * P k) = fun k : ℕ ↦
          n * (szaszBasisZ n ((k : ℤ) - 1) x - MeasureTheory.szaszBasis n k x) * P k :=
        funext fun k ↦ by
          have hs : MeasureTheory.szaszBasis n k = szaszBasisZ n k :=
            funext fun t ↦ (szaszBasisZ_of_natCast n k t).symm
          rw [hs, deriv_szaszBasisZ, szaszBasisZ_of_natCast]
      have h1 : Summable fun k : ℕ ↦ n * (szaszBasisZ n ((k : ℤ) - 1) x * P k) := by
        rw [← summable_nat_add_iff 1]
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, szaszBasisZ_of_natCast]
        exact (summable_szaszBasis_mul_bound hn.le (C := C * (2 : ℝ) ^ r)
          (fun m ↦ by dsimp [P]; simpa [pow_succ', mul_assoc] using hc (m + 1)) x).mul_left n
      rw [heq]; exact (h1.sub ((hP_sum x).mul_left n)).congr fun k ↦ by ring
    have hM_eq : (fun y ↦ ∑' k : ℕ, MeasureTheory.szaszBasis n k y * P k) =
        fun y ↦ n ^ r * Q y := funext fun y ↦ by
      have hih := ih y; rw [fullSzaszMoment_apply, zpow_neg, zpow_natCast] at hih
      have hn0 : n ^ r ≠ 0 := pow_ne_zero r hn.ne'
      calc ∑' k : ℕ, MeasureTheory.szaszBasis n k y * P k
        _ = n ^ r * ((n ^ r)⁻¹ * ∑' k : ℕ, MeasureTheory.szaszBasis n k y * P k) := by field_simp
        _ = n ^ r * Q y := by rw [hih]
    have hQ_der : HasDerivAt Q (∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ *
        n ^ (-((k : ℤ))) * cf r k * (((r - k : ℕ) : ℝ) * x ^ (r - k - 1))) x :=
      HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_pow (r - k) x).const_mul _).congr_deriv (by ring)
    have hder_eq : (∑' k : ℕ, deriv (MeasureTheory.szaszBasis n k) x * P k) =
        n ^ r * (∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
          cf r k * (((r - k : ℕ) : ℝ) * x ^ (r - k - 1))) :=
      ((hasDerivAt_szaszBasis_mul_bound hn.le (by positivity) hC hc x).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (congrFun hM_eq y).symm)).unique (hQ_der.const_mul (n ^ r))
    have hrec : (∑' k : ℕ, MeasureTheory.szaszBasis n k x *
        (((k : ℝ) - j + ((r + 1 : ℕ) : ℝ)) * P k)) =
        (n * x + ((r + 1 : ℕ) : ℝ) - j) * (n ^ r * Q x) +
          x * (∑' k : ℕ, deriv (MeasureTheory.szaszBasis n k) x * P k) := by
      have hlhs : (fun k : ℕ ↦ MeasureTheory.szaszBasis n k x *
          (((k : ℝ) - j + ((r + 1 : ℕ) : ℝ)) * P k)) =
          fun k ↦ (n * x + ((r + 1 : ℕ) : ℝ) - j) * (MeasureTheory.szaszBasis n k x * P k) +
            x * (deriv (MeasureTheory.szaszBasis n k) x * P k) := funext fun k ↦ by
        linear_combination P k * nat_mul_szaszBasis n k x
      rw [hlhs, ((hP_sum x).mul_left _).tsum_add (hd_sum.mul_left x), tsum_mul_left,
        tsum_mul_left, congrFun hM_eq x]
    have hprod_succ (k : ℕ) : (∏ a ∈ Finset.Icc 1 (r + 1), ((k : ℝ) - j + a)) =
        ((k : ℝ) - j + ((r + 1 : ℕ) : ℝ)) * P k := by
      rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
        ext a; simp [Finset.mem_Icc]; omega, Finset.prod_insert (by simp)]
    have hS1 : x * Q x = ∑ k ∈ Finset.range (r + 1),
        (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * cf r k * x ^ (r + 1 - k) := by
      dsimp [Q]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show r + 1 - k = (r - k) + 1 by have := Finset.mem_range.mp hk; omega, pow_succ]; ring
    have hS2 : (((r + 1 : ℕ) : ℝ) - j) * n⁻¹ * Q x + x * n⁻¹ * (∑ k ∈ Finset.range (r + 1),
        (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * cf r k * (((r - k : ℕ) : ℝ) * x ^ (r - k - 1))) =
        ∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ * n ^ (-(((k + 1 : ℕ) : ℤ))) *
          ((2 * (r : ℝ) + 2 - j - ((k + 1 : ℕ) : ℝ)) * cf r k) * x ^ (r - k) := by
      dsimp [Q]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hz : n⁻¹ * n ^ (-((k : ℤ))) = n ^ (-((k : ℤ) + 1)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hn.ne']; congr 1; ring
      have hz' : n ^ (-((k : ℤ) + 1)) = n ^ (-(((k + 1 : ℕ) : ℤ))) := by
        rw [Nat.cast_add, Nat.cast_one]
      rcases eq_or_lt_of_le hkr with rfl | hlt
      · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, pow_zero, mul_one]
        rw [← hz]; push_cast; ring
      · have hxp : x * x ^ (r - k - 1) = x ^ (r - k) := by
          rw [← pow_succ', show r - k - 1 + 1 = r - k by omega]
        rw [Nat.cast_sub hkr, show (((r + 1 : ℕ) : ℝ) - j) * n⁻¹ *
            ((k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * cf r k * x ^ (r - k)) +
            x * n⁻¹ * ((k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * cf r k *
              (((r : ℝ) - k) * x ^ (r - k - 1))) =
            (k.factorial : ℝ)⁻¹ * (n⁻¹ * n ^ (-((k : ℤ)))) *
              ((2 * (r : ℝ) + 2 - j - ((k + 1 : ℕ) : ℝ)) * cf r k) * x ^ (r - k) +
            (k.factorial : ℝ)⁻¹ * (n⁻¹ * n ^ (-((k : ℤ)))) * ((r : ℝ) - k) * cf r k *
              (x * x ^ (r - k - 1) - x ^ (r - k)) by push_cast; ring,
          hxp, sub_self, mul_zero, add_zero, hz, hz']
    have hsplit_rhs : ∑ k ∈ Finset.range (r + 1 + 1),
        (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * cf (r + 1) k * x ^ (r + 1 - k) =
        x * Q x + ∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ *
          n ^ (-(((k + 1 : ℕ) : ℤ))) * ((2 * (r : ℝ) + 2 - j - ((k + 1 : ℕ) : ℝ)) * cf r k) *
          x ^ (r - k) := by
      have hcr0 : cf r (r + 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self r)) (by ring)
      have hfirst : x ^ (r + 1) + ∑ k ∈ Finset.range (r + 1),
          ((k + 1 : ℕ).factorial : ℝ)⁻¹ * n ^ (-(((k + 1 : ℕ) : ℤ))) * cf r (k + 1) *
            x ^ (r + 1 - (k + 1)) = x * Q x := by
        rw [Finset.sum_range_succ _ r, hcr0, mul_zero, zero_mul, add_zero, hS1,
          Finset.sum_range_succ']
        simp [cf]; ring
      have hT : ∑ k ∈ Finset.range (r + 1),
          ((k + 1 : ℕ).factorial : ℝ)⁻¹ * n ^ (-(((k + 1 : ℕ) : ℤ))) *
            cf (r + 1) (k + 1) * x ^ (r + 1 - (k + 1)) =
          (∑ k ∈ Finset.range (r + 1), ((k + 1 : ℕ).factorial : ℝ)⁻¹ *
            n ^ (-(((k + 1 : ℕ) : ℤ))) * cf r (k + 1) * x ^ (r + 1 - (k + 1))) +
          ∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ * n ^ (-(((k + 1 : ℕ) : ℤ))) *
            ((2 * (r : ℝ) + 2 - j - ((k + 1 : ℕ) : ℝ)) * cf r k) * x ^ (r - k) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrec_k := coeff_recurrence j r (k + 1) (by omega)
        change cf r (k + 1) + ((k + 1 : ℕ) : ℝ) * (2 * (r : ℝ) + 2 - j - ((k + 1 : ℕ) : ℝ)) *
            cf r k = cf (r + 1) (k + 1) at hrec_k
        rw [Nat.succ_sub_succ_eq_sub, ← hrec_k, Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [hk1]
      have h0 : ((0 : ℕ).factorial : ℝ)⁻¹ * n ^ (-((0 : ℕ) : ℤ)) * cf (r + 1) 0 *
          x ^ (r + 1 - 0) = x ^ (r + 1) := by
        simp [cf]
      rw [Finset.sum_range_succ' _ (r + 1), hT, h0]
      linarith [hfirst]
    have hzn : n ^ (-(((r + 1 : ℕ) : ℤ))) * n ^ r = n⁻¹ := by
      rw [zpow_neg, zpow_natCast, pow_succ]; field_simp [hn.ne']
    have hnn : n⁻¹ * n = 1 := inv_mul_cancel₀ hn.ne'
    calc fullSzaszMoment n j (r + 1) x
      _ = (n ^ (-(((r + 1 : ℕ) : ℤ))) * n ^ r) * ((n * x + ((r + 1 : ℕ) : ℝ) - j) * Q x +
            x * (∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
              cf r k * (((r - k : ℕ) : ℝ) * x ^ (r - k - 1)))) := by
          rw [fullSzaszMoment_apply]; simp_rw [hprod_succ]; rw [hrec, hder_eq]; ring
      _ = x * Q x + ((((r + 1 : ℕ) : ℝ) - j) * n⁻¹ * Q x + x * n⁻¹ * (∑ k ∈ Finset.range (r + 1),
            (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * cf r k *
              (((r - k : ℕ) : ℝ) * x ^ (r - k - 1)))) := by
          rw [hzn]; linear_combination Q x * x * hnn
      _ = _ := by rw [hS2, ← hsplit_rhs]

/-- Expansion of `fullSzaszMoment n j r x` in terms of $(\mathcal{D}_j^2)^k e_r(x)$ for
$0 < n$ and $x \ge 0$. -/
theorem fullSzaszMoment_eq_sum {n : ℝ} (hn : 0 < n) (j : ℤ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    fullSzaszMoment n j r x = ∑ k ∈ Finset.range (r + 1),
      (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * (diffOp2 j)^[k] (fun t : ℝ ↦ t ^ r) x := by
  rw [fullSzaszMoment_eq_poly_sum hn j r x]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_diffOp2_pow j k r hx]; ring

private lemma factorial_add_div_factorial (l r : ℕ) :
    ((l + r).factorial : ℝ) / (l.factorial : ℝ) = ∏ a ∈ Finset.Icc 1 r, ((l : ℝ) + a) := by
  induction r with
  | zero => simp [Nat.cast_ne_zero.mpr l.factorial_ne_zero]
  | succ r ih =>
    rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
        ext a; simp [Finset.mem_Icc]; omega,
      Finset.prod_insert (by simp), ← ih, ← add_assoc, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

/-- Exact formula for the difference between `szaszMirakjanDurrmeyer n j e_r x` and
`fullSzaszMoment n j r x` for $0 < n$: it vanishes for $j \le 0$ or $r = 0$, and equals the
finitely many missing basis terms $0 \le k < j$ otherwise. -/
theorem szaszMirakjanDurrmeyer_pow_sub_fullSzaszMoment {n : ℝ} (hn : 0 < n) (j : ℤ) (r : ℕ)
    (x : ℝ) :
    szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ t ^ r) x - fullSzaszMoment n j r x =
      if 1 ≤ j ∧ 1 ≤ r then
        -(n ^ (-((r : ℤ))) * ∑ k ∈ Finset.range j.toNat,
          MeasureTheory.szaszBasis n k x * ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a))
      else 0 := by
  have hint (l : ℕ) : n * ∫ t in Ici (0 : ℝ), MeasureTheory.szaszBasis n l t * t ^ r =
      n ^ (-((r : ℤ))) * ∏ a ∈ Finset.Icc 1 r, ((l : ℝ) + a) := by
    rw [integral_szaszBasis_mul_pow_Ici hn l r, factorial_add_div_factorial l r]
    have hz : n * n ^ (-((r : ℤ) + 1)) = n ^ (-((r : ℤ))) := by
      rw [← zpow_one_add₀ hn.ne']; congr 1; omega
    linear_combination (∏ a ∈ Finset.Icc 1 r, ((l : ℝ) + a)) * hz
  rcases le_or_gt j 0 with hj | hj
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), szaszMirakjanDurrmeyer_of_nonpos hj,
      fullSzaszMoment_apply]
    simp_rw [hint]
    have hj_cast : ((-j).toNat : ℝ) = -j := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hterm (k : ℕ) : MeasureTheory.szaszBasis n k x * (n ^ (-((r : ℤ))) *
        ∏ a ∈ Finset.Icc 1 r, (((k + (-j).toNat : ℕ) : ℝ) + a)) =
        n ^ (-((r : ℤ))) * (MeasureTheory.szaszBasis n k x *
          ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a)) := by
      have hp : (∏ a ∈ Finset.Icc 1 r, (((k + (-j).toNat : ℕ) : ℝ) + a)) =
          ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a) :=
        Finset.prod_congr rfl fun a _ ↦ by push_cast; rw [hj_cast]; ring
      rw [hp]; ring
    simp_rw [hterm, tsum_mul_left, sub_self]
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      simp [szaszMirakjanDurrmeyer_one hn, fullSzaszMoment_apply, MeasureTheory.tsum_szaszBasis]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hj, hr⟩ h), szaszMirakjanDurrmeyer_of_nonneg hj.le,
        zero_pow hr.ne', zero_mul, zero_add, fullSzaszMoment_apply]
      rcases poly_seq_bound j r with ⟨_, _, hc⟩
      have hsum := summable_szaszBasis_mul_bound hn.le hc x
      let S₁ : ℝ := ∑ k ∈ Finset.range j.toNat,
        MeasureTheory.szaszBasis n k x * ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a)
      let S₂ : ℝ := ∑' m : ℕ, MeasureTheory.szaszBasis n (m + j.toNat) x *
        ∏ a ∈ Finset.Icc 1 r, (((m + j.toNat : ℕ) : ℝ) - j + a)
      have hfull : (∑' k : ℕ, MeasureTheory.szaszBasis n k x *
          ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a)) = S₁ + S₂ :=
        (hsum.sum_add_tsum_nat_add j.toNat).symm
      have hj_cast : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj.le
      have hS_eq : (∑' m : ℕ, MeasureTheory.szaszBasis n (j.toNat + m) x *
          (n * ∫ t in Ici (0 : ℝ), MeasureTheory.szaszBasis n m t * t ^ r)) =
          n ^ (-((r : ℤ))) * S₂ := by
        simp_rw [hint, mul_left_comm _ (n ^ (-((r : ℤ))))]; rw [tsum_mul_left]
        refine congrArg (n ^ (-((r : ℤ))) * ·) (tsum_congr fun m ↦ ?_)
        have hp : (∏ a ∈ Finset.Icc 1 r, ((m : ℝ) + a)) =
            ∏ a ∈ Finset.Icc 1 r, (((m + j.toNat : ℕ) : ℝ) - j + a) :=
          Finset.prod_congr rfl fun a _ ↦ by
            simp only [Nat.cast_add, hj_cast, add_sub_cancel_right]
        rw [hp, add_comm j.toNat m]
      rw [hS_eq, hfull]; ring

private lemma szaszBasis_isLittleO_rpow {k : ℕ} {x : ℝ} (hx : 0 < x) (c : ℝ) :
    (fun n : ℝ ↦ MeasureTheory.szaszBasis n k x) =o[atTop] fun n : ℝ ↦ n ^ c := by
  rw [show (fun n : ℝ ↦ MeasureTheory.szaszBasis n k x) =
      fun n ↦ (x ^ k / (k.factorial : ℝ)) * (n ^ k * Real.exp (-x * n)) by
    ext n; rw [MeasureTheory.szaszBasis_apply, mul_pow, neg_mul, mul_comm x n]; ring]
  refine IsLittleO.const_mul_left ?_ _
  refine ((isBigO_refl (fun n : ℝ ↦ n ^ (k : ℝ)) atTop).mul_isLittleO
    (isLittleO_exp_neg_mul_rpow_atTop hx (c - k))).congr'
    (Eventually.of_forall fun n ↦ by simp [Real.rpow_natCast]) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [← Real.rpow_add hn]; congr 1; ring

/-- For $x > 0$, `szaszMirakjanDurrmeyer n j e_r x` agrees with `fullSzaszMoment n j r x` up to
$o(n^{-c})$ for every $c \in \mathbb{R}$. -/
theorem szaszMirakjanDurrmeyer_pow_sub_fullSzaszMoment_isLittleO (j : ℤ) (r : ℕ) {x : ℝ}
    (hx : 0 < x) (c : ℝ) :
    (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ t ^ r) x - fullSzaszMoment n j r x)
      =o[atTop] fun n : ℝ ↦ n ^ (-c) := by
  have heq : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ t ^ r) x -
      fullSzaszMoment n j r x) =ᶠ[atTop] fun n : ℝ ↦
      if 1 ≤ j ∧ 1 ≤ r then -(n ^ (-((r : ℤ))) * ∑ k ∈ Finset.range j.toNat,
        MeasureTheory.szaszBasis n k x * ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a)) else 0 :=
    eventually_gt_atTop (0 : ℝ) |>.mono fun n hn ↦
      szaszMirakjanDurrmeyer_pow_sub_fullSzaszMoment hn j r x
  refine IsLittleO.congr' ?_ heq.symm EventuallyEq.rfl
  by_cases hjr : 1 ≤ j ∧ 1 ≤ r
  · simp only [hjr, and_self, ↓reduceIte]
    refine IsLittleO.neg_left ?_
    have hsum : (fun n : ℝ ↦ ∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k x *
        ∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a)) =o[atTop] fun n : ℝ ↦ n ^ ((r : ℝ) - c) :=
      IsLittleO.fun_sum fun k _ ↦ ((szaszBasis_isLittleO_rpow hx ((r : ℝ) - c)).const_mul_left
        (∏ a ∈ Finset.Icc 1 r, ((k : ℝ) - j + a))).congr (fun _ ↦ mul_comm _ _) (fun _ ↦ rfl)
    refine ((isBigO_refl _ atTop).mul_isLittleO hsum).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    rw [← Real.rpow_intCast n (-((r : ℤ))), ← Real.rpow_add hn]; congr 1; push_cast; ring
  · simp only [hjr, ↓reduceIte]; exact isLittleO_zero _ _

/-- Every polynomial monomial $t \mapsto t^r$ lies in $E_1$ (hence in $E$). -/
theorem pow_mem_expGrowthSubmodule (r : ℕ) :
    (fun t : ℝ ↦ t ^ r) ∈ MeasureTheory.expGrowthSubmodule 1 := by
  refine MeasureTheory.mem_expGrowthSubmodule_iff.mpr
    ((MeasureTheory.hasExpGrowthOnIci_iff 1 _).mpr
      ⟨(continuous_pow r).continuousOn.locallyIntegrableOn measurableSet_Ici,
        (r.factorial : ℝ), by positivity, fun t ht ↦ ?_⟩)
  rw [abs_of_nonneg (pow_nonneg ht r), one_mul, mul_comm (r.factorial : ℝ)]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mp
    (Real.pow_div_factorial_le_exp t ht r)

private lemma sub_pow_eq_sum (x : ℝ) (r : ℕ) :
    (fun t : ℝ ↦ (t - x) ^ r) = fun t ↦ ∑ m ∈ Finset.range (r + 1),
      ((r.choose m : ℝ) * (-x) ^ (r - m)) * t ^ m := by
  ext t; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Every shifted monomial $t \mapsto (t - x)^r$ lies in $E_1$. -/
theorem sub_pow_mem_expGrowthSubmodule (x : ℝ) (r : ℕ) :
    (fun t : ℝ ↦ (t - x) ^ r) ∈ MeasureTheory.expGrowthSubmodule 1 := by
  rw [show (fun t : ℝ ↦ (t - x) ^ r) = ∑ m ∈ Finset.range (r + 1),
    ((r.choose m : ℝ) * (-x) ^ (r - m)) • (fun t : ℝ ↦ t ^ m) by
      ext t; rw [congrFun (sub_pow_eq_sum x r) t]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  exact (MeasureTheory.expGrowthSubmodule 1).sum_mem fun m _ ↦
    (MeasureTheory.expGrowthSubmodule 1).smul_mem _ (pow_mem_expGrowthSubmodule m)

/-- Finite-linear-combination linearity of $S_{n,j}$ on $E_A$ for $0 \le A < n$. -/
theorem szaszMirakjanDurrmeyer_linear_comb {ι : Type*} {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (j : ℤ) (s : Finset ι) (c : ι → ℝ) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, f i ∈ MeasureTheory.expGrowthSubmodule A) (x : ℝ) :
    szaszMirakjanDurrmeyer n j (fun t ↦ ∑ i ∈ s, c i * f i t) x =
      ∑ i ∈ s, c i * szaszMirakjanDurrmeyer n j (f i) x := by
  rw [show (fun t ↦ ∑ i ∈ s, c i * f i t) = ∑ i ∈ s, c i • f i by ext; simp,
    szaszMirakjanDurrmeyer_sum s hA hAn j fun i hi ↦
      (MeasureTheory.expGrowthSubmodule A).smul_mem _ (hf i hi)]
  exact Finset.sum_congr rfl fun i _ ↦ szaszMirakjanDurrmeyer_smul n j (c i) (f i) x

/-- Vanishing of $(\mathcal{D}_j^2)^k ((t - x)^r)$ on $[0, \infty)$ whenever $r < k$. -/
theorem iterate_diffOp2_sub_pow_of_lt (j : ℤ) {k r : ℕ} (hkr : r < k) (x : ℝ) {y : ℝ}
    (hy : 0 ≤ y) : (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ r) y = 0 := by
  rw [sub_pow_eq_sum x r, iterate_diffOp2_linear_comb j k _ _
    (f := fun i t ↦ t ^ i) (fun i _ ↦ contDiff_id.pow i) hy]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [iterate_diffOp2_pow_of_lt j (by have := Finset.mem_range.mp hi; omega) hy, mul_zero]

private lemma zpow_isBigO_zpow {a b : ℤ} (hab : a ≤ b) :
    (fun n : ℝ ↦ n ^ a) =O[atTop] fun n : ℝ ↦ n ^ b := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hn0 _),
    abs_of_pos (zpow_pos hn0 _), ← Real.rpow_intCast, ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le hn (Int.cast_le.mpr hab)

/-- For $x > 0$ and any $c \in \mathbb{R}$, the central moment $(S_{n,j}(t - x)^r)(x)$ agrees
with its finite expansion $\sum_{k=0}^r \frac{1}{k! n^k} (\mathcal{D}_j^2)^k ((t - x)^r)(x)$ up to
$o(n^{-c})$ as $n \to \infty$. -/
theorem centralMoment_sub_full_isLittleO (j : ℤ) (r : ℕ) {x : ℝ} (hx : 0 < x) (c : ℝ) :
    (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ (t - x) ^ r) x -
      ∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
        (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ r) x) =o[atTop] fun n : ℝ ↦ n ^ (-c) := by
  have hcon : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ (t - x) ^ r) x -
      ∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
        (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ r) x) =ᶠ[atTop]
      fun n ↦ ∑ m ∈ Finset.range (r + 1), ((r.choose m : ℝ) * (-x) ^ (r - m)) *
        (szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ t ^ m) x - fullSzaszMoment n j m x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
    have hn0 : 0 < n := zero_lt_one.trans hn
    have hS : szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ (t - x) ^ r) x =
        ∑ m ∈ Finset.range (r + 1), ((r.choose m : ℝ) * (-x) ^ (r - m)) *
          szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ t ^ m) x := by
      rw [sub_pow_eq_sum x r]
      exact szaszMirakjanDurrmeyer_linear_comb zero_le_one hn j _ _
        (fun m _ ↦ pow_mem_expGrowthSubmodule m) x
    have h1 : ∀ m ∈ Finset.range (r + 1), fullSzaszMoment n j m x =
        ∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
          (diffOp2 j)^[k] (fun t : ℝ ↦ t ^ m) x := fun m hm ↦ by
      rw [fullSzaszMoment_eq_sum hn0 j m hx.le]
      exact Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hm; omega))
        fun k _ hk2 ↦ by
          rw [iterate_diffOp2_pow_of_lt j (by simpa using hk2) hx.le, mul_zero]
    have hfull : (∑ m ∈ Finset.range (r + 1), ((r.choose m : ℝ) * (-x) ^ (r - m)) *
        fullSzaszMoment n j m x) = ∑ k ∈ Finset.range (r + 1),
        (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
          (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ r) x := by
      calc _ = ∑ m ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (r + 1),
              (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
                (((r.choose m : ℝ) * (-x) ^ (r - m)) * (diffOp2 j)^[k] (fun t ↦ t ^ m) x) :=
            Finset.sum_congr rfl fun m hm ↦ by
              rw [h1 m hm, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
              ∑ m ∈ Finset.range (r + 1), ((r.choose m : ℝ) * (-x) ^ (r - m)) *
                (diffOp2 j)^[k] (fun t ↦ t ^ m) x := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
        _ = _ := Finset.sum_congr rfl fun k _ ↦ by
            rw [sub_pow_eq_sum x r, iterate_diffOp2_linear_comb j k _ _
              (f := fun m t ↦ t ^ m) (fun m _ ↦ contDiff_id.pow m) hx.le]
    rw [hS, ← hfull, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  refine IsLittleO.congr' ?_ hcon.symm EventuallyEq.rfl
  exact IsLittleO.fun_sum fun m _ ↦
    (szaszMirakjanDurrmeyer_pow_sub_fullSzaszMoment_isLittleO j m hx c).const_mul_left
      ((r.choose m : ℝ) * (-x) ^ (r - m))

/-- Central moment decay bound: for all $j \in \mathbb{Z}$, $r \in \mathbb{N}$, and $x \ge 0$,
$(S_{n,j}(t - x)^r)(x) = O\bigl(n^{-\lfloor (r+1)/2 \rfloor}\bigr)$ as $n \to \infty$. -/
theorem centralMoment_isBigO (j : ℤ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ (t - x) ^ r) x)
      =O[atTop] fun n : ℝ ↦ n ^ (-(((r + 1) / 2 : ℕ) : ℤ)) := by
  let K : ℕ := (r + 1) / 2
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · by_cases hj : 1 ≤ j
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · refine IsBigO.congr' (isBigO_refl _ atTop) ?_ EventuallyEq.rfl
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
        simp [szaszMirakjanDurrmeyer_one hn]
      · have h0 : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ (t - 0) ^ r) 0) = 0 := by
          ext n; simp [szaszMirakjanDurrmeyer_at_zero _ hj, zero_pow hr.ne']
        rw [h0]; exact isBigO_zero _ _
    · have heq : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ (t - 0) ^ r) 0) =ᶠ[atTop]
          fun n : ℝ ↦ ((r.factorial : ℝ)⁻¹ * (diffOp2 j)^[r] (fun t : ℝ ↦ t ^ r) 0) *
            n ^ (-((r : ℤ))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
        have h1 := szaszMirakjanDurrmeyer_pow_sub_fullSzaszMoment hn j r 0
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), sub_eq_zero] at h1
        simp only [sub_zero, h1, fullSzaszMoment_eq_sum hn j r le_rfl]
        rw [Finset.sum_eq_single r]
        · ring
        · intro k hk _; rw [iterate_diffOp2_pow j k r le_rfl,
            zero_pow (by have := Finset.mem_range.mp hk; omega), mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hmem
      exact ((zpow_isBigO_zpow (a := -(r : ℤ)) (b := -(K : ℤ)) (by omega)).const_mul_left
        _).congr' heq.symm EventuallyEq.rfl
  · have hsplit : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ (t - x) ^ r) x -
        ∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
          (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ r) x) =O[atTop]
        fun n : ℝ ↦ n ^ (-((K : ℤ))) := by
      refine (centralMoment_sub_full_isLittleO j r hx_pos (K : ℝ)).isBigO.congr'
        EventuallyEq.rfl ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
      rw [Real.rpow_neg hn.le, Real.rpow_natCast, zpow_neg, zpow_natCast]
    have hfull : (fun n : ℝ ↦ ∑ k ∈ Finset.range (r + 1),
        (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
          (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ r) x) =O[atTop]
        fun n : ℝ ↦ n ^ (-((K : ℤ))) := by
      refine IsBigO.fun_sum fun k _ ↦ ?_
      by_cases hk : 2 * k < r
      · rw [iterate_diffOp2_sub_pow_eq_zero j hk hx]; simp only [mul_zero]; exact isBigO_zero _ _
      · have hK : K ≤ k := by dsimp [K]; omega
        exact ((zpow_isBigO_zpow (a := -(k : ℤ)) (b := -(K : ℤ)) (by omega)).const_mul_left
          ((k.factorial : ℝ)⁻¹ * (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ r) x)).congr
          (fun n ↦ by ring) (fun _ ↦ rfl)
    exact (hsplit.add hfull).congr (fun n ↦ by ring) (fun _ ↦ rfl)

/-- Real-power version of `centralMoment_isBigO`. -/
theorem centralMoment_isBigO_rpow (j : ℤ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ (t - x) ^ r) x)
      =O[atTop] fun n : ℝ ↦ n ^ (-((r + 1) / 2 : ℕ) : ℝ) := by
  refine (centralMoment_isBigO j r hx).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [← Real.rpow_intCast n (-(((r + 1) / 2 : ℕ) : ℤ))]; norm_cast

end MonomialMoments

end Papers.arxiv_2407_21722
