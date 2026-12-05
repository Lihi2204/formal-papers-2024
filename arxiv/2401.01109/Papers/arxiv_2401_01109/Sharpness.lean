module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Övgü Gürel Yılmaz, Sofiya Ostrovska, Mehmet
   Turan, "The impact of the limit $q$-Durrmeyer operator on continuous functions",
   arXiv:2401.01109, https://arxiv.org/abs/2401.01109. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01109.AsymptoticTools
public import Papers.arxiv_2401_01109.Continuation

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Sharpness of Growth Estimates for the Limit $q$-Durrmeyer Operator

This module formalizes the sharpness theorem for the entire-function growth estimates of Gupta's
limit $q$-Durrmeyer operator $D_{\infty, q}$ in Yılmaz, Ostrovska, and Turan (`arXiv:2401.01109`),
proved under standard Lean axioms.

For every $q \in (0, 1)$ and every exponent $\lambda > 1$, setting $\alpha = q^{\lambda - 1} \in
(0, 1)$ and defining the auxiliary sequence
$$s_j = \sum_{k=0}^j \frac{\alpha^k}{(q; q)_{j - k}}, \qquad j \in \mathbb{N},$$
produces a strictly increasing bounded positive sequence so that $\{(q; q)_j s_j\}_{j \ge 0}$
converges as $j \to \infty$. By the Tietze extension theorem applied on the one-point
compactification $\mathbb{N} \cup \{\infty\} \hookrightarrow [0, 1]$ sending $j \mapsto q^j$ and
$\infty \mapsto 0$, there exists a real-valued continuous function $f \in C([0, 1], \mathbb{R})$
interpolating $f(q^j) = (q; q)_j s_j$ for all $j \in \mathbb{N}$. For any continuous function with
these nodal values:

* $\rho(z) = (q z; q)_\infty^{-1} (1 - \alpha q z)^{-1}$ and $g(z) = (1 - \alpha q z)^{-1}$ on the
  open disc $\{z \in \mathbb{C} : \lVert z \rVert < 1 / q\}$,
* the geometric-node divided differences evaluate in closed form to
  $g[1; q; \dots; q^k] = \frac{(\alpha q)^k}{(\alpha q; q)_{k + 1}} \ge (\alpha q)^k > 0$,
* for every $r \ge 0$, the maximum modulus on $\Delta_r$ is attained along the negative real ray,
  $M(r; D_{\infty, q} f) = \mathrm{Re}((D_{\infty, q} f)(-r)) \ge (q; q)_\infty (-\alpha q r;
  q)_\infty$,
* combining with the Zeng--Zhang shift asymptotic estimate yields $C > 0$ such that
  $M(r; D_{\infty, q} f) \ge C r^{-\lambda} (-r; q)_\infty$ for all sufficiently large $r$, proving
  that the upper growth bound $M(r; D_{\infty, q} f) = o(r^{-\lambda} (-r; q)_\infty)$ cannot hold
  for any $\lambda > 1$ uniformly over $C([0, 1])$.

## Main declarations

* `Papers.arxiv_2401_01109.sharpnessSeq`, `Papers.arxiv_2401_01109.sharpnessSeq_def`,
  `Papers.arxiv_2401_01109.sharpnessSeq_zero`, `Papers.arxiv_2401_01109.sharpnessSeq_pos`,
  `Papers.arxiv_2401_01109.strictMono_sharpnessSeq`, `Papers.arxiv_2401_01109.sharpnessSeq_le`,
  `Papers.arxiv_2401_01109.exists_tendsto_qPochhammer_mul_sharpnessSeq`: the sequence $s_j$ and
  its positivity, strict monotonicity, uniform upper bound, and nodal-product convergence.
* `Papers.arxiv_2401_01109.exists_real_continuousMap_eq_at_qPow`: continuous interpolation on
  $[0, 1]$ of any convergent sequence at the geometric nodes $q^j \to 0$.
* `Papers.arxiv_2401_01109.rhoSeries_eq_of_eq_sharpnessSeq`,
  `Papers.arxiv_2401_01109.auxGenFun_eq_of_eq_sharpnessSeq`,
  `Papers.arxiv_2401_01109.auxGenFun_qPow_eq_of_eq_sharpnessSeq`,
  `Papers.arxiv_2401_01109.qDividedDiff_auxGenFun_eq_of_eq_sharpnessSeq`,
  `Papers.arxiv_2401_01109.qDividedDiff_auxGenFun_ge_of_eq_sharpnessSeq`: exact rational
  evaluations and lower bounds for $\rho(z)$, $g(z)$, and $g[1; q; \dots; q^k]$.
* `Papers.arxiv_2401_01109.maxModulus_eq_re_eval_neg_of_eq_sharpnessSeq`,
  `Papers.arxiv_2401_01109.maxModulus_eq_tsum_dividedDiff_of_eq_sharpnessSeq`,
  `Papers.arxiv_2401_01109.maxModulus_ge_qPochhammerInf_of_eq_sharpnessSeq`: negative-axis
  attainment and infinite $q$-Pochhammer lower bound for $M(r; D_{\infty, q} f)$.
* `Papers.arxiv_2401_01109.exists_real_continuousMap_maxModulus_ge`,
  `Papers.arxiv_2401_01109.exists_continuousMap_maxModulus_ge`,
  `Papers.arxiv_2401_01109.exists_continuousMap_not_isLittleO_maxModulus`,
  `Papers.arxiv_2401_01109.sharpness_one_half_two_witness`: sharpness of the growth estimate for
  every $\lambda > 1$ (real and complex forms, non-little-$o$ corollary, and concrete witness at
  $q = 1 / 2$, $\lambda = 2$).

## Source correspondence

Corresponds to `arXiv:2401.01109` (`main.tex`):
* Section 2, Theorem 2.8 (`\label{teocntrd}`): `exists_real_continuousMap_maxModulus_ge`,
  `exists_continuousMap_maxModulus_ge`, `exists_continuousMap_not_isLittleO_maxModulus`,
  `sharpness_one_half_two_witness`.
* Section 4, Proof of Theorem 2.8 (lines 385–420): `sharpnessSeq`, `sharpnessSeq_pos`,
  `strictMono_sharpnessSeq`, `sharpnessSeq_le`, `exists_tendsto_qPochhammer_mul_sharpnessSeq`,
  `exists_real_continuousMap_eq_at_qPow`, `rhoSeries_eq_of_eq_sharpnessSeq`,
  `auxGenFun_eq_of_eq_sharpnessSeq`, `auxGenFun_qPow_eq_of_eq_sharpnessSeq`,
  `qDividedDiff_auxGenFun_eq_of_eq_sharpnessSeq`, `qDividedDiff_auxGenFun_ge_of_eq_sharpnessSeq`,
  `maxModulus_eq_re_eval_neg_of_eq_sharpnessSeq`,
  `maxModulus_eq_tsum_dividedDiff_of_eq_sharpnessSeq`,
  `maxModulus_ge_qPochhammerInf_of_eq_sharpnessSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2401_01109

open scoped Topology

/-! ### 1. The auxiliary sharpness sequence $s_j$ -/

/-- Auxiliary convolution sequence $s_j = \sum_{k=0}^j \frac{\alpha^k}{(q; q)_{j - k}}$ used to
construct continuous functions attaining the critical growth scale of $D_{\infty, q}$. -/
noncomputable def sharpnessSeq (q α : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), α ^ k / TauCeti.qPochhammer q q (j - k)

/-- Definitional formula for `sharpnessSeq`. -/
theorem sharpnessSeq_def (q α : ℝ) (j : ℕ) :
    sharpnessSeq q α j = ∑ k ∈ Finset.range (j + 1), α ^ k / TauCeti.qPochhammer q q (j - k) :=
  rfl

/-- At `j = 0`, `sharpnessSeq q α 0` evaluates to `1`. -/
@[simp, grind =]
theorem sharpnessSeq_zero (q α : ℝ) : sharpnessSeq q α 0 = 1 := by
  simp [sharpnessSeq_def]

private lemma q_norm_lt_one_real {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) : ‖q‖ < 1 := by
  rwa [Real.norm_of_nonneg hq₀.le]

private lemma q_norm_lt_one_complex {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg hq₀.le]; exact hq₁

private lemma qPochhammer_self_succ_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    TauCeti.qPochhammer q q (n + 1) ≤ TauCeti.qPochhammer q q n := by
  rw [TauCeti.qPochhammer_succ]
  have hpos : 0 ≤ TauCeti.qPochhammer q q n :=
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).le
  have hfac : 1 - q * q ^ n ≤ 1 := by linarith [mul_pos hq₀ (pow_pos hq₀ n)]
  exact mul_le_of_le_one_right hpos hfac

/-- Positivity of `sharpnessSeq q α j` for `0 < q < 1`, `0 < α`, and `j : ℕ`. -/
theorem sharpnessSeq_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {α : ℝ} (hα : 0 < α) (j : ℕ) :
    0 < sharpnessSeq q α j := by
  rw [sharpnessSeq_def]
  exact Finset.sum_pos
    (fun k _ ↦ div_pos (pow_pos hα k) (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (j - k)))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ j)⟩

/-- Strict monotonicity of `j ↦ sharpnessSeq q α j` for `0 < q < 1` and `0 < α`, via
$s_{j+1} - s_j = \sum_{k=0}^j \alpha^k ((q; q)_{j+1-k}^{-1} - (q; q)_{j-k}^{-1}) + \alpha^{j+1}
> 0$. -/
theorem strictMono_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {α : ℝ} (hα : 0 < α) :
    StrictMono (sharpnessSeq q α) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [sharpnessSeq_def, sharpnessSeq_def, Finset.sum_range_succ _ (j + 1), Nat.sub_self,
    TauCeti.qPochhammer_zero, div_one]
  have hsum_le :
      ∑ k ∈ Finset.range (j + 1), α ^ k / TauCeti.qPochhammer q q (j - k) ≤
        ∑ k ∈ Finset.range (j + 1), α ^ k / TauCeti.qPochhammer q q (j + 1 - k) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hsub : j + 1 - k = (j - k) + 1 := by omega
    rw [hsub]
    exact div_le_div_of_nonneg_left (pow_nonneg hα.le k)
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le ((j - k) + 1))
      (qPochhammer_self_succ_le hq₀ hq₁ (j - k))
  linarith [pow_pos hα (j + 1)]

/-- Uniform upper bound `sharpnessSeq q α j ≤ ((q; q)_∞ * (1 - α))⁻¹` for `0 < q < 1`,
`0 ≤ α < 1`, and `j : ℕ`. -/
theorem sharpnessSeq_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (j : ℕ) :
    sharpnessSeq q α j ≤ (TauCeti.qPochhammerInf q q * (1 - α))⁻¹ := by
  have hinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos hq₀ hq₁
  rw [sharpnessSeq_def]
  have hterm :
      ∑ k ∈ Finset.range (j + 1), α ^ k / TauCeti.qPochhammer q q (j - k) ≤
        (∑ k ∈ Finset.range (j + 1), α ^ k) / TauCeti.qPochhammerInf q q := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_left (pow_nonneg hα₀ k) hinf_pos
      (qPochhammer_le_qPochhammerInf_self hq₀ hq₁ (j - k))
  have hgeom : ∑ k ∈ Finset.range (j + 1), α ^ k ≤ (1 - α)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hα₀ hα₁]
    exact (summable_geometric_of_lt_one hα₀ hα₁).sum_le_tsum (Finset.range (j + 1))
      fun k _ ↦ pow_nonneg hα₀ k
  calc ∑ k ∈ Finset.range (j + 1), α ^ k / TauCeti.qPochhammer q q (j - k)
      ≤ (∑ k ∈ Finset.range (j + 1), α ^ k) / TauCeti.qPochhammerInf q q := hterm
    _ ≤ (1 - α)⁻¹ / TauCeti.qPochhammerInf q q := div_le_div_of_nonneg_right hgeom hinf_pos.le
    _ = (TauCeti.qPochhammerInf q q * (1 - α))⁻¹ := by rw [div_eq_mul_inv, mul_inv, mul_comm]

/-- Convergence of the nodal target sequence `(q; q)_j * s_j` as `j → ∞` for `0 < q < 1` and
`0 < α < 1`. -/
theorem exists_tendsto_qPochhammer_mul_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ L : ℝ, Filter.Tendsto
      (fun j : ℕ ↦ TauCeti.qPochhammer q q j * sharpnessSeq q α j) Filter.atTop (nhds L) := by
  have hbdd : BddAbove (Set.range (sharpnessSeq q α)) :=
    ⟨(TauCeti.qPochhammerInf q q * (1 - α))⁻¹, by
      rintro _ ⟨j, rfl⟩; exact sharpnessSeq_le hq₀ hq₁ hα₀.le hα₁ j⟩
  have hs_lim : Filter.Tendsto (sharpnessSeq q α) Filter.atTop (nhds (⨆ j, sharpnessSeq q α j)) :=
    tendsto_atTop_ciSup (strictMono_sharpnessSeq hq₀ hq₁ hα₀).monotone hbdd
  have hq_lim : Filter.Tendsto (fun j : ℕ ↦ TauCeti.qPochhammer q q j) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q)) :=
    TauCeti.tendsto_qPochhammer (q_norm_lt_one_real hq₀ hq₁) q
  exact ⟨TauCeti.qPochhammerInf q q * (⨆ j, sharpnessSeq q α j), hq_lim.mul hs_lim⟩

/-! ### 2. Continuous interpolation at geometric nodes $q^j$ -/

/-- Continuous interpolation at the geometric sequence $q^j \in [0, 1]$ (`0 < q < 1`): for every
convergent real sequence $y_j \to L$, there exists a continuous function $f \in C([0, 1],
\mathbb{R})$ satisfying $f(q^j) = y_j$ for all $j \in \mathbb{N}$ and $f(0) = L$. -/
theorem exists_real_continuousMap_eq_at_qPow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {y : ℕ → ℝ} {L : ℝ} (hy : Filter.Tendsto y Filter.atTop (nhds L)) :
    ∃ f : C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ = y j) ∧ f 0 = L := by
  have hnode_lim : Filter.Tendsto
      (fun j : ℕ ↦ (⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ : Set.Icc (0 : ℝ) 1))
      Filter.atTop (nhds (0 : Set.Icc (0 : ℝ) 1)) :=
    tendsto_subtype_rng.mpr (by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁)
  let e : C(OnePoint ℕ, Set.Icc (0 : ℝ) 1) :=
    OnePoint.continuousMapMkNat
      (fun j : ℕ ↦ (⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ : Set.Icc (0 : ℝ) 1)) 0 hnode_lim
  have he_inj : Function.Injective e := by
    intro x₁ x₂ hx
    induction x₁ using OnePoint.rec with
    | infty =>
      induction x₂ using OnePoint.rec with
      | infty => rfl
      | coe j =>
        have hval : (0 : ℝ) = q ^ j := congrArg Subtype.val hx
        exact absurd hval.symm (pow_pos hq₀ j).ne'
    | coe i =>
      induction x₂ using OnePoint.rec with
      | infty =>
        have hval : q ^ i = (0 : ℝ) := congrArg Subtype.val hx
        exact absurd hval (pow_pos hq₀ i).ne'
      | coe j =>
        have hval : q ^ i = q ^ j := congrArg Subtype.val hx
        exact congrArg OnePoint.some ((pow_right_strictAnti₀ hq₀ hq₁).injective hval)
  have he_closed : Topology.IsClosedEmbedding e := e.continuous.isClosedEmbedding he_inj
  let Y : C(OnePoint ℕ, ℝ) := OnePoint.continuousMapMkNat y L hy
  obtain ⟨f, hf⟩ := Y.exists_extension' he_closed
  refine ⟨f, fun j ↦ ?_, ?_⟩
  · exact congr_fun hf (j : OnePoint ℕ)
  · exact congr_fun hf OnePoint.infty

/-! ### 3. Generating-function, divided-difference, and maximum-modulus identities -/

/-- Closed-form evaluation of `rhoSeries q f z` on the open disc `‖z‖ < 1 / q` when
$f(q^j) = (q; q)_j s_j$:
$\rho(z) = (q z; q)_\infty^{-1} (1 - \alpha q z)^{-1}$. -/
theorem rhoSeries_eq_of_eq_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ =
      ((TauCeti.qPochhammer q q j * sharpnessSeq q α j : ℝ) : ℂ))
    {z : ℂ} (hz : ‖z‖ < 1 / q) :
    rhoSeries q f z =
      (TauCeti.qPochhammerInf ((q : ℂ) * z) (q : ℂ))⁻¹ * (1 - ((α * q : ℝ) : ℂ) * z)⁻¹ := by
  have hq : ‖(q : ℂ)‖ < 1 := q_norm_lt_one_complex hq₀ hq₁
  have hqz_real : q * ‖z‖ < 1 := by
    rwa [mul_comm, ← lt_div_iff₀ hq₀]
  have hqz : ‖(q : ℂ) * z‖ < 1 := by
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
  have hαqz : ‖((α * q : ℝ) : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hα₀.le hq₀.le), mul_assoc]
    exact (mul_lt_of_lt_one_right hα₀ hqz_real).trans hα₁
  let u : ℕ → ℂ := fun m ↦ ((q : ℂ) * z) ^ m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m
  let v : ℕ → ℂ := fun k ↦ (((α * q : ℝ) : ℂ) * z) ^ k
  have hu_norm : Summable fun m : ℕ ↦ ‖u m‖ := by
    refine (QCalculus.summable_norm_qBinomial_term 0 hq hqz).congr fun m ↦ ?_
    dsimp only [u]
    rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]
  have hv_norm : Summable fun k : ℕ ↦ ‖v k‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg _) hαqz).congr fun k ↦ ?_
    dsimp only [v]; rw [norm_pow]
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hv_norm hu_norm
  have hu_sum : ∑' m : ℕ, u m = (TauCeti.qPochhammerInf ((q : ℂ) * z) (q : ℂ))⁻¹ := by
    dsimp only [u]
    rw [QCalculus.tsum_inv_qPochhammer_mul_pow hq hqz, one_div]
  have hv_sum : ∑' k : ℕ, v k = (1 - ((α * q : ℝ) : ℂ) * z)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hαqz).tsum_eq
  rw [← hu_sum, ← hv_sum, mul_comm (∑' m : ℕ, u m) (∑' k : ℕ, v k), hcauchy,
    rhoSeries_eq_tsum hq₀ hq₁ f z]
  refine tsum_congr fun j ↦ ?_
  have hqqj : TauCeti.qPochhammer (q : ℂ) (q : ℂ) j ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
  rw [hf j, Complex.ofReal_mul, ofReal_qPochhammer, sharpnessSeq_def, Complex.ofReal_sum]
  have hcancel :
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
          (∑ x ∈ Finset.range (j + 1),
            ((α ^ x / TauCeti.qPochhammer q q (j - x) : ℝ) : ℂ)) *
          (q : ℂ) ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * z ^ j =
        (∑ x ∈ Finset.range (j + 1),
          ((α ^ x / TauCeti.qPochhammer q q (j - x) : ℝ) : ℂ)) * ((q : ℂ) * z) ^ j := by
    rw [mul_pow]; field_simp [hqqj]
  rw [hcancel, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow : ((q : ℂ) * z) ^ j = ((q : ℂ) * z) ^ k * ((q : ℂ) * z) ^ (j - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkj]
  dsimp only [u, v]
  rw [Complex.ofReal_div, Complex.ofReal_pow, ofReal_qPochhammer, Complex.ofReal_mul,
    mul_assoc (α : ℂ) (q : ℂ) z, mul_pow (α : ℂ) ((q : ℂ) * z) k, hpow]
  ring

/-- Closed-form evaluation of `auxGenFun q f z` on the open disc `‖z‖ < 1 / q` when
$f(q^j) = (q; q)_j s_j$: $g(z) = (1 - \alpha q z)^{-1}$. -/
theorem auxGenFun_eq_of_eq_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ =
      ((TauCeti.qPochhammer q q j * sharpnessSeq q α j : ℝ) : ℂ))
    {z : ℂ} (hz : ‖z‖ < 1 / q) :
    auxGenFun q f z = (1 - ((α * q : ℝ) : ℂ) * z)⁻¹ := by
  have hq : ‖(q : ℂ)‖ < 1 := q_norm_lt_one_complex hq₀ hq₁
  have hqz : ‖(q : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq₀.le, mul_comm]
    exact (lt_div_iff₀ hq₀).mp hz
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqz
  rw [auxGenFun_def, rhoSeries_eq_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf hz,
    mul_inv_cancel_left₀ hne]

/-- Nodal evaluation `auxGenFun q f (q ^ j) = (1 - (α * q) * q ^ j)⁻¹` for every `j : ℕ` when
$f(q^j) = (q; q)_j s_j$. -/
theorem auxGenFun_qPow_eq_of_eq_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ =
      ((TauCeti.qPochhammer q q j * sharpnessSeq q α j : ℝ) : ℂ))
    (j : ℕ) :
    auxGenFun q f ((q : ℂ) ^ j) = (1 - ((α * q : ℝ) : ℂ) * (q : ℂ) ^ j)⁻¹ := by
  refine auxGenFun_eq_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf ?_
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
  exact (pow_le_one₀ hq₀.le hq₁.le).trans_lt (one_lt_one_div hq₀ hq₁)

private lemma alpha_mul_q_lt_one {q α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hq₁ : q < 1) :
    α * q < 1 :=
  (mul_le_of_le_one_right hα₀.le hq₁.le).trans_lt hα₁

/-- Exact closed-form evaluation of the geometric-node divided difference
$g[1; q; \dots; q^k] = \frac{(\alpha q)^k}{(\alpha q; q)_{k + 1}}$ when
$f(q^j) = (q; q)_j s_j$. -/
theorem qDividedDiff_auxGenFun_eq_of_eq_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ =
      ((TauCeti.qPochhammer q q j * sharpnessSeq q α j : ℝ) : ℂ))
    (k : ℕ) :
    qDividedDiff q (auxGenFun q f) k =
      (((α * q) ^ k / TauCeti.qPochhammer (α * q) q (k + 1) : ℝ) : ℂ) := by
  set c : ℂ := ((α * q : ℝ) : ℂ) with hc_def
  have hc_real_pos : 0 < α * q := mul_pos hα₀ hq₀
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_real_pos.ne'
  have hcongr :
      FiniteDifference.dividedDiff (Finset.range (k + 1)) (qNode q) (auxGenFun q f) =
        FiniteDifference.dividedDiff (Finset.range (k + 1)) (qNode q)
          (fun t : ℂ ↦ c⁻¹ * (c⁻¹ - t)⁻¹) := by
    refine FiniteDifference.dividedDiff_congr fun j _ ↦ ?_
    rw [qNode_apply, auxGenFun_qPow_eq_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf j]
    change (1 - c * (q : ℂ) ^ j)⁻¹ = c⁻¹ * (c⁻¹ - (q : ℂ) ^ j)⁻¹
    rw [← mul_inv, mul_sub, mul_inv_cancel₀ hc_ne]
  have havoid : ∀ j ∈ Finset.range (k + 1), qNode q j ≠ c⁻¹ := by
    intro j _ hj
    have hmul : c * qNode q j = 1 := by rw [hj, mul_inv_cancel₀ hc_ne]
    rw [qNode_apply, hc_def, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hmul
    have hreal : α * q * q ^ j = 1 := Complex.ofReal_eq_one.mp hmul
    have hlt1 : α * q < 1 := alpha_mul_q_lt_one hα₀ hα₁ hq₁
    have hlt2 : α * q * q ^ j < 1 :=
      (mul_le_of_le_one_right hc_real_pos.le (pow_le_one₀ hq₀.le hq₁.le)).trans_lt hlt1
    exact hlt2.ne hreal
  rw [qDividedDiff_def, hcongr, FiniteDifference.dividedDiff_const_mul,
    FiniteDifference.dividedDiff_inv_sub (injective_qNode hq₀ hq₁).injOn
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ havoid]
  have hprod :
      ∏ j ∈ Finset.range (k + 1), (c⁻¹ - qNode q j)⁻¹ =
        c ^ (k + 1) * (TauCeti.qPochhammer c (q : ℂ) (k + 1))⁻¹ := by
    have hfac : ∀ j ∈ Finset.range (k + 1),
        (c⁻¹ - qNode q j)⁻¹ = c * (1 - c * (q : ℂ) ^ j)⁻¹ := fun j _ ↦ by
      rw [qNode_apply]
      have hsub : c⁻¹ - (q : ℂ) ^ j = c⁻¹ * (1 - c * (q : ℂ) ^ j) := by
        rw [mul_sub, mul_one, inv_mul_cancel_left₀ hc_ne]
      rw [hsub, mul_inv, inv_inv]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_inv_distrib, ← TauCeti.qPochhammer_def]
  rw [hprod, pow_succ' c k, mul_assoc c, inv_mul_cancel_left₀ hc_ne, ← div_eq_mul_inv,
    Complex.ofReal_div, Complex.ofReal_pow, ofReal_qPochhammer]

private lemma qPochhammer_alpha_mul_pos {q α : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hα₀ : 0 < α) (hα₁ : α < 1) (n : ℕ) :
    0 < TauCeti.qPochhammer (α * q) q n :=
  TauCeti.qPochhammer_pos (alpha_mul_q_lt_one hα₀ hα₁ hq₁) hq₀.le hq₁.le n

private lemma qPochhammer_alpha_mul_le_one {q α : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hα₀ : 0 < α) (hα₁ : α < 1) (n : ℕ) :
    TauCeti.qPochhammer (α * q) q n ≤ 1 := by
  have hαq_lt : α * q < 1 := alpha_mul_q_lt_one hα₀ hα₁ hq₁
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_le_one₀ (fun j _ ↦ ?_)
    (fun j _ ↦ by linarith [mul_nonneg (mul_nonneg hα₀.le hq₀.le) (pow_nonneg hq₀.le j)])
  linarith [mul_le_mul hαq_lt.le (pow_le_one₀ hq₀.le hq₁.le) (pow_nonneg hq₀.le j) zero_le_one]

/-- Geometric lower bound `(α * q) ^ k ≤ (qDividedDiff q (auxGenFun q f) k).re` for every `k : ℕ`
when $f(q^j) = (q; q)_j s_j$. -/
theorem qDividedDiff_auxGenFun_ge_of_eq_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ =
      ((TauCeti.qPochhammer q q j * sharpnessSeq q α j : ℝ) : ℂ))
    (k : ℕ) :
    (α * q) ^ k ≤ (qDividedDiff q (auxGenFun q f) k).re := by
  rw [qDividedDiff_auxGenFun_eq_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf k, Complex.ofReal_re]
  exact le_div_self (pow_nonneg (mul_nonneg hα₀.le hq₀.le) k)
    (qPochhammer_alpha_mul_pos hq₀ hq₁ hα₀ hα₁ (k + 1))
    (qPochhammer_alpha_mul_le_one hq₀ hq₁ hα₀ hα₁ (k + 1))

private lemma hasSum_eval_neg_re_of_eq_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ =
      ((TauCeti.qPochhammer q q j * sharpnessSeq q α j : ℝ) : ℂ))
    (r : ℝ) :
    HasSum (fun k : ℕ ↦ q ^ (k * (k - 1) / 2) * (qDividedDiff q (auxGenFun q f) k).re * r ^ k)
      (limitQDurrmeyer q f (-(r : ℂ))).re := by
  have hsum_c := hasSum_limitQDurrmeyer_dividedDiff hq₀ hq₁ f (-(r : ℂ))
  have hsum_re := hsum_c.map Complex.reCLM Complex.reCLM.continuous
  refine hsum_re.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Complex.reCLM_apply]
  rw [qDividedDiff_auxGenFun_eq_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf k]
  set d : ℝ := (α * q) ^ k / TauCeti.qPochhammer (α * q) q (k + 1)
  have hterm :
      (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) * (d : ℂ) * (-(r : ℂ)) ^ k =
        ((q ^ (k * (k - 1) / 2) * d * r ^ k : ℝ) : ℂ) := by
    have hneg : (-(r : ℂ)) ^ k = (-1 : ℂ) ^ k * (r : ℂ) ^ k := neg_pow (r : ℂ) k
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hneg, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
    calc (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) * (d : ℂ) * ((-1 : ℂ) ^ k * (r : ℂ) ^ k)
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((q : ℂ) ^ (k * (k - 1) / 2) * (d : ℂ) * (r : ℂ) ^ k) :=
            by ring
      _ = (q : ℂ) ^ (k * (k - 1) / 2) * (d : ℂ) * (r : ℂ) ^ k := by rw [hsq, one_mul]
  rw [hterm, Complex.ofReal_re, Complex.ofReal_re]

/-- For `0 ≤ r` and any `f ∈ C([0, 1], ℂ)` satisfying $f(q^j) = (q; q)_j s_j$, the maximum modulus
`maxModulus r (limitQDurrmeyer q f)` is attained at `z = -r` and equals the real part
`(limitQDurrmeyer q f (-r)).re`. -/
theorem maxModulus_eq_re_eval_neg_of_eq_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ =
      ((TauCeti.qPochhammer q q j * sharpnessSeq q α j : ℝ) : ℂ))
    {r : ℝ} (hr : 0 ≤ r) :
    maxModulus r (limitQDurrmeyer q f) = (limitQDurrmeyer q f (-(r : ℂ))).re := by
  have hcont : ContinuousOn (limitQDurrmeyer q f) (closedDisc r) :=
    (differentiable_limitQDurrmeyer hq₀ hq₁ f).continuous.continuousOn
  have hhasSum := hasSum_eval_neg_re_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf r
  refine le_antisymm ?_ ?_
  · rw [maxModulus_le_iff hr hcont]
    intro z hz
    rw [mem_closedDisc] at hz
    rw [limitQDurrmeyer_eq_tsum_dividedDiff hq₀ hq₁ f z, ← hhasSum.tsum_eq]
    have hle_term : ∀ k : ℕ,
        ‖(-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) * qDividedDiff q (auxGenFun q f) k * z ^ k‖ ≤
          q ^ (k * (k - 1) / 2) * (qDividedDiff q (auxGenFun q f) k).re * r ^ k := fun k ↦ by
      have hd_pos : 0 < (qDividedDiff q (auxGenFun q f) k).re :=
        (pow_pos (mul_pos hα₀ hq₀) k).trans_le
          (qDividedDiff_auxGenFun_ge_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf k)
      have hd_norm : ‖qDividedDiff q (auxGenFun q f) k‖ =
          (qDividedDiff q (auxGenFun q f) k).re := by
        rw [qDividedDiff_auxGenFun_eq_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf k, Complex.ofReal_re,
          Complex.norm_real]
        rw [qDividedDiff_auxGenFun_eq_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf k,
          Complex.ofReal_re] at hd_pos
        exact Real.norm_of_nonneg hd_pos.le
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le, hd_norm, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k)
        (mul_nonneg (pow_nonneg hq₀.le _) hd_pos.le)
    have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term hhasSum.summable
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum hle_term hhasSum.summable)
  · have hmem : -(r : ℂ) ∈ closedDisc r := by
      rw [mem_closedDisc, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr]
    exact (Complex.re_le_norm _).trans (norm_le_maxModulus hcont hmem)

/-- Positive divided-difference series representation for the maximum modulus when
$f(q^j) = (q; q)_j s_j$ and `0 ≤ r`:
$M(r; D_{\infty, q} f) = \sum_{k=0}^\infty q^{k(k-1)/2} \mathrm{Re}(g[1; q; \dots; q^k]) r^k$. -/
theorem maxModulus_eq_tsum_dividedDiff_of_eq_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ =
      ((TauCeti.qPochhammer q q j * sharpnessSeq q α j : ℝ) : ℂ))
    {r : ℝ} (hr : 0 ≤ r) :
    maxModulus r (limitQDurrmeyer q f) =
      ∑' k : ℕ, q ^ (k * (k - 1) / 2) * (qDividedDiff q (auxGenFun q f) k).re * r ^ k := by
  rw [maxModulus_eq_re_eval_neg_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf hr,
    (hasSum_eval_neg_re_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf r).tsum_eq]

/-- Infinite $q$-Pochhammer lower bound for the maximum modulus when $f(q^j) = (q; q)_j s_j$ and
`0 ≤ r`: `(q; q)_∞ * (-(α * q * r); q)_∞ ≤ maxModulus r (limitQDurrmeyer q f)`. -/
theorem maxModulus_ge_qPochhammerInf_of_eq_sharpnessSeq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ =
      ((TauCeti.qPochhammer q q j * sharpnessSeq q α j : ℝ) : ℂ))
    {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-(α * q * r)) q ≤
      maxModulus r (limitQDurrmeyer q f) := by
  rw [maxModulus_eq_re_eval_neg_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf hr]
  have hq_real : ‖q‖ < 1 := q_norm_lt_one_real hq₀ hq₁
  have heuler := (QCalculus.hasSum_euler_qPochhammerInf hq_real (-(α * q * r))).mul_left
    (TauCeti.qPochhammerInf q q)
  have hmax := hasSum_eval_neg_re_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf r
  refine hasSum_le (fun k ↦ ?_) heuler hmax
  have hqqk_pos : 0 < TauCeti.qPochhammer q q k := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le k
  have hratio_le : TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q k ≤ 1 :=
    (div_le_one hqqk_pos).mpr (qPochhammer_le_qPochhammerInf_self hq₀ hq₁ k)
  have hdiv_ge := qDividedDiff_auxGenFun_ge_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁ f hf k
  have heuler_term :
      TauCeti.qPochhammerInf q q *
          ((-1 : ℝ) ^ k * q ^ k.choose 2 * (-(α * q * r)) ^ k / TauCeti.qPochhammer q q k) =
        (TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q k) *
          (q ^ (k * (k - 1) / 2) * (α * q) ^ k * r ^ k) := by
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [Nat.choose_two_right, neg_pow (α * q * r) k, mul_pow (α * q) r k]
    calc TauCeti.qPochhammerInf q q *
            ((-1 : ℝ) ^ k * q ^ (k * (k - 1) / 2) * ((-1 : ℝ) ^ k * ((α * q) ^ k * r ^ k)) /
              TauCeti.qPochhammer q q k)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            ((TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q k) *
              (q ^ (k * (k - 1) / 2) * (α * q) ^ k * r ^ k)) := by ring
      _ = _ := by rw [hsq, one_mul]
  rw [heuler_term]
  have hbase_nn : 0 ≤ q ^ (k * (k - 1) / 2) * (α * q) ^ k * r ^ k :=
    mul_nonneg (mul_nonneg (pow_nonneg hq₀.le _) (pow_nonneg (mul_nonneg hα₀.le hq₀.le) k))
      (pow_nonneg hr k)
  calc (TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q k) *
          (q ^ (k * (k - 1) / 2) * (α * q) ^ k * r ^ k)
      ≤ 1 * (q ^ (k * (k - 1) / 2) * (α * q) ^ k * r ^ k) :=
        mul_le_mul_of_nonneg_right hratio_le hbase_nn
    _ = q ^ (k * (k - 1) / 2) * (α * q) ^ k * r ^ k := one_mul _
    _ ≤ q ^ (k * (k - 1) / 2) * (qDividedDiff q (auxGenFun q f) k).re * r ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_ge (pow_nonneg hq₀.le _))
          (pow_nonneg hr k)

/-! ### 4. Main sharpness theorems for $C([0, 1])$ -/

/-- Real-valued sharpness theorem for the limit $q$-Durrmeyer operator (`0 < q < 1`): for every
$\lambda > 1$, there exist a real-valued continuous function $f \in C([0, 1], \mathbb{R})$ and a
constant $C > 0$ such that $M(r; D_{\infty, q} f) \ge C r^{-\lambda} (-r; q)_\infty$ for all
sufficiently large $r$. -/
theorem exists_real_continuousMap_maxModulus_ge {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {lam : ℝ} (hlam : 1 < lam) :
    ∃ (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (C : ℝ), 0 < C ∧
      ∀ᶠ r : ℝ in Filter.atTop,
        C * (r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) ≤
          maxModulus r (limitQDurrmeyer q (ofRealContinuousMap f)) := by
  let α : ℝ := q ^ (lam - 1)
  have hα₀ : 0 < α := Real.rpow_pos_of_pos hq₀ (lam - 1)
  have hα₁ : α < 1 := Real.rpow_lt_one hq₀.le hq₁ (sub_pos.mpr hlam)
  have hαq : α * q = q ^ lam := by
    calc α * q = q ^ (lam - 1) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = q ^ (lam - 1 + 1) := (Real.rpow_add hq₀ (lam - 1) 1).symm
      _ = q ^ lam := by rw [sub_add_cancel]
  obtain ⟨L, hL⟩ := exists_tendsto_qPochhammer_mul_sharpnessSeq hq₀ hq₁ hα₀ hα₁
  obtain ⟨f, hf_nodes, -⟩ := exists_real_continuousMap_eq_at_qPow hq₀ hq₁ hL
  have hf_coe : ∀ j : ℕ,
      (ofRealContinuousMap f) ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ =
        ((TauCeti.qPochhammer q q j * sharpnessSeq q α j : ℝ) : ℂ) := fun j ↦ by
    rw [ofRealContinuousMap_apply, hf_nodes j]
  obtain ⟨C₁, hC₁_pos, _, _, hshift⟩ := exists_qPochhammerInf_neg_mul_rpow_bounds hq₀ hq₁ lam
  have hqinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos hq₀ hq₁
  refine ⟨f, TauCeti.qPochhammerInf q q * C₁, mul_pos hqinf_pos hC₁_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hshift] with r hr₁ hr_shift
  have hr₀ : 0 ≤ r := zero_le_one.trans hr₁
  have hr_rpow : r ^ (-lam) * TauCeti.qPochhammerInf (-r) q =
      TauCeti.qPochhammerInf (-r) q / r ^ lam := by
    rw [Real.rpow_neg hr₀, inv_mul_eq_div]
  calc (TauCeti.qPochhammerInf q q * C₁) * (r ^ (-lam) * TauCeti.qPochhammerInf (-r) q)
      = TauCeti.qPochhammerInf q q * (C₁ * (TauCeti.qPochhammerInf (-r) q / r ^ lam)) := by
          rw [hr_rpow, mul_assoc]
    _ ≤ TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-(q ^ lam * r)) q :=
          mul_le_mul_of_nonneg_left hr_shift.1 hqinf_pos.le
    _ = TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-(α * q * r)) q := by rw [hαq]
    _ ≤ maxModulus r (limitQDurrmeyer q (ofRealContinuousMap f)) :=
          maxModulus_ge_qPochhammerInf_of_eq_sharpnessSeq hq₀ hq₁ hα₀ hα₁
            (ofRealContinuousMap f) hf_coe hr₀

/-- Complex-valued sharpness theorem for the limit $q$-Durrmeyer operator (`0 < q < 1`): for every
$\lambda > 1$, there exist $f \in C([0, 1], \mathbb{C})$ and $C > 0$ such that
$M(r; D_{\infty, q} f) \ge C r^{-\lambda} (-r; q)_\infty$ eventually as $r \to \infty$. -/
theorem exists_continuousMap_maxModulus_ge {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {lam : ℝ} (hlam : 1 < lam) :
    ∃ (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (C : ℝ), 0 < C ∧
      ∀ᶠ r : ℝ in Filter.atTop,
        C * (r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) ≤
          maxModulus r (limitQDurrmeyer q f) := by
  obtain ⟨f, C, hC, hf⟩ := exists_real_continuousMap_maxModulus_ge hq₀ hq₁ hlam
  exact ⟨ofRealContinuousMap f, C, hC, hf⟩

/-- Asymptotic non-little-$o$ formulation of sharpness (`0 < q < 1`): for every $\lambda > 1$,
there exists $f \in C([0, 1], \mathbb{C})$ whose image growth $M(r; D_{\infty, q} f)$ fails to be
$o(r^{-\lambda} (-r; q)_\infty)$ as $r \to \infty$. -/
theorem exists_continuousMap_not_isLittleO_maxModulus {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {lam : ℝ} (hlam : 1 < lam) :
    ∃ f : C(Set.Icc (0 : ℝ) 1, ℂ),
      ¬ ((fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
        (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q)) := by
  obtain ⟨f, C, hC, hf_ge⟩ := exists_continuousMap_maxModulus_ge hq₀ hq₁ hlam
  refine ⟨f, fun ho ↦ ?_⟩
  have hev := (Filter.eventually_ge_atTop (1 : ℝ)).and (hf_ge.and (ho.bound (half_pos hC)))
  obtain ⟨r, hr₁, hr_lo, hr_hi⟩ := hev.exists
  have hr_pos : 0 < r := zero_lt_one.trans_le hr₁
  have hscale_pos : 0 < r ^ (-lam) * TauCeti.qPochhammerInf (-r) q :=
    mul_pos (Real.rpow_pos_of_pos hr_pos (-lam)) (qPochhammerInf_neg_pos hq₀ hq₁ hr_pos.le)
  rw [Real.norm_of_nonneg (maxModulus_nonneg r _), Real.norm_of_nonneg hscale_pos.le] at hr_hi
  nlinarith

/-! ### 5. Concrete witness -/

/-- Concrete witness for the sharpness theorem at $q = 1 / 2$ and $\lambda = 2$. -/
theorem sharpness_one_half_two_witness :
    ∃ (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (C : ℝ), 0 < C ∧
      ∀ᶠ r : ℝ in Filter.atTop,
        C * (r ^ (-(2 : ℝ)) * TauCeti.qPochhammerInf (-r) (1 / 2)) ≤
          maxModulus r (limitQDurrmeyer (1 / 2) (ofRealContinuousMap f)) :=
  exists_real_continuousMap_maxModulus_ge (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2401_01109
