module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganbileg Bat-Ochir, Khongorzul Dorjgotov,
   Uuganbayar Zunderiya, "Solutions of time fractional anomalous diffusion equations with
   coefficients depending on both time and space variables", arXiv:2405.07285 (arXiv:2405.07285v1),
   https://arxiv.org/abs/2405.07285v1, DOI: https://doi.org/10.1007/s13540-026-00565-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.WrightOperators

/-!
# Generalized Wright Convergence, Conjugate Symmetry, and Operator Shifts

Establishes under standard Lean axioms the power-series convergence, entire/disk analyticity, and
real-axis conjugate-permutation symmetry of `Complex.foxWright` and `Real.foxWright`, the
Mittag-Leffler and ${}_0\Psi_1$ Wright reductions, and the Riemann–Liouville fractional derivative
and Euler differential operator shift identities for generalized Wright series in Bat-Ochir,
Dorjgotov, and Zunderiya (`arXiv:2405.07285v1`).

## Main declarations

* `Papers.arxiv_2405_07285.foxWright_abs_summable`,
  `Papers.arxiv_2405_07285.foxWright_entire`,
  `Papers.arxiv_2405_07285.real_foxWright_abs_summable_and_smooth`,
  `Papers.arxiv_2405_07285.foxWright_abs_summable_of_delta_eq_neg_one`,
  `Papers.arxiv_2405_07285.foxWright_analyticOnNhd_ball_of_delta_eq_neg_one`,
  `Papers.arxiv_2405_07285.real_foxWright_abs_summable_of_delta_eq_neg_one`,
  `Papers.arxiv_2405_07285.conj_foxWrightCoeff_ofReal`,
  `Papers.arxiv_2405_07285.conj_foxWright_ofReal`,
  `Papers.arxiv_2405_07285.conj_foxWright_eq_self_of_conj_perm`,
  `Papers.arxiv_2405_07285.im_foxWright_eq_zero_of_conj_perm`,
  `Papers.arxiv_2405_07285.ofReal_re_foxWright_of_conj_perm`: convergence, analyticity, and
  real-axis conjugate-permutation symmetry of `Complex.foxWright` and `Real.foxWright`.
* `Papers.arxiv_2405_07285.mittagLeffler_eq_foxWright`,
  `Papers.arxiv_2405_07285.real_mittagLeffler_eq_foxWright`,
  `Papers.arxiv_2405_07285.foxWright_zero_one_eq_wright`,
  `Papers.arxiv_2405_07285.real_foxWright_zero_one_eq_wright`,
  `Papers.arxiv_2405_07285.foxWright_zero_one_eq_inv_Gamma_add_series`,
  `Papers.arxiv_2405_07285.real_foxWright_zero_one_eq_inv_Gamma_add_series`,
  `Papers.arxiv_2405_07285.foxWright_zero_one_eq_pos_index_series_of_inv_Gamma_eq_zero`,
  `Papers.arxiv_2405_07285.foxWright_zero_one_ne_pos_index_series_counterexample`: Mittag-Leffler
  and ${}_0\Psi_1$ Wright reductions and the $k = 0$ origin-term counterexample.
* `Papers.arxiv_2405_07285.foxWright_rlDeriv_shift`,
  `Papers.arxiv_2405_07285.real_foxWright_rlDeriv_shift`,
  `Papers.arxiv_2405_07285.foxWright_euler_shift`,
  `Papers.arxiv_2405_07285.real_foxWright_euler_shift`: Riemann–Liouville fractional derivative
  and Euler differential operator shifts for generalized Wright series.

## Source correspondence

* `main.tex` (`arXiv:2405.07285v1`):
  * `\label{ub3}` (`main.tex:78-86`): `foxWright_abs_summable`, `foxWright_entire`,
    `real_foxWright_abs_summable_and_smooth`, `foxWright_abs_summable_of_delta_eq_neg_one`,
    `foxWright_analyticOnNhd_ball_of_delta_eq_neg_one`,
    `real_foxWright_abs_summable_of_delta_eq_neg_one`, `conj_foxWrightCoeff_ofReal`,
    `conj_foxWright_ofReal`, `conj_foxWright_eq_self_of_conj_perm`,
    `im_foxWright_eq_zero_of_conj_perm`, `ofReal_re_foxWright_of_conj_perm`.
  * `\label{eq13}` (`main.tex:120-130`): `mittagLeffler_eq_foxWright`,
    `real_mittagLeffler_eq_foxWright`, `foxWright_zero_one_eq_wright`,
    `real_foxWright_zero_one_eq_wright`, `foxWright_zero_one_eq_inv_Gamma_add_series`,
    `real_foxWright_zero_one_eq_inv_Gamma_add_series`,
    `foxWright_zero_one_eq_pos_index_series_of_inv_Gamma_eq_zero`,
    `foxWright_zero_one_ne_pos_index_series_counterexample`.
  * `\label{le3}` (`main.tex:186-214`): `foxWright_rlDeriv_shift`, `real_foxWright_rlDeriv_shift`,
    `foxWright_euler_shift`, `real_foxWright_euler_shift`.

## Formalization Notes

* In `\label{eq13}` (`main.tex:126`), the Wright series starts at $k = 1$, omitting the $k = 0$
  term $\Gamma(\beta)^{-1}$ of ${}_0\Psi_1[z \mid -; (\beta, \alpha)]$; see
  `foxWright_zero_one_ne_pos_index_series_counterexample` and `README.md#formalization-notes`
  (and `WrightDivergence.lean` for the divergence counterexamples on $\Delta$ and scaling weights).
-/

public section

open scoped Real ContDiff
open ComplexConjugate MeasureTheory

namespace Papers.arxiv_2405_07285

/-! ### 1. Generalized Wright Convergence and Conjugate-Permutation Symmetry -/

/-- Absolute convergence of `Complex.foxWright` on all of $\mathbb{C}$ when `(a i).2 > 0`,
`(b j).2 > 0`, and $\Delta = \mathrm{Complex.foxWrightIndex}\, a\, b > -1$. -/
theorem foxWright_abs_summable {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < Complex.foxWrightIndex a b) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖Complex.foxWrightCoeff a b k * z ^ k‖ :=
  Complex.summable_norm_foxWrightTerm a b ha hb hΔ z

/-- Entire analyticity and complex differentiability of `Complex.foxWright` on $\mathbb{C}$ when
`(a i).2 > 0`, `(b j).2 > 0`, and $\Delta > -1$. -/
theorem foxWright_entire {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < Complex.foxWrightIndex a b) :
    AnalyticOnNhd ℂ (Complex.foxWright a b) Set.univ ∧
      Differentiable ℂ (Complex.foxWright a b) :=
  ⟨Complex.analyticOnNhd_foxWright a b ha hb hΔ,
    Complex.differentiable_foxWright a b ha hb hΔ⟩

/-- Global absolute summability, real analyticity, and $C^\infty$ smoothness of `Real.foxWright` on
$\mathbb{R}$ when `(a i).2 > 0`, `(b j).2 > 0`, and $\Delta > -1$. -/
theorem real_foxWright_abs_summable_and_smooth {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < Real.foxWrightIndex a b) :
    (∀ x : ℝ, Summable fun k : ℕ ↦ ‖Real.foxWrightCoeff a b k * x ^ k‖) ∧
      AnalyticOnNhd ℝ (Real.foxWright a b) Set.univ ∧
      ContDiff ℝ ∞ (Real.foxWright a b) :=
  ⟨Real.summable_norm_foxWrightTerm a b ha hb hΔ,
    Real.analyticOnNhd_foxWright a b ha hb hΔ,
    Real.contDiff_foxWright a b ha hb hΔ⟩

/-- Absolute convergence of `Complex.foxWright` inside the open disk
$\|z\| < \mathrm{Complex.foxWrightRadius}\, a\, b$ in the critical case $\Delta = -1$. -/
theorem foxWright_abs_summable_of_delta_eq_neg_one {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : Complex.foxWrightIndex a b = -1)
    {z : ℂ} (hz : ‖z‖ < Complex.foxWrightRadius a b) :
    Summable fun k : ℕ ↦ ‖Complex.foxWrightCoeff a b k * z ^ k‖ :=
  Complex.summable_norm_foxWrightTerm_of_norm_lt_radius a b ha hb hΔ hz

/-- Holomorphic analyticity of `Complex.foxWright` on the open disk of radius
`Complex.foxWrightRadius a b` when $\Delta = -1$. -/
theorem foxWright_analyticOnNhd_ball_of_delta_eq_neg_one {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : Complex.foxWrightIndex a b = -1) :
    AnalyticOnNhd ℂ (Complex.foxWright a b)
      (Metric.ball 0 (Complex.foxWrightRadius a b)) :=
  Complex.analyticOnNhd_foxWright_ball a b ha hb hΔ

/-- Real critical-disk absolute convergence of `Real.foxWright` when $\Delta = -1$ and
$|x| < \mathrm{Real.foxWrightRadius}\, a\, b$. -/
theorem real_foxWright_abs_summable_of_delta_eq_neg_one {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : Real.foxWrightIndex a b = -1)
    {x : ℝ} (hx : |x| < Real.foxWrightRadius a b) :
    Summable fun k : ℕ ↦ ‖Real.foxWrightCoeff a b k * x ^ k‖ :=
  Real.summable_norm_foxWrightTerm_of_abs_lt_radius a b ha hb hΔ hx

/-- Termwise complex conjugation of `Complex.foxWrightCoeff a b k * (x : ℂ) ^ k` along $\mathbb{R}$
conjugates the first components `(a i).1` and `(b j).1` while preserving `(a i).2` and `(b j).2`.
-/
theorem conj_foxWrightCoeff_ofReal {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (k : ℕ) :
    conj (Complex.foxWrightCoeff a b k) =
      Complex.foxWrightCoeff (fun i ↦ (conj (a i).1, (a i).2))
        (fun j ↦ (conj (b j).1, (b j).2)) k := by
  rw [Complex.foxWrightCoeff_def, Complex.foxWrightCoeff_def, map_div₀, map_mul, map_prod,
    map_prod, map_natCast]
  simp only [← Complex.Gamma_conj, map_add, map_mul, map_natCast, Complex.conj_ofReal]

/-- Along $\mathbb{R}$, complex conjugation of `Complex.foxWright` conjugates `(a i).1` and
`(b j).1` while keeping the scaling weights `(a i).2` and `(b j).2` fixed. -/
theorem conj_foxWright_ofReal {p q : ℕ} (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ) (x : ℝ) :
    conj (Complex.foxWright a b (x : ℂ)) =
      Complex.foxWright (fun i ↦ (conj (a i).1, (a i).2))
        (fun j ↦ (conj (b j).1, (b j).2)) (x : ℂ) := by
  rw [Complex.foxWright_def, Complex.foxWright_def, Complex.conj_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, conj_foxWrightCoeff_ofReal]

/-- Conjugate self-invariance of `Complex.foxWright` on $\mathbb{R}$ when permutations
$\sigma_p, \sigma_q$ send `(a i)` and `(b j)` to `(conj (a i).1, (a i).2)` and
`(conj (b j).1, (b j).2)`. -/
theorem conj_foxWright_eq_self_of_conj_perm {p q : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (ha : ∀ i : Fin p, a (σp i) = (conj (a i).1, (a i).2))
    (hb : ∀ j : Fin q, b (σq j) = (conj (b j).1, (b j).2)) (x : ℝ) :
    conj (Complex.foxWright a b (x : ℂ)) = Complex.foxWright a b (x : ℂ) := by
  rw [conj_foxWright_ofReal]
  have ha_eq : (fun i ↦ (conj (a i).1, (a i).2)) = a ∘ σp := funext fun i ↦ (ha i).symm
  have hb_eq : (fun j ↦ (conj (b j).1, (b j).2)) = b ∘ σq := funext fun j ↦ (hb j).symm
  rw [ha_eq, hb_eq, Complex.foxWright_comp_equiv_left σp a (b ∘ σq) (x : ℂ),
    Complex.foxWright_comp_equiv_right σq a b (x : ℂ)]

/-- Vanishing of the imaginary part of `Complex.foxWright` on $\mathbb{R}$ under conjugate-paired
upper and lower parameter tuples. -/
theorem im_foxWright_eq_zero_of_conj_perm {p q : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (ha : ∀ i : Fin p, a (σp i) = (conj (a i).1, (a i).2))
    (hb : ∀ j : Fin q, b (σq j) = (conj (b j).1, (b j).2)) (x : ℝ) :
    (Complex.foxWright a b (x : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_foxWright_eq_self_of_conj_perm ha hb x)

/-- Real-part coercion identity for `Complex.foxWright` on $\mathbb{R}$ under conjugate-paired
upper and lower parameter tuples. -/
theorem ofReal_re_foxWright_of_conj_perm {p q : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    {σp : Equiv.Perm (Fin p)} {σq : Equiv.Perm (Fin q)}
    (ha : ∀ i : Fin p, a (σp i) = (conj (a i).1, (a i).2))
    (hb : ∀ j : Fin q, b (σq j) = (conj (b j).1, (b j).2)) (x : ℝ) :
    ((Complex.foxWright a b (x : ℂ)).re : ℂ) = Complex.foxWright a b (x : ℂ) :=
  Complex.conj_eq_iff_re.mp (conj_foxWright_eq_self_of_conj_perm ha hb x)

/-! ### 2. Mittag-Leffler and Wright Reductions and Origin-Term Counterexample -/

/-- Expression of the two-parameter complex Mittag-Leffler function as
$E_{\alpha, \beta}(z) = {}_1\Psi_1[z \mid (1, 1); (\beta, \alpha)]$. -/
theorem mittagLeffler_eq_foxWright (α : ℝ) (β z : ℂ) :
    Complex.mittagLeffler (α : ℂ) β z = Complex.foxWright ![(1, 1)] ![(β, α)] z :=
  (Complex.foxWright_one_one_eq_mittagLeffler α β z).symm

/-- Expression of the real two-parameter Mittag-Leffler function as
$E_{\alpha, \beta}(x) = {}_1\Psi_1[x \mid (1, 1); (\beta, \alpha)]$. -/
theorem real_mittagLeffler_eq_foxWright (α β x : ℝ) :
    Real.mittagLeffler α β x = Real.foxWright ![(1, 1)] ![(β, α)] x :=
  (Real.foxWright_one_one_eq_mittagLeffler α β x).symm

/-- Unconditional identification of ${}_0\Psi_1[z \mid -; (\beta, \alpha)]$ with the complex
two-parameter Wright function `Complex.wright`. -/
theorem foxWright_zero_one_eq_wright (α : ℝ) (β z : ℂ) :
    Complex.foxWright ![] ![(β, α)] z = Complex.wright α β z :=
  Complex.foxWright_zero_one_eq_wright α β z

/-- Unconditional identification of ${}_0\Psi_1[x \mid -; (\beta, \alpha)]$ with the real
two-parameter Wright function `Real.wright`. -/
theorem real_foxWright_zero_one_eq_wright (α β x : ℝ) :
    Real.foxWright ![] ![(β, α)] x = Real.wright α β x :=
  Real.foxWright_zero_one_eq_wright α β x

/-- Decomposition of ${}_0\Psi_1[z \mid -; (\beta, \alpha)]$ for $\alpha > 0$ into its $k = 0$
constant term $\Gamma(\beta)^{-1}$ plus the $k \ge 1$ series
$\sum_{k=1}^\infty \frac{z^k}{k!\, \Gamma(\alpha k + \beta)}$. -/
theorem foxWright_zero_one_eq_inv_Gamma_add_series {α : ℝ} (hα : 0 < α) (β z : ℂ) :
    Complex.foxWright ![] ![(β, α)] z =
      (Complex.Gamma β)⁻¹ +
        ∑' k : ℕ, z ^ (k + 1) /
          (((k + 1).factorial : ℂ) * Complex.Gamma ((α : ℂ) * (k + 1) + β)) :=
  Complex.foxWright_zero_one_eq_inv_Gamma_add_tsum hα β z

/-- Real decomposition of ${}_0\Psi_1[x \mid -; (\beta, \alpha)]$ for $\alpha > 0$ into
$\Gamma(\beta)^{-1}$ plus the $k \ge 1$ series. -/
theorem real_foxWright_zero_one_eq_inv_Gamma_add_series {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    Real.foxWright ![] ![(β, α)] x =
      (Real.Gamma β)⁻¹ +
        ∑' k : ℕ, x ^ (k + 1) /
          (((k + 1).factorial : ℝ) * Real.Gamma (α * (k + 1) + β)) :=
  Real.foxWright_zero_one_eq_inv_Gamma_add_tsum hα β x

/-- When $\Gamma(\beta)^{-1} = 0$ (for instance at $\beta = 0$ or negative integers),
${}_0\Psi_1[z \mid -; (\beta, \alpha)]$ agrees with the $k \ge 1$ series. -/
theorem foxWright_zero_one_eq_pos_index_series_of_inv_Gamma_eq_zero {α : ℝ} (hα : 0 < α)
    {β : ℂ} (hβ : (Complex.Gamma β)⁻¹ = 0) (z : ℂ) :
    Complex.foxWright ![] ![(β, α)] z =
      ∑' k : ℕ, z ^ (k + 1) /
        (((k + 1).factorial : ℂ) * Complex.Gamma ((α : ℂ) * (k + 1) + β)) := by
  rw [foxWright_zero_one_eq_inv_Gamma_add_series hα β z, hβ, zero_add]

/-- Counterexample witnessing that starting the Wright series at $k = 1$ omits the $k = 0$ term
$\Gamma(\beta)^{-1}$: at $\alpha = 1$, $\beta = 1$, and $z = 0$, the $k \ge 1$ series vanishes
whereas ${}_0\Psi_1[0 \mid -; (1, 1)] = 1$. -/
theorem foxWright_zero_one_ne_pos_index_series_counterexample :
    (∑' k : ℕ, (0 : ℝ) ^ (k + 1) /
        (((k + 1).factorial : ℝ) * Real.Gamma (1 * (k + 1) + 1))) = 0 ∧
      Real.foxWright ![] ![(1, 1)] 0 = 1 ∧
      Real.foxWright ![] ![(1, 1)] 0 ≠
        ∑' k : ℕ, (0 : ℝ) ^ (k + 1) /
          (((k + 1).factorial : ℝ) * Real.Gamma (1 * (k + 1) + 1)) := by
  have hser : (∑' k : ℕ, (0 : ℝ) ^ (k + 1) /
      (((k + 1).factorial : ℝ) * Real.Gamma (1 * (k + 1) + 1))) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  have hfw : Real.foxWright ![] ![(1, 1)] 0 = 1 := by
    rw [Real.foxWright_zero, Fin.prod_univ_zero, Fin.prod_univ_one]
    simp
  exact ⟨hser, hfw, by rw [hfw, hser]; exact one_ne_zero⟩

/-! ### 3. Fox–Wright Fractional and Euler Differential Operators -/

/-- Left-sided Riemann–Liouville fractional derivative of order $\alpha_{\mathrm{ord}}$ of
$t \mapsto t^{B_0 - 1} {}_{p+1}\Psi_{q+1}[a t^{\beta_0}]$ over $\mathbb{C}$ when `(A i).2 > 0`,
`(B j).2 > 0`, $\Delta > -1$, $B_0 > 0$, and `A 0 = (1, 1)`, expressed with the minimal
nonnegative pole-annihilation shift $m$ via `Nat.find`. -/
theorem foxWright_rlDeriv_shift {p q : ℕ}
    (A : Fin (p + 1) → ℂ × ℝ) (B : Fin (q + 1) → ℂ × ℝ)
    (hA : ∀ i, 0 < (A i).2) (hB : ∀ j, 0 < (B j).2)
    (hA0 : A 0 = (1, 1))
    {B₀ : ℝ} (hB0 : (B 0).1 = (B₀ : ℂ)) (hB₀_pos : 0 < B₀)
    (hΔ : -1 < Complex.foxWrightIndex A B)
    (α_ord : ℝ) (a : ℂ) {z : ℝ} (hz : 0 < z) :
    let m : ℕ := @Nat.find
      (fun k : ℕ ↦ ∀ r : ℕ, B₀ + (k : ℝ) * (B 0).2 - α_ord - 1 ≠ -((r + 1 : ℕ) : ℝ))
      (Classical.decPred _)
      (Complex.exists_not_neg_succ_foxWright_shift (b₀ := B₀) (α_ord := α_ord) (hB 0))
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α_ord⌋₊ + 1) α_ord 0
      (fun t : ℝ ↦ ((t ^ (B₀ - 1) : ℝ) : ℂ) *
        Complex.foxWright A B (a * ((t ^ (B 0).2 : ℝ) : ℂ))) z =
      a ^ m * ((z ^ (B₀ + (m : ℝ) * (B 0).2 - 1 - α_ord) : ℝ) : ℂ) *
        Complex.foxWright
          (Fin.cons (1, 1)
            (fun i : Fin p ↦ ((A i.succ).1 + (m : ℂ) * ((A i.succ).2 : ℂ), (A i.succ).2)))
          (Fin.cons (((B₀ + (m : ℝ) * (B 0).2 - α_ord : ℝ) : ℂ), (B 0).2)
            (fun j : Fin q ↦ ((B j.succ).1 + (m : ℂ) * ((B j.succ).2 : ℂ), (B j.succ).2)))
          (a * ((z ^ (B 0).2 : ℝ) : ℂ)) := by
  have hN : α_ord < ((⌊α_ord⌋₊ + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one α_ord
    push_cast
    linarith
  have hsmul : (fun t : ℝ ↦ ((t ^ (B₀ - 1) : ℝ) : ℂ) *
        Complex.foxWright A B (a * ((t ^ (B 0).2 : ℝ) : ℂ))) =
      fun t : ℝ ↦ (t ^ (B₀ - 1)) •
        Complex.foxWright A B (a * ((t ^ (B 0).2 : ℝ) : ℂ)) := by
    ext t
    rw [Complex.real_smul]
  dsimp only
  rw [hsmul]
  exact Complex.riemannLiouvilleDerivOrder_rpow_mul_foxWright_min
    A B hA hB hA0 hB0 hB₀_pos hΔ hN a hz

/-- Real specialization of the left-sided Riemann–Liouville fractional derivative shift for
`Real.foxWright` on $(0, \infty)$ with minimal `Nat.find` shift $m$. -/
theorem real_foxWright_rlDeriv_shift {p q : ℕ}
    (A : Fin (p + 1) → ℝ × ℝ) (B : Fin (q + 1) → ℝ × ℝ)
    (hA : ∀ i, 0 < (A i).2) (hB : ∀ j, 0 < (B j).2)
    (hA0 : A 0 = (1, 1))
    {B₀ : ℝ} (hB0 : (B 0).1 = B₀) (hB₀_pos : 0 < B₀)
    (hΔ : -1 < Real.foxWrightIndex A B)
    (α_ord a : ℝ) {z : ℝ} (hz : 0 < z) :
    let m : ℕ := @Nat.find
      (fun k : ℕ ↦ ∀ r : ℕ, B₀ + (k : ℝ) * (B 0).2 - α_ord - 1 ≠ -((r + 1 : ℕ) : ℝ))
      (Classical.decPred _)
      (Complex.exists_not_neg_succ_foxWright_shift (b₀ := B₀) (α_ord := α_ord) (hB 0))
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α_ord⌋₊ + 1) α_ord 0
      (fun t : ℝ ↦ t ^ (B₀ - 1) * Real.foxWright A B (a * t ^ (B 0).2)) z =
      a ^ m * z ^ (B₀ + (m : ℝ) * (B 0).2 - 1 - α_ord) *
        Real.foxWright
          (Fin.cons (1, 1)
            (fun i : Fin p ↦ ((A i.succ).1 + (m : ℝ) * (A i.succ).2, (A i.succ).2)))
          (Fin.cons (B₀ + (m : ℝ) * (B 0).2 - α_ord, (B 0).2)
            (fun j : Fin q ↦ ((B j.succ).1 + (m : ℝ) * (B j.succ).2, (B j.succ).2)))
          (a * z ^ (B 0).2) := by
  have hN : α_ord < ((⌊α_ord⌋₊ + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one α_ord
    push_cast
    linarith
  exact Real.riemannLiouvilleDerivOrder_rpow_mul_foxWright_min
    A B hA hB hA0 hB0 hB₀_pos hΔ hN a hz

/-- Euler differential operator shift at index `idx : Fin p` over $\mathbb{C}$:
$(\frac{1}{\alpha_0} z \frac{\mathrm{d}}{\mathrm{d}z} + R)
(z^{a_{\mathrm{idx}} \sigma / \alpha_{\mathrm{idx}} - \alpha_0 R} {}_{p}\Psi_q[c z^\sigma]) =
\frac{\sigma}{\alpha_{\mathrm{idx}} \alpha_0}
z^{a_{\mathrm{idx}} \sigma / \alpha_{\mathrm{idx}} - \alpha_0 R}
{}_{p}\Psi_q[c z^\sigma \mid (a_{\mathrm{idx}}, \alpha_{\mathrm{idx}}) \mapsto
(a_{\mathrm{idx}} + 1, \alpha_{\mathrm{idx}})]$ for $z > 0$. -/
theorem foxWright_euler_shift_at {p q : ℕ}
    (a : Fin p → ℂ × ℝ) (b : Fin q → ℂ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < Complex.foxWrightIndex a b)
    (idx : Fin p) (σ : ℝ) {α₀ : ℂ} (hα₀ : α₀ ≠ 0) (R c : ℂ)
    (ha_ne : ∀ k : ℕ, (a idx).1 + ((a idx).2 : ℂ) * (k : ℂ) ≠ 0) {z : ℝ} (hz : 0 < z) :
    (1 / α₀) * (z : ℂ) * deriv (fun t : ℝ ↦
        (t : ℂ) ^ ((a idx).1 * (σ : ℂ) / ((a idx).2 : ℂ) - α₀ * R) *
          Complex.foxWright a b (c * ((t ^ σ : ℝ) : ℂ))) z +
      R * ((z : ℂ) ^ ((a idx).1 * (σ : ℂ) / ((a idx).2 : ℂ) - α₀ * R) *
        Complex.foxWright a b (c * ((z ^ σ : ℝ) : ℂ))) =
      ((σ : ℂ) / (((a idx).2 : ℂ) * α₀)) *
        (z : ℂ) ^ ((a idx).1 * (σ : ℂ) / ((a idx).2 : ℂ) - α₀ * R) *
        Complex.foxWright (Function.update a idx ((a idx).1 + 1, (a idx).2)) b
          (c * ((z ^ σ : ℝ) : ℂ)) :=
  Complex.eulerShift_cpow_mul_foxWright a b ha hb hΔ idx σ R c hα₀ ha_ne hz

/-- Euler differential operator shift at index `0` over $\mathbb{C}$ for
$(1/\alpha_{\mathrm{ord}})\, z \frac{\mathrm{d}}{\mathrm{d}z} + R$ acting on
$z^{(A 0).1 \sigma / (A 0).2 - \alpha_{\mathrm{ord}} R} {}_{p+1}\Psi_q[a z^\sigma]$ for $z > 0$.
-/
theorem foxWright_euler_shift {p q : ℕ}
    (A : Fin (p + 1) → ℂ × ℝ) (B : Fin q → ℂ × ℝ)
    (hA : ∀ i, 0 < (A i).2) (hB : ∀ j, 0 < (B j).2)
    (hΔ : -1 < Complex.foxWrightIndex A B)
    (σ : ℝ) {α_ord : ℝ} (hα_ord : 0 < α_ord) (R a : ℂ)
    (hA0 : ∀ k : ℕ, (A 0).1 + ((A 0).2 : ℂ) * (k : ℂ) ≠ 0) {z : ℝ} (hz : 0 < z) :
    ((1 / α_ord : ℝ) : ℂ) * (z : ℂ) * deriv (fun t : ℝ ↦
        (t : ℂ) ^ ((A 0).1 * (σ : ℂ) / ((A 0).2 : ℂ) - (α_ord : ℂ) * R) *
          Complex.foxWright A B (a * ((t ^ σ : ℝ) : ℂ))) z +
      R * ((z : ℂ) ^ ((A 0).1 * (σ : ℂ) / ((A 0).2 : ℂ) - (α_ord : ℂ) * R) *
        Complex.foxWright A B (a * ((z ^ σ : ℝ) : ℂ))) =
      ((σ : ℂ) / (((A 0).2 : ℂ) * (α_ord : ℂ))) *
        (z : ℂ) ^ ((A 0).1 * (σ : ℂ) / ((A 0).2 : ℂ) - (α_ord : ℂ) * R) *
        Complex.foxWright (Function.update A 0 ((A 0).1 + 1, (A 0).2)) B
          (a * ((z ^ σ : ℝ) : ℂ)) := by
  have h1 : ((1 / α_ord : ℝ) : ℂ) = 1 / (α_ord : ℂ) := by simp
  rw [h1]
  exact foxWright_euler_shift_at A B hA hB hΔ 0 σ (Complex.ofReal_ne_zero.mpr hα_ord.ne') R a hA0 hz

/-- Real Euler differential operator shift at index `idx : Fin p` for `Real.foxWright` on
$(0, \infty)$. -/
theorem real_foxWright_euler_shift_at {p q : ℕ}
    (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (ha : ∀ i, 0 < (a i).2) (hb : ∀ j, 0 < (b j).2)
    (hΔ : -1 < Real.foxWrightIndex a b)
    (idx : Fin p) (σ : ℝ) {α₀ : ℝ} (hα₀ : α₀ ≠ 0) (R c : ℝ)
    (ha_ne : ∀ k : ℕ, (a idx).1 + (a idx).2 * (k : ℝ) ≠ 0) {z : ℝ} (hz : 0 < z) :
    (1 / α₀) * z * deriv (fun t : ℝ ↦
        t ^ ((a idx).1 * σ / (a idx).2 - α₀ * R) * Real.foxWright a b (c * t ^ σ)) z +
      R * (z ^ ((a idx).1 * σ / (a idx).2 - α₀ * R) * Real.foxWright a b (c * z ^ σ)) =
      (σ / ((a idx).2 * α₀)) * z ^ ((a idx).1 * σ / (a idx).2 - α₀ * R) *
        Real.foxWright (Function.update a idx ((a idx).1 + 1, (a idx).2)) b (c * z ^ σ) :=
  Real.eulerShift_rpow_mul_foxWright a b ha hb hΔ idx σ R c hα₀ ha_ne hz

/-- Real Euler differential operator shift at index `0` for `Real.foxWright` on $(0, \infty)$. -/
theorem real_foxWright_euler_shift {p q : ℕ}
    (A : Fin (p + 1) → ℝ × ℝ) (B : Fin q → ℝ × ℝ)
    (hA : ∀ i, 0 < (A i).2) (hB : ∀ j, 0 < (B j).2)
    (hΔ : -1 < Real.foxWrightIndex A B)
    (σ : ℝ) {α_ord : ℝ} (hα_ord : 0 < α_ord) (R a : ℝ)
    (hA0 : ∀ k : ℕ, (A 0).1 + (A 0).2 * (k : ℝ) ≠ 0) {z : ℝ} (hz : 0 < z) :
    (1 / α_ord) * z * deriv (fun t : ℝ ↦
        t ^ ((A 0).1 * σ / (A 0).2 - α_ord * R) *
          Real.foxWright A B (a * t ^ σ)) z +
      R * (z ^ ((A 0).1 * σ / (A 0).2 - α_ord * R) *
        Real.foxWright A B (a * z ^ σ)) =
      (σ / ((A 0).2 * α_ord)) * z ^ ((A 0).1 * σ / (A 0).2 - α_ord * R) *
        Real.foxWright (Function.update A 0 ((A 0).1 + 1, (A 0).2)) B (a * z ^ σ) :=
  real_foxWright_euler_shift_at A B hA hB hΔ 0 σ hα_ord.ne' R a hA0 hz

end Papers.arxiv_2405_07285
