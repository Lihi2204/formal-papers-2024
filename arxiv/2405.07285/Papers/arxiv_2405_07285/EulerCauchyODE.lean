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

public import Papers.arxiv_2405_07285.Defs
import PaperLib.Analysis.SpecialFunctions.FoxH.Identities
import PaperLib.Analysis.SpecialFunctions.FoxH.Operators

/-!
# Fractional Euler–Cauchy Operators and Fox $H$-Function Solutions for `arXiv:2405.07285v1`

Formalizes the shared fractional-operator bridges, Euler–Cauchy operator factorizations, and
Proposition 1 Part 1 ($0 < \alpha < n$, Fox $H$-function regime) of Bat-Ochir, Dorjgotov, and
Zunderiya (`arXiv:2405.07285v1`) under standard Lean axioms:

1. **Fractional-operator and real-part bridges**: scalar multiplication and finite-sum linearity
   for `RiemannLiouvilleIntegrable`, `riemannLiouvilleIntegral`, and `riemannLiouvilleDerivOrder`,
   real-to-complex `iteratedDeriv` commutation, real-part ODE extraction
   (`real_ode_of_complex_ode`), and scaling/congruence for `Complex.realEulerLinearChain`.
2. **Euler–Cauchy operator factorization**: expresses `eulerCauchyOp` and
   `realEulerCauchyOp` via `Complex.realEulerLinearChain` and `Real.eulerLinearChain` whenever
   `Polynomial.eulerCauchyCharPoly` factors into linear terms.
3. **Fox $H$-function solutions for $0 < \alpha < n$ (`\label{thm1}`(1))**: proves
   $C^\infty$ regularity on $(0, \infty)$, verifies that `eulerCauchyFoxHSol` solves the fractional
   Euler–Cauchy equation for both `riemannLiouvilleDerivOrder (⌊α⌋₊ + 1)` and
   `riemannLiouvilleDeriv` ($0 < \alpha < 1$), and establishes real-valuedness and real ODE
   solutions under conjugate-permuted characteristic roots.

## Main declarations

* `Papers.arxiv_2405_07285.riemannLiouvilleIntegrable_const_mul`,
  `Papers.arxiv_2405_07285.riemannLiouvilleIntegral_const_mul`,
  `Papers.arxiv_2405_07285.riemannLiouvilleDerivOrder_const_mul`,
  `Papers.arxiv_2405_07285.riemannLiouvilleIntegrable_finset_sum`,
  `Papers.arxiv_2405_07285.riemannLiouvilleIntegral_finset_sum`,
  `Papers.arxiv_2405_07285.deriv_ofReal_comp`,
  `Papers.arxiv_2405_07285.ofReal_iteratedDeriv`,
  `Papers.arxiv_2405_07285.real_ode_of_complex_ode`,
  `Papers.arxiv_2405_07285.realEulerLinearChain_const_mul`,
  `Papers.arxiv_2405_07285.realEulerLinearChain_congr_Ioi`
* `Papers.arxiv_2405_07285.eulerCauchyOp_eq_realEulerLinearChain`,
  `Papers.arxiv_2405_07285.realEulerCauchyOp_eq_eulerLinearChain`
* `Papers.arxiv_2405_07285.contDiffOn_eulerCauchyFoxHSol`,
  `Papers.arxiv_2405_07285.eulerCauchyFoxHSol_solves_ode`,
  `Papers.arxiv_2405_07285.eulerCauchyFoxHSol_solves_ode_of_lt_one`,
  `Papers.arxiv_2405_07285.im_eulerCauchyFoxHSol_eq_zero_of_conj_perm`,
  `Papers.arxiv_2405_07285.re_eulerCauchyFoxHSol_solves_ode`,
  `Papers.arxiv_2405_07285.re_eulerCauchyFoxHSol_solves_ode_of_lt_one`

## Source correspondence

* `main.tex` (`arXiv:2405.07285v1`):
  * `\label{char}` (`main.tex:252-264`): operator factorizations.
  * `\label{thm1}`, `\label{uuu2}` (`main.tex:282-287, 296-343`): Fox $H$-function regime.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Real Topology

namespace Papers.arxiv_2405_07285

/-! ### Shared Fractional-Operator and Real-Part Bridges -/

section SharedHelpers

/-- Complex scalar multiplication preserves `RiemannLiouvilleIntegrable`. -/
theorem riemannLiouvilleIntegrable_const_mul {ν a y : ℝ} (c : ℂ) {f : ℝ → ℂ}
    (hf : RiemannLiouvilleIntegrable ν a f y) :
    RiemannLiouvilleIntegrable ν a (fun t ↦ c * f t) y := by
  rw [riemannLiouvilleIntegrable_iff] at hf ⊢
  refine (hf.const_mul c).congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.real_smul, Complex.real_smul]
  ring

/-- Complex scalar multiplication commutes with `riemannLiouvilleIntegral`. -/
theorem riemannLiouvilleIntegral_const_mul (ν a : ℝ) (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    riemannLiouvilleIntegral ν a (fun t ↦ c * f t) y =
      c * riemannLiouvilleIntegral ν a f y := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [Complex.real_smul, Complex.real_smul]
  ring

/-- Complex scalar multiplication commutes with `riemannLiouvilleDerivOrder`. -/
theorem riemannLiouvilleDerivOrder_const_mul (N : ℕ) (ν a : ℝ) (c : ℂ) (f : ℝ → ℂ)
    (z : ℝ) :
    riemannLiouvilleDerivOrder N ν a (fun t ↦ c * f t) z =
      c * riemannLiouvilleDerivOrder N ν a f z := by
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def]
  have hfun : riemannLiouvilleIntegral ((N : ℝ) - ν) a (fun t ↦ c * f t) =
      fun y ↦ c * riemannLiouvilleIntegral ((N : ℝ) - ν) a f y :=
    funext (riemannLiouvilleIntegral_const_mul ((N : ℝ) - ν) a c f)
  rw [hfun, iteratedDeriv_const_mul_field]

/-- Finite sums preserve `RiemannLiouvilleIntegrable` for complex-valued functions. -/
theorem riemannLiouvilleIntegrable_finset_sum {ι : Type*} (s : Finset ι) {ν a y : ℝ}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, RiemannLiouvilleIntegrable ν a (f i) y) :
    RiemannLiouvilleIntegrable ν a (fun t ↦ ∑ i ∈ s, f i t) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t :=
      funext fun t ↦ Finset.sum_insert hi
    rw [hfun]
    exact hi_int.add hs_int

/-- `riemannLiouvilleIntegral` distributes over finite sums of integrable complex-valued
functions. -/
theorem riemannLiouvilleIntegral_finset_sum {ι : Type*} (s : Finset ι) {ν a y : ℝ}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, RiemannLiouvilleIntegrable ν a (f i) y) :
    riemannLiouvilleIntegral ν a (fun t ↦ ∑ i ∈ s, f i t) y =
      ∑ i ∈ s, riemannLiouvilleIntegral ν a (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Pi.zero_def] using riemannLiouvilleIntegral_zero (E := ℂ) ν a y
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int := riemannLiouvilleIntegrable_finset_sum s
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t :=
      funext fun t ↦ Finset.sum_insert hi
    rw [hfun, riemannLiouvilleIntegral_add hi_int hs_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

/-- Real differentiation commutes with the coercion `ℝ → ℂ`. -/
theorem deriv_ofReal_comp (f : ℝ → ℝ) (z : ℝ) :
    deriv (fun x : ℝ ↦ (f x : ℂ)) z = ((deriv f z : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hnf : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ (f x : ℂ)) z := fun hg ↦
      hf (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp z hg)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnf,
      Complex.ofReal_zero]

/-- Iterated real differentiation commutes with the coercion `ℝ → ℂ`. -/
theorem ofReal_iteratedDeriv (k : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    ((iteratedDeriv k f z : ℝ) : ℂ) = iteratedDeriv k (fun x : ℝ ↦ (f x : ℂ)) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun u : ℝ ↦ (f u : ℂ)) =
        fun u ↦ ((iteratedDeriv k f u : ℝ) : ℂ) from funext fun u ↦ (ih u).symm,
      deriv_ofReal_comp]

/-- Extracts a real fractional Euler–Cauchy ODE solution from a complex solution whose imaginary
part vanishes on $(0, \infty)$ and whose Riemann–Liouville fractional integral is integrable. -/
theorem real_ode_of_complex_ode {n m : ℕ} {α : ℝ} (a : Fin (n + 1) → ℝ)
    {yC : ℝ → ℂ} (him : ∀ t > 0, (yC t).im = 0)
    (hint : ∀ y : ℝ, RiemannLiouvilleIntegrable ((⌊α⌋₊ + 1 : ℕ) - α) 0 yC y)
    {z : ℝ} (hz : 0 < z)
    (hode : riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0 yC z =
      ((z ^ m : ℝ) : ℂ) * eulerCauchyOp n a yC z) :
    riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0 (fun t ↦ (yC t).re) z =
      z ^ m * realEulerCauchyOp n a (fun t ↦ (yC t).re) z := by
  let yR : ℝ → ℝ := fun t ↦ (yC t).re
  have hy_eq : ∀ t > 0, yC t = (yR t : ℂ) := fun t ht ↦
    Complex.ext rfl (by simp [him t ht])
  have hint_eq : ∀ y : ℝ,
      riemannLiouvilleIntegral ((⌊α⌋₊ + 1 : ℕ) - α) 0 yC y =
        ((riemannLiouvilleIntegral ((⌊α⌋₊ + 1 : ℕ) - α) 0 yR y : ℝ) : ℂ) := fun y ↦ by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    have hcongr : EqOn
        (fun t ↦ ((y - t) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) /
          Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α)) • yC t)
        (fun t ↦ Complex.ofRealCLM
          (((y - t) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) /
            Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α)) • yR t)) (Ioo 0 y) := fun t ht ↦ by
      dsimp only
      rw [hy_eq t ht.1, Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul,
        ← Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hint_R : IntegrableOn
        (fun t ↦ ((y - t) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) /
          Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α)) • yR t) (Ioo 0 y) := by
      have hC := hint y
      rw [riemannLiouvilleIntegrable_iff] at hC
      refine (Complex.reCLM.integrable_comp hC).congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      change (((y - t) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) /
        Real.Gamma (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α)) • yC t).re = _
      dsimp only
      rw [hy_eq t ht.1, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, smul_eq_mul]
    exact Complex.ofRealCLM.integral_comp_comm hint_R
  have hlhs : riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0 yC z =
      ((riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0 yR z : ℝ) : ℂ) := by
    rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def,
      show riemannLiouvilleIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) 0 yC =
        fun y ↦ ((riemannLiouvilleIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) 0 yR y : ℝ) : ℂ) from
        funext hint_eq,
      ← ofReal_iteratedDeriv]
  have hrhs : eulerCauchyOp n a yC z = ((realEulerCauchyOp n a yR z : ℝ) : ℂ) := by
    rw [eulerCauchyOp_def, realEulerCauchyOp_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hev : yC =ᶠ[𝓝 z] fun t ↦ (yR t : ℂ) := by
      filter_upwards [Ioi_mem_nhds hz] with t ht using hy_eq t (mem_Ioi.mp ht)
    rw [hev.iteratedDeriv_eq k.1, ← ofReal_iteratedDeriv, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_pow]
  apply Complex.ofReal_injective
  rw [← hlhs, hode, hrhs, ← Complex.ofReal_mul]

/-- Complex scalar multiplication commutes with `Complex.realEulerLinearChain`. -/
theorem realEulerLinearChain_const_mul (l : ℕ) (s : Fin l → ℂ) (c : ℂ) (y : ℝ → ℂ)
    (w : ℝ) :
    Complex.realEulerLinearChain l s (fun t ↦ c * y t) w =
      c * Complex.realEulerLinearChain l s y w := by
  induction l generalizing w with
  | zero =>
    rw [Complex.realEulerLinearChain_zero, Complex.realEulerLinearChain_zero]
  | succ l ih =>
    rw [Complex.realEulerLinearChain_succ, Complex.realEulerLinearChain_succ,
      show Complex.realEulerLinearChain l (Fin.init s) (fun t ↦ c * y t) =
        fun t ↦ c * Complex.realEulerLinearChain l (Fin.init s) y t from
        funext (ih (Fin.init s)),
      Complex.realEulerDeriv_apply, Complex.realEulerDeriv_apply,
      deriv_const_mul_field']
    dsimp only
    ring

/-- Congruence of `Complex.realEulerLinearChain` for functions agreeing on $(0, \infty)$. -/
theorem realEulerLinearChain_congr_Ioi (l : ℕ) (s : Fin l → ℂ) {f g : ℝ → ℂ}
    (hfg : EqOn f g (Set.Ioi 0)) {w : ℝ} (hw : 0 < w) :
    Complex.realEulerLinearChain l s f w = Complex.realEulerLinearChain l s g w := by
  induction l generalizing w with
  | zero =>
    rw [Complex.realEulerLinearChain_zero, Complex.realEulerLinearChain_zero]
    exact hfg hw
  | succ l ih =>
    have hev : Complex.realEulerLinearChain l (Fin.init s) f =ᶠ[𝓝 w]
        Complex.realEulerLinearChain l (Fin.init s) g := by
      filter_upwards [Ioi_mem_nhds hw] with u hu using ih (Fin.init s) (mem_Ioi.mp hu)
    rw [Complex.realEulerLinearChain_succ, Complex.realEulerLinearChain_succ,
      Complex.realEulerDeriv_apply, Complex.realEulerDeriv_apply, hev.deriv_eq,
      ih (Fin.init s) hw]

end SharedHelpers

/-! ### 1. Euler–Cauchy Differential Operator Factorization -/

section Factorization

/-- Factors the complex-valued $n$-th order Euler–Cauchy differential operator
`eulerCauchyOp n a y z` on $(0, \infty)$ as `a_top * Complex.realEulerLinearChain n s y z`
whenever the characteristic polynomial `Polynomial.eulerCauchyCharPoly n a` splits over
$\mathbb{C}[X]$ with leading coefficient `a_top` and roots `s`. -/
theorem eulerCauchyOp_eq_realEulerLinearChain {n : ℕ} (a : Fin (n + 1) → ℝ) (a_top : ℝ)
    (s : Fin n → ℂ)
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    {y : ℝ → ℂ} (hy : ContDiffOn ℝ n y (Set.Ioi 0)) {z : ℝ} (hz : 0 < z) :
    eulerCauchyOp n a y z = (a_top : ℂ) * Complex.realEulerLinearChain n s y z := by
  rw [eulerCauchyOp_def]
  rw [Polynomial.eulerCauchyCharPoly_map] at hfact
  have hfact' : Polynomial.eulerCauchyCharPoly n (fun k ↦ (a k : ℂ)) =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)) := by
    simpa only [Complex.ofRealHom_eq_coe] using hfact
  exact Complex.sum_mul_pow_iteratedDeriv_eq_realEulerLinearChain_of_contDiffOn
    (fun k ↦ (a k : ℂ)) (a_top : ℂ) s hfact' hy hz

/-- Factors the real-valued $n$-th order Euler–Cauchy differential operator
`realEulerCauchyOp n a y z` on $(0, \infty)$ as `a_top * Real.eulerLinearChain n s y z`
whenever `Polynomial.eulerCauchyCharPoly n a` splits over $\mathbb{R}[X]$. -/
theorem realEulerCauchyOp_eq_eulerLinearChain {n : ℕ} (a : Fin (n + 1) → ℝ) (a_top : ℝ)
    (s : Fin n → ℝ)
    (hfact : Polynomial.eulerCauchyCharPoly n a =
      Polynomial.C a_top * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ n y (Set.Ioi 0)) {z : ℝ} (hz : 0 < z) :
    realEulerCauchyOp n a y z = a_top * Real.eulerLinearChain n s y z := by
  rw [realEulerCauchyOp_def]
  exact Real.sum_mul_pow_iteratedDeriv_eq_eulerLinearChain_of_contDiffOn a a_top s hfact hy hz

end Factorization

/-! ### 2. Proposition 1 Part 1: Fox $H$-Function Solutions ($0 < \alpha < n$) -/

section FoxHRegime

private lemma foxHOmega_eulerCauchyFoxH {α : ℝ} {m n : ℕ} (hα_lt : α < (n : ℝ)) :
    Real.foxHOmega (n + m) 0 1 (n + m) (fun _ ↦ α + (m : ℝ)) (fun _ ↦ 1) = (n : ℝ) - α ∧
      0 < Real.foxHOmega (n + m) 0 1 (n + m) (fun _ ↦ α + (m : ℝ)) (fun _ ↦ 1) := by
  have hlt : Finset.univ.filter (fun j : Fin (n + m) ↦ j.1 < n + m) = Finset.univ := by
    ext j; simp
  have hge : Finset.univ.filter (fun j : Fin (n + m) ↦ n + m ≤ j.1) = ∅ := by
    ext j; simp [not_le.mpr j.isLt]
  have homega :
      Real.foxHOmega (n + m) 0 1 (n + m) (fun _ ↦ α + (m : ℝ)) (fun _ ↦ 1) = (n : ℝ) - α := by
    rw [Real.foxHOmega_zero_left, hlt, hge, Finset.sum_empty, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Fin.sum_univ_one]
    ring
  exact ⟨homega, by linarith⟩

private lemma eulerCauchyFoxHSol_eq_const_mul {α : ℝ} {m n : ℕ} {a_top : ℝ} (s : Fin n → ℂ)
    (c₁ : ℂ) (t : ℝ) :
    eulerCauchyFoxHSol α m n a_top s c₁ t =
      c₁ * Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ))
        (eulerCauchyFoxHLowerB α m n s) (fun _ ↦ 1)
        ((((a_top * (α + (m : ℝ)) ^ (m + n))⁻¹ * t ^ (-(α + (m : ℝ))) : ℝ) : ℂ)) := by
  rw [eulerCauchyFoxHSol_def, eulerCauchyFoxHArg_apply, div_eq_inv_mul]

/-- Smoothness ($C^\infty$) of `eulerCauchyFoxHSol α m n a_top s c₁` on $(0, \infty)$ whenever
$0 < \alpha < n$ and $0 < a_{\mathrm{top}}$. -/
theorem contDiffOn_eulerCauchyFoxHSol {α : ℝ} {m n : ℕ} {a_top : ℝ}
    (hα : 0 < α) (hα_lt : α < (n : ℝ)) (ha_top : 0 < a_top)
    (s : Fin n → ℂ) (c₁ : ℂ) :
    ContDiffOn ℝ ∞ (eulerCauchyFoxHSol α m n a_top s c₁) (Set.Ioi 0) := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  let c₀ : ℝ := (a_top * (α + (m : ℝ)) ^ (m + n))⁻¹
  have hc0_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hμ := (foxHOmega_eulerCauchyFoxH (m := m) hα_lt).2
  have harg : |(c₀ : ℂ).arg| <
      Real.pi * Real.foxHOmega (n + m) 0 (0 + 1) (n + m)
        (fun _ ↦ α + (m : ℝ)) (fun _ ↦ 1) / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hc0_pos.le, abs_zero]
    exact div_pos (mul_pos Real.pi_pos hμ) two_pos
  have hcd := Complex.contDiffOn_foxH_rpow_neg (m := n + m) (p := 0) (q := n + m)
    (fun _ ↦ 1) (eulerCauchyFoxHLowerB α m n s) (fun _ ↦ hαm) (fun _ ↦ one_pos)
    (Complex.ofReal_ne_zero.mpr hc0_pos.ne') harg
  refine ((contDiffOn_const (c := c₁)).mul hcd).congr fun t _ ↦ ?_
  rw [eulerCauchyFoxHSol_eq_const_mul, Complex.ofReal_mul]

private lemma realEulerLinearChain_foxH_step {α : ℝ} {m n : ℕ} (hα : 0 < α)
    (hα_lt : α < (n : ℝ)) {a_top : ℝ} (ha_top : 0 < a_top) (s : Fin n → ℂ) (l : ℕ)
    (hl : l ≤ n) {w : ℝ} (hw : 0 < w) :
    let c₀ : ℝ := (a_top * (α + (m : ℝ)) ^ (m + n))⁻¹
    let H : (Fin (n + m) → ℂ) → ℝ → ℂ := fun b t ↦
      Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ)) b (fun _ ↦ 1)
        ((c₀ : ℂ) * ((t ^ (-(α + (m : ℝ))) : ℝ) : ℂ))
    Complex.realEulerLinearChain l (fun i : Fin l ↦ s ⟨i.1, lt_of_lt_of_le i.2 hl⟩)
        (H (eulerCauchyFoxHLowerB α m n s)) w =
      ((α + (m : ℝ) : ℝ) : ℂ) ^ l *
        H (fun j : Fin (n + m) ↦
          if j.1 < l then eulerCauchyFoxHLowerB α m n s j + 1
          else eulerCauchyFoxHLowerB α m n s j) w := by
  intro c₀ H
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hμ := (foxHOmega_eulerCauchyFoxH (m := m) hα_lt).2
  have harg : |(c₀ : ℂ).arg| <
      Real.pi * Real.foxHOmega (n + m) 0 1 (n + m)
        (fun _ ↦ α + (m : ℝ)) (fun _ ↦ 1) / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hc₀_pos.le, abs_zero]
    exact div_pos (mul_pos Real.pi_pos hμ) two_pos
  induction l generalizing w with
  | zero =>
    simp [Complex.realEulerLinearChain_zero]
  | succ l ih =>
    have hl_le : l ≤ n := Nat.le_of_succ_le hl
    let b_l : Fin (n + m) → ℂ := fun j ↦
      if j.1 < l then eulerCauchyFoxHLowerB α m n s j + 1 else eulerCauchyFoxHLowerB α m n s j
    have hev : Complex.realEulerLinearChain l
        (Fin.init (fun i : Fin (l + 1) ↦ s ⟨i.1, lt_of_lt_of_le i.2 hl⟩))
        (H (eulerCauchyFoxHLowerB α m n s)) =ᶠ[𝓝 w]
        fun u ↦ ((α + (m : ℝ) : ℝ) : ℂ) ^ l * H b_l u := by
      filter_upwards [Ioi_mem_nhds hw] with u hu
      have hinit : Fin.init (fun i : Fin (l + 1) ↦ s ⟨i.1, lt_of_lt_of_le i.2 hl⟩) =
          fun i : Fin l ↦ s ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩ := by
        ext i; rfl
      rw [hinit]
      exact ih hl_le (mem_Ioi.mp hu)
    have hinit : Fin.init (fun i : Fin (l + 1) ↦ s ⟨i.1, lt_of_lt_of_le i.2 hl⟩) =
        fun i : Fin l ↦ s ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩ := by
      ext i; rfl
    have hlast : (⟨(Fin.last l).1, lt_of_lt_of_le (Fin.last l).isLt hl⟩ : Fin n) =
        ⟨l, hl⟩ := by
      ext; simp
    rw [Complex.realEulerLinearChain_succ, Complex.realEulerDeriv_apply, hev.deriv_eq,
      hinit, ih hl_le hw, deriv_const_mul_field', hlast]
    let idx : Fin (n + m) := ⟨l, by omega⟩
    have hb_idx : b_l idx = -s ⟨l, hl⟩ / ((α + (m : ℝ) : ℝ) : ℂ) := by
      have hnl : ¬ idx.1 < l := by dsimp [idx]; omega
      dsimp only [b_l]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnl, eulerCauchyFoxHLowerB_def]
      have hcast : idx = Fin.castAdd m ⟨l, hl⟩ := by ext; rfl
      rw [hcast, Fin.append_left]
    have hshift := Complex.realEulerDeriv_sub_foxH_rpow_neg (m := n + m) (p := 0) (q := n + m)
      (fun _ ↦ 1) b_l (fun _ ↦ hαm) (fun _ ↦ one_pos) (idx := idx) (by dsimp [idx]; omega)
      rfl (s_val := s ⟨l, hl⟩) hb_idx (Complex.ofReal_ne_zero.mpr hc₀_pos.ne') harg hw
    rw [Complex.realEulerDeriv_apply] at hshift
    have hupd : Function.update b_l idx (b_l idx + 1) =
        fun j : Fin (n + m) ↦
          if j.1 < l + 1 then eulerCauchyFoxHLowerB α m n s j + 1
          else eulerCauchyFoxHLowerB α m n s j := by
      ext j
      by_cases hjeq : j = idx
      · subst hjeq
        have hj1 : idx.1 < l + 1 := by dsimp [idx]; omega
        have hj0 : ¬ idx.1 < l := by dsimp [idx]; omega
        simp [b_l, hj1, hj0]
      · have hj_ne : j.1 ≠ l := fun h ↦ hjeq (Fin.ext h)
        have hiff : j.1 < l + 1 ↔ j.1 < l := by omega
        simp [b_l, hjeq, hiff]
    have hcalc : (w : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ l * deriv (H b_l) w) -
          s ⟨l, hl⟩ * (((α + (m : ℝ) : ℝ) : ℂ) ^ l * H b_l w) =
        ((α + (m : ℝ) : ℝ) : ℂ) ^ l *
          ((w : ℂ) * deriv (H b_l) w - s ⟨l, hl⟩ * H b_l w) := by
      ring
    rw [hcalc, hshift, hupd]
    change ((α + (m : ℝ) : ℝ) : ℂ) ^ l *
        (((α + (m : ℝ) : ℝ) : ℂ) * H _ w) =
      ((α + (m : ℝ) : ℝ) : ℂ) ^ (l + 1) * H _ w
    rw [pow_succ']
    ring

/-- For $0 < \alpha < n$, $0 < a_{\mathrm{top}}$, and characteristic factorization of
`Polynomial.eulerCauchyCharPoly n a`, `eulerCauchyFoxHSol α m n a_top s c₁` solves the fractional
Euler–Cauchy equation on $(0, \infty)$. -/
theorem eulerCauchyFoxHSol_solves_ode {α : ℝ} {m n : ℕ} (hα : 0 < α) (hα_lt : α < (n : ℝ))
    (a : Fin (n + 1) → ℝ) {a_top : ℝ} (ha_top : 0 < a_top) (s : Fin n → ℂ)
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    (c₁ : ℂ) {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (eulerCauchyFoxHSol α m n a_top s c₁) z =
      ((z ^ m : ℝ) : ℂ) * eulerCauchyOp n a (eulerCauchyFoxHSol α m n a_top s c₁) z := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  let c₀ : ℝ := (a_top * (α + (m : ℝ)) ^ (m + n))⁻¹
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hμ := (foxHOmega_eulerCauchyFoxH (m := m) hα_lt).2
  have hcd : ContDiffOn ℝ n (eulerCauchyFoxHSol α m n a_top s c₁) (Set.Ioi 0) :=
    (contDiffOn_eulerCauchyFoxHSol (m := m) hα hα_lt ha_top s c₁).of_le
      (by norm_cast; exact le_top)
  let b₀ : Fin (n + m) → ℂ := eulerCauchyFoxHLowerB α m n s
  let b_n : Fin (n + m) → ℂ := fun j ↦ if j.1 < n then b₀ j + 1 else b₀ j
  let w : ℝ := c₀ * z ^ (-(α + (m : ℝ)))
  have hw_pos : 0 < w := mul_pos hc₀_pos (Real.rpow_pos_of_pos hz _)
  have harg_w : |(w : ℂ).arg| <
      Real.pi * Real.foxHOmega (n + m) 0 1 (n + m)
        (fun _ ↦ α + (m : ℝ)) (fun _ ↦ 1) / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hw_pos.le, abs_zero]
    exact div_pos (mul_pos Real.pi_pos hμ) two_pos
  have hrhs_chain : Complex.realEulerLinearChain n s (eulerCauchyFoxHSol α m n a_top s c₁) z =
      c₁ * (((α + (m : ℝ) : ℝ) : ℂ) ^ n *
        Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ)) b_n
          (fun _ ↦ 1) (w : ℂ)) := by
    have hfun : eulerCauchyFoxHSol α m n a_top s c₁ =
        fun t ↦ c₁ * Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ))
          b₀ (fun _ ↦ 1) ((c₀ : ℂ) * ((t ^ (-(α + (m : ℝ))) : ℝ) : ℂ)) :=
      funext fun t ↦ by rw [eulerCauchyFoxHSol_eq_const_mul, Complex.ofReal_mul]
    rw [hfun, realEulerLinearChain_const_mul]
    congr 1
    have hstep := realEulerLinearChain_foxH_step (m := m) hα hα_lt ha_top s n le_rfl hz
    have hs_fun : (fun i : Fin n ↦ s ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) = s := by
      ext i; rfl
    have harg_w_eq : (c₀ : ℂ) * ((z ^ (-(α + (m : ℝ))) : ℝ) : ℂ) = (w : ℂ) := by
      dsimp only [w]; rw [Complex.ofReal_mul]
    dsimp only at hstep
    rw [hs_fun, harg_w_eq] at hstep
    exact hstep
  have hrhs : ((z ^ m : ℝ) : ℂ) * eulerCauchyOp n a (eulerCauchyFoxHSol α m n a_top s c₁) z =
      c₁ * ((z ^ m : ℝ) : ℂ) * (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) *
        Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ)) b_n
          (fun _ ↦ 1) (w : ℂ) := by
    rw [eulerCauchyOp_eq_realEulerLinearChain a a_top s hfact hcd hz, hrhs_chain]
    ring
  have hlhs_fun : eulerCauchyFoxHSol α m n a_top s c₁ =
      fun t ↦ c₁ * Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ))
        b₀ (fun _ ↦ 1) (((c₀ * t ^ (-(α + (m : ℝ))) : ℝ) : ℂ)) :=
    funext (eulerCauchyFoxHSol_eq_const_mul s c₁)
  have hlhs_rl := Complex.riemannLiouvilleDerivOrder_floor_foxH_rpow_neg
    (m := n + m) (p := 0) (q := n + m) (fun _ ↦ 1) b₀
    (fun _ ↦ hαm) (fun _ ↦ one_pos) hμ rfl hc₀_pos hα hz
  have hupd_a : Function.update (fun _ : Fin 1 ↦ (1 : ℂ)) (Fin.last 0) ((1 - α : ℝ) : ℂ) =
      fun _ ↦ ((1 - α : ℝ) : ℂ) := by
    ext i; fin_cases i; simp
  rw [hupd_a] at hlhs_rl
  have hshift_w := Complex.cpow_mul_foxH (m := n + m) (l := 0) (p := 1) (q := n + m)
    (a := fun _ ↦ ((1 - α : ℝ) : ℂ)) (α := fun _ ↦ α + (m : ℝ)) (b := b₀) (β := fun _ ↦ 1)
    (fun _ ↦ hαm) (fun _ ↦ one_pos) hμ
    (Real.foxHStrip_nonempty_of_zero_left _ _ _ (fun _ ↦ one_pos)) hw_pos 1
  have ha_shift : (fun _ : Fin 1 ↦ ((1 - α : ℝ) : ℂ) + 1 * ((α + (m : ℝ) : ℝ) : ℂ)) =
      fun _ ↦ ((1 + (m : ℝ) : ℝ) : ℂ) := by
    ext _; push_cast; ring
  have hb_shift : (fun j : Fin (n + m) ↦ b₀ j + 1 * ((1 : ℝ) : ℂ)) = fun j ↦ b₀ j + 1 := by
    ext j; simp
  rw [Complex.cpow_one, ha_shift, hb_shift] at hshift_w
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hfox_shift : Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ ((1 - α : ℝ) : ℂ))
        (fun _ ↦ α + (m : ℝ)) b₀ (fun _ ↦ 1) (w : ℂ) =
      (w : ℂ)⁻¹ * Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ ((1 + (m : ℝ) : ℝ) : ℂ))
        (fun _ ↦ α + (m : ℝ)) (fun j ↦ b₀ j + 1) (fun _ ↦ 1) (w : ℂ) := by
    rw [← hshift_w, inv_mul_cancel_left₀ hw_ne]
  have hpow_pref : ((z ^ (-α) : ℝ) : ℂ) * (w : ℂ)⁻¹ =
      ((z ^ m : ℝ) : ℂ) * (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ (m + n)) := by
    have hr : z ^ (-α) * w⁻¹ = z ^ m * a_top * (α + (m : ℝ)) ^ (m + n) := by
      dsimp only [w, c₀]
      rw [mul_inv_rev, inv_inv, ← Real.rpow_neg hz.le, neg_neg, ← mul_assoc,
        ← Real.rpow_add hz, show -α + (α + (m : ℝ)) = (m : ℝ) by ring, Real.rpow_natCast]
      ring
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hr]
    push_cast
    ring
  obtain ⟨γ, hγ₀, hγ_neg⟩ := Real.exists_lt_mem_foxHStrip_of_zero_left
    (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ ↦ α + (m : ℝ)) b₀ (fun _ ↦ one_pos) 0
  have hγ_lhs : γ ∈ Real.foxHStrip (n + m) 0 1 (n + m)
      (fun _ ↦ ((1 + (m : ℝ) : ℝ) : ℂ)) (fun _ ↦ α + (m : ℝ))
      (fun j ↦ b₀ j + 1) (fun _ ↦ 1) := by
    rw [Real.foxHStrip_zero_left] at hγ₀ ⊢
    intro j hj
    have h1 := hγ₀ j hj
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hγ_rhs : γ ∈ Real.foxHStrip (n + m) 0 1 (n + m)
      (fun _ ↦ (1 : ℂ)) (fun _ ↦ α + (m : ℝ)) b_n (fun _ ↦ 1) := by
    rw [Real.foxHStrip_zero_left] at hγ₀ ⊢
    intro j hj
    have h1 := hγ₀ j hj
    dsimp only [b_n]
    split_ifs with hjn
    · rw [Complex.add_re, Complex.one_re]
      linarith
    · exact h1
  have hfox_eq : (((α + (m : ℝ) : ℝ) : ℂ) ^ m) *
        Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ ((1 + (m : ℝ) : ℝ) : ℂ))
          (fun _ ↦ α + (m : ℝ)) (fun j ↦ b₀ j + 1) (fun _ ↦ 1) (w : ℂ) =
      Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ (1 : ℂ)) (fun _ ↦ α + (m : ℝ)) b_n
        (fun _ ↦ 1) (w : ℂ) := by
    rw [Complex.foxH_eq_foxHContour (fun _ ↦ hαm) (fun _ ↦ one_pos) hw_ne harg_w hγ_lhs,
      Complex.foxH_eq_foxHContour (fun _ ↦ hαm) (fun _ ↦ one_pos) hw_ne harg_w hγ_rhs,
      Complex.foxHContour_def, Complex.foxHContour_def,
      ← mul_left_comm ((2 * Real.pi : ℂ)⁻¹), ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only
    set s_int : ℂ := (γ : ℂ) + (τ : ℂ) * Complex.I
    have hθ_lhs : Complex.foxHTheta (n + m) 0 1 (n + m) (fun _ ↦ ((1 + (m : ℝ) : ℝ) : ℂ))
          (fun _ ↦ α + (m : ℝ)) (fun j ↦ b₀ j + 1) (fun _ ↦ 1) s_int =
        ((∏ i : Fin n, Complex.Gamma (b₀ (Fin.castAdd m i) + 1 - s_int)) *
          (∏ i : Fin m, Complex.Gamma
            (((i.1 + 1 : ℕ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) + (-s_int) + 1))) /
          Complex.Gamma (1 + ((α + (m : ℝ) : ℝ) : ℂ) * (-s_int) + (m : ℂ)) := by
      have hfilt1 : Finset.univ.filter (fun i : Fin 1 ↦ i.1 < 0) = ∅ := by ext i; simp
      have hfilt2 : Finset.univ.filter (fun j : Fin (n + m) ↦ j.1 < n + m) = Finset.univ := by
        ext j; simp
      have hfilt3 : Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ i.1) = Finset.univ := by ext i; simp
      have hfilt4 : Finset.univ.filter (fun j : Fin (n + m) ↦ n + m ≤ j.1) = ∅ := by
        ext j; simp [not_le.mpr j.isLt]
      rw [Complex.foxHTheta_def, hfilt1, hfilt2, hfilt3, hfilt4, Finset.prod_empty, mul_one,
        Finset.prod_empty, mul_one, Fin.prod_univ_one, Fin.prod_univ_add]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [Complex.ofReal_one, one_mul]
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hb : b₀ (Fin.natAdd n i) =
              ((i.1 + 1 : ℕ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) := by
            simp [b₀, eulerCauchyFoxHLowerB_def]
          simp only [Complex.ofReal_one, one_mul, hb]
          congr 1; ring
      · congr 1; push_cast; ring
    have hθ_rhs : Complex.foxHTheta (n + m) 0 1 (n + m) (fun _ ↦ (1 : ℂ))
          (fun _ ↦ α + (m : ℝ)) b_n (fun _ ↦ 1) s_int =
        ((∏ i : Fin n, Complex.Gamma (b₀ (Fin.castAdd m i) + 1 - s_int)) *
          (∏ i : Fin m, Complex.Gamma
            (((i.1 + 1 : ℕ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) + (-s_int)))) /
          Complex.Gamma (1 + ((α + (m : ℝ) : ℝ) : ℂ) * (-s_int)) := by
      have hfilt1 : Finset.univ.filter (fun i : Fin 1 ↦ i.1 < 0) = ∅ := by ext i; simp
      have hfilt2 : Finset.univ.filter (fun j : Fin (n + m) ↦ j.1 < n + m) = Finset.univ := by
        ext j; simp
      have hfilt3 : Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ i.1) = Finset.univ := by ext i; simp
      have hfilt4 : Finset.univ.filter (fun j : Fin (n + m) ↦ n + m ≤ j.1) = ∅ := by
        ext j; simp [not_le.mpr j.isLt]
      rw [Complex.foxHTheta_def, hfilt1, hfilt2, hfilt3, hfilt4, Finset.prod_empty, mul_one,
        Finset.prod_empty, mul_one, Fin.prod_univ_one, Fin.prod_univ_add]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [b_n]
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hnle : ¬ (Fin.natAdd n i).1 < n := by simp
          have hb : b₀ (Fin.natAdd n i) =
              ((i.1 + 1 : ℕ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) := by
            simp [b₀, eulerCauchyFoxHLowerB_def]
          simp only [b_n, hnle, ↓reduceIte, Complex.ofReal_one, one_mul, hb]
          congr 1
      · congr 1; ring
    have ha_ne : ((α + (m : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαm.ne'
    have hno_pole : ∀ r : ℕ, 1 + ((α + (m : ℝ) : ℝ) : ℂ) * (-s_int) ≠ -(r : ℂ) := fun r hr ↦ by
      have hre : (1 + ((α + (m : ℝ) : ℝ) : ℂ) * (-s_int)).re = 1 - (α + (m : ℝ)) * γ := by
        simp [s_int]; ring
      have hr_re : (-(r : ℂ)).re = -(r : ℝ) := by simp
      linarith [congrArg Complex.re hr, mul_neg_of_pos_of_neg hαm hγ_neg,
        Nat.cast_nonneg (α := ℝ) r]
    have hstep := Complex.inv_Gamma_add_nat_mul_prod_fin_Gamma_add_one ha_ne m hno_pole
    rw [hθ_lhs, hθ_rhs]
    set P := ∏ i : Fin n, Complex.Gamma (b₀ (Fin.castAdd m i) + 1 - s_int)
    set Q1 := ∏ i : Fin m, Complex.Gamma
      (((i.1 + 1 : ℕ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) + (-s_int) + 1)
    set Q0 := ∏ i : Fin m, Complex.Gamma
      (((i.1 + 1 : ℕ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ) + (-s_int))
    set G1 := Complex.Gamma (1 + ((α + (m : ℝ) : ℝ) : ℂ) * (-s_int) + (m : ℂ))
    set G0 := Complex.Gamma (1 + ((α + (m : ℝ) : ℝ) : ℂ) * (-s_int))
    have hstep' : G1⁻¹ * Q1 = (((α + (m : ℝ) : ℝ) : ℂ) ^ m)⁻¹ * (G0⁻¹ * Q0) := by
      rw [mul_inv, mul_assoc] at hstep
      exact hstep
    have hpow_ne : (((α + (m : ℝ) : ℝ) : ℂ) ^ m) ≠ 0 := pow_ne_zero m ha_ne
    calc ((α + (m : ℝ) : ℝ) : ℂ) ^ m * (P * Q1 / G1 * (w : ℂ) ^ s_int)
        = P * (((α + (m : ℝ) : ℝ) : ℂ) ^ m * (G1⁻¹ * Q1)) * (w : ℂ) ^ s_int := by
          rw [div_eq_mul_inv]; ring
      _ = P * ((((α + (m : ℝ) : ℝ) : ℂ) ^ m * (((α + (m : ℝ) : ℝ) : ℂ) ^ m)⁻¹) *
            (G0⁻¹ * Q0)) * (w : ℂ) ^ s_int := by rw [hstep']; ring
      _ = P * Q0 / G0 * (w : ℂ) ^ s_int := by
          rw [mul_inv_cancel₀ hpow_ne, one_mul, div_eq_mul_inv]; ring
  have hlhs_eq : MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (eulerCauchyFoxHSol α m n a_top s c₁) z =
      c₁ * ((z ^ m : ℝ) : ℂ) * (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) *
        Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ (1 : ℂ)) (fun _ ↦ α + (m : ℝ)) b_n
          (fun _ ↦ 1) (w : ℂ) := by
    rw [hlhs_fun, riemannLiouvilleDerivOrder_const_mul, hlhs_rl, hfox_shift,
      ← mul_assoc ((z ^ (-α) : ℝ) : ℂ) (w : ℂ)⁻¹, hpow_pref]
    have hpow_split : (((α + (m : ℝ) : ℝ) : ℂ) ^ (m + n)) =
        (((α + (m : ℝ) : ℝ) : ℂ) ^ n) * (((α + (m : ℝ) : ℝ) : ℂ) ^ m) := by
      rw [add_comm m n, pow_add]
    rw [hpow_split]
    calc c₁ * (((z ^ m : ℝ) : ℂ) * (a_top : ℂ) *
          ((((α + (m : ℝ) : ℝ) : ℂ) ^ n) * (((α + (m : ℝ) : ℝ) : ℂ) ^ m)) *
          Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ ((1 + (m : ℝ) : ℝ) : ℂ))
            (fun _ ↦ α + (m : ℝ)) (fun j ↦ b₀ j + 1) (fun _ ↦ 1) (w : ℂ))
        = c₁ * ((z ^ m : ℝ) : ℂ) * (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) *
            ((((α + (m : ℝ) : ℝ) : ℂ) ^ m) *
              Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ ((1 + (m : ℝ) : ℝ) : ℂ))
                (fun _ ↦ α + (m : ℝ)) (fun j ↦ b₀ j + 1) (fun _ ↦ 1) (w : ℂ)) := by ring
      _ = c₁ * ((z ^ m : ℝ) : ℂ) * (a_top : ℂ) * (((α + (m : ℝ) : ℝ) : ℂ) ^ n) *
            Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ (1 : ℂ)) (fun _ ↦ α + (m : ℝ)) b_n
              (fun _ ↦ 1) (w : ℂ) := by rw [hfox_eq]
  rw [hlhs_eq, hrhs]

/-- Specialization of `eulerCauchyFoxHSol_solves_ode` to $0 < \alpha < 1$ using
`MeasureTheory.riemannLiouvilleDeriv`. -/
theorem eulerCauchyFoxHSol_solves_ode_of_lt_one {α : ℝ} {m n : ℕ} (hn : 1 ≤ n)
    (hα : 0 < α) (hα_lt : α < 1) (a : Fin (n + 1) → ℝ) {a_top : ℝ} (ha_top : 0 < a_top)
    (s : Fin n → ℂ)
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    (c₁ : ℂ) {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDeriv α 0 (eulerCauchyFoxHSol α m n a_top s c₁) z =
      ((z ^ m : ℝ) : ℂ) * eulerCauchyOp n a (eulerCauchyFoxHSol α m n a_top s c₁) z := by
  have hfloor : ⌊α⌋₊ = 0 := Nat.floor_eq_zero.mpr hα_lt
  have hα_n : α < (n : ℝ) := lt_of_lt_of_le hα_lt (by exact_mod_cast hn)
  have hode := eulerCauchyFoxHSol_solves_ode (m := m) hα hα_n a ha_top s hfact c₁ hz
  rwa [hfloor, zero_add, MeasureTheory.riemannLiouvilleDerivOrder_one] at hode

/-- Real-valuedness of `eulerCauchyFoxHSol α m n a_top s (c₁ : ℂ)` on $(0, \infty)$ when the
characteristic roots $s$ are closed under complex conjugation via a permutation of `Fin n`. -/
theorem im_eulerCauchyFoxHSol_eq_zero_of_conj_perm {α : ℝ} {m n : ℕ} (hα : 0 < α)
    {a_top : ℝ} (ha_top : 0 < a_top) {s : Fin n → ℂ}
    (hs_conj : ∃ σ : Equiv.Perm (Fin n), ∀ i, s (σ i) = conj (s i))
    (c₁ : ℝ) {z : ℝ} (hz : 0 < z) :
    (eulerCauchyFoxHSol α m n a_top s (c₁ : ℂ) z).im = 0 := by
  obtain ⟨σ, hσ⟩ := hs_conj
  have hαm : 0 < α + (m : ℝ) := by positivity
  have harg_pos : 0 < eulerCauchyFoxHArg α m n a_top z := by
    rw [eulerCauchyFoxHArg_apply]
    exact div_pos (Real.rpow_pos_of_pos hz _) (mul_pos ha_top (pow_pos hαm _))
  let σq : Equiv.Perm (Fin (n + m)) :=
    finSumFinEquiv.symm.trans ((σ.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv)
  have hfox_im : (Complex.foxHAuto (n + m) 0 1 (n + m) (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ))
      (eulerCauchyFoxHLowerB α m n s) (fun _ ↦ 1)
      ((eulerCauchyFoxHArg α m n a_top z : ℝ) : ℂ)).im = 0 := by
    refine Complex.im_foxH_eq_zero_of_conj_perm (σp := Equiv.refl (Fin 1)) (σq := σq)
      (fun _ ↦ Iff.rfl) (fun j ↦ by simp [j.isLt])
      (fun _ ↦ ⟨by simp, rfl⟩) (fun j ↦ ⟨?_, rfl⟩) harg_pos
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) j
    · have hσ_eq : σq (Fin.castAdd m i) = Fin.castAdd m (σ i) := by
        simp [σq, finSumFinEquiv_apply_left]
      rw [hσ_eq, eulerCauchyFoxHLowerB_def, Fin.append_left, Fin.append_left, hσ i]
      rw [map_div₀, map_neg, Complex.conj_ofReal]
    · have hσ_eq : σq (Fin.natAdd n j) = Fin.natAdd n j := by
        simp [σq, finSumFinEquiv_apply_right]
      rw [hσ_eq, eulerCauchyFoxHLowerB_def, Fin.append_right,
        map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [eulerCauchyFoxHSol_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    hfox_im, mul_zero, zero_mul, add_zero]

/-- Real-part ODE theorem for `eulerCauchyFoxHSol` when $0 < \alpha < n$, $0 < a_{\mathrm{top}}$,
$c_1 \in \mathbb{R}$, and the characteristic roots $s$ are closed under complex conjugation. -/
theorem re_eulerCauchyFoxHSol_solves_ode {α : ℝ} {m n : ℕ} (hα : 0 < α) (hα_lt : α < (n : ℝ))
    (a : Fin (n + 1) → ℝ) {a_top : ℝ} (ha_top : 0 < a_top) {s : Fin n → ℂ}
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    (hs_conj : ∃ σ : Equiv.Perm (Fin n), ∀ i, s (σ i) = conj (s i))
    (c₁ : ℝ) {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun t ↦ (eulerCauchyFoxHSol α m n a_top s (c₁ : ℂ) t).re) z =
      z ^ m * realEulerCauchyOp n a
        (fun t ↦ (eulerCauchyFoxHSol α m n a_top s (c₁ : ℂ) t).re) z := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  let c₀ : ℝ := (a_top * (α + (m : ℝ)) ^ (m + n))⁻¹
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hμ := (foxHOmega_eulerCauchyFoxH (m := m) hα_lt).2
  have hν : 0 < ((⌊α⌋₊ + 1 : ℕ) : ℝ) - α := by
    have := Nat.lt_floor_add_one α
    push_cast
    linarith
  let yC := eulerCauchyFoxHSol α m n a_top s (c₁ : ℂ)
  have hyC_eq : yC = fun t ↦ (c₁ : ℂ) * Complex.foxHAuto (n + m) 0 1 (n + m)
      (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ)) (eulerCauchyFoxHLowerB α m n s) (fun _ ↦ 1)
      (((c₀ * t ^ (-(α + (m : ℝ))) : ℝ) : ℂ)) :=
    funext (eulerCauchyFoxHSol_eq_const_mul s (c₁ : ℂ))
  have hint : ∀ y : ℝ, RiemannLiouvilleIntegrable ((⌊α⌋₊ + 1 : ℕ) - α) 0 yC y := fun y ↦ by
    rw [hyC_eq]
    exact riemannLiouvilleIntegrable_const_mul (c₁ : ℂ)
      (Complex.riemannLiouvilleIntegrable_foxH_rpow_neg (m := n + m) (p := 0) (q := n + m)
        (fun _ ↦ 1) (eulerCauchyFoxHLowerB α m n s) (fun _ ↦ hαm) (fun _ ↦ one_pos)
        hμ hc₀_pos hν y)
  exact real_ode_of_complex_ode a
    (fun t ht ↦ im_eulerCauchyFoxHSol_eq_zero_of_conj_perm hα ha_top hs_conj c₁ ht)
    hint hz (eulerCauchyFoxHSol_solves_ode hα hα_lt a ha_top s hfact (c₁ : ℂ) hz)

/-- Specialization of `re_eulerCauchyFoxHSol_solves_ode` to $0 < \alpha < 1$ using
`MeasureTheory.riemannLiouvilleDeriv`. -/
theorem re_eulerCauchyFoxHSol_solves_ode_of_lt_one {α : ℝ} {m n : ℕ} (hn : 1 ≤ n)
    (hα : 0 < α) (hα_lt : α < 1) (a : Fin (n + 1) → ℝ) {a_top : ℝ} (ha_top : 0 < a_top)
    {s : Fin n → ℂ}
    (hfact : (Polynomial.eulerCauchyCharPoly n a).map Complex.ofRealHom =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    (hs_conj : ∃ σ : Equiv.Perm (Fin n), ∀ i, s (σ i) = conj (s i))
    (c₁ : ℝ) {z : ℝ} (hz : 0 < z) :
    MeasureTheory.riemannLiouvilleDeriv α 0
        (fun t ↦ (eulerCauchyFoxHSol α m n a_top s (c₁ : ℂ) t).re) z =
      z ^ m * realEulerCauchyOp n a
        (fun t ↦ (eulerCauchyFoxHSol α m n a_top s (c₁ : ℂ) t).re) z := by
  have hfloor : ⌊α⌋₊ = 0 := Nat.floor_eq_zero.mpr hα_lt
  have hα_n : α < (n : ℝ) := lt_of_lt_of_le hα_lt (by exact_mod_cast hn)
  have hode := re_eulerCauchyFoxHSol_solves_ode (m := m) hα hα_n a ha_top hfact hs_conj c₁ hz
  rwa [hfloor, zero_add, MeasureTheory.riemannLiouvilleDerivOrder_one] at hode

end FoxHRegime

end Papers.arxiv_2405_07285
