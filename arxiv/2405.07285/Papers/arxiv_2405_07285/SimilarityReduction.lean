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
import PaperLib.Analysis.SpecialFunctions.FoxH.WrightOperators

/-!
# Similarity Reduction and Characteristic Root Factorization

Formalizes the similarity substitution $u(x, t) = x^a \varphi(x^{(d-2)/(\alpha+m)} t)$ reducing the
variable-coefficient time-fractional anomalous diffusion PDE to a second-order fractional
Euler–Cauchy ODE, the quadratic factorization of its characteristic polynomial in $\mathbb{C}[X]$
and $\mathbb{R}[X]$ across all discriminant signs, the $d = 2$ degeneration, the $+AC$
constant-term counterexample (`printed_charEq_AC_typo_counterexample`), and explicit ansatz
bridges connecting the anomalous diffusion solution families to `eulerCauchyFoxHSol` and
`eulerCauchyWrightSol`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07285.charSqrtDiscriminant_sq`, `charSqrtDiscriminant_of_nonneg`,
  `charRootPlus_of_nonneg`, `charRootMinus_of_nonneg`, `charRootPair_of_nonneg`,
  `charSqrtDiscriminant_of_neg`, `conj_charSqrtDiscriminant_of_neg`, `conj_charRootPair`,
  `exists_perm_conj_charRootPair`: discriminant square root and conjugate root symmetry.
* `Papers.arxiv_2405_07285.eulerCauchyCharPoly_reducedCoeffs_eq`,
  `eulerCauchyCharPoly_reducedCoeffs_real_eq`, `reducedCoeffs_d_eq_two`,
  `printed_charEq_AC_typo_counterexample`: quadratic factorization ($d \ne 2$), $d = 2$
  degeneration, and the $+AC$ constant-term counterexample.
* `Papers.arxiv_2405_07285.similarityVar_pos`, `similarityVar_d_eq_two`,
  `eulerCauchyOp_reducedCoeffs_d_eq_two`, `realEulerCauchyOp_reducedCoeffs_d_eq_two`,
  `anomalousSpatialOp_ansatz`, `realAnomalousSpatialOp_ansatz`,
  `riemannLiouvilleDerivOrder_ansatz`, `riemannLiouvilleDeriv_ansatz`: similarity substitution
  identities for spatial and Riemann–Liouville time operators.
* `Papers.arxiv_2405_07285.ansatz_solves_anomalous_pde_of_reduced_ode`,
  `riemannLiouvilleDeriv_ansatz_of_reduced_ode`,
  `real_ansatz_solves_real_anomalous_pde_of_reduced_ode`, `re_solves_real_anomalous_pde_order`,
  `re_solves_real_anomalous_pde`, `re_solves_real_anomalous_pde_of_lt_one`,
  `re_solves_real_anomalous_pde_rlDeriv`: ODE-to-PDE reduction and real-part extraction.
* `Papers.arxiv_2405_07285.anomalousFoxHSol_eq_ansatz_eulerCauchyFoxHSol`,
  `anomalousWrightMode_eq_ansatz_eulerCauchyWrightMode`,
  `anomalousWrightSol_eq_ansatz_eulerCauchyWrightSol`,
  `realAnomalousWrightMode_eq_re_ansatz_eulerCauchyWrightMode`,
  `realAnomalousWrightSol_eq_re_ansatz_eulerCauchyWrightSol`,
  `anomalousDegenerateMode_eq_ansatz_eulerCauchyWrightMode`,
  `anomalousDegenerateSol_eq_ansatz_eulerCauchyWrightSol`,
  `realAnomalousDegenerateMode_eq_re_ansatz_eulerCauchyWrightMode`,
  `realAnomalousDegenerateSol_eq_re_ansatz_eulerCauchyWrightSol`: ansatz bridges to
  `eulerCauchyFoxHSol` and `eulerCauchyWrightSol`.

## Source correspondence

* `main.tex` (`arXiv:2405.07285v1`):
  * `\label{main}`, `\label{nem1}` (`main.tex:133-158`): characteristic roots $s_{1,2}$, conjugate
    pairing, and solution bridges for `anomalousFoxHSol`, `anomalousWrightSol`, and
    `anomalousDegenerateSol`.
  * `\label{ansatz}`, `\label{a3}` (`main.tex:385-419`): similarity substitution, reduced
    Euler–Cauchy ODE, quadratic characteristic factorization, and $+AC$ counterexample
    (`main.tex:398`).
-/

public section

open scoped Real ComplexConjugate ContDiff

namespace Papers.arxiv_2405_07285

/-! ### Characteristic Discriminant, Conjugate Root Symmetry, and Quadratic Factorization -/

/-- Squaring `charSqrtDiscriminant A B C` recovers `(charDiscriminant A B C : ℂ)` unconditionally
for all real coefficients $A, B, C \in \mathbb{R}$, regardless of discriminant sign. -/
theorem charSqrtDiscriminant_sq (A B C : ℝ) :
    (charSqrtDiscriminant A B C) ^ 2 = (charDiscriminant A B C : ℂ) := by
  rw [charSqrtDiscriminant_def]
  set D : ℂ := (charDiscriminant A B C : ℂ)
  by_cases hD : D = 0
  · simp [hD]
  · rw [Complex.cpow_def_of_ne_zero hD, ← Complex.exp_nat_mul]
    have hmul : (2 : ℕ) * (Complex.log D * (1 / 2 : ℂ)) = Complex.log D := by
      push_cast; ring
    rw [hmul, Complex.exp_log hD]

/-- When `0 ≤ charDiscriminant A B C`, the principal complex square root `charSqrtDiscriminant`
agrees with the real square root coerced to `ℂ`. -/
theorem charSqrtDiscriminant_of_nonneg {A B C : ℝ} (hD : 0 ≤ charDiscriminant A B C) :
    charSqrtDiscriminant A B C = ((Real.sqrt (charDiscriminant A B C) : ℝ) : ℂ) := by
  rw [charSqrtDiscriminant_def, Real.sqrt_eq_rpow, Complex.ofReal_cpow hD]
  norm_num

/-- When `0 ≤ charDiscriminant A B C`, `charRootPlus` coincides with `realCharRootPlus`. -/
theorem charRootPlus_of_nonneg (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (hD : 0 ≤ charDiscriminant A B C) :
    charRootPlus α m d A B C a = (realCharRootPlus α m d A B C a : ℂ) := by
  rw [charRootPlus_def, realCharRootPlus_def, charSqrtDiscriminant_of_nonneg hD]
  push_cast; rfl

/-- When `0 ≤ charDiscriminant A B C`, `charRootMinus` coincides with `realCharRootMinus`. -/
theorem charRootMinus_of_nonneg (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (hD : 0 ≤ charDiscriminant A B C) :
    charRootMinus α m d A B C a = (realCharRootMinus α m d A B C a : ℂ) := by
  rw [charRootMinus_def, realCharRootMinus_def, charSqrtDiscriminant_of_nonneg hD]
  push_cast; rfl

/-- When `0 ≤ charDiscriminant A B C`, `charRootPair` coincides componentwise with
`realCharRootPair`. -/
theorem charRootPair_of_nonneg (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (hD : 0 ≤ charDiscriminant A B C) :
    charRootPair α m d A B C a = fun i ↦ (realCharRootPair α m d A B C a i : ℂ) := by
  ext i; fin_cases i
  · simp [charRootPlus_of_nonneg α m d A B C a hD]
  · simp [charRootMinus_of_nonneg α m d A B C a hD]

/-- When `charDiscriminant A B C < 0`, `charSqrtDiscriminant A B C` is purely imaginary, equal to
`i * Real.sqrt (-charDiscriminant A B C)`. -/
theorem charSqrtDiscriminant_of_neg {A B C : ℝ} (hD : charDiscriminant A B C < 0) :
    charSqrtDiscriminant A B C =
      ((Real.sqrt (-charDiscriminant A B C) : ℝ) : ℂ) * Complex.I := by
  set r : ℝ := charDiscriminant A B C
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne
  have hneg_pos : 0 < -r := neg_pos.mpr hD
  rw [charSqrtDiscriminant_def, Complex.cpow_def_of_ne_zero hr_ne]
  have hlog : Complex.log (r : ℂ) = ((Real.log (-r) : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (Complex.log (r : ℂ)), Complex.log_re, Complex.log_im,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg hD, Complex.arg_ofReal_of_neg hD]
  have hhalf : Complex.log (r : ℂ) * (1 / 2 : ℂ) =
      ((Real.log (-r) / 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hlog]; push_cast; ring
  rw [hhalf, Complex.exp_add, ← Complex.ofReal_exp, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hneg_pos]
  have hexpI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hexpI]
  congr 2
  ring_nf

/-- When `charDiscriminant A B C < 0`, complex conjugation negates `charSqrtDiscriminant A B C`. -/
theorem conj_charSqrtDiscriminant_of_neg {A B C : ℝ} (hD : charDiscriminant A B C < 0) :
    conj (charSqrtDiscriminant A B C) = -charSqrtDiscriminant A B C := by
  rw [charSqrtDiscriminant_of_neg hD, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- Dichotomy for complex conjugation of `charRootPair`: either `0 ≤ charDiscriminant A B C` and
both roots are real (fixed by `conj`), or `charDiscriminant A B C < 0` and `conj` swaps the two
roots via `Equiv.swap 0 1`. -/
theorem conj_charRootPair (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    (0 ≤ charDiscriminant A B C ∧
      ∀ i : Fin 2, conj (charRootPair α m d A B C a i) = charRootPair α m d A B C a i) ∨
    (charDiscriminant A B C < 0 ∧
      ∀ i : Fin 2, conj (charRootPair α m d A B C a i) =
        charRootPair α m d A B C a (Equiv.swap 0 1 i)) := by
  rcases le_or_gt 0 (charDiscriminant A B C) with hD | hD
  · left
    refine ⟨hD, fun i ↦ ?_⟩
    rw [charRootPair_of_nonneg α m d A B C a hD, Complex.conj_ofReal]
  · right
    refine ⟨hD, fun i ↦ ?_⟩
    fin_cases i
    · change conj (charRootPair α m d A B C a 0) = charRootPair α m d A B C a 1
      simp [charRootPlus_def, charRootMinus_def, conj_charSqrtDiscriminant_of_neg hD,
        map_ofNat, sub_eq_add_neg]
    · change conj (charRootPair α m d A B C a 1) = charRootPair α m d A B C a 0
      simp [charRootPlus_def, charRootMinus_def, conj_charSqrtDiscriminant_of_neg hD,
        map_ofNat, sub_eq_add_neg]

/-- For all real parameters, complex conjugation permutes `charRootPair α m d A B C a` by a
permutation `σ : Equiv.Perm (Fin 2)`. -/
theorem exists_perm_conj_charRootPair (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    ∃ σ : Equiv.Perm (Fin 2),
      ∀ i : Fin 2, charRootPair α m d A B C a (σ i) = conj (charRootPair α m d A B C a i) := by
  rcases conj_charRootPair α m d A B C a with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨Equiv.refl _, fun i ↦ (h i).symm⟩
  · exact ⟨Equiv.swap 0 1, fun i ↦ (h i).symm⟩

/-- Complex quadratic factorization of the Euler–Cauchy characteristic polynomial of
`reducedCoeffs α m d A B C a` into linear factors over `charRootPair α m d A B C a` when `0 < A`,
`d ≠ 2`, and `0 < α + (m : ℝ)`. -/
theorem eulerCauchyCharPoly_reducedCoeffs_eq {α : ℝ} {m : ℕ} {d A : ℝ} (B C a : ℝ)
    (hA : 0 < A) (hd : d ≠ 2) (hαm : 0 < α + (m : ℝ)) :
    (Polynomial.eulerCauchyCharPoly 2 (reducedCoeffs α m d A B C a)).map Complex.ofRealHom =
      Polynomial.C (reducedCoeffs α m d A B C a 2 : ℂ) *
        ∏ i : Fin 2, (Polynomial.X - Polynomial.C (charRootPair α m d A B C a i)) := by
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hd_ne : (d : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd)
  have hαm_ne : (α : ℂ) + (m : ℂ) ≠ 0 := by exact_mod_cast hαm.ne'
  rw [Polynomial.eulerCauchyCharPoly_map, Polynomial.eulerCauchyCharPoly_def,
    Fin.sum_univ_three, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Finset.range_zero, Finset.prod_empty,
    Finset.range_one, Finset.prod_singleton, Nat.cast_zero, map_zero, sub_zero,
    Finset.prod_range_succ, Nat.cast_one, map_one, Complex.ofRealHom_eq_coe,
    reducedCoeffs_zero, reducedCoeffs_one, reducedCoeffs_two, charRootPair_zero, charRootPair_one]
  set c₀ : ℂ := ((A * a ^ 2 - A * a + B * a + C : ℝ) : ℂ)
  set c₁ : ℂ := ((((d - 2) / (α + (m : ℝ))) *
    (A * (d - 2) / (α + (m : ℝ)) + B + 2 * A * a - A) : ℝ) : ℂ)
  set c₂ : ℂ := ((A * (d - 2) ^ 2 / (α + (m : ℝ)) ^ 2 : ℝ) : ℂ)
  set s₁ : ℂ := charRootPlus α m d A B C a
  set s₂ : ℂ := charRootMinus α m d A B C a
  have hsum : -c₂ * (s₁ + s₂) = c₁ - c₂ := by
    simp only [c₁, c₂, s₁, s₂, charRootPlus_def, charRootMinus_def]
    push_cast
    have h2 : (2 : ℂ) * ((2 : ℂ) - (d : ℂ)) = -(2 * ((d : ℂ) - 2)) := by ring
    rw [h2]
    field_simp [hA_ne, hd_ne, hαm_ne]
    ring
  have hprod : c₂ * s₁ * s₂ = c₀ := by
    have hsq := charSqrtDiscriminant_sq A B C
    rw [charDiscriminant_apply] at hsq
    have hs12 : s₁ * s₂ =
        ((((α + (m : ℝ)) / (2 * (2 - d)) : ℝ) : ℂ) ^ 2) *
          ((((B / A + 2 * a - 1 : ℝ) : ℂ) ^ 2) - (charSqrtDiscriminant A B C) ^ 2) := by
      simp only [s₁, s₂, charRootPlus_def, charRootMinus_def]
      ring
    rw [mul_assoc, hs12, hsq]
    simp only [c₀, c₂]
    push_cast
    have h2 : (2 : ℂ) * ((2 : ℂ) - (d : ℂ)) = -(2 * ((d : ℂ) - 2)) := by ring
    rw [h2]
    field_simp [hA_ne, hd_ne, hαm_ne]
    ring
  have hc₀ : Polynomial.C c₀ = Polynomial.C c₂ * Polynomial.C s₁ * Polynomial.C s₂ := by
    rw [← map_mul, ← map_mul, hprod]
  have hc₁ : Polynomial.C c₁ =
      Polynomial.C c₂ - Polynomial.C c₂ * (Polynomial.C s₁ + Polynomial.C s₂) := by
    rw [← map_add, ← map_mul, ← map_sub]
    congr 1; linear_combination -hsum
  rw [hc₀, hc₁]
  ring

/-- Real quadratic factorization of `Polynomial.eulerCauchyCharPoly 2 (reducedCoeffs α m d A B C a)`
over `ℝ[X]` when `0 < A`, `d ≠ 2`, `0 < α + (m : ℝ)`, and `0 ≤ charDiscriminant A B C`. -/
theorem eulerCauchyCharPoly_reducedCoeffs_real_eq {α : ℝ} {m : ℕ} {d A B C : ℝ} (a : ℝ)
    (hA : 0 < A) (hd : d ≠ 2) (hαm : 0 < α + (m : ℝ)) (hD : 0 ≤ charDiscriminant A B C) :
    Polynomial.eulerCauchyCharPoly 2 (reducedCoeffs α m d A B C a) =
      Polynomial.C (reducedCoeffs α m d A B C a 2) *
        ∏ i : Fin 2, (Polynomial.X - Polynomial.C (realCharRootPair α m d A B C a i)) := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [eulerCauchyCharPoly_reducedCoeffs_eq B C a hA hd hαm, charRootPair_of_nonneg α m d A B C a hD]
  simp [Polynomial.map_mul]

/-- At the critical spatial exponent $d = 2$, the first- and second-order coefficients of
`reducedCoeffs α m 2 A B C a` vanish and the zeroth coefficient equals `charConstantK A B C a`. -/
theorem reducedCoeffs_d_eq_two (α : ℝ) (m : ℕ) (A B C a : ℝ) :
    reducedCoeffs α m 2 A B C a 0 = charConstantK A B C a ∧
      reducedCoeffs α m 2 A B C a 1 = 0 ∧
      reducedCoeffs α m 2 A B C a 2 = 0 := by
  refine ⟨by simp [charConstantK_apply], by simp, by simp⟩

/-- Counterexample for the printed $+AC$ constant term in the reduced characteristic equation:
at $(A, B, C, a, d, \alpha, m) = (2, 1, 1, 0, 1, 1, 0)$, the characteristic root
$s_1 = \mathrm{charRootPlus}\,1\,0\,1\,2\,1\,1\,0$ annihilates
`Polynomial.eulerCauchyCharPoly 2 (reducedCoeffs 1 0 1 2 1 1 0)` (constant term $C = 1$), whereas
replacing $+C$ by $+AC = 2$ evaluates to $1 \ne 0$. -/
theorem printed_charEq_AC_typo_counterexample :
    let s₁ : ℂ := charRootPlus 1 0 1 2 1 1 0
    Polynomial.aeval s₁ (Polynomial.eulerCauchyCharPoly 2 (reducedCoeffs 1 0 1 2 1 1 0)) = 0 ∧
      ((2 * (1 - 2) ^ 2 / (1 + (0 : ℝ)) ^ 2 : ℝ) : ℂ) * s₁ * (s₁ - 1) +
        ((((1 - 2) / (1 + (0 : ℝ))) *
          (2 * (1 - 2) / (1 + (0 : ℝ)) + 1 + 2 * (2 * 0 - 1)) : ℝ) : ℂ) * s₁ +
        ((2 * 0 * (0 - 1) + 1 * 0 + 2 * 1 : ℝ) : ℂ) = 1 := by
  intro s₁
  have hfact := eulerCauchyCharPoly_reducedCoeffs_eq (α := 1) (m := 0) (d := 1) (A := 2)
    1 1 0 (by positivity) (by norm_num) (by positivity)
  have hroot : Polynomial.aeval s₁
      (Polynomial.eulerCauchyCharPoly 2 (reducedCoeffs 1 0 1 2 1 1 0)) = 0 := by
    have hmap : Complex.ofRealHom = algebraMap ℝ ℂ := rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hmap, hfact]
    simp [s₁]
  refine ⟨hroot, ?_⟩
  have hexpand : Polynomial.aeval s₁
      (Polynomial.eulerCauchyCharPoly 2 (reducedCoeffs 1 0 1 2 1 1 0)) =
      ((2 * (1 - 2) ^ 2 / (1 + (0 : ℝ)) ^ 2 : ℝ) : ℂ) * s₁ * (s₁ - 1) +
        ((((1 - 2) / (1 + (0 : ℝ))) *
          (2 * (1 - 2) / (1 + (0 : ℝ)) + 1 + 2 * (2 * 0 - 1)) : ℝ) : ℂ) * s₁ + 1 := by
    rw [Polynomial.eulerCauchyCharPoly_def, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Finset.range_zero, Finset.prod_empty,
      Finset.range_one, Finset.prod_singleton, Nat.cast_zero, map_zero, sub_zero,
      Finset.prod_range_succ, Nat.cast_one, map_one, map_add, map_mul, map_sub,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      reducedCoeffs_zero, reducedCoeffs_one, reducedCoeffs_two]
    norm_num; ring
  rw [hroot] at hexpand
  have hdiff : ((2 * (1 - 2) ^ 2 / (1 + (0 : ℝ)) ^ 2 : ℝ) : ℂ) * s₁ * (s₁ - 1) +
      ((((1 - 2) / (1 + (0 : ℝ))) *
        (2 * (1 - 2) / (1 + (0 : ℝ)) + 1 + 2 * (2 * 0 - 1)) : ℝ) : ℂ) * s₁ +
      ((2 * 0 * (0 - 1) + 1 * 0 + 2 * 1 : ℝ) : ℂ) =
      (((2 * (1 - 2) ^ 2 / (1 + (0 : ℝ)) ^ 2 : ℝ) : ℂ) * s₁ * (s₁ - 1) +
        ((((1 - 2) / (1 + (0 : ℝ))) *
          (2 * (1 - 2) / (1 + (0 : ℝ)) + 1 + 2 * (2 * 0 - 1)) : ℝ) : ℂ) * s₁ + 1) + 1 := by
    push_cast; ring
  rw [hdiff, ← hexpand, zero_add]

/-! ### Similarity Substitution, PDE Reduction, and Solution Bridges -/

section SimilaritySubstitution

open Filter MeasureTheory Set
open scoped Topology

private lemma deriv_ofReal_comp_aux (f : ℝ → ℝ) (z : ℝ) :
    deriv (fun x : ℝ ↦ (f x : ℂ)) z = ((deriv f z : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt (fun hg ↦
      hf (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp z hg)),
      Complex.ofReal_zero]

private lemma ofReal_iteratedDeriv_aux (k : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    ((iteratedDeriv k f z : ℝ) : ℂ) = iteratedDeriv k (fun x : ℝ ↦ (f x : ℂ)) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv k
      (fun u : ℝ ↦ (f u : ℂ)) = fun u ↦ ((iteratedDeriv k f u : ℝ) : ℂ) from
      funext fun u ↦ (ih u).symm, deriv_ofReal_comp_aux]

private lemma riemannLiouvilleDerivOrder_const_mul_aux (N : ℕ) (ν a : ℝ) (c : ℂ) (f : ℝ → ℂ)
    (z : ℝ) :
    riemannLiouvilleDerivOrder N ν a (fun t ↦ c * f t) z =
      c * riemannLiouvilleDerivOrder N ν a f z := by
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def, show riemannLiouvilleIntegral
      ((N : ℝ) - ν) a (fun t ↦ c * f t) = fun y ↦ c * riemannLiouvilleIntegral ((N : ℝ) - ν) a
      f y from funext fun y ↦ by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
          rw [Complex.real_smul, Complex.real_smul]; ring,
    iteratedDeriv_const_mul_field]

private lemma hasDerivAt_rpow_mul_comp_ansatz {p r t x : ℝ} (hx : 0 < x)
    {g : ℝ → ℂ} (hg : DifferentiableAt ℝ g (x ^ p * t)) :
    HasDerivAt (fun y : ℝ ↦ ((y ^ r : ℝ) : ℂ) * g (y ^ p * t))
      (((r : ℂ) * ((x ^ (r - 1) : ℝ) : ℂ) * g (x ^ p * t)) +
        ((p * t : ℝ) : ℂ) * ((x ^ (r + p - 1) : ℝ) : ℂ) * deriv g (x ^ p * t)) x := by
  have hr : HasDerivAt (fun y : ℝ ↦ ((y ^ r : ℝ) : ℂ)) ((r * x ^ (r - 1) : ℝ) : ℂ) x := by
    simpa [one_mul, mul_comm] using
      ((hasDerivAt_id' x).rpow_const (p := r) (Or.inl hx.ne')).ofReal_comp
  have hcomp : HasDerivAt (fun y : ℝ ↦ g (y ^ p * t))
      (((p * x ^ (p - 1) * t : ℝ) : ℂ) * deriv g (x ^ p * t)) x := by
    simpa [Function.comp_def, Complex.real_smul, one_mul] using hg.hasDerivAt.scomp x
      (((hasDerivAt_id' x).rpow_const (p := p) (Or.inl hx.ne')).mul_const t)
  refine (hr.mul hcomp).congr_deriv ?_
  rw [show ((r * x ^ (r - 1) : ℝ) : ℂ) * g (x ^ p * t) +
        ((x ^ r : ℝ) : ℂ) * (((p * x ^ (p - 1) * t : ℝ) : ℂ) * deriv g (x ^ p * t)) =
      (r : ℂ) * ((x ^ (r - 1) : ℝ) : ℂ) * g (x ^ p * t) +
        ((x ^ r * (p * x ^ (p - 1) * t) : ℝ) : ℂ) * deriv g (x ^ p * t) by push_cast; ring,
    show x ^ r * (p * x ^ (p - 1) * t) = p * t * x ^ (r + p - 1) by
      rw [show x ^ r * (p * x ^ (p - 1) * t) = p * t * (x ^ r * x ^ (p - 1)) by ring,
        ← Real.rpow_add hx, show r + (p - 1) = r + p - 1 by ring],
    Complex.ofReal_mul]

private lemma similarityVar_rpow_prefactor (α : ℝ) (m : ℕ) (d a : ℝ)
    (hαm : α + (m : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    x ^ a * x ^ ((d - 2) * α / (α + (m : ℝ))) * (similarityVar α m d x t) ^ m =
      t ^ m * x ^ (a + d - 2) := by
  rw [similarityVar_apply, mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx.le,
    show x ^ a * x ^ ((d - 2) * α / (α + (m : ℝ))) *
        (x ^ (((d - 2) / (α + (m : ℝ))) * (m : ℝ)) * t ^ m) =
      t ^ m * (x ^ a * x ^ ((d - 2) * α / (α + (m : ℝ))) *
        x ^ (((d - 2) / (α + (m : ℝ))) * (m : ℝ))) by ring,
    ← Real.rpow_add hx, ← Real.rpow_add hx,
    show a + (d - 2) * α / (α + (m : ℝ)) + ((d - 2) / (α + (m : ℝ))) * (m : ℝ) =
      a + d - 2 by field_simp [hαm]; ring]

/-- Positivity of `similarityVar α m d x t` when `0 < x` and `0 < t`. -/
theorem similarityVar_pos (α : ℝ) (m : ℕ) (d : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    0 < similarityVar α m d x t := by
  rw [similarityVar_apply]; exact mul_pos (Real.rpow_pos_of_pos hx _) ht

/-- At the critical spatial exponent $d = 2$, `similarityVar α m 2 x t` reduces to `t`. -/
theorem similarityVar_d_eq_two (α : ℝ) (m : ℕ) (x t : ℝ) : similarityVar α m 2 x t = t := by
  rw [similarityVar_apply, sub_self, zero_div, Real.rpow_zero, one_mul]

/-- At $d = 2$, `eulerCauchyOp 2 (reducedCoeffs ...)` reduces to the zeroth-order operator with
constant coefficient `charConstantK A B C a`. -/
theorem eulerCauchyOp_reducedCoeffs_d_eq_two (α : ℝ) (m : ℕ) (A B C a : ℝ) (φ : ℝ → ℂ) (z : ℝ) :
    eulerCauchyOp 2 (reducedCoeffs α m 2 A B C a) φ z =
      eulerCauchyOp 0 (fun _ ↦ charConstantK A B C a) φ z := by
  rw [eulerCauchyOp_apply, eulerCauchyOp_apply, Fin.sum_univ_three, Fin.sum_univ_one]
  simp [reducedCoeffs_zero, reducedCoeffs_one, reducedCoeffs_two, charConstantK_apply]

/-- Real counterpart of `eulerCauchyOp_reducedCoeffs_d_eq_two`. -/
theorem realEulerCauchyOp_reducedCoeffs_d_eq_two (α : ℝ) (m : ℕ) (A B C a : ℝ) (φ : ℝ → ℝ) (z : ℝ) :
    realEulerCauchyOp 2 (reducedCoeffs α m 2 A B C a) φ z =
      realEulerCauchyOp 0 (fun _ ↦ charConstantK A B C a) φ z := by
  rw [realEulerCauchyOp_apply, realEulerCauchyOp_apply, Fin.sum_univ_three, Fin.sum_univ_one]
  simp [reducedCoeffs_zero, reducedCoeffs_one, reducedCoeffs_two, charConstantK_apply]

/-- Exact spatial operator identity under the similarity substitution
$u(x, t) = x^a \varphi(x^{(d-2)/(\alpha+m)} t)$ over $\mathbb{C}$ for $\varphi \in C^2(0, \infty)$.
-/
theorem anomalousSpatialOp_ansatz (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0)) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    anomalousSpatialOp d A B C (fun y s ↦ ((y ^ a : ℝ) : ℂ) * φ (similarityVar α m d y s)) x t =
      ((x ^ (a + d - 2) : ℝ) : ℂ) *
        eulerCauchyOp 2 (reducedCoeffs α m d A B C a) φ (similarityVar α m d x t) := by
  let p : ℝ := (d - 2) / (α + (m : ℝ))
  let z : ℝ := similarityVar α m d x t
  have hz : 0 < z := similarityVar_pos α m d hx ht
  have hz_eq : x ^ p * t = z := (similarityVar_apply α m d x t).symm
  have hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0) := hφ.differentiableOn (by norm_num)
  have hφ'_diff : DifferentiableOn ℝ (deriv φ) (Set.Ioi 0) := by
    simpa only [iteratedDeriv_one] using (hφ.differentiableOn_iteratedDerivWithin (m := 1)
      (by norm_num) isOpen_Ioi.uniqueDiffOn).congr (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm
  have hu_eq : (fun y ↦ ((y ^ a : ℝ) : ℂ) * φ (similarityVar α m d y t)) =
      fun y ↦ ((y ^ a : ℝ) : ℂ) * φ (y ^ p * t) := by ext y; simp [p, similarityVar_apply]
  have hd_on : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s ↦ ((s ^ a : ℝ) : ℂ) * φ (s ^ p * t))
      ((a : ℂ) * ((y ^ (a - 1) : ℝ) : ℂ) * φ (y ^ p * t) +
        ((p * t : ℝ) : ℂ) * ((y ^ (a + p - 1) : ℝ) : ℂ) * deriv φ (y ^ p * t)) y :=
    fun y (hy : 0 < y) ↦ hasDerivAt_rpow_mul_comp_ansatz hy
      ((hφ_diff _ (mul_pos (Real.rpow_pos_of_pos hy _) ht)).differentiableAt
        (isOpen_Ioi.mem_nhds (mul_pos (Real.rpow_pos_of_pos hy _) ht)))
  have hev : deriv (fun y ↦ ((y ^ a : ℝ) : ℂ) * φ (y ^ p * t)) =ᶠ[𝓝 x]
      fun y ↦ (a : ℂ) * (((y ^ (a - 1) : ℝ) : ℂ) * φ (y ^ p * t)) +
        ((p * t : ℝ) : ℂ) * (((y ^ (a + p - 1) : ℝ) : ℂ) * deriv φ (y ^ p * t)) :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ by rw [(hd_on y hy).deriv]; ring
  have hsum : HasDerivAt
      (fun y ↦ (a : ℂ) * (((y ^ (a - 1) : ℝ) : ℂ) * φ (y ^ p * t)) +
        ((p * t : ℝ) : ℂ) * (((y ^ (a + p - 1) : ℝ) : ℂ) * deriv φ (y ^ p * t))) _ x :=
    ((hasDerivAt_rpow_mul_comp_ansatz (r := a - 1) hx (hz_eq ▸ (hφ_diff z hz).differentiableAt
        (isOpen_Ioi.mem_nhds hz))).const_mul (a : ℂ)).add
      ((hasDerivAt_rpow_mul_comp_ansatz (r := a + p - 1) hx
        (hz_eq ▸ (hφ'_diff z hz).differentiableAt
          (isOpen_Ioi.mem_nhds hz))).const_mul ((p * t : ℝ) : ℂ))
  have hz_def : (z : ℂ) = ((x ^ p : ℝ) : ℂ) * (t : ℂ) := by rw [← hz_eq, Complex.ofReal_mul]
  rw [anomalousSpatialOp_apply, eulerCauchyOp_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, mul_one, iteratedDeriv_zero, Fin.val_one, pow_one,
    iteratedDeriv_one, Fin.val_two, reducedCoeffs_zero,
    show reducedCoeffs α m d A B C a 1 = p * (A * p + B + 2 * A * a - A) by
      rw [reducedCoeffs_one, mul_div_assoc],
    show reducedCoeffs α m d A B C a 2 = A * p ^ 2 by
      rw [reducedCoeffs_two, mul_div_assoc, ← div_pow]]
  rw [hu_eq, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hsum.deriv, (hd_on x hx).deriv,
    hz_eq, hz_def,
    show deriv (deriv φ) z = iteratedDeriv 2 φ z by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show a - 1 - 1 = a - 2 by ring, show a - 1 + p - 1 = a + p - 2 by ring,
    show a + p - 1 - 1 = a + p - 2 by ring, show a + p - 1 + p - 1 = a + 2 * p - 2 by ring]
  have cx0 (r s : ℝ) (h : r + s = a + d - 2) :
      ((x ^ r : ℝ) : ℂ) * ((x ^ s : ℝ) : ℂ) = ((x ^ (a + d - 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hx, h]
  have cxp (r s : ℝ) (h : r + s = a + d - 2 + p) : ((x ^ r : ℝ) : ℂ) * ((x ^ s : ℝ) : ℂ) =
      ((x ^ (a + d - 2) : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hx, h, Real.rpow_add hx, Complex.ofReal_mul]
  have cx3 : ((x ^ d : ℝ) : ℂ) * ((x ^ (a + 2 * p - 2) : ℝ) : ℂ) =
      ((x ^ (a + d - 2) : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ) * ((x ^ p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hx,
      show d + (a + 2 * p - 2) = a + d - 2 + (p + p) by ring, Real.rpow_add hx,
      Real.rpow_add hx, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]
  push_cast
  linear_combination (A : ℂ) * (a : ℂ) * ((a : ℂ) - 1) * φ z * cx0 d (a - 2) (by ring) +
    (A : ℂ) * (p : ℂ) * (t : ℂ) * ((2 * (a : ℂ) + (p : ℂ) - 1) * deriv φ z) *
      cxp d (a + p - 2) (by ring) +
    (A : ℂ) * ((p : ℂ) * (t : ℂ)) ^ 2 * iteratedDeriv 2 φ z * cx3 +
    (B : ℂ) * (a : ℂ) * φ z * cx0 (d - 1) (a - 1) (by ring) +
    (B : ℂ) * (p : ℂ) * (t : ℂ) * deriv φ z * cxp (d - 1) (a + p - 1) (by ring) +
    (C : ℂ) * φ z * cx0 (d - 2) a (by ring)

/-- Exact real spatial operator identity under the similarity substitution
$u(x, t) = x^a \varphi(x^{(d-2)/(\alpha+m)} t)$ for $\varphi \in C^2(0, \infty)$. -/
theorem realAnomalousSpatialOp_ansatz (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0)) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    realAnomalousSpatialOp d A B C (fun y s ↦ y ^ a * φ (similarityVar α m d y s)) x t =
      x ^ (a + d - 2) *
        realEulerCauchyOp 2 (reducedCoeffs α m d A B C a) φ (similarityVar α m d x t) := by
  have hC := anomalousSpatialOp_ansatz α m d A B C a
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hφ) hx ht
  have hfun : (fun y ↦ ((y ^ a * φ (similarityVar α m d y t) : ℝ) : ℂ)) =
      fun y ↦ ((y ^ a : ℝ) : ℂ) * (φ (similarityVar α m d y t) : ℂ) := by
    ext y; rw [Complex.ofReal_mul]
  apply Complex.ofReal_injective
  rw [realAnomalousSpatialOp_apply, Complex.ofReal_mul, realEulerCauchyOp_apply, Complex.ofReal_sum]
  rw [anomalousSpatialOp_apply, eulerCauchyOp_apply] at hC
  push_cast at hC ⊢
  rw [← deriv_ofReal_comp_aux, ofReal_iteratedDeriv_aux 2, hfun]
  simpa only [ofReal_iteratedDeriv_aux, Function.comp_def, Complex.ofRealCLM_apply] using hC

/-- Positive-dilation scaling of the arbitrary-order left-sided Riemann–Liouville time derivative
under the similarity ansatz $u(x, s) = x^a \varphi(x^{(d-2)/(\alpha+m)} s)$. -/
theorem riemannLiouvilleDerivOrder_ansatz (N : ℕ) (α : ℝ) (m : ℕ) (d a : ℝ)
    (φ : ℝ → ℂ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    riemannLiouvilleDerivOrder N α 0 (fun s ↦ ((x ^ a : ℝ) : ℂ) * φ (similarityVar α m d x s)) t =
      ((x ^ a : ℝ) : ℂ) * ((x ^ ((d - 2) * α / (α + (m : ℝ))) : ℝ) : ℂ) *
        riemannLiouvilleDerivOrder N α 0 φ (similarityVar α m d x t) := by
  let c : ℝ := x ^ ((d - 2) / (α + (m : ℝ)))
  have hc : 0 < c := Real.rpow_pos_of_pos hx _
  rw [show (fun s ↦ ((x ^ a : ℝ) : ℂ) * φ (similarityVar α m d x s)) =
      fun s ↦ ((x ^ a : ℝ) : ℂ) * φ (c * s) from funext fun s ↦ by simp [c, similarityVar_apply],
    riemannLiouvilleDerivOrder_const_mul_aux,
    riemannLiouvilleDerivOrder_comp_mul_left_of_pos hc N α φ t, Complex.real_smul,
    show c ^ α = x ^ ((d - 2) * α / (α + (m : ℝ))) by
      dsimp only [c]; rw [← Real.rpow_mul hx.le, div_mul_eq_mul_div],
    similarityVar_apply]
  ring

/-- Positive-dilation scaling of `MeasureTheory.riemannLiouvilleDeriv` under the similarity ansatz.
-/
theorem riemannLiouvilleDeriv_ansatz (α : ℝ) (m : ℕ) (d a : ℝ)
    (φ : ℝ → ℂ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    riemannLiouvilleDeriv α 0
        (fun s ↦ ((x ^ a : ℝ) : ℂ) * φ (similarityVar α m d x s)) t =
      ((x ^ a : ℝ) : ℂ) * ((x ^ ((d - 2) * α / (α + (m : ℝ))) : ℝ) : ℂ) *
        riemannLiouvilleDeriv α 0 φ (similarityVar α m d x t) := by
  rw [← riemannLiouvilleDerivOrder_one, ← riemannLiouvilleDerivOrder_one]
  exact riemannLiouvilleDerivOrder_ansatz 1 α m d a φ hx t

/-- If $\varphi \in C^2(0, \infty)$ solves the reduced fractional Euler–Cauchy ODE of order
$(N, \alpha)$, then $u(x, t) = x^a \varphi(x^{(d-2)/(\alpha+m)} t)$ solves the complex anomalous
diffusion PDE `(1)` on $(0, \infty)^2$. -/
theorem ansatz_solves_anomalous_pde_of_reduced_ode (N : ℕ) (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (hαm : α + (m : ℝ) ≠ 0) {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hode : ∀ z > 0, riemannLiouvilleDerivOrder N α 0 φ z =
      ((z ^ m : ℝ) : ℂ) * eulerCauchyOp 2 (reducedCoeffs α m d A B C a) φ z)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    riemannLiouvilleDerivOrder N α 0
        (fun s ↦ ((x ^ a : ℝ) : ℂ) * φ (similarityVar α m d x s)) t =
      ((t ^ m : ℝ) : ℂ) *
        anomalousSpatialOp d A B C
          (fun y s ↦ ((y ^ a : ℝ) : ℂ) * φ (similarityVar α m d y s)) x t := by
  have hz : 0 < similarityVar α m d x t := similarityVar_pos α m d hx ht
  rw [riemannLiouvilleDerivOrder_ansatz N α m d a φ hx t, hode _ hz,
    anomalousSpatialOp_ansatz α m d A B C a hφ hx ht]
  have hpow := congrArg ((↑) : ℝ → ℂ) (similarityVar_rpow_prefactor α m d a hαm hx t)
  simp only [Complex.ofReal_mul] at hpow
  rw [← mul_assoc ((_ : ℂ) * _), ← mul_assoc, hpow]

/-- Specialization of `ansatz_solves_anomalous_pde_of_reduced_ode` to
`MeasureTheory.riemannLiouvilleDeriv`. -/
theorem riemannLiouvilleDeriv_ansatz_of_reduced_ode (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (hαm : α + (m : ℝ) ≠ 0) {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hode : ∀ z > 0, riemannLiouvilleDeriv α 0 φ z =
      ((z ^ m : ℝ) : ℂ) * eulerCauchyOp 2 (reducedCoeffs α m d A B C a) φ z)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    riemannLiouvilleDeriv α 0
        (fun s ↦ ((x ^ a : ℝ) : ℂ) * φ (similarityVar α m d x s)) t =
      ((t ^ m : ℝ) : ℂ) *
        anomalousSpatialOp d A B C
          (fun y s ↦ ((y ^ a : ℝ) : ℂ) * φ (similarityVar α m d y s)) x t := by
  rw [← riemannLiouvilleDerivOrder_one]
  exact ansatz_solves_anomalous_pde_of_reduced_ode 1 α m d A B C a hαm hφ
    (fun z hz ↦ by rw [riemannLiouvilleDerivOrder_one]; exact hode z hz) hx ht

/-- Real similarity reduction from a real reduced Euler–Cauchy ODE solution $\varphi \in C^2$ to
the real anomalous diffusion PDE on $(0, \infty)^2$. -/
theorem real_ansatz_solves_real_anomalous_pde_of_reduced_ode (N : ℕ) (α : ℝ) (m : ℕ)
    (d A B C a : ℝ) (hαm : α + (m : ℝ) ≠ 0) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hode : ∀ z > 0, riemannLiouvilleDerivOrder N α 0 φ z =
      z ^ m * realEulerCauchyOp 2 (reducedCoeffs α m d A B C a) φ z)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    riemannLiouvilleDerivOrder N α 0 (fun s ↦ x ^ a * φ (similarityVar α m d x s)) t =
      t ^ m *
        realAnomalousSpatialOp d A B C (fun y s ↦ y ^ a * φ (similarityVar α m d y s)) x t := by
  let c : ℝ := x ^ ((d - 2) / (α + (m : ℝ)))
  rw [show (fun s ↦ x ^ a * φ (similarityVar α m d x s)) = (x ^ a) • (fun s ↦ φ (c * s)) from
      funext fun s ↦ by simp [c, similarityVar_apply, smul_eq_mul],
    riemannLiouvilleDerivOrder_smul,
    riemannLiouvilleDerivOrder_comp_mul_left_of_pos (Real.rpow_pos_of_pos hx _) N α φ t,
    smul_eq_mul, smul_eq_mul,
    show c ^ α = x ^ ((d - 2) * α / (α + (m : ℝ))) by
      dsimp only [c]; rw [← Real.rpow_mul hx.le, div_mul_eq_mul_div],
    show c * t = similarityVar α m d x t from (similarityVar_apply α m d x t).symm,
    hode _ (similarityVar_pos α m d hx ht),
    realAnomalousSpatialOp_ansatz α m d A B C a hφ hx ht]
  linear_combination (realEulerCauchyOp 2 (reducedCoeffs α m d A B C a) φ
    (similarityVar α m d x t)) * similarityVar_rpow_prefactor α m d a hαm hx t

/-- Extracts a real anomalous diffusion PDE solution of arbitrary fractional derivative ceiling
`N` from a complex PDE solution `uC` whose imaginary part vanishes on $(0, \infty)^2$. -/
theorem re_solves_real_anomalous_pde_order (N : ℕ) (α : ℝ) (m : ℕ) (d A B C : ℝ)
    (uC : ℝ → ℝ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (him : ∀ y > 0, ∀ s > 0, (uC y s).im = 0)
    (hint : ∀ y > 0, RiemannLiouvilleIntegrable ((N : ℝ) - α) 0 (fun s ↦ uC x s) y)
    (hpde : riemannLiouvilleDerivOrder N α 0 (fun s ↦ uC x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C uC x t) :
    riemannLiouvilleDerivOrder N α 0 (fun s ↦ (uC x s).re) t =
      t ^ m * realAnomalousSpatialOp d A B C (fun y s ↦ (uC y s).re) x t := by
  let uR : ℝ → ℝ → ℝ := fun y s ↦ (uC y s).re
  have hu_eq : ∀ y > 0, ∀ s > 0, uC y s = (uR y s : ℂ) := fun y hy s hs ↦
    Complex.ext rfl (by simp [him y hy s hs])
  have hint_eq : riemannLiouvilleIntegral ((N : ℝ) - α) 0 (fun s ↦ uC x s) =ᶠ[𝓝 t]
      fun y ↦ ((riemannLiouvilleIntegral ((N : ℝ) - α) 0 (fun s ↦ uR x s) y : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with y (hy : 0 < y)
    let K : ℝ → ℝ := fun s ↦ (y - s) ^ ((N : ℝ) - α - 1) / Real.Gamma ((N : ℝ) - α)
    have hC := hint y hy; rw [riemannLiouvilleIntegrable_iff] at hC
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ show K s • uC x s =
        Complex.ofRealCLM (K s • uR x s) by rw [hu_eq x hx s hs.1, Complex.ofRealCLM_apply,
          Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul]]
    exact Complex.ofRealCLM.integral_comp_comm ((Complex.reCLM.integrable_comp hC).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        change (K s • uC x s).re = K s • uR x s
        rw [hu_eq x hx s hs.1, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re,
          smul_eq_mul]))
  have hev_x : (fun y ↦ uC y t) =ᶠ[𝓝 x] fun y ↦ (uR y t : ℂ) :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ hu_eq y hy t ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← show riemannLiouvilleDerivOrder N α 0 (fun s ↦ uC x s) t =
        ((riemannLiouvilleDerivOrder N α 0 (fun s ↦ uR x s) t : ℝ) : ℂ) by
      rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def,
        hint_eq.iteratedDeriv_eq N, ← ofReal_iteratedDeriv_aux],
    hpde, show anomalousSpatialOp d A B C uC x t =
        ((realAnomalousSpatialOp d A B C uR x t : ℝ) : ℂ) by
      rw [anomalousSpatialOp_apply, realAnomalousSpatialOp_apply, hev_x.iteratedDeriv_eq 2,
        hev_x.deriv_eq, hu_eq x hx t ht, ← ofReal_iteratedDeriv_aux, deriv_ofReal_comp_aux]
      push_cast; rfl]

/-- Extracts a real anomalous diffusion PDE solution of ceiling `⌊α⌋₊ + 1` from a complex PDE
solution `uC` whose imaginary part vanishes on $(0, \infty)^2$. -/
theorem re_solves_real_anomalous_pde (α : ℝ) (m : ℕ) (d A B C : ℝ) (uC : ℝ → ℝ → ℂ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (him : ∀ y > 0, ∀ s > 0, (uC y s).im = 0)
    (hint : ∀ y > 0, RiemannLiouvilleIntegrable ((⌊α⌋₊ + 1 : ℕ) - α) 0 (fun s ↦ uC x s) y)
    (hpde : riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0 (fun s ↦ uC x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C uC x t) :
    riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0 (fun s ↦ (uC x s).re) t =
      t ^ m * realAnomalousSpatialOp d A B C (fun y s ↦ (uC y s).re) x t :=
  re_solves_real_anomalous_pde_order (⌊α⌋₊ + 1) α m d A B C uC hx ht him hint hpde

/-- Specialization of `re_solves_real_anomalous_pde` to `MeasureTheory.riemannLiouvilleDeriv`
when `α < 1`. -/
theorem re_solves_real_anomalous_pde_of_lt_one (α : ℝ) (hα_lt : α < 1) (m : ℕ) (d A B C : ℝ)
    (uC : ℝ → ℝ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (him : ∀ y > 0, ∀ s > 0, (uC y s).im = 0)
    (hint : ∀ y > 0, RiemannLiouvilleIntegrable ((⌊α⌋₊ + 1 : ℕ) - α) 0 (fun s ↦ uC x s) y)
    (hpde : riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0 (fun s ↦ uC x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C uC x t) :
    riemannLiouvilleDeriv α 0 (fun s ↦ (uC x s).re) t =
      t ^ m * realAnomalousSpatialOp d A B C (fun y s ↦ (uC y s).re) x t := by
  have h := re_solves_real_anomalous_pde α m d A B C uC hx ht him hint hpde
  rwa [Nat.floor_eq_zero.mpr hα_lt, zero_add, riemannLiouvilleDerivOrder_one] at h

/-- Direct `MeasureTheory.riemannLiouvilleDeriv` variant of `re_solves_real_anomalous_pde_order`
(`N = 1`). -/
theorem re_solves_real_anomalous_pde_rlDeriv (α : ℝ) (m : ℕ) (d A B C : ℝ) (uC : ℝ → ℝ → ℂ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (him : ∀ y > 0, ∀ s > 0, (uC y s).im = 0)
    (hint : ∀ y > 0, RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ uC x s) y)
    (hpde : riemannLiouvilleDeriv α 0 (fun s ↦ uC x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C uC x t) :
    riemannLiouvilleDeriv α 0 (fun s ↦ (uC x s).re) t =
      t ^ m * realAnomalousSpatialOp d A B C (fun y s ↦ (uC y s).re) x t := by
  rw [← riemannLiouvilleDerivOrder_one]
  exact re_solves_real_anomalous_pde_order 1 α m d A B C uC hx ht him (by simpa using hint)
    (by rwa [riemannLiouvilleDerivOrder_one])

/-! ### Solution Bridges Between Anomalous Diffusion and Reduced Euler–Cauchy Solutions -/

/-- Bridges `anomalousFoxHSol` directly to the similarity ansatz applied to `eulerCauchyFoxHSol`.
-/
theorem anomalousFoxHSol_eq_ansatz_eulerCauchyFoxHSol (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (hαm : α + (m : ℝ) ≠ 0) (c₁ : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    anomalousFoxHSol α m d A B C a c₁ x t =
      ((x ^ a : ℝ) : ℂ) *
        eulerCauchyFoxHSol α m 2 (reducedCoeffs α m d A B C a 2)
          (charRootPair α m d A B C a) c₁ (similarityVar α m d x t) := by
  rw [anomalousFoxHSol_def, eulerCauchyFoxHSol_def,
    show eulerCauchyFoxHArg α m 2 (reducedCoeffs α m d A B C a 2) (similarityVar α m d x t) =
        x ^ (2 - d) / (A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * t ^ (α + (m : ℝ))) by
      rw [eulerCauchyFoxHArg_apply, reducedCoeffs_two, similarityVar_apply,
        Real.mul_rpow (Real.rpow_pos_of_pos hx _).le ht.le, ← Real.rpow_mul hx.le,
        show ((d - 2) / (α + (m : ℝ))) * -(α + (m : ℝ)) = 2 - d by field_simp [hαm]; ring,
        Real.rpow_neg ht.le, pow_add,
        show (A * (d - 2) ^ 2 / (α + (m : ℝ)) ^ 2) * ((α + (m : ℝ)) ^ m * (α + (m : ℝ)) ^ 2) =
          A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m by field_simp [hαm]]
      simp only [div_eq_mul_inv, mul_inv]; ring]
  ring

/-- Bridges `anomalousWrightMode` directly to the similarity ansatz applied to
`eulerCauchyWrightMode`. -/
theorem anomalousWrightMode_eq_ansatz_eulerCauchyWrightMode (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (hαm : α + (m : ℝ) ≠ 0) (k : ℕ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    anomalousWrightMode α m d A B C a k x t =
      ((x ^ a : ℝ) : ℂ) *
        eulerCauchyWrightMode α m 2 (reducedCoeffs α m d A B C a 2)
          (charRootPair α m d A B C a) k (similarityVar α m d x t) := by
  have hx_le : 0 ≤ x ^ ((d - 2) / (α + (m : ℝ))) := (Real.rpow_pos_of_pos hx _).le
  rw [anomalousWrightMode_def, eulerCauchyWrightMode_def,
    show (similarityVar α m d x t) ^ (α - (k : ℝ)) =
        x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) * t ^ (α - (k : ℝ)) by
      rw [similarityVar_apply, Real.mul_rpow hx_le ht.le, ← Real.rpow_mul hx.le,
        div_mul_eq_mul_div],
    show reducedCoeffs α m d A B C a 2 * (α + (m : ℝ)) ^ (m + 2) *
          (similarityVar α m d x t) ^ (α + (m : ℝ)) =
        A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * x ^ (d - 2) * t ^ (α + (m : ℝ)) by
      rw [reducedCoeffs_two, similarityVar_apply, Real.mul_rpow hx_le ht.le,
        ← Real.rpow_mul hx.le, div_mul_cancel₀ _ hαm, pow_add,
        show (A * (d - 2) ^ 2 / (α + (m : ℝ)) ^ 2) * ((α + (m : ℝ)) ^ m * (α + (m : ℝ)) ^ 2) =
          A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m by field_simp [hαm]]
      ring,
    ← mul_assoc, ← Complex.ofReal_mul, mul_assoc (x ^ a)]

/-- Bridges `anomalousWrightSol` directly to the similarity ansatz applied to
`eulerCauchyWrightSol`. -/
theorem anomalousWrightSol_eq_ansatz_eulerCauchyWrightSol (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (hαm : α + (m : ℝ) ≠ 0) (c : ℕ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    anomalousWrightSol α m d A B C a c x t =
      ((x ^ a : ℝ) : ℂ) *
        eulerCauchyWrightSol α m 2 (reducedCoeffs α m d A B C a 2)
          (charRootPair α m d A B C a) c (similarityVar α m d x t) := by
  rw [anomalousWrightSol_eq_sum_modes, eulerCauchyWrightSol_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [anomalousWrightMode_eq_ansatz_eulerCauchyWrightMode α m d A B C a hαm k hx ht]; ring

/-- Bridges `realAnomalousWrightMode` to the real part of the similarity ansatz on
`eulerCauchyWrightMode` when `0 ≤ charDiscriminant A B C`. -/
theorem realAnomalousWrightMode_eq_re_ansatz_eulerCauchyWrightMode (α : ℝ) (m : ℕ)
    (d A B C a : ℝ) (hD : 0 ≤ charDiscriminant A B C) (hαm : α + (m : ℝ) ≠ 0) (k : ℕ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    realAnomalousWrightMode α m d A B C a k x t =
      x ^ a * (eulerCauchyWrightMode α m 2 (reducedCoeffs α m d A B C a 2)
        (charRootPair α m d A B C a) k (similarityVar α m d x t)).re := by
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] using
    congr_arg Complex.re ((ofReal_realAnomalousWrightMode α m d A B C a hD k x t).trans
      (anomalousWrightMode_eq_ansatz_eulerCauchyWrightMode α m d A B C a hαm k hx ht))

/-- Bridges `realAnomalousWrightSol` to the real part of the similarity ansatz on
`eulerCauchyWrightSol` when `0 ≤ charDiscriminant A B C`. -/
theorem realAnomalousWrightSol_eq_re_ansatz_eulerCauchyWrightSol (α : ℝ) (m : ℕ)
    (d A B C a : ℝ) (hD : 0 ≤ charDiscriminant A B C) (hαm : α + (m : ℝ) ≠ 0) (c : ℕ → ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    realAnomalousWrightSol α m d A B C a c x t =
      x ^ a * (eulerCauchyWrightSol α m 2 (reducedCoeffs α m d A B C a 2)
        (charRootPair α m d A B C a) (fun k ↦ (c k : ℂ)) (similarityVar α m d x t)).re := by
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] using
    congr_arg Complex.re ((ofReal_realAnomalousWrightSol α m d A B C a hD c x t).trans
      (anomalousWrightSol_eq_ansatz_eulerCauchyWrightSol α m d A B C a hαm _ hx ht))

/-- Bridges `anomalousDegenerateMode` ($d = 2$) directly to the similarity ansatz applied to
`eulerCauchyWrightMode` with `n = 0`, `a_top = charConstantK A B C a`, and `s = Fin.elim0`. -/
theorem anomalousDegenerateMode_eq_ansatz_eulerCauchyWrightMode (α : ℝ) (m : ℕ) (A B C a : ℝ)
    (k : ℕ) (x t : ℝ) :
    anomalousDegenerateMode α m A B C a k x t =
      ((x ^ a : ℝ) : ℂ) * eulerCauchyWrightMode α m 0 (charConstantK A B C a) Fin.elim0 k
        (similarityVar α m 2 x t) := by
  let e : Fin (m + 1) ≃ Fin ((0 + m) + 1) := (finCongr (by omega)).symm
  have hi (i : Fin (m + 1)) : eulerCauchyWrightUpperPairs α m 0 Fin.elim0 k (e i) =
      anomalousDegenerateUpperPairs α m k i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [show e (Fin.last m) = Fin.last (0 + m) from Fin.ext (by simp [e])]
      simp [eulerCauchyWrightUpperPairs_apply, anomalousDegenerateUpperPairs_apply,
        eulerCauchyWrightUpperA_def, anomalousDegenerateUpperA_def]
    · rw [show e j.castSucc = (Fin.natAdd 0 j).castSucc from Fin.ext (by simp [e]),
        eulerCauchyWrightUpperPairs_apply, anomalousDegenerateUpperPairs_apply,
        eulerCauchyWrightUpperA_def, anomalousDegenerateUpperA_def,
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]; simp
  rw [anomalousDegenerateMode_def, eulerCauchyWrightMode_def, similarityVar_d_eq_two,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 1; rw [Complex.foxWright_def, Complex.foxWright_def]
  refine tsum_congr fun r ↦ ?_; congr 1
  rw [Complex.foxWrightCoeff_def, Complex.foxWrightCoeff_def,
    show (∏ i : Fin ((0 + m) + 1), Complex.Gamma
          ((eulerCauchyWrightUpperPairs α m 0 Fin.elim0 k i).1 +
            ((eulerCauchyWrightUpperPairs α m 0 Fin.elim0 k i).2 : ℂ) * (r : ℂ))) =
        ∏ i : Fin (m + 1), Complex.Gamma ((anomalousDegenerateUpperPairs α m k i).1 +
          ((anomalousDegenerateUpperPairs α m k i).2 : ℂ) * (r : ℂ)) from
      (Equiv.prod_comp e _).symm.trans (Finset.prod_congr rfl fun i _ ↦ by rw [hi])]

/-- Bridges `anomalousDegenerateSol` ($d = 2$) directly to the similarity ansatz applied to
`eulerCauchyWrightSol` with `n = 0`, `a_top = charConstantK A B C a`, and `s = Fin.elim0`. -/
theorem anomalousDegenerateSol_eq_ansatz_eulerCauchyWrightSol (α : ℝ) (m : ℕ) (A B C a : ℝ)
    (c : ℕ → ℂ) (x t : ℝ) :
    anomalousDegenerateSol α m A B C a c x t =
      ((x ^ a : ℝ) : ℂ) * eulerCauchyWrightSol α m 0 (charConstantK A B C a) Fin.elim0 c
        (similarityVar α m 2 x t) := by
  rw [anomalousDegenerateSol_eq_sum_modes, eulerCauchyWrightSol_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [anomalousDegenerateMode_eq_ansatz_eulerCauchyWrightMode α m A B C a k x t]; ring

/-- Bridges `realAnomalousDegenerateMode` to the real part of the similarity ansatz on
`eulerCauchyWrightMode` at $d = 2$. -/
theorem realAnomalousDegenerateMode_eq_re_ansatz_eulerCauchyWrightMode (α : ℝ) (m : ℕ)
    (A B C a : ℝ) (k : ℕ) (x t : ℝ) :
    realAnomalousDegenerateMode α m A B C a k x t =
      x ^ a * (eulerCauchyWrightMode α m 0 (charConstantK A B C a) Fin.elim0 k
        (similarityVar α m 2 x t)).re := by
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] using
    congr_arg Complex.re ((ofReal_realAnomalousDegenerateMode α m A B C a k x t).trans
      (anomalousDegenerateMode_eq_ansatz_eulerCauchyWrightMode α m A B C a k x t))

/-- Bridges `realAnomalousDegenerateSol` to the real part of the similarity ansatz on
`eulerCauchyWrightSol` at $d = 2$. -/
theorem realAnomalousDegenerateSol_eq_re_ansatz_eulerCauchyWrightSol (α : ℝ) (m : ℕ)
    (A B C a : ℝ) (c : ℕ → ℝ) (x t : ℝ) :
    realAnomalousDegenerateSol α m A B C a c x t =
      x ^ a * (eulerCauchyWrightSol α m 0 (charConstantK A B C a) Fin.elim0
        (fun k ↦ (c k : ℂ)) (similarityVar α m 2 x t)).re := by
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] using
    congr_arg Complex.re ((ofReal_realAnomalousDegenerateSol α m A B C a c x t).trans
      (anomalousDegenerateSol_eq_ansatz_eulerCauchyWrightSol α m A B C a _ x t))

end SimilaritySubstitution

end Papers.arxiv_2405_07285
