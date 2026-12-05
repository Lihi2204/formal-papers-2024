module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshun Yao, Yingjian Liu, Tengxiang Lin,
   Xin Wang, "Sample-Efficient Estimation of Nonlinear Quantum State Functions",
   arXiv:2412.01696, https://arxiv.org/abs/2412.01696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01696.QSF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Variant QSF Framework Without State-Preparation PQC (Appendix A)

Formalizes Appendix A (`\label{apx: variant}`, `main.tex:808-843`) of Yao, Liu, Lin, and Wang
(`arXiv:2412.01696`):

* Uniform superposition preparation unitary `uniformStatePrepUnitary` on `Fin n` (and the
  explicit Walsh–Hadamard unitary `walshHadamard` $H^{\otimes r}$ when $n = 2^r$, matching
  Fig. S1 at `main.tex:814-821`).
* Exact output state formula (Eq. (S1), `main.tex:832`) and Pauli-$X$ expectation value
  (Eq. (S2), `main.tex:837`) with rotation angles $\theta_j = \arcsin(\alpha_j / \gamma_{\max})$
  where $\gamma_{\max} = \max_{1 \le j \le n} |\alpha_j|$ (`main.tex:840`).
* **Proposition S1** (`\label{prop:variant_circuit}`, `main.tex:825-827`): exact Hoeffding sample
  complexity $n \cdot \lceil 2 n^2 \gamma_{\max}^2 / \varepsilon^2 \cdot \ln(2/\delta) \rceil$,
  plus the $\mathcal{O}(n^3 / \varepsilon^2)$ bound for uniformly bounded $\gamma_{\max}$.
-/

public section

namespace Papers.arxiv_2412_01696

open Matrix Finset
open scoped Kronecker ComplexOrder

section UniformPrep

/-- Single-qubit Hadamard gate $H = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1
\end{pmatrix}$ on `Bool`. -/
noncomputable def hadamardGate : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    (((if b && c then (-1 : ℝ) else 1) / Real.sqrt 2 : ℝ) : ℂ)

theorem hadamardGate_mem_unitaryGroup : hadamardGate ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  rw [Matrix.star_eq_conjTranspose]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, hadamardGate,
      Matrix.of_apply, Bool.false_and, Bool.true_and, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal, Matrix.one_apply, Bool.false_eq_true,
      Bool.true_eq_false] <;>
    push_cast
  · have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    linear_combination -hsq
  · ring
  · ring
  · have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    linear_combination -hsq

/-- The $r$-qubit Walsh–Hadamard gate $H^{\otimes r}$ on `Fin r → Bool` (`main.tex:830`),
sending $\ket{0}^{\otimes r}$ to the uniform superposition
$2^{-r/2} \sum_{x} \ket{x}$. -/
noncomputable def walshHadamard (r : ℕ) : Matrix (Fin r → Bool) (Fin r → Bool) ℂ :=
  tensorPower r hadamardGate

theorem walshHadamard_mem_unitaryGroup (r : ℕ) :
    walshHadamard r ∈ Matrix.unitaryGroup (Fin r → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, walshHadamard,
    tensorPower_conjTranspose, tensorPower_mul]
  have hH := Matrix.mem_unitaryGroup_iff.mp hadamardGate_mem_unitaryGroup
  rw [Matrix.star_eq_conjTranspose] at hH
  rw [hH, tensorPower_eq_tensorProd, tensorProd_one]

theorem walshHadamard_col_zero (r : ℕ) (x : Fin r → Bool) :
    walshHadamard r x (fun _ ↦ false) = (((Real.sqrt (2 ^ r : ℕ))⁻¹ : ℝ) : ℂ) := by
  rw [walshHadamard, tensorPower_apply]
  have hterm : ∀ i : Fin r, hadamardGate (x i) false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro i
    simp [hadamardGate, one_div]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Complex.ofReal_pow]
  congr 1
  rw [inv_pow, _root_.inv_inj, Nat.cast_pow, Nat.cast_ofNat]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]

/-- Uniform superposition preparation unitary on `Fin n` sending $\ket{0} \mapsto
\frac{1}{\sqrt{n}}\sum_{j=0}^{n-1}\ket{j}$ for any $n \ge 1$. -/
noncomputable def uniformStatePrepUnitary {n : ℕ} (hn : 0 < n) : Matrix (Fin n) (Fin n) ℂ :=
  householderFromZero hn fun _ ↦ (Real.sqrt n)⁻¹

theorem uniformStatePrepUnitary_mem_unitaryGroup {n : ℕ} (hn : 0 < n) :
    uniformStatePrepUnitary hn ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  householderFromZero_mem_unitaryGroup hn _

theorem uniformStatePrepUnitary_col_zero {n : ℕ} (hn : 0 < n) (j : Fin n) :
    uniformStatePrepUnitary hn j ⟨0, hn⟩ = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) := by
  refine householderFromZero_col_zero hn ?_ j
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
    Real.sq_sqrt hn_pos.le]
  exact mul_inv_cancel₀ hn_pos.ne'

end UniformPrep

section VariantCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rotation angle $\theta_j = \arcsin(\alpha_j / \gamma_{\max})$ in the variant QSF circuit
(`main.tex:820`, `840`). -/
noncomputable def variantAngle {n : ℕ} (α : Fin n → ℝ) (j : Fin n) : ℝ :=
  Real.arcsin (α j / coeffLInfNorm α)

theorem sin_variantAngle {n : ℕ} {α : Fin n → ℝ} (hγ : 0 < coeffLInfNorm α) (j : Fin n) :
    Real.sin (variantAngle α j) = α j / coeffLInfNorm α := by
  unfold variantAngle
  have hle : |α j / coeffLInfNorm α| ≤ 1 := by
    rw [abs_div, abs_of_pos hγ, div_le_one hγ]
    exact abs_le_coeffLInfNorm α j
  exact Real.sin_arcsin (abs_le.mp hle).1 (abs_le.mp hle).2

/-- Output density matrix of the variant QSF circuit (`main.tex:832`, Eq. (S1)). -/
noncomputable def variantQsfOutput {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) (ρ : Matrix ι ι ℂ) :
    Matrix (Fin n × (Bool × (Fin n → ι))) (Fin n × (Bool × (Fin n → ι))) ℂ :=
  generalQsfOutput hn (uniformStatePrepUnitary hn)
    (fun j ↦ qsfBranchUnitary n (j.1 + 1) (θ j) ι) (ket0Proj ⊗ₖ tensorPower n ρ)

/-- **Equation (S1) (`main.tex:832`)**: exact output density matrix entries of the variant QSF
circuit. -/
theorem variantQsfOutput_apply {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) (ρ : Matrix ι ι ℂ)
    (j k : Fin n) (x y : Bool × (Fin n → ι)) :
    variantQsfOutput hn θ ρ (j, x) (k, y) =
      ((n : ℂ)⁻¹) *
        (qsfBranchUnitary n (j.1 + 1) (θ j) ι * (ket0Proj ⊗ₖ tensorPower n ρ) *
          (qsfBranchUnitary n (k.1 + 1) (θ k) ι)ᴴ) x y := by
  unfold variantQsfOutput
  rw [generalQsfOutput_apply, uniformStatePrepUnitary_col_zero hn j,
    uniformStatePrepUnitary_col_zero hn k, Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n),
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Reduced ancilla density matrix on $A'$ for the variant QSF circuit (`main.tex:835`). -/
noncomputable def variantQsfReducedAncilla {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (ρ : Matrix ι ι ℂ) : Matrix Bool Bool ℂ :=
  generalQsfReducedAncilla hn (uniformStatePrepUnitary hn) (fun j ↦ j.1 + 1) θ (tensorPower n ρ)

theorem isDensityMatrix_variantQsfReducedAncilla {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (variantQsfReducedAncilla hn θ ρ) :=
  isDensityMatrix_generalQsfReducedAncilla hn (uniformStatePrepUnitary_mem_unitaryGroup hn)
    (fun j ↦ j.1 + 1) θ (isDensityMatrix_tensorPower n hρ)

/-- Pauli-$X$ outcome PMF of one run of the variant QSF circuit (`main.tex:835`). -/
noncomputable def variantQsfOutcomePMF {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) : PMF Bool :=
  pauliXPOVM.measureDensity (variantQsfReducedAncilla hn θ ρ)
    (isDensityMatrix_variantQsfReducedAncilla hn θ hρ)

/-- **Equation (S2) (`main.tex:837`)**: exact Pauli-$X$ expectation value of the variant circuit
for arbitrary angles $\theta$: $\langle X_{A'} \rangle = \sum_{j=1}^n \frac{\sin\theta_j}{n}
\mathrm{Tr}(\rho^j)$. -/
theorem variant_pauliX_expectation_angles {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (Cslib.Quantum.pauliX * variantQsfReducedAncilla hn θ ρ).trace =
      ∑ j : Fin n, (((Real.sin (θ j) / n : ℝ) : ℂ) * (ρ ^ (j.1 + 1)).trace) := by
  unfold variantQsfReducedAncilla
  rw [trace_pauliX_generalQsfReducedAncilla]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [uniformStatePrepUnitary_col_zero hn j, Complex.star_def, Complex.conj_ofReal,
    trace_cyclicPermMatrix_mul_tensorPower (by omega) (by omega) hρ.trace_eq_one,
    trace_tensorPower_mul_cyclicPermMatrix_conjTranspose (by omega) (by omega) hρ.trace_eq_one]
  have hsq : (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [hsq]
  push_cast
  ring

/-- **Equation (S2) with $\theta_j = \arcsin(\alpha_j / \gamma_{\max})$ (`main.tex:840`)**:
$\langle X_{A'} \rangle = \frac{f_n(\rho)}{n \gamma_{\max}}$. -/
theorem variant_pauliX_expectation {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffLInfNorm α) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (Cslib.Quantum.pauliX * variantQsfReducedAncilla hn (variantAngle α) ρ).trace.re =
      polyStateFn α ρ / (n * coeffLInfNorm α) := by
  rw [variant_pauliX_expectation_angles hn _ hρ, Complex.re_sum, polyStateFn_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sin_variantAngle hγ j, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

/-- **Proposition S1 (`\label{prop:variant_circuit}`, `main.tex:825-827`, exact explicit
$\gamma_{\max}$ form)**: Running the variant QSF circuit $M$ times with
$M \ge \frac{2 n^2 \gamma_{\max}^2}{\varepsilon^2} \ln\frac{2}{\delta}$ (using $n M$ copies of
$\rho$) produces an estimator $\hat{f}_n(\rho)$ satisfying
$\mathbb{P}(|\hat{f}_n(\rho) - f_n(\rho)| \ge \varepsilon) \le \delta$. -/
theorem proposition_variant_circuit {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffLInfNorm α) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {M : ℕ}
    (hM : 2 * ((n : ℝ) * coeffLInfNorm α) ^ 2 / ε ^ 2 * Real.log (2 / δ) ≤ M) :
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦
      variantQsfOutcomePMF hn (variantAngle α) hρ).toOuterMeasure
      {ω | ε ≤ |qsfSampleMean ((n : ℝ) * coeffLInfNorm α) ω - polyStateFn α ρ|} ≤
      ENNReal.ofReal δ := by
  have hs : 0 < (n : ℝ) * coeffLInfNorm α := mul_pos (Nat.cast_pos.mpr hn) hγ
  have hmean :
      ((n : ℝ) * coeffLInfNorm α) *
        ∑ b : Bool, (variantQsfOutcomePMF hn (variantAngle α) hρ b).toReal * outcomeSign b =
      polyStateFn α ρ := by
    rw [variantQsfOutcomePMF, sum_pauliXPOVM_mul_outcomeSign, variant_pauliX_expectation hn hγ hρ]
    exact mul_div_cancel₀ _ hs.ne'
  rw [← hmean]
  exact qsf_hoeffding_bound _ hs hε hδ hM

/-- **Proposition S1 (`\label{prop:variant_circuit}`, $\mathcal{O}(n^3/\varepsilon^2)$ form for
bounded $\gamma_{\max}$)**: For fixed $B > 0$ and $\delta \in (0, 1)$, there exists $C > 0$
independent of $n, d, \alpha, \rho, \varepsilon$ such that for all $n \ge 1$, all $\alpha$ with
$0 < \gamma_{\max} \le B$, and all $\varepsilon \in (0, 1]$, the variant circuit achieves error
$< \varepsilon$ with probability $\ge 1 - \delta$ using at most $C n^3 / \varepsilon^2$ copies. -/
theorem proposition_variant_circuit_bigO {B δ : ℝ} (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 0 < n)
        {α : Fin n → ℝ}, 0 < coeffLInfNorm α → coeffLInfNorm α ≤ B →
        ∀ {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
        {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ M : ℕ,
          ((n * M : ℕ) : ℝ) ≤ C * (n : ℝ) ^ 3 / ε ^ 2 ∧
          (Cslib.Probability.PMF.pi fun _ : Fin M ↦
            variantQsfOutcomePMF hn (variantAngle α) hρ).toOuterMeasure
            {ω | ε ≤ |qsfSampleMean ((n : ℝ) * coeffLInfNorm α) ω - polyStateFn α ρ|} ≤
            ENNReal.ofReal δ := by
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  refine ⟨2 * B ^ 2 * Real.log (2 / δ) + 1, by positivity, ?_⟩
  intro ι _ _ n hn α hγ0 hγle ρ hρ ε hε0 hε1
  set M := Nat.ceil (2 * ((n : ℝ) * coeffLInfNorm α) ^ 2 / ε ^ 2 * Real.log (2 / δ))
  refine ⟨M, ?_, ?_⟩
  · have hM_lt : (M : ℝ) < 2 * ((n : ℝ) * coeffLInfNorm α) ^ 2 / ε ^ 2 * Real.log (2 / δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / ε ^ 2 := (one_le_div (by positivity)).mpr (by nlinarith)
    have hcoeff : coeffLInfNorm α ^ 2 ≤ B ^ 2 := by nlinarith
    have hterm :
        2 * ((n : ℝ) * coeffLInfNorm α) ^ 2 / ε ^ 2 * Real.log (2 / δ) ≤
          2 * B ^ 2 * Real.log (2 / δ) * (n : ℝ) ^ 2 / ε ^ 2 := by
      have hnum : 2 * ((n : ℝ) * coeffLInfNorm α) ^ 2 * Real.log (2 / δ) ≤
          2 * B ^ 2 * Real.log (2 / δ) * (n : ℝ) ^ 2 := by
        have hmul : (n : ℝ) ^ 2 * coeffLInfNorm α ^ 2 ≤ (n : ℝ) ^ 2 * B ^ 2 :=
          mul_le_mul_of_nonneg_left hcoeff (by positivity)
        have : 2 * ((n : ℝ) * coeffLInfNorm α) ^ 2 = 2 * ((n : ℝ) ^ 2 * coeffLInfNorm α ^ 2) := by
          ring
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ ε ^ 2 by positivity)
      simpa only [mul_div_right_comm] using hdiv
    have hM_le : (M : ℝ) ≤ (2 * B ^ 2 * Real.log (2 / δ) + 1) * (n : ℝ) ^ 2 / ε ^ 2 := by
      have hsplit :
          (2 * B ^ 2 * Real.log (2 / δ) + 1) * (n : ℝ) ^ 2 / ε ^ 2 =
            2 * B ^ 2 * Real.log (2 / δ) * (n : ℝ) ^ 2 / ε ^ 2 + (n : ℝ) ^ 2 / ε ^ 2 := by
        ring
      linarith
    rw [Nat.cast_mul]
    calc
      (n : ℝ) * (M : ℝ)
        ≤ (n : ℝ) * ((2 * B ^ 2 * Real.log (2 / δ) + 1) * (n : ℝ) ^ 2 / ε ^ 2) :=
          mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg n)
      _ = (2 * B ^ 2 * Real.log (2 / δ) + 1) * (n : ℝ) ^ 3 / ε ^ 2 := by ring
  · exact proposition_variant_circuit hn hγ0 hρ hε0 hδ0 (Nat.le_ceil _)

/-- Concrete non-degenerate joint-hypothesis witness for Proposition S1. -/
theorem proposition_variant_circuit_witness :
    ∃ (ρ : Matrix Bool Bool ℂ) (α : Fin 2 → ℝ) (hρ : Cslib.Quantum.IsDensityMatrix ρ),
      0 < coeffLInfNorm α ∧
      ∃ M : ℕ, 0 < M ∧
        (Cslib.Probability.PMF.pi fun _ : Fin M ↦
          variantQsfOutcomePMF (by omega : 0 < 2) (variantAngle α) hρ).toOuterMeasure
          {ω | (1 / 4 : ℝ) ≤ |qsfSampleMean ((2 : ℝ) * coeffLInfNorm α) ω - polyStateFn α ρ|} ≤
          ENNReal.ofReal (1 / 10 : ℝ) := by
  let ρ : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ if b then (1 / 4 : ℂ) else (3 / 4 : ℂ)
  let α : Fin 2 → ℝ := ![1, -2]
  have hρ : Cslib.Quantum.IsDensityMatrix ρ :=
    { posSemidef := Matrix.posSemidef_diagonal_iff.mpr fun b ↦ by
        cases b
        · exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
        · exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
      trace_eq_one := by simp [ρ, Matrix.trace_diagonal]; norm_num }
  have hγpos : 0 < coeffLInfNorm α := by
    have hle := abs_le_coeffLInfNorm α 0
    have h0 : |α 0| = 1 := by simp [α]
    linarith
  set M := max 1 (Nat.ceil (2 * ((2 : ℝ) * coeffLInfNorm α) ^ 2 / (1 / 4 : ℝ) ^ 2 *
    Real.log (2 / (1 / 10 : ℝ))))
  refine ⟨ρ, α, hρ, hγpos, M, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  exact proposition_variant_circuit (by omega) hγpos hρ (by norm_num) (by norm_num)
    (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _)))

end VariantCircuit

end Papers.arxiv_2412_01696
