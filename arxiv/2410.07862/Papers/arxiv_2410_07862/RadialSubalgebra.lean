module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne,
"Dynamical and invariance algebras of the d-dimensional Dunkl-Coulomb problem",
arXiv:2410.07862 (v2; Rep. Math. Phys. 96 (2025) 147-158), https://arxiv.org/abs/2410.07862v2.
Original paper copyright (c) 2024-2025 Christiane Quesne, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2410_07862/README.md.
-/

public import Papers.arxiv_2410_07862.Defs

/-!
# Radial `𝔰𝔬(2, 1)` Subalgebra, Casimir Identity, and Radial-Vector Commutators

First part of Section 3 of `arXiv:2410.07862v2` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` under standard Lean axioms: the radial
`𝔰𝔬(2, 1)` commutation relations, the Casimir identity relating
`Q² = Γ_0² - Γ_{d+1}² - T²` to `J²` and `S_μ`, reflection invariance of `Γ_0`, `Γ_{d+1}`, `T`,
and all commutators of `Γ_0`, `Γ_{d+1}`, `T` with `J_{ij}`, `A_i`, `M_i`, `Γ_i`.

## Main declarations

- `\label{eq:com-1}` & Casimir:
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaZero_radialGammaLast`,
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaZero_radialDilation`,
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaLast_radialDilation`,
  `Papers.arxiv_2410_07862.radialCasimir_eq`,
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_radialCasimir`,
  `Papers.arxiv_2410_07862.commutatorOp_radialCasimir_radialGammaZero`,
  `Papers.arxiv_2410_07862.commutatorOp_radialCasimir_radialGammaLast`,
  `Papers.arxiv_2410_07862.commutatorOp_radialCasimir_radialDilation`,
  `Papers.arxiv_2410_07862.radialCasimir_one_onesVec_two_ne_zero`.
- `\label{eq:com-R}` (radial generators):
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_radialGammaZero`,
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_radialGammaLast`,
  `Papers.arxiv_2410_07862.commutatorOp_reflOp_radialDilation`.
- `\label{eq:com-2}`:
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaZero_dunklAngular`,
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaLast_dunklAngular`,
  `Papers.arxiv_2410_07862.commutatorOp_radialDilation_dunklAngular`,
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaZero_dynA`,
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaLast_dynM`,
  `Papers.arxiv_2410_07862.commutatorOp_radialDilation_dynGamma`,
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaLast_dynA`,
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaZero_dynM`,
  `Papers.arxiv_2410_07862.commutatorOp_radialDilation_dynA`,
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaZero_dynGamma`,
  `Papers.arxiv_2410_07862.commutatorOp_radialDilation_dynM`,
  `Papers.arxiv_2410_07862.commutatorOp_radialGammaLast_dynGamma`.

## Source correspondence

- `arXiv:2410.07862v2` (`Dunkl-Coulomb-d-2---copie.tex`, Section 3):
  - `\label{eq:so(2,1)}`, and unlabelled Casimir `Q²` (lines 147–189):
    `Papers.arxiv_2410_07862.commutatorOp_radialGammaZero_radialGammaLast`,
    `Papers.arxiv_2410_07862.commutatorOp_radialGammaZero_radialDilation`,
    `Papers.arxiv_2410_07862.commutatorOp_radialGammaLast_radialDilation`,
    `Papers.arxiv_2410_07862.radialCasimir_eq`.
  - `\label{eq:com-2}` (lines 213–222) and radial lines of `\label{eq:com-R}` (line 255):
    declarations listed under `Main declarations` above.

## Formalization notes

- Minor typographical slip in `\label{eq:so(2,1)}`: prints `\mathbf{r}\cdot\mathbf{D}` for
  `\mathbf{x}\cdot\mathbf{D}` (`DunklCalculus.dunklEuler μ`).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_07862

open DunklCalculus QuantumInformation

private theorem eq_of_I_smul_eq {d : ℕ} {X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (h : Complex.I • X = Complex.I • Y) : X = Y := by
  have h1 := congr_arg ((-Complex.I) • ·) h
  rwa [smul_smul, smul_smul, show (-Complex.I) * Complex.I = 1 by simp, one_smul, one_smul] at h1

/-! ### Radial `𝔰𝔬(2, 1)` Commutators, Reflection Invariance, and Casimir Identity -/

section RadialDilationCommutators

variable {d : ℕ} (μ : Fin d → ℝ)

/-- Reflection invariance `[R_k, T_μ] = 0` of the radial dilation generator. -/
@[simp] theorem commutatorOp_reflOp_radialDilation (k : Fin d) :
    commutatorOp (reflOp d k) (radialDilation μ) = 0 := by
  rw [radialDilation_def, commutatorOp_smul_right, commutatorOp_add_right, commutatorOp_add_right,
    commutatorOp_reflOp_dunklEuler, commutatorOp_smul_right, commutatorOp_one_right,
    commutatorOp_reflOp_reflSum]; simp

/-- Angular invariance `[T_μ, J_{ij}] = 0` of the radial dilation generator. -/
@[simp] theorem commutatorOp_radialDilation_dunklAngular (i j : Fin d) :
    commutatorOp (radialDilation μ) (dunklAngular μ i j) = 0 := by
  rw [radialDilation_def, add_right_comm (dunklEuler μ), commutatorOp_smul_left,
    commutatorOp_add_left, commutatorOp_dunklEuler_add_reflSum_dunklAngular,
    commutatorOp_smul_left, commutatorOp_one_left]; simp

end RadialDilationCommutators

section RadialSO21

variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ)

/-- Reflection invariance `[R_k, Γ_0] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_reflOp_radialGammaZero (k : Fin d) :
    commutatorOp (reflOp d k) (radialGammaZero μ) = 0 := by
  rw [radialGammaZero_def, commutatorOp_smul_right, commutatorOp_mul_right,
    commutatorOp_reflOp_radialOp, zero_mul, zero_add, commutatorOp_add_right,
    commutatorOp_neg_right, commutatorOp_reflOp_dunklLaplacian, commutatorOp_one_right]; simp

/-- Reflection invariance `[R_k, Γ_{d+1}] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_reflOp_radialGammaLast (k : Fin d) :
    commutatorOp (reflOp d k) (radialGammaLast μ) = 0 := by
  rw [radialGammaLast_def, commutatorOp_smul_right, commutatorOp_mul_right,
    commutatorOp_reflOp_radialOp, zero_mul, zero_add, commutatorOp_sub_right,
    commutatorOp_neg_right, commutatorOp_reflOp_dunklLaplacian, commutatorOp_one_right]; simp

/-- Angular invariance `[Γ_0, J_{ij}] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_radialGammaZero_dunklAngular (i j : Fin d) :
    commutatorOp (radialGammaZero μ) (dunklAngular μ i j) = 0 := by
  rw [radialGammaZero_def, commutatorOp_smul_left, commutatorOp_mul_left,
    commutatorOp_radialOp_dunklAngular, zero_mul, add_zero, commutatorOp_add_left,
    commutatorOp_neg_left, commutatorOp_dunklLaplacian_dunklAngular, commutatorOp_one_left]; simp

/-- Angular invariance `[Γ_{d+1}, J_{ij}] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_radialGammaLast_dunklAngular (i j : Fin d) :
    commutatorOp (radialGammaLast μ) (dunklAngular μ i j) = 0 := by
  rw [radialGammaLast_def, commutatorOp_smul_left, commutatorOp_mul_left,
    commutatorOp_radialOp_dunklAngular, zero_mul, add_zero, commutatorOp_sub_left,
    commutatorOp_neg_left, commutatorOp_dunklLaplacian_dunklAngular, commutatorOp_one_left]; simp

/-- Radial `𝔰𝔬(2, 1)` commutation relation `[Γ_0, Γ_{d+1}] = i T_μ` (`d ≥ 1`). -/
theorem commutatorOp_radialGammaZero_radialGammaLast :
    commutatorOp (radialGammaZero μ) (radialGammaLast μ) = Complex.I • radialDilation μ := by
  rw [radialGammaZero_def, radialGammaLast_def, radialDilation_def, commutatorOp_smul_left,
    commutatorOp_smul_right, smul_smul, smul_smul]
  have hI : Complex.I * (-Complex.I) = 1 := by simp
  have hquarter : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 2 * 2 = 1 := by norm_num
  rw [hI, one_smul, mul_add, mul_neg, mul_one, mul_sub, mul_neg, mul_one, commutatorOp_add_left,
    commutatorOp_sub_right, commutatorOp_sub_right, commutatorOp_self, commutatorOp_neg_left,
    commutatorOp_neg_right, commutatorOp_skew (radialOp d) (radialOp d * dunklLaplacian μ),
    sub_neg_eq_add, zero_add, neg_neg, commutatorOp_self, sub_zero, ← two_smul ℂ,
    commutatorOp_mul_left, commutatorOp_self, zero_mul, add_zero,
    commutatorOp_dunklLaplacian_radialOp, mul_smul_comm, ← mul_assoc, radialOp_mul_radialInvOp,
    one_mul, smul_smul, smul_smul, hquarter, one_smul]

private theorem commutatorOp_radialGamma_dilation_aux (c : ℂ) :
    commutatorOp (((2 : ℂ)⁻¹) • (radialOp d * (-dunklLaplacian μ + c • 1))) (radialDilation μ) =
      (-Complex.I) • (((2 : ℂ)⁻¹) • (radialOp d * (-dunklLaplacian μ - c • 1))) := by
  rw [radialDilation_def, add_right_comm (dunklEuler μ), commutatorOp_smul_left,
    commutatorOp_smul_right, commutatorOp_add_right, commutatorOp_smul_right,
    commutatorOp_one_right, smul_zero, add_zero, commutatorOp_skew _ (dunklEuler μ + reflSum μ),
    commutatorOp_mul_right, commutatorOp_dunklEuler_add_reflSum_radialOp, commutatorOp_add_right,
    commutatorOp_neg_right, commutatorOp_dunklEuler_add_reflSum_dunklLaplacian,
    commutatorOp_smul_right, commutatorOp_one_right, smul_zero, add_zero, neg_smul (2 : ℂ),
    neg_neg, ← mul_add, neg_smul Complex.I, smul_neg, smul_neg, smul_neg, neg_neg]
  have hsum : -dunklLaplacian μ + c • 1 + (2 : ℂ) • dunklLaplacian μ =
      -(-dunklLaplacian μ - c • 1) := by rw [two_smul]; abel
  have hc : -((2 : ℂ)⁻¹ * Complex.I) = (-Complex.I) * (2 : ℂ)⁻¹ := by ring
  rw [hsum, mul_neg, smul_neg, smul_neg, smul_smul, smul_smul, ← neg_smul, hc]

/-- Radial `𝔰𝔬(2, 1)` commutation relation `[Γ_0, T_μ] = -i Γ_{d+1}` (`d ≥ 1`). -/
theorem commutatorOp_radialGammaZero_radialDilation :
    commutatorOp (radialGammaZero μ) (radialDilation μ) = (-Complex.I) • radialGammaLast μ := by
  simpa [radialGammaZero_def, radialGammaLast_def] using commutatorOp_radialGamma_dilation_aux μ 1

/-- Radial `𝔰𝔬(2, 1)` commutation relation `[Γ_{d+1}, T_μ] = -i Γ_0` (`d ≥ 1`). -/
theorem commutatorOp_radialGammaLast_radialDilation :
    commutatorOp (radialGammaLast μ) (radialDilation μ) = (-Complex.I) • radialGammaZero μ := by
  simpa [radialGammaLast_def, radialGammaZero_def, sub_eq_add_neg] using
    commutatorOp_radialGamma_dilation_aux μ (-1)

/-- Difference identity `Γ_0 - Γ_{d+1} = r` (`d ≥ 1`). -/
theorem radialGammaZero_sub_radialGammaLast :
    radialGammaZero μ - radialGammaLast μ = radialOp d := by
  rw [radialGammaZero_def, radialGammaLast_def, ← smul_sub, ← mul_sub]
  have hsub : (-dunklLaplacian μ + 1) - (-dunklLaplacian μ - 1) = (2 : ℂ) • 1 := by
    rw [two_smul]; abel
  rw [hsub, mul_smul_comm, mul_one, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]

/-- Casimir identity for the radial `𝔰𝔬(2, 1)` dynamical algebra:
`Q² = Γ_0² - Γ_{d+1}² - T_μ² = J² + (((d - 3) / 2) · 1 + S_μ) (((d - 1) / 2) · 1 + S_μ)`
(`d ≥ 1`). -/
theorem radialCasimir_eq : radialCasimir μ = dunklAngularSq μ +
    ((((d : ℂ) - 3) / 2) • 1 + reflSum μ) * ((((d : ℂ) - 1) / 2) • 1 + reflSum μ) := by
  set H : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ
  have hdiff : radialGammaZero μ ^ 2 - radialGammaLast μ ^ 2 =
      -(radialOp d ^ 2 * dunklLaplacian μ) - H := by
    set A : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
      -(radialOp d * dunklLaplacian μ)
    set B : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := radialOp d
    have hg0 : radialGammaZero μ = ((2 : ℂ)⁻¹) • (A + B) := by
      rw [radialGammaZero_def, mul_add, mul_neg, mul_one]
    have hgl : radialGammaLast μ = ((2 : ℂ)⁻¹) • (A - B) := by
      rw [radialGammaLast_def, mul_sub, mul_neg, mul_one]
    have hsq : ((2 : ℂ)⁻¹ • (A + B)) ^ 2 - ((2 : ℂ)⁻¹ • (A - B)) ^ 2 =
        ((2 : ℂ)⁻¹) • (A * B + B * A) := by
      simp only [sq, Algebra.smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add, ← smul_sub,
        add_mul, mul_add, sub_mul, mul_sub]
      have hab : A * A + B * A + (A * B + B * B) - (A * A - B * A - (A * B - B * B)) =
          (2 : ℂ) • (A * B + B * A) := by rw [two_smul]; abel
      have hhalf : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ := by norm_num
      rw [hab, smul_smul, hhalf]
    have hDR : dunklLaplacian μ * radialOp d =
        radialOp d * dunklLaplacian μ + (2 : ℂ) • (radialInvOp d * H) := by
      rw [mul_eq_swap_add_commutatorOp, commutatorOp_dunklLaplacian_radialOp]
    have hAB : A * B + B * A = -(2 : ℂ) • (radialOp d ^ 2 * dunklLaplacian μ + H) := by
      dsimp only [A, B]
      rw [neg_mul, mul_neg, mul_assoc (radialOp d) (dunklLaplacian μ), hDR, mul_add, mul_smul_comm,
        ← mul_assoc (radialOp d) (radialInvOp d), radialOp_mul_radialInvOp, one_mul,
        ← mul_assoc (radialOp d) (radialOp d), ← sq, neg_smul, two_smul ℂ, two_smul ℂ]; abel
    have h2 : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
    rw [hg0, hgl, hsq, hAB, neg_smul, smul_neg, smul_smul, h2, one_smul]; abel
  have hT : -(radialDilation μ ^ 2) = H ^ 2 := by
    have hI : (-Complex.I) * (-Complex.I) = -1 := by simp
    rw [radialDilation_def, sq ((-Complex.I) • H), Algebra.smul_mul_assoc, mul_smul_comm, smul_smul,
      hI, neg_one_smul, neg_neg, ← sq]
  have hpoly_gen : ∀ E K : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ), K * E = E * K →
      (E + K) ^ 2 - (E + K) = E ^ 2 + E * ((2 : ℂ) • K - 1) + (K - 1) * K := fun E K hKE ↦ by
    rw [sq, add_mul, mul_add, mul_add, hKE, ← sq, mul_sub, mul_one, two_smul, mul_add, sub_mul,
      one_mul]; abel
  let K : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    (((d : ℂ) - 1) / 2) • 1 + reflSum μ
  have hHK : H = dunklEuler μ + K := add_assoc _ _ _
  have hKE : K * dunklEuler μ = dunklEuler μ * K := by
    dsimp only [K]; rw [add_mul, mul_add, Algebra.smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      reflSum_mul_dunklEuler]
  have h2K : (2 : ℂ) • K - 1 = ((d : ℂ) - 2) • 1 + (2 : ℂ) • reflSum μ := by
    dsimp only [K]; have hd : (2 : ℂ) * (((d : ℂ) - 1) / 2) = (d : ℂ) - 1 := by ring
    have hd2 : ((d : ℂ) - 2) = ((d : ℂ) - 1) - 1 := by ring
    rw [smul_add, smul_smul, hd, hd2, sub_smul ((d : ℂ) - 1) 1, one_smul]; abel
  have hK1 : K - 1 = (((d : ℂ) - 3) / 2) • 1 + reflSum μ := by
    dsimp only [K]; have hd3 : (((d : ℂ) - 3) / 2) = (((d : ℂ) - 1) / 2) - 1 := by ring
    rw [hd3, sub_smul, one_smul]; abel
  rw [radialCasimir_def, sub_eq_add_neg (_ - _), hdiff, hT,
    show -(radialOp d ^ 2 * dunklLaplacian μ) - H + H ^ 2 =
      -(radialOp d ^ 2 * dunklLaplacian μ) + (H ^ 2 - H) by abel,
    hHK, hpoly_gen (dunklEuler μ) K hKE, h2K, hK1, ← add_assoc, ← add_assoc,
    ← dunklAngularSq_eq_of_neZero]

/-- Reflection invariance `[R_k, Q²] = 0` of the radial Casimir operator (`d ≥ 1`). -/
@[simp] theorem commutatorOp_reflOp_radialCasimir (k : Fin d) :
    commutatorOp (reflOp d k) (radialCasimir μ) = 0 := by
  rw [radialCasimir_def, commutatorOp_sub_right, commutatorOp_sub_right, commutatorOp_sq_right,
    commutatorOp_sq_right, commutatorOp_sq_right, commutatorOp_reflOp_radialGammaZero,
    commutatorOp_reflOp_radialGammaLast, commutatorOp_reflOp_radialDilation]
  simp

/-- Casimir centrality `[Q², Γ_0] = 0` in the radial `𝔰𝔬(2, 1)` subalgebra (`d ≥ 1`). -/
@[simp] theorem commutatorOp_radialCasimir_radialGammaZero :
    commutatorOp (radialCasimir μ) (radialGammaZero μ) = 0 := by
  rw [radialCasimir_def, commutatorOp_sub_left, commutatorOp_sub_left, commutatorOp_sq_left,
    commutatorOp_self, commutatorOp_sq_left,
    commutatorOp_skew (radialGammaLast μ) (radialGammaZero μ),
    commutatorOp_radialGammaZero_radialGammaLast, commutatorOp_sq_left,
    commutatorOp_skew (radialDilation μ) (radialGammaZero μ),
    commutatorOp_radialGammaZero_radialDilation]
  simp only [mul_zero, zero_mul, add_zero, neg_smul, neg_neg, mul_neg, neg_mul, mul_smul_comm,
    Algebra.smul_mul_assoc]
  abel

/-- Casimir centrality `[Q², Γ_{d+1}] = 0` in the radial `𝔰𝔬(2, 1)` subalgebra (`d ≥ 1`). -/
@[simp] theorem commutatorOp_radialCasimir_radialGammaLast :
    commutatorOp (radialCasimir μ) (radialGammaLast μ) = 0 := by
  rw [radialCasimir_def, commutatorOp_sub_left, commutatorOp_sub_left, commutatorOp_sq_left,
    commutatorOp_radialGammaZero_radialGammaLast, commutatorOp_sq_left, commutatorOp_self,
    commutatorOp_sq_left, commutatorOp_skew (radialDilation μ) (radialGammaLast μ),
    commutatorOp_radialGammaLast_radialDilation]
  simp only [mul_zero, zero_mul, add_zero, sub_zero, neg_smul, neg_neg, mul_smul_comm,
    Algebra.smul_mul_assoc]
  abel

/-- Casimir centrality `[Q², T_μ] = 0` in the radial `𝔰𝔬(2, 1)` subalgebra (`d ≥ 1`). -/
@[simp] theorem commutatorOp_radialCasimir_radialDilation :
    commutatorOp (radialCasimir μ) (radialDilation μ) = 0 := by
  rw [radialCasimir_def, commutatorOp_sub_left, commutatorOp_sub_left, commutatorOp_sq_left,
    commutatorOp_radialGammaZero_radialDilation, commutatorOp_sq_left,
    commutatorOp_radialGammaLast_radialDilation, commutatorOp_sq_left, commutatorOp_self]
  simp only [mul_zero, zero_mul, add_zero, sub_zero, mul_smul_comm, Algebra.smul_mul_assoc]
  abel

end RadialSO21

/-- Non-vacuity witness: on `ℝ²` with `μ = (1, 1)`, `(radialCasimir μ 1)(1, 1) ≠ 0`. -/
theorem radialCasimir_one_onesVec_two_ne_zero :
    radialCasimir (fun _ : Fin 2 ↦ (1 : ℝ)) 1
      ⟨onesVec 2, onesVec_mem_regularLocusOpens 2⟩ ≠ 0 := by
  have hj0 : dunklAngularSq (fun _ : Fin 2 ↦ (1 : ℝ)) 1 = 0 := by
    simp [dunklAngularSq_def, dunklAngular_def, sq]
  have hs : reflSum (fun _ : Fin 2 ↦ (1 : ℝ)) 1 = (2 : ℂ) • 1 := by
    simp [reflSum_def, Fin.sum_univ_two, two_smul]
  rw [radialCasimir_eq]
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hj0, zero_add, hs, LinearMap.smul_apply,
    one_apply_eq_self, map_add, map_smul, IsAddApply.add_apply, IsSMulApply.smul_apply,
    IsOneApply.one_apply]
  norm_num

/-! ### Radial `𝔰𝔬(2, 1)` Commutators with Vector Generators -/

private theorem gamma_dynGamma_lin {d : ℕ} (s : ℂ)
    (X Y Z : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) :
    ((2 : ℂ)⁻¹ * -Complex.I) • ((X - (2 : ℂ) • Y) + s • -Z) =
      Complex.I • (-((2 : ℂ)⁻¹) • X + Y + (s * (2 : ℂ)⁻¹) • Z) := by
  have hc1 : (2 : ℂ)⁻¹ * -Complex.I = Complex.I * -(2 : ℂ)⁻¹ := by ring
  have hc2 : (2 : ℂ)⁻¹ * -Complex.I * 2 = -Complex.I := by ring
  have hc3 : -(((2 : ℂ)⁻¹ * -Complex.I) * s) = Complex.I * (s * (2 : ℂ)⁻¹) := by ring
  rw [smul_neg, smul_add, smul_sub, smul_neg, smul_smul, smul_smul, ← neg_smul, hc2, hc3, hc1,
    neg_smul Complex.I, smul_add, smul_add, smul_smul, smul_smul]; abel

private theorem commutatorOp_dunklLaplacian_dynA {d : ℕ} (μ : Fin d → ℝ) (i : Fin d) :
    commutatorOp (dunklLaplacian μ) (dynA μ i) = (dunklLaplacian μ - 1) * dunklOp μ i := by
  have h1 : commutatorOp (dunklLaplacian μ) (coordOp d i * dunklLaplacian μ) =
      (2 : ℂ) • (dunklOp μ i * dunklLaplacian μ) := by
    rw [commutatorOp_mul_right, commutatorOp_dunklLaplacian_coordOp, commutatorOp_self, mul_zero,
      add_zero, Algebra.smul_mul_assoc]
  have h2 : commutatorOp (dunklLaplacian μ)
        (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)) =
      (2 : ℂ) • (dunklOp μ i * dunklLaplacian μ) := by
    rw [add_right_comm (dunklEuler μ), commutatorOp_mul_right,
      commutatorOp_dunklLaplacian_dunklOp, zero_mul, zero_add, commutatorOp_add_right,
      commutatorOp_skew (dunklLaplacian μ) (dunklEuler μ + reflSum μ),
      commutatorOp_dunklEuler_add_reflSum_dunklLaplacian, commutatorOp_smul_right,
      commutatorOp_one_right, smul_zero, add_zero, neg_smul, neg_neg, mul_smul_comm]
  have hdcomm : dunklOp μ i * dunklLaplacian μ = dunklLaplacian μ * dunklOp μ i :=
    ((commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_dunklLaplacian_dunklOp μ i)).symm
  rw [dynA_def, commutatorOp_sub_right, commutatorOp_add_right, commutatorOp_smul_right,
    commutatorOp_smul_right, h1, h2, commutatorOp_dunklLaplacian_coordOp, smul_smul,
    show -((2 : ℂ)⁻¹) * 2 = -1 by norm_num, neg_one_smul, smul_smul,
    show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul, two_smul, hdcomm, sub_mul, one_mul]; abel

section RadialVectorCommutators

variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (i : Fin d)

private theorem commutatorOp_dunklEuler_add_reflSum_radialOp_mul_dunklOp :
    commutatorOp (dunklEuler μ + reflSum μ) (radialOp d * dunklOp μ i) = 0 := by
  rw [commutatorOp_mul_right, commutatorOp_dunklEuler_add_reflSum_radialOp,
    commutatorOp_dunklEuler_add_reflSum_dunklOp, mul_neg, add_neg_cancel]

/-- Commutativity `[T_μ, Γ_i] = 0` of the radial dilation generator with `Γ_i` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_radialDilation_dynGamma :
    commutatorOp (radialDilation μ) (dynGamma μ i) = 0 := by
  rw [radialDilation_def, dynGamma_def, add_right_comm (dunklEuler μ), commutatorOp_smul_left,
    commutatorOp_smul_right, commutatorOp_add_left,
    commutatorOp_dunklEuler_add_reflSum_radialOp_mul_dunklOp, commutatorOp_smul_left,
    commutatorOp_one_left, smul_zero, add_zero, smul_zero, smul_zero]

private theorem commutatorOp_radialOp_radialOp_mul_dunklOp :
    commutatorOp (radialOp d) (radialOp d * dunklOp μ i) = -coordOp d i := by
  have hxr : radialOp d * coordOp d i = coordOp d i * radialOp d :=
    ((commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_coordOp_radialOp d i)).symm
  rw [commutatorOp_mul_right, commutatorOp_self, zero_mul, zero_add,
    commutatorOp_skew (radialOp d) (dunklOp μ i), commutatorOp_dunklOp_radialOp, mul_neg,
    ← mul_assoc, hxr, mul_assoc, radialOp_mul_radialInvOp, mul_one]

private theorem commutatorOp_dunklLaplacian_radialOp_mul_dunklOp :
    commutatorOp (dunklLaplacian μ) (radialOp d * dunklOp μ i) =
      (2 : ℂ) • (radialInvOp d *
        (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ))) := by
  have hd : ((d : ℂ) - 3) / 2 + 1 = ((d : ℂ) - 1) / 2 := by ring
  rw [commutatorOp_mul_right, commutatorOp_dunklLaplacian_radialOp,
    commutatorOp_dunklLaplacian_dunklOp, mul_zero, add_zero, Algebra.smul_mul_assoc, mul_assoc,
    ← hd, ← dunklOp_mul_dunklEuler_add_reflSum]

private theorem commutatorOp_neg_radialOp_mul_dunklLaplacian_radialOp_mul_dunklOp :
    commutatorOp (-(radialOp d * dunklLaplacian μ)) (radialOp d * dunklOp μ i) =
      coordOp d i * dunklLaplacian μ -
        (2 : ℂ) • (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)) := by
  rw [commutatorOp_neg_left, commutatorOp_mul_left,
    commutatorOp_dunklLaplacian_radialOp_mul_dunklOp, commutatorOp_radialOp_radialOp_mul_dunklOp,
    mul_smul_comm, ← mul_assoc (radialOp d) (radialInvOp d), radialOp_mul_radialInvOp, one_mul,
    neg_mul]; abel

/-- Commutator `[Γ_0, Γ_i] = i M_i` (`d ≥ 1`). -/
theorem commutatorOp_radialGammaZero_dynGamma :
    commutatorOp (radialGammaZero μ) (dynGamma μ i) = Complex.I • dynM μ i := by
  have hlin := gamma_dynGamma_lin (1 : ℂ) (coordOp d i * dunklLaplacian μ)
    (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)) (coordOp d i)
  rw [one_smul, one_mul] at hlin
  rw [radialGammaZero_def, dynGamma_def, mul_add, mul_neg, mul_one, commutatorOp_smul_left,
    commutatorOp_smul_right, commutatorOp_add_left,
    commutatorOp_neg_radialOp_mul_dunklLaplacian_radialOp_mul_dunklOp,
    commutatorOp_radialOp_radialOp_mul_dunklOp, smul_smul, hlin, dynM_def]

/-- Commutator `[Γ_{d+1}, Γ_i] = i A_i` (`d ≥ 1`). -/
theorem commutatorOp_radialGammaLast_dynGamma :
    commutatorOp (radialGammaLast μ) (dynGamma μ i) = Complex.I • dynA μ i := by
  have hlin := gamma_dynGamma_lin (-1 : ℂ) (coordOp d i * dunklLaplacian μ)
    (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)) (coordOp d i)
  rw [neg_one_smul, neg_one_mul, neg_smul (2 : ℂ)⁻¹ (coordOp d i), ← sub_eq_add_neg,
    ← sub_eq_add_neg] at hlin
  rw [radialGammaLast_def, dynGamma_def, mul_sub, mul_neg, mul_one, commutatorOp_smul_left,
    commutatorOp_smul_right, commutatorOp_sub_left,
    commutatorOp_neg_radialOp_mul_dunklLaplacian_radialOp_mul_dunklOp,
    commutatorOp_radialOp_radialOp_mul_dunklOp, smul_smul, hlin, dynA_def]

private theorem commutatorOp_radialOp_dynA :
    commutatorOp (radialOp d) (dynA μ i) = (-Complex.I) • dynGamma μ i := by
  set A : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    (coordOp d i * radialInvOp d) * (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ)
  set B : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    (coordOp d i * radialInvOp d) * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)
  have h1 : commutatorOp (radialOp d) (coordOp d i * dunklLaplacian μ) = -(2 : ℂ) • A := by
    rw [commutatorOp_mul_right, commutatorOp_skew (radialOp d) (coordOp d i),
      commutatorOp_coordOp_radialOp, neg_zero, zero_mul, zero_add,
      commutatorOp_skew (radialOp d) (dunklLaplacian μ), commutatorOp_dunklLaplacian_radialOp,
      mul_neg, mul_smul_comm, ← mul_assoc, ← neg_smul]
  have h2 : commutatorOp (radialOp d)
        (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)) =
      -B - dunklOp μ i * radialOp d := by
    dsimp only [B]
    rw [add_right_comm (dunklEuler μ), commutatorOp_mul_right,
      commutatorOp_skew (radialOp d) (dunklOp μ i), commutatorOp_dunklOp_radialOp,
      commutatorOp_add_right, commutatorOp_skew (radialOp d) (dunklEuler μ + reflSum μ),
      commutatorOp_dunklEuler_add_reflSum_radialOp, commutatorOp_smul_right,
      commutatorOp_one_right, smul_zero, add_zero, mul_neg, ← add_right_comm (dunklEuler μ),
      neg_mul]; abel
  have hdiff : A - B = coordOp d i * radialInvOp d := by
    dsimp only [A, B]; rw [← mul_sub]
    have hs : (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) -
        (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) = 1 := by
      calc (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) -
            (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)
          = (((d : ℂ) - 1) / 2) • (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) -
              (((d : ℂ) - 3) / 2) • 1 := by abel
        _ = 1 := by rw [← sub_smul, show ((d : ℂ) - 1) / 2 - ((d : ℂ) - 3) / 2 = 1 by ring,
          one_smul]
    rw [hs, mul_one]
  have hAB : A = B + coordOp d i * radialInvOp d := eq_add_of_sub_eq' hdiff
  have hdr : dunklOp μ i * radialOp d = radialOp d * dunklOp μ i + coordOp d i * radialInvOp d := by
    rw [mul_eq_swap_add_commutatorOp, commutatorOp_dunklOp_radialOp]
  rw [dynA_def, dynGamma_def, commutatorOp_sub_right, commutatorOp_add_right,
    commutatorOp_smul_right, commutatorOp_smul_right, commutatorOp_skew (radialOp d) (coordOp d i),
    commutatorOp_coordOp_radialOp, neg_zero, smul_zero, sub_zero, h1, h2, smul_smul,
    show -((2 : ℂ)⁻¹) * -(2 : ℂ) = 1 by norm_num, one_smul, hdr, smul_smul,
    show (-Complex.I) * (-Complex.I) = -1 by simp, neg_one_smul, hAB]; abel

/-- Commutativity `[Γ_0, A_i] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_radialGammaZero_dynA :
    commutatorOp (radialGammaZero μ) (dynA μ i) = 0 := by
  have hr : commutatorOp (radialOp d) (dynA μ i) = -(radialOp d * dunklOp μ i) := by
    rw [commutatorOp_radialOp_dynA, dynGamma_def, smul_smul,
      show (-Complex.I) * (-Complex.I) = -1 by simp, neg_one_smul]
  have hl : commutatorOp (-dunklLaplacian μ + 1) (dynA μ i) =
      dunklOp μ i * (-dunklLaplacian μ + 1) := by
    have hdcomm : dunklLaplacian μ * dunklOp μ i = dunklOp μ i * dunklLaplacian μ :=
      (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_dunklLaplacian_dunklOp μ i)
    rw [commutatorOp_add_left, commutatorOp_neg_left, commutatorOp_one_left, add_zero,
      commutatorOp_dunklLaplacian_dynA, sub_mul, one_mul, hdcomm, mul_add, mul_neg, mul_one]; abel
  rw [radialGammaZero_def, commutatorOp_smul_left, commutatorOp_mul_left, hl, hr, neg_mul,
    ← mul_assoc, add_neg_cancel, smul_zero]

/-- Commutator `[Γ_{d+1}, A_i] = i Γ_i` (`d ≥ 1`). -/
theorem commutatorOp_radialGammaLast_dynA :
    commutatorOp (radialGammaLast μ) (dynA μ i) = Complex.I • dynGamma μ i := by
  have hgl : radialGammaLast μ = radialGammaZero μ - radialOp d := by
    rw [← radialGammaZero_sub_radialGammaLast μ]; abel
  rw [hgl, commutatorOp_sub_left, commutatorOp_radialGammaZero_dynA, zero_sub,
    commutatorOp_radialOp_dynA, neg_smul, neg_neg]

/-- Commutativity `[Γ_{d+1}, M_i] = 0` (`d ≥ 1`). -/
@[simp] theorem commutatorOp_radialGammaLast_dynM :
    commutatorOp (radialGammaLast μ) (dynM μ i) = 0 := by
  have hj := commutatorOp_jacobi (radialGammaZero μ) (radialGammaLast μ) (dynGamma μ i)
  rw [commutatorOp_radialGammaLast_dynGamma, commutatorOp_smul_right,
    commutatorOp_radialGammaZero_dynA, smul_zero, zero_add,
    commutatorOp_skew (dynGamma μ i) (radialGammaZero μ), commutatorOp_radialGammaZero_dynGamma,
    commutatorOp_neg_right, commutatorOp_smul_right, commutatorOp_radialGammaZero_radialGammaLast,
    commutatorOp_smul_right, commutatorOp_skew (dynGamma μ i) (radialDilation μ),
    commutatorOp_radialDilation_dynGamma, neg_zero, smul_zero, add_zero, neg_eq_zero] at hj
  exact eq_of_I_smul_eq (hj.trans (smul_zero Complex.I).symm)

/-- Commutator `[Γ_0, M_i] = -i Γ_i` (`d ≥ 1`). -/
theorem commutatorOp_radialGammaZero_dynM :
    commutatorOp (radialGammaZero μ) (dynM μ i) = (-Complex.I) • dynGamma μ i := by
  have hg0 : radialGammaZero μ = radialGammaLast μ + radialOp d := by
    rw [← radialGammaZero_sub_radialGammaLast μ]; abel
  have hm : dynM μ i = dynA μ i + coordOp d i := by rw [← dynM_sub_dynA μ i]; abel
  rw [hg0, commutatorOp_add_left, commutatorOp_radialGammaLast_dynM, zero_add, hm,
    commutatorOp_add_right, commutatorOp_radialOp_dynA,
    commutatorOp_skew (radialOp d) (coordOp d i), commutatorOp_coordOp_radialOp, neg_zero, add_zero]

private theorem commutatorOp_radialDilation_of_gamma
    {G G' V V' : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hGT : commutatorOp G (radialDilation μ) = (-Complex.I) • G')
    (hGΓ : commutatorOp G (dynGamma μ i) = Complex.I • V)
    (hG'Γ : commutatorOp G' (dynGamma μ i) = Complex.I • V') :
    commutatorOp (radialDilation μ) V = Complex.I • V' := by
  have hj := commutatorOp_jacobi (radialDilation μ) G (dynGamma μ i)
  rw [hGΓ, commutatorOp_smul_right, commutatorOp_skew (dynGamma μ i) (radialDilation μ),
    commutatorOp_radialDilation_dynGamma, neg_zero, commutatorOp_zero_right, add_zero,
    commutatorOp_skew (radialDilation μ) G, hGT, neg_smul, neg_neg, commutatorOp_smul_right,
    commutatorOp_skew (dynGamma μ i) G', hG'Γ, smul_neg] at hj
  exact eq_of_I_smul_eq (eq_neg_of_add_eq_zero_left hj |>.trans (neg_neg _))

end RadialVectorCommutators

section DilationVectorCommutators

variable {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)

/-- Commutator `[T_μ, A_i] = i M_i`. -/
theorem commutatorOp_radialDilation_dynA :
    commutatorOp (radialDilation μ) (dynA μ i) = Complex.I • dynM μ i := by
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  exact commutatorOp_radialDilation_of_gamma μ i (commutatorOp_radialGammaLast_radialDilation μ)
    (commutatorOp_radialGammaLast_dynGamma μ i) (commutatorOp_radialGammaZero_dynGamma μ i)

/-- Commutator `[T_μ, M_i] = i A_i`. -/
theorem commutatorOp_radialDilation_dynM :
    commutatorOp (radialDilation μ) (dynM μ i) = Complex.I • dynA μ i := by
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  exact commutatorOp_radialDilation_of_gamma μ i (commutatorOp_radialGammaZero_radialDilation μ)
    (commutatorOp_radialGammaZero_dynGamma μ i) (commutatorOp_radialGammaLast_dynGamma μ i)

end DilationVectorCommutators

end Papers.arxiv_2410_07862
