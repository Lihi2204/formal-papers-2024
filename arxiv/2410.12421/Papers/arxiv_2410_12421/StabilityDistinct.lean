module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, Kyle A. Gallivan, "The
   eigenvalue decomposition of normal matrices by the skew-symmetric part", arXiv:2410.12421v1,
   https://arxiv.org/abs/2410.12421v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12421.Defs
public import Papers.arxiv_2410_12421.FrobeniusEstimates

import PaperLib.Analysis.Matrix.SubmatrixNorms
import Mathlib.Analysis.Complex.Trigonometric
import Papers.arxiv_2410_12421.StepsOneToFour

/-!
# Distinct-Imaginary-Part Invariant Subspace Sensitivity (`§4.2`)

Formalization of Section `§4.2` (`Set 1`: distinct nonzero imaginary parts, `r = 0`) of Mataigne
and Gallivan (`arXiv:2410.12421v1`), proved under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:

* Residual equivalence under skew-part perturbation (`lem:approx_backward`):
  `norm_skewPart_mul_sub_le_of_perturbed` and `approx_backward_skew_rsd`, reusing the
  skew-Schur Hoffman–Wielandt estimate `frobenius_norm_skewDiagBlock_sub_le`.
* Sensitivity gap constant `distinctImagGapConst`, main distinct-imaginary-part stability theorem
  `accuracy_distinct_imag` (`thm:accuracy`, `eq:final_result`), and tangent simplification
  `distinctImagGapConst_orthogonal_eq_tan` for orthogonal matrices (`eq:tangent`).
* Near-orthogonal generalizations `generalized_accuracy_distinct_imag` and
  `generalized_accuracy_of_perturbed_skew` (`cor:generalized_accuracy`).

## Main declarations

* `Papers.arxiv_2410_12421.norm_skewPart_mul_sub_le_of_perturbed`,
  `Papers.arxiv_2410_12421.approx_backward_skew_rsd`.
* `Papers.arxiv_2410_12421.distinctImagGapConst`,
  `Papers.arxiv_2410_12421.distinctImagGapConst_def`,
  `Papers.arxiv_2410_12421.distinctImagGapConst_nonneg`,
  `Papers.arxiv_2410_12421.le_distinctImagGapConst`.
* `Papers.arxiv_2410_12421.accuracy_distinct_imag`,
  `Papers.arxiv_2410_12421.distinctImagGapConst_orthogonal_eq_tan`,
  `Papers.arxiv_2410_12421.generalized_accuracy_distinct_imag`,
  `Papers.arxiv_2410_12421.generalized_accuracy_of_perturbed_skew`.

## Source correspondence

- `ELA9957.tex`, Section `§4.2` (lines 1011–1099):
  - `\label{lem:approx_backward}`: `norm_skewPart_mul_sub_le_of_perturbed`,
    `approx_backward_skew_rsd`.
  - `\label{thm:accuracy}`, `\label{eq:tangent}`:
    `distinctImagGapConst`, `distinctImagGapConst_def`, `distinctImagGapConst_nonneg`,
    `le_distinctImagGapConst`, `accuracy_distinct_imag`,
    `distinctImagGapConst_orthogonal_eq_tan`.
  - `\label{cor:generalized_accuracy}`: `generalized_accuracy_distinct_imag`,
    `generalized_accuracy_of_perturbed_skew`.

## Formalization Notes

- Corollary `\label{cor:generalized_accuracy}` (`ELA9957.tex`, lines 1095–1097): in the second
  part of the proof, the paper replaces `Ω` by `Ωhat` in the triangle inequality for
  `‖Ω * Qhat_* - Qhat_* * skew(S)‖_F` without accounting for `Ω - Ωhat`, while in the next line
  still writing `‖Ω‖_F`. When the residual assumption is placed on `Ω`,
  `generalized_accuracy_distinct_imag` proves `‖Ω * Qhat_* - Qhat_* * skewPart S‖_F ≤
  (2 * κ + τ) * ε_m * ‖A‖_F`; when placed on a perturbed `Ωhat`,
  `generalized_accuracy_of_perturbed_skew` proves the bound with `+(1 + κ * ε_m) * ‖Ω - Ωhat‖_F`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Approximate Backward Equivalence (`lem:approx_backward`) -/

section ApproxBackward

private def threeToTwoEquiv (p : ℕ) : Fin p ⊕ Fin 0 ⊕ Fin p ≃ Fin p ⊕ Fin p where
  toFun := Sum.elim Sum.inl (Sum.elim Fin.elim0 Sum.inr)
  invFun := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  left_inv := fun x ↦ match x with
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl k) => k.elim0
    | Sum.inr (Sum.inr _) => rfl
  right_inv := fun x ↦ by rcases x with i | i <;> rfl

private lemma skewPart_realNormalSchur_eq_skewDiag {p : ℕ} (a b : Fin p → ℝ) (c : Fin 0 → ℝ) :
    (realNormalSchurBlock a b c).skewPart =
      (skewDiagBlock b).submatrix (threeToTwoEquiv p) (threeToTwoEquiv p) := by
  ext (i | k | i) (j | l | j)
  · by_cases hij : i = j
    · subst hij; simp [threeToTwoEquiv, skewPart_apply]
    · simp [threeToTwoEquiv, skewPart_apply, hij, Ne.symm hij]
  · exact l.elim0
  · by_cases hij : i = j
    · subst hij; simp [threeToTwoEquiv, skewPart_apply]; ring
    · simp [threeToTwoEquiv, skewPart_apply, hij, Ne.symm hij]
  · exact k.elim0
  · exact k.elim0
  · exact k.elim0
  · by_cases hij : i = j
    · subst hij; simp [threeToTwoEquiv, skewPart_apply]; ring
    · simp [threeToTwoEquiv, skewPart_apply, hij, Ne.symm hij]
  · exact l.elim0
  · by_cases hij : i = j
    · subst hij; simp [threeToTwoEquiv, skewPart_apply]
    · simp [threeToTwoEquiv, skewPart_apply, hij, Ne.symm hij]

/-- Core perturbation bound for `lem:approx_backward`:
`‖Ω * Qhat - Qhat * skewPart S‖_F ≤ 2 * ‖Ehat‖_F + 2 * ‖Ωhat - Ω‖_F`. -/
theorem norm_skewPart_mul_sub_le_of_perturbed {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) {Q Ω Ωhat Qhat : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (hQhat : Qhat ∈ orthogonalGroup n ℝ)
    {a b ahat bhat : Fin p → ℝ} (hb0 : ∀ j, 0 ≤ b j) (hb : Antitone b)
    (hbhat0 : ∀ j, 0 ≤ bhat j) (hbhat : Antitone bhat)
    (hΩ : Ω = Q * ((realNormalSchurBlock a b (0 : Fin 0 → ℝ)).skewPart).submatrix
      e.symm e.symm * Qᵀ)
    (hΩhat_skew : Ωhatᵀ = -Ωhat) :
    let S := (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    let Shat := (realNormalSchurBlock ahat bhat (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    let Ehat := Ωhat * Qhat - Qhat * skewPart Shat
    ‖Ω * Qhat - Qhat * skewPart S‖ ≤ 2 * ‖Ehat‖ + 2 * ‖Ωhat - Ω‖ := by
  intro S Shat Ehat
  let e' : Fin p ⊕ Fin p ≃ n := (threeToTwoEquiv p).symm.trans e
  have hcard : Fintype.card n = 2 * p := by
    simpa [Fintype.card_sum, two_mul] using Fintype.card_congr e'.symm
  obtain ⟨e₂, Q₂, b₂, hQ₂, hb₂0, hb₂, hΩhat_eq⟩ :=
    exists_skewDiagBlock_of_skewSymm hcard hΩhat_skew
  have hsub_sp : ∀ (x y : Fin p → ℝ) (M : Matrix n n ℝ),
      M = (realNormalSchurBlock x y (0 : Fin 0 → ℝ)).submatrix e.symm e.symm →
      skewPart M = (skewDiagBlock y).submatrix e'.symm e'.symm := fun x y M hM ↦ by
    have hsp : skewPart M = ((realNormalSchurBlock x y (0 : Fin 0 → ℝ)).skewPart).submatrix
        e.symm e.symm := by rw [hM]; ext i j; rfl
    rw [hsp, skewPart_realNormalSchur_eq_skewDiag]; rfl
  have hS_skew := hsub_sp a b S rfl
  have hShat_skew := hsub_sp ahat bhat Shat rfl
  have hΩ_eq' : Ω = Q * (skewDiagBlock b).submatrix e'.symm e'.symm * Qᵀ := by
    rw [hΩ, skewPart_realNormalSchur_eq_skewDiag]; rfl
  have hMhat_eq : Qhat * skewPart Shat * Qhatᵀ =
      Qhat * (skewDiagBlock bhat).submatrix e'.symm e'.symm * Qhatᵀ := by rw [hShat_skew]
  have hdiff1 := frobenius_norm_skewDiagBlock_sub_le e' e₂ hQ hQ₂ hb0 hb hb₂0 hb₂ hΩ_eq' hΩhat_eq
  have hdiff2 :=
    frobenius_norm_skewDiagBlock_sub_le e₂ e' hQ₂ hQhat hb₂0 hb₂ hbhat0 hbhat hΩhat_eq hMhat_eq
  have hEhat_eq : Ωhat - Qhat * skewPart Shat * Qhatᵀ = Ehat * Qhatᵀ := by
    calc Ωhat - Qhat * skewPart Shat * Qhatᵀ
        = Ωhat * (Qhat * Qhatᵀ) - Qhat * skewPart Shat * Qhatᵀ := by
          rw [(mem_orthogonalGroup_iff _ _).mp hQhat, Matrix.mul_one]
      _ = Ehat * Qhatᵀ := by simp only [Ehat, Matrix.sub_mul, Matrix.mul_assoc]
  have hQT : Qhatᵀ ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' _ _).mp hQhat
  have hdiff2' : ‖skewDiagBlock b₂ - skewDiagBlock bhat‖ ≤ ‖Ehat‖ := by
    rwa [hEhat_eq, frobenius_norm_mul_orthogonal _ hQT] at hdiff2
  have hskew_diff : ‖skewPart S - skewPart Shat‖ ≤ ‖Ωhat - Ω‖ + ‖Ehat‖ := by
    have hre : skewPart S - skewPart Shat =
        (skewDiagBlock b - skewDiagBlock bhat).submatrix e'.symm e'.symm := by
      rw [hS_skew, hShat_skew]; ext i j; simp
    rw [hre, Matrix.frobenius_norm_submatrix_equiv _ e'.symm e'.symm]
    calc ‖skewDiagBlock b - skewDiagBlock bhat‖
        = ‖(skewDiagBlock b - skewDiagBlock b₂) + (skewDiagBlock b₂ - skewDiagBlock bhat)‖ := by
          congr 1; abel
      _ ≤ ‖skewDiagBlock b - skewDiagBlock b₂‖ + ‖skewDiagBlock b₂ - skewDiagBlock bhat‖ :=
          norm_add_le _ _
      _ ≤ ‖Ω - Ωhat‖ + ‖Ehat‖ := add_le_add hdiff1 hdiff2'
      _ = ‖Ωhat - Ω‖ + ‖Ehat‖ := by rw [norm_sub_rev]
  have hid : Ω * Qhat - Qhat * skewPart S =
      Ehat - (Ωhat - Ω) * Qhat - Qhat * (skewPart S - skewPart Shat) := by
    simp only [Ehat, Matrix.sub_mul, Matrix.mul_sub]; abel
  calc ‖Ω * Qhat - Qhat * skewPart S‖
      = ‖Ehat - (Ωhat - Ω) * Qhat - Qhat * (skewPart S - skewPart Shat)‖ := by rw [hid]
    _ ≤ ‖Ehat - (Ωhat - Ω) * Qhat‖ + ‖Qhat * (skewPart S - skewPart Shat)‖ := norm_sub_le _ _
    _ ≤ (‖Ehat‖ + ‖(Ωhat - Ω) * Qhat‖) + ‖Qhat * (skewPart S - skewPart Shat)‖ := by
        gcongr; exact norm_sub_le _ _
    _ = ‖Ehat‖ + ‖Ωhat - Ω‖ + ‖skewPart S - skewPart Shat‖ := by
        rw [frobenius_norm_mul_orthogonal _ hQhat, frobenius_norm_orthogonal_mul hQhat]
    _ ≤ ‖Ehat‖ + ‖Ωhat - Ω‖ + (‖Ωhat - Ω‖ + ‖Ehat‖) := by linarith [hskew_diff]
    _ = 2 * ‖Ehat‖ + 2 * ‖Ωhat - Ω‖ := by ring

/-- **Lemma `lem:approx_backward`** (`ELA9957.tex:1015–1040`). -/
theorem approx_backward_skew_rsd {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) {A Q Qhat ΔA : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (hQhat : Qhat ∈ orthogonalGroup n ℝ)
    {a b ahat bhat : Fin p → ℝ} (hb0 : ∀ j, 0 ≤ b j) (hb : Antitone b)
    (hbhat0 : ∀ j, 0 ≤ bhat j) (hbhat : Antitone bhat)
    (hA : A = Q * (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    {ε_m τ_hat : ℝ} (hτ : 0 ≤ τ_hat) (hΔ : ∀ i j : n, |ΔA i j| ≤ ε_m)
    (hEhat : let Ωhat := skewPart (Matrix.of fun i j ↦ A i j * (1 + ΔA i j))
      let Shat := (realNormalSchurBlock ahat bhat (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
      ‖Ωhat * Qhat - Qhat * skewPart Shat‖ ≤ τ_hat * ε_m * ‖Ωhat‖) :
    let S := (realNormalSchurBlock a b (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    ‖skewPart A * Qhat - Qhat * skewPart S‖ ≤
      (2 * τ_hat + 4) * ε_m * ‖A‖ + 4 * τ_hat * ε_m ^ 2 * ‖A‖ := by
  intro S
  let Ahat : Matrix n n ℝ := Matrix.of fun i j ↦ A i j * (1 + ΔA i j)
  let Ω := skewPart A
  let Ωhat := skewPart Ahat
  let Shat := (realNormalSchurBlock ahat bhat (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
  have hΩ_eq : Ω = Q * ((realNormalSchurBlock a b (0 : Fin 0 → ℝ)).skewPart).submatrix
      e.symm e.symm * Qᵀ := by
    change skewPart A = _
    rw [hA, skewPart_conj_orth]; congr 2
  have hΩhat_skew : Ωhatᵀ = -Ωhat := by ext i j; simp [Ωhat, skewPart_apply]; ring
  have hpert := norm_skewPart_mul_sub_le_of_perturbed e hQ hQhat hb0 hb hbhat0 hbhat hΩ_eq
    hΩhat_skew (ahat := ahat)
  have hdiff : ‖Ωhat - Ω‖ ≤ 2 * ε_m * ‖A‖ := by
    rw [norm_sub_rev]; exact (frobenius_norm_skewPart_sub_le A ΔA hΔ).2
  have hΩhat_le : ‖Ωhat‖ ≤ ‖A‖ + 2 * ε_m * ‖A‖ := by
    calc ‖Ωhat‖ = ‖Ω + (Ωhat - Ω)‖ := by congr 1; abel
      _ ≤ ‖Ω‖ + ‖Ωhat - Ω‖ := norm_add_le _ _
      _ ≤ ‖A‖ + 2 * ε_m * ‖A‖ := add_le_add (frobenius_norm_skewPart_le A) hdiff
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    have hε : 0 ≤ ε_m := (abs_nonneg (ΔA i₀ i₀)).trans (hΔ i₀ i₀)
    have hEhat' : ‖Ωhat * Qhat - Qhat * skewPart Shat‖ ≤ τ_hat * ε_m * (‖A‖ + 2 * ε_m * ‖A‖) :=
      hEhat.trans (mul_le_mul_of_nonneg_left hΩhat_le (mul_nonneg hτ hε))
    calc ‖Ω * Qhat - Qhat * skewPart S‖
        ≤ 2 * ‖Ωhat * Qhat - Qhat * skewPart Shat‖ + 2 * ‖Ωhat - Ω‖ := hpert
      _ ≤ 2 * (τ_hat * ε_m * (‖A‖ + 2 * ε_m * ‖A‖)) + 2 * (2 * ε_m * ‖A‖) := by linarith [hdiff]
      _ = (2 * τ_hat + 4) * ε_m * ‖A‖ + 4 * τ_hat * ε_m ^ 2 * ‖A‖ := by ring
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have h0 : A = 0 := by ext i; exact isEmptyElim i
    have h0' : Qhat = 0 := by ext i; exact isEmptyElim i
    simp [h0, h0']

end ApproxBackward

/-! ### 2. Distinct Imaginary-Part Stability and Orthogonal Tangent Formula
(`thm:accuracy`, `eq:tangent`, `cor:generalized_accuracy`) -/

section DistinctImagStability

/-- Sensitivity gap factor
`max_{i ≠ j} |λ_i cos θ_i - λ_j cos θ_j| / |λ_i sin θ_i - λ_j sin θ_j|`
from `thm:accuracy` (`ELA9957.tex:1045`). -/
def distinctImagGapConst {ι : Type*} [Fintype ι] [DecidableEq ι] (lam θ : ι → ℝ) : ℝ :=
  NNReal.toReal <| (Finset.univ.filter fun ij : ι × ι ↦ ij.1 ≠ ij.2).sup fun ij ↦
    ‖(lam ij.1 * Real.cos (θ ij.1) - lam ij.2 * Real.cos (θ ij.2)) /
      (lam ij.1 * Real.sin (θ ij.1) - lam ij.2 * Real.sin (θ ij.2))‖₊

/-- Definitional expansion of `distinctImagGapConst`. -/
theorem distinctImagGapConst_def {ι : Type*} [Fintype ι] [DecidableEq ι] (lam θ : ι → ℝ) :
    distinctImagGapConst lam θ =
      NNReal.toReal ((Finset.univ.filter fun ij : ι × ι ↦ ij.1 ≠ ij.2).sup fun ij ↦
        ‖(lam ij.1 * Real.cos (θ ij.1) - lam ij.2 * Real.cos (θ ij.2)) /
          (lam ij.1 * Real.sin (θ ij.1) - lam ij.2 * Real.sin (θ ij.2))‖₊) := by rfl

@[simp]
theorem distinctImagGapConst_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (lam θ : ι → ℝ) :
    0 ≤ distinctImagGapConst lam θ := NNReal.coe_nonneg _

theorem le_distinctImagGapConst {ι : Type*} [Fintype ι] [DecidableEq ι] (lam θ : ι → ℝ)
    {i j : ι} (hij : i ≠ j) :
    |lam i * Real.cos (θ i) - lam j * Real.cos (θ j)| /
      |lam i * Real.sin (θ i) - lam j * Real.sin (θ j)| ≤ distinctImagGapConst lam θ := by
  have hmem : (i, j) ∈ Finset.univ.filter (fun ij : ι × ι ↦ ij.1 ≠ ij.2) := by simp [hij]
  have hsup := Finset.le_sup (f := fun ij : ι × ι ↦
    ‖(lam ij.1 * Real.cos (θ ij.1) - lam ij.2 * Real.cos (θ ij.2)) /
      (lam ij.1 * Real.sin (θ ij.1) - lam ij.2 * Real.sin (θ ij.2))‖₊) hmem
  rw [distinctImagGapConst_def]
  simpa [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_div] using hsup

private lemma two_by_two_schur_comm_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ} (hb0 : ∀ i, 0 ≤ b i) (hb_inj : Function.Injective b)
    (K : ℝ) (hK : 0 ≤ K) (hK_bd : ∀ i j : ι, i ≠ j → |a i - a j| / |b i - b j| ≤ K)
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    let S₀ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
      fromBlocks (diagonal a) (-diagonal b) (diagonal b) (diagonal a)
    ‖S₀ * X - X * S₀‖ ≤ (1 + K) * ‖skewPart S₀ * X - X * skewPart S₀‖ := by
  intro S₀
  let sym₀ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks (diagonal a) 0 0 (diagonal a)
  let skew₀ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := skewPart S₀
  have hskew_eq : skew₀ = fromBlocks 0 (-diagonal b) (diagonal b) 0 := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [skew₀, S₀, skewPart_apply]
      · simp [skew₀, S₀, skewPart_apply, hij, Ne.symm hij]
    · by_cases hij : i = j
      · subst hij; simp [skew₀, S₀, skewPart_apply]; ring
      · simp [skew₀, S₀, skewPart_apply, hij, Ne.symm hij]
    · by_cases hij : i = j
      · subst hij; simp [skew₀, S₀, skewPart_apply]; ring
      · simp [skew₀, S₀, skewPart_apply, hij, Ne.symm hij]
    · by_cases hij : i = j
      · subst hij; simp [skew₀, S₀, skewPart_apply]
      · simp [skew₀, S₀, skewPart_apply, hij, Ne.symm hij]
  have hS_split : S₀ = sym₀ + skew₀ := by
    rw [hskew_eq]; ext (i | i) (j | j) <;> simp [S₀, sym₀, diagonal_apply]
  have hX_blk := X.fromBlocks_toBlocks.symm
  let E := skew₀ * X - X * skew₀
  have hsym_norm : ‖sym₀ * X - X * sym₀‖ ≤ K * ‖E‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp ?_
    rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    have hsum_split : ∀ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ,
        ∑ x : ι ⊕ ι, ∑ y : ι ⊕ ι, M x y ^ 2 =
        ∑ i : ι, ∑ j : ι, (M (Sum.inl i) (Sum.inl j) ^ 2 + M (Sum.inl i) (Sum.inr j) ^ 2 +
          M (Sum.inr i) (Sum.inl j) ^ 2 + M (Sum.inr i) (Sum.inr j) ^ 2) := fun M ↦ by
      simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]; ring
    rw [hsum_split, hsum_split, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsym_sq : ((sym₀ * X - X * sym₀) (Sum.inl i) (Sum.inl j)) ^ 2 +
        ((sym₀ * X - X * sym₀) (Sum.inl i) (Sum.inr j)) ^ 2 +
        ((sym₀ * X - X * sym₀) (Sum.inr i) (Sum.inl j)) ^ 2 +
        ((sym₀ * X - X * sym₀) (Sum.inr i) (Sum.inr j)) ^ 2 =
        (a i - a j) ^ 2 * (X.toBlocks₁₁ i j ^ 2 + X.toBlocks₁₂ i j ^ 2 +
          X.toBlocks₂₁ i j ^ 2 + X.toBlocks₂₂ i j ^ 2) := by
      conv_lhs => rw [hX_blk]
      simp only [sym₀, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        diagonal_mul, mul_diagonal, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂]; ring
    have hE_sq : (E (Sum.inl i) (Sum.inl j)) ^ 2 + (E (Sum.inl i) (Sum.inr j)) ^ 2 +
        (E (Sum.inr i) (Sum.inl j)) ^ 2 + (E (Sum.inr i) (Sum.inr j)) ^ 2 =
        (-b i * X.toBlocks₂₁ i j - X.toBlocks₁₂ i j * b j) ^ 2 +
        (-b i * X.toBlocks₂₂ i j + X.toBlocks₁₁ i j * b j) ^ 2 +
        (b i * X.toBlocks₁₁ i j - X.toBlocks₂₂ i j * b j) ^ 2 +
        (b i * X.toBlocks₁₂ i j + X.toBlocks₂₁ i j * b j) ^ 2 := by
      dsimp only [E]; conv_lhs => rw [hX_blk, hskew_eq]
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_apply, Matrix.neg_apply, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, diagonal_mul, mul_diagonal]
      ring
    rw [hsym_sq, hE_sq]
    by_cases hij : i = j
    · subst hij; simp only [sub_self, zero_pow two_ne_zero, zero_mul]; positivity
    · have hbne : |b i - b j| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hij (hb_inj h))
      have hsqK : (a i - a j) ^ 2 ≤ K ^ 2 * (b i - b j) ^ 2 := by
        rw [← sq_abs (a i - a j), ← sq_abs (b i - b j), ← mul_pow]
        have h1 := mul_le_mul_of_nonneg_right (hK_bd i j hij) (abs_nonneg (b i - b j))
        rw [div_mul_cancel₀ _ hbne] at h1
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsylv := two_by_two_skew_sylvester_sq (hb0 i) (hb0 j)
        (x₁₁ := X.toBlocks₁₁ i j) (x₁₂ := X.toBlocks₁₂ i j)
        (x₂₁ := X.toBlocks₂₁ i j) (x₂₂ := X.toBlocks₂₂ i j)
      exact (mul_le_mul_of_nonneg_right hsqK (by positivity)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsylv (sq_nonneg K))
  calc ‖S₀ * X - X * S₀‖ = ‖(sym₀ * X - X * sym₀) + (skew₀ * X - X * skew₀)‖ := by
        rw [hS_split, Matrix.add_mul, Matrix.mul_add]; congr 1; abel
    _ ≤ ‖sym₀ * X - X * sym₀‖ + ‖E‖ := norm_add_le _ _
    _ ≤ K * ‖E‖ + ‖E‖ := by linarith [hsym_norm]
    _ = (1 + K) * ‖E‖ := by ring

private lemma accuracy_distinct_imag_aux {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) {A Q Qhat : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hb_inj : Function.Injective (fun j ↦ lam j * Real.sin (θ j)))
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    {bound : ℝ}
    (hres : let S := (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
      ‖skewPart A * Qhat - Qhat * skewPart S‖ ≤ bound) :
    let S := (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    ‖A * Qhat - Qhat * S‖ ≤ bound * (1 + distinctImagGapConst lam θ) := by
  intro S
  let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
  let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
  let S₀ : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ :=
    fromBlocks (diagonal a) (-diagonal b) (diagonal b) (diagonal a)
  let e' : Fin p ⊕ Fin p ≃ n := (threeToTwoEquiv p).symm.trans e
  have hS_reind : S = S₀.submatrix e'.symm e'.symm := by
    ext x y; obtain ⟨x', rfl⟩ := e'.surjective x; obtain ⟨y', rfl⟩ := e'.surjective y
    rcases x' with i | i <;> rcases y' with j | j <;> by_cases hij : i = j
    all_goals first
      | (subst hij; simp [S, S₀, a, b, threeToTwoEquiv, e'])
      | simp [S, S₀, a, b, threeToTwoEquiv, e', hij]
  let X₀ : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := (Qᵀ * Qhat).submatrix e' e'
  have hQQT := (mem_orthogonalGroup_iff _ _).mp hQ
  have hconj_comm : ∀ M : Matrix n n ℝ,
      (Q * M * Qᵀ) * Qhat - Qhat * M = Q * (M * (Qᵀ * Qhat) - (Qᵀ * Qhat) * M) := fun M ↦ by
    calc (Q * M * Qᵀ) * Qhat - Qhat * M
        = Q * (M * (Qᵀ * Qhat)) - (Q * Qᵀ) * (Qhat * M) := by
          rw [hQQT, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Q * (M * (Qᵀ * Qhat) - (Qᵀ * Qhat) * M) := by
          rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
  have hAQ : A * Qhat - Qhat * S = Q * (S * (Qᵀ * Qhat) - (Qᵀ * Qhat) * S) := by
    conv_lhs => rw [hA]
    exact hconj_comm S
  have hΩQ : skewPart A * Qhat - Qhat * skewPart S =
      Q * (skewPart S * (Qᵀ * Qhat) - (Qᵀ * Qhat) * skewPart S) := by
    have hΩ : skewPart A = Q * skewPart S * Qᵀ := by rw [hA, skewPart_conj_orth]
    rw [hΩ]; exact hconj_comm (skewPart S)
  have hcomm1 : (S * (Qᵀ * Qhat) - (Qᵀ * Qhat) * S).submatrix e' e' = S₀ * X₀ - X₀ * S₀ := by
    rw [hS_reind]; ext i j
    simp [X₀, Matrix.mul_apply, submatrix_apply, ← Equiv.sum_comp e'.symm]
  have hcomm2 : (skewPart S * (Qᵀ * Qhat) - (Qᵀ * Qhat) * skewPart S).submatrix e' e' =
      skewPart S₀ * X₀ - X₀ * skewPart S₀ := by
    have hsp : skewPart S = (skewPart S₀).submatrix e'.symm e'.symm := by
      rw [hS_reind]; ext i j; simp [skewPart_apply]
    rw [hsp]; ext i j
    simp [X₀, Matrix.mul_apply, submatrix_apply, ← Equiv.sum_comp e'.symm]
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦
    mul_nonneg (hlam j).le (Real.sin_pos_of_pos_of_lt_pi (hθ j).1 (hθ j).2).le
  have hbd := two_by_two_schur_comm_norm_le hb0 hb_inj (distinctImagGapConst lam θ)
    (distinctImagGapConst_nonneg _ _) (fun i j hij ↦ le_distinctImagGapConst lam θ hij) X₀
  have hnorm_eq1 : ‖A * Qhat - Qhat * S‖ = ‖S₀ * X₀ - X₀ * S₀‖ := by
    rw [hAQ, frobenius_norm_orthogonal_mul hQ, ← Matrix.frobenius_norm_submatrix_equiv _ e' e',
      hcomm1]
  have hnorm_eq2 : ‖skewPart A * Qhat - Qhat * skewPart S‖ =
      ‖skewPart S₀ * X₀ - X₀ * skewPart S₀‖ := by
    rw [hΩQ, frobenius_norm_orthogonal_mul hQ, ← Matrix.frobenius_norm_submatrix_equiv _ e' e',
      hcomm2]
  have hpos : 0 ≤ 1 + distinctImagGapConst lam θ := by
    linarith [distinctImagGapConst_nonneg lam θ]
  calc ‖A * Qhat - Qhat * S‖ = ‖S₀ * X₀ - X₀ * S₀‖ := hnorm_eq1
    _ ≤ (1 + distinctImagGapConst lam θ) * ‖skewPart S₀ * X₀ - X₀ * skewPart S₀‖ := hbd
    _ = ‖skewPart A * Qhat - Qhat * skewPart S‖ * (1 + distinctImagGapConst lam θ) := by
        rw [← hnorm_eq2, mul_comm]
    _ ≤ bound * (1 + distinctImagGapConst lam θ) := mul_le_mul_of_nonneg_right hres hpos

/-- **Theorem `thm:accuracy`** (`ELA9957.tex:1042–1051`). -/
theorem accuracy_distinct_imag {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) {A Q Qhat : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hb_inj : Function.Injective (fun j ↦ lam j * Real.sin (θ j)))
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    {τ ε_m : ℝ}
    (hres : let S := (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
      ‖skewPart A * Qhat - Qhat * skewPart S‖ ≤ τ * ε_m * ‖A‖) :
    let S := (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    ‖A * Qhat - Qhat * S‖ ≤ τ * ε_m * ‖A‖ * (1 + distinctImagGapConst lam θ) :=
  accuracy_distinct_imag_aux e hQ hlam hθ hb_inj hA hres

/-- Tangent formula for orthogonal matrices (`eq:tangent`, `ELA9957.tex:1048–1050`). -/
theorem distinctImagGapConst_orthogonal_eq_tan {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam θ : ι → ℝ} (hlam : ∀ j : ι, lam j = 1) (hθ : ∀ j : ι, θ j ∈ Set.Ioo 0 Real.pi)
    (hsin : Function.Injective (fun j ↦ Real.sin (θ j))) :
    distinctImagGapConst lam θ =
      NNReal.toReal ((Finset.univ.filter fun ij : ι × ι ↦ ij.1 ≠ ij.2).sup fun ij ↦
        ‖Real.tan ((θ ij.1 + θ ij.2) / 2)‖₊) := by
  rw [distinctImagGapConst_def]; congr 1
  refine Finset.sup_congr rfl fun ij hij ↦ ?_
  have hij' : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
  have h1 : Real.cos (θ ij.1) - Real.cos (θ ij.2) =
      -2 * Real.sin ((θ ij.1 + θ ij.2) / 2) * Real.sin ((θ ij.1 - θ ij.2) / 2) := by
    have h := Real.two_mul_sin_mul_sin ((θ ij.1 + θ ij.2) / 2) ((θ ij.1 - θ ij.2) / 2)
    rw [show (θ ij.1 + θ ij.2) / 2 - (θ ij.1 - θ ij.2) / 2 = θ ij.2 by ring,
      show (θ ij.1 + θ ij.2) / 2 + (θ ij.1 - θ ij.2) / 2 = θ ij.1 by ring] at h; linarith
  have h2 : Real.sin (θ ij.1) - Real.sin (θ ij.2) =
      2 * Real.cos ((θ ij.1 + θ ij.2) / 2) * Real.sin ((θ ij.1 - θ ij.2) / 2) := by
    have h := Real.two_mul_sin_mul_cos ((θ ij.1 - θ ij.2) / 2) ((θ ij.1 + θ ij.2) / 2)
    rw [show (θ ij.1 - θ ij.2) / 2 - (θ ij.1 + θ ij.2) / 2 = -θ ij.2 by ring,
      show (θ ij.1 - θ ij.2) / 2 + (θ ij.1 + θ ij.2) / 2 = θ ij.1 by ring, Real.sin_neg] at h
    linarith
  have hsin_ne : Real.sin ((θ ij.1 - θ ij.2) / 2) ≠ 0 := fun h0 ↦ by
    have hθ_lt : |θ ij.1 - θ ij.2| < Real.pi := abs_sub_lt_iff.mpr
      ⟨by linarith [(hθ ij.1).2, (hθ ij.2).1], by linarith [(hθ ij.2).2, (hθ ij.1).1]⟩
    have hhalf : (θ ij.1 - θ ij.2) / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [abs_lt] at hθ_lt; constructor <;> linarith
    have hinj := Real.strictMonoOn_sin.injOn (x₁ := (θ ij.1 - θ ij.2) / 2) (x₂ := 0)
      ⟨hhalf.1.le, hhalf.2.le⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by rw [h0, Real.sin_zero])
    exact hij' (hsin (congrArg Real.sin (by linarith)))
  have hcos_ne : Real.cos ((θ ij.1 + θ ij.2) / 2) ≠ 0 := fun h0 ↦ by
    have hsum : (θ ij.1 + θ ij.2) / 2 ∈ Set.Ioo 0 Real.pi :=
      ⟨by linarith [(hθ ij.1).1, (hθ ij.2).1], by linarith [(hθ ij.1).2, (hθ ij.2).2]⟩
    have hpi2 := Real.strictAntiOn_cos.injOn (x₁ := (θ ij.1 + θ ij.2) / 2) (x₂ := Real.pi / 2)
      ⟨hsum.1.le, hsum.2.le⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by rw [h0, Real.cos_pi_div_two])
    have hsin_eq : Real.sin (θ ij.2) = Real.sin (θ ij.1) := by
      rw [show θ ij.2 = Real.pi - θ ij.1 by linarith, Real.sin_pi_sub]
    exact hij' (hsin hsin_eq.symm)
  have hdiv : (lam ij.1 * Real.cos (θ ij.1) - lam ij.2 * Real.cos (θ ij.2)) /
      (lam ij.1 * Real.sin (θ ij.1) - lam ij.2 * Real.sin (θ ij.2)) =
      -Real.tan ((θ ij.1 + θ ij.2) / 2) := by
    simp only [hlam, one_mul, h1, h2, Real.tan_eq_sin_div_cos]
    field_simp [hsin_ne, hcos_ne]
  rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs, hdiv,
    abs_neg]

private lemma cor_generalized_core {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) {A Ωhat Q Qhat : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hb_inj : Function.Injective (fun j ↦ lam j * Real.sin (θ j)))
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    {κ τ ε_m : ℝ} (hdist : distToOrthogonal Qhat ≤ κ * ε_m)
    (hres : let S := (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
      ‖Ωhat * Qhat - Qhat * skewPart S‖ ≤ τ * ε_m * ‖A‖) :
    let S := (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    ∃ Qhat_star ∈ orthogonalGroup n ℝ, ‖Qhat_star - Qhat‖ = distToOrthogonal Qhat ∧
      ‖skewPart A * Qhat_star - Qhat_star * skewPart S‖ ≤
        (2 * κ + τ) * ε_m * ‖A‖ + (1 + κ * ε_m) * ‖skewPart A - Ωhat‖ ∧
      ‖A * Qhat_star - Qhat_star * S‖ ≤
        ((2 * κ + τ) * ε_m * ‖A‖ + (1 + κ * ε_m) * ‖skewPart A - Ωhat‖) *
          (1 + distinctImagGapConst lam θ) ∧
      ‖A * Qhat - Qhat * S‖ ≤ 2 * κ * ε_m * ‖A‖ + ‖A * Qhat_star - Qhat_star * S‖ := by
  intro S
  obtain ⟨Qhat_star, hQstar_mem, hQstar_dist⟩ := exists_mem_orthogonalGroup_dist_eq Qhat
  have hκε : 0 ≤ κ * ε_m := (distToOrthogonal_nonneg Qhat).trans hdist
  have hdist' : ‖Qhat_star - Qhat‖ ≤ κ * ε_m := hQstar_dist.le.trans hdist
  have hQT : Qᵀ ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' _ _).mp hQ
  have hS : ‖S‖ = ‖A‖ := by
    rw [hA, frobenius_norm_mul_orthogonal _ hQT, frobenius_norm_orthogonal_mul hQ]
  have hΩ_le : ‖skewPart A‖ ≤ ‖A‖ := frobenius_norm_skewPart_le A
  have hSskew_le : ‖skewPart S‖ ≤ ‖A‖ := by rw [← hS]; exact frobenius_norm_skewPart_le S
  have hskew_star : ‖skewPart A * Qhat_star - Qhat_star * skewPart S‖ ≤
      (2 * κ + τ) * ε_m * ‖A‖ + (1 + κ * ε_m) * ‖skewPart A - Ωhat‖ := by
    have hid : skewPart A * Qhat_star - Qhat_star * skewPart S =
        (skewPart A * (Qhat_star - Qhat) - (Qhat_star - Qhat) * skewPart S) +
          (skewPart A - Ωhat) * Qhat_star + (skewPart A - Ωhat) * (Qhat - Qhat_star) +
          (Ωhat * Qhat - Qhat * skewPart S) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have hnorm1 : ‖(skewPart A - Ωhat) * Qhat_star‖ = ‖skewPart A - Ωhat‖ :=
      frobenius_norm_mul_orthogonal _ hQstar_mem
    have hnorm2 : ‖(skewPart A - Ωhat) * (Qhat - Qhat_star)‖ ≤
        ‖skewPart A - Ωhat‖ * (κ * ε_m) :=
      (frobenius_norm_mul_le _ _).trans <|
        mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) (norm_nonneg _)
    have hsub : ‖skewPart A * (Qhat_star - Qhat) - (Qhat_star - Qhat) * skewPart S‖ ≤
        ‖A‖ * (κ * ε_m) + (κ * ε_m) * ‖A‖ :=
      (norm_sub_le _ _).trans <| add_le_add
        ((frobenius_norm_mul_le _ _).trans (by gcongr))
        ((frobenius_norm_mul_le _ _).trans (by gcongr))
    calc ‖skewPart A * Qhat_star - Qhat_star * skewPart S‖
        ≤ ‖skewPart A * (Qhat_star - Qhat) - (Qhat_star - Qhat) * skewPart S +
            (skewPart A - Ωhat) * Qhat_star‖ + ‖(skewPart A - Ωhat) * (Qhat - Qhat_star)‖ +
            ‖Ωhat * Qhat - Qhat * skewPart S‖ := by
          rw [hid]
          calc ‖_ + _ + _ + _‖ ≤ ‖_ + _ + _‖ + ‖_‖ := norm_add_le _ _
            _ ≤ ‖_ + _‖ + ‖_‖ + ‖_‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖skewPart A * (Qhat_star - Qhat) - (Qhat_star - Qhat) * skewPart S‖ +
            ‖(skewPart A - Ωhat) * Qhat_star‖ + ‖(skewPart A - Ωhat) * (Qhat - Qhat_star)‖ +
            ‖Ωhat * Qhat - Qhat * skewPart S‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (‖A‖ * (κ * ε_m) + (κ * ε_m) * ‖A‖ + ‖skewPart A - Ωhat‖ +
            ‖skewPart A - Ωhat‖ * (κ * ε_m)) + τ * ε_m * ‖A‖ := by
          linarith [hsub, hnorm1, hnorm2, hres]
      _ = (2 * κ + τ) * ε_m * ‖A‖ + (1 + κ * ε_m) * ‖skewPart A - Ωhat‖ := by ring
  have hQ_step : ‖A * Qhat - Qhat * S‖ ≤
      2 * κ * ε_m * ‖A‖ + ‖A * Qhat_star - Qhat_star * S‖ := by
    have hid : A * Qhat - Qhat * S =
        (A * (Qhat - Qhat_star) - (Qhat - Qhat_star) * S) + (A * Qhat_star - Qhat_star * S) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    calc ‖A * Qhat - Qhat * S‖
        ≤ ‖A * (Qhat - Qhat_star) - (Qhat - Qhat_star) * S‖ +
            ‖A * Qhat_star - Qhat_star * S‖ := by rw [hid]; exact norm_add_le _ _
      _ ≤ (‖A * (Qhat - Qhat_star)‖ + ‖(Qhat - Qhat_star) * S‖) +
            ‖A * Qhat_star - Qhat_star * S‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (‖A‖ * ‖Qhat - Qhat_star‖ + ‖Qhat - Qhat_star‖ * ‖S‖) +
            ‖A * Qhat_star - Qhat_star * S‖ := by gcongr <;> exact frobenius_norm_mul_le _ _
      _ ≤ (‖A‖ * (κ * ε_m) + (κ * ε_m) * ‖A‖) + ‖A * Qhat_star - Qhat_star * S‖ := by
          rw [hS, norm_sub_rev Qhat Qhat_star]; gcongr
      _ = 2 * κ * ε_m * ‖A‖ + ‖A * Qhat_star - Qhat_star * S‖ := by ring
  exact ⟨Qhat_star, hQstar_mem, hQstar_dist, hskew_star,
    accuracy_distinct_imag_aux e hQ hlam hθ hb_inj hA hskew_star, hQ_step⟩

/-- **Corollary `cor:generalized_accuracy` (exact `Ω` form)** (`ELA9957.tex:1083–1099`). -/
theorem generalized_accuracy_distinct_imag {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) {A Q Qhat : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hb_inj : Function.Injective (fun j ↦ lam j * Real.sin (θ j)))
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    {κ τ ε_m : ℝ} (hdist : distToOrthogonal Qhat ≤ κ * ε_m)
    (hres : let S := (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
      ‖skewPart A * Qhat - Qhat * skewPart S‖ ≤ τ * ε_m * ‖A‖) :
    let S := (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    ∃ Qhat_star ∈ orthogonalGroup n ℝ, ‖Qhat_star - Qhat‖ = distToOrthogonal Qhat ∧
      ‖skewPart A * Qhat_star - Qhat_star * skewPart S‖ ≤ (2 * κ + τ) * ε_m * ‖A‖ ∧
      ‖A * Qhat_star - Qhat_star * S‖ ≤
        (2 * κ + τ) * ε_m * ‖A‖ * (1 + distinctImagGapConst lam θ) ∧
      ‖A * Qhat - Qhat * S‖ ≤ 2 * κ * ε_m * ‖A‖ + ‖A * Qhat_star - Qhat_star * S‖ := by
  simpa using cor_generalized_core e hQ hlam hθ hb_inj hA hdist (Ωhat := skewPart A) hres

/-- **Corollary `cor:generalized_accuracy` (perturbed `Ωhat` residual form)**
(`ELA9957.tex:1083–1099`, erratum resolution). -/
theorem generalized_accuracy_of_perturbed_skew {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (e : Fin p ⊕ Fin 0 ⊕ Fin p ≃ n) {A Ωhat Q Qhat : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hb_inj : Function.Injective (fun j ↦ lam j * Real.sin (θ j)))
    (hA : A = Q * (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm * Qᵀ)
    {κ τ ε_m : ℝ} (hdist : distToOrthogonal Qhat ≤ κ * ε_m)
    (hres : let S := (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
      ‖Ωhat * Qhat - Qhat * skewPart S‖ ≤ τ * ε_m * ‖A‖) :
    let S := (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
      (fun j ↦ lam j * Real.sin (θ j)) (0 : Fin 0 → ℝ)).submatrix e.symm e.symm
    ∃ Qhat_star ∈ orthogonalGroup n ℝ, ‖Qhat_star - Qhat‖ = distToOrthogonal Qhat ∧
      ‖skewPart A * Qhat_star - Qhat_star * skewPart S‖ ≤
        (2 * κ + τ) * ε_m * ‖A‖ + (1 + κ * ε_m) * ‖skewPart A - Ωhat‖ ∧
      ‖A * Qhat_star - Qhat_star * S‖ ≤
        ((2 * κ + τ) * ε_m * ‖A‖ + (1 + κ * ε_m) * ‖skewPart A - Ωhat‖) *
          (1 + distinctImagGapConst lam θ) ∧
      ‖A * Qhat - Qhat * S‖ ≤ 2 * κ * ε_m * ‖A‖ + ‖A * Qhat_star - Qhat_star * S‖ :=
  cor_generalized_core e hQ hlam hθ hb_inj hA hdist hres

end DistinctImagStability

end Papers.arxiv_2410_12421
