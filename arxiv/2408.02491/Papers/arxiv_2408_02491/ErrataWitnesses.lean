module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil,
   "Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in Hilbert
   space", arXiv:2408.02491 (v1), https://arxiv.org/abs/2408.02491v1, DOI:
   https://doi.org/10.1016/j.physleta.2024.129782. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02491.TwoLevelUnfoldings
public import Papers.arxiv_2408_02491.FourLevelModel

/-!
# Source Discrepancy Disproofs and Standing-Hypothesis Non-Vacuity

Formal disproofs of the overbroad claims in `13arev.tex` (`arXiv:2408.02491v1`), together with
non-vacuity witnesses establishing that the standing quasi-Hermiticity hypotheses are genuinely
satisfied by non-Hermitian Hamiltonians, all proved under standard Lean axioms.

## Main declarations

* Section `2.2` (`13arev.tex:491-498`):
  `disproof_section2_hamiltonianMetric_zero_eigenvalue`,
  `disproof_section2_hamiltonianMetric_negative_eigenvalue`,
  `nonvacuity_section2_hamiltonianMetric`.
* Sections `4.1–4.4` and `6` (`13arev.tex:153-158, 923-939, 960-979, 983-1000, 1018-1023,
  1416-1438`):
  `disproof_twoLevel_quasiHermitian_prolongation`,
  `disproof_twoLevel_concrete_prolongation_points`,
  `nonvacuity_twoLevel_quasiHermitian`.
* Sections `5.2` and `6` (`13arev.tex:1344-1385, 1416-1438`):
  `disproof_fourLevel_intertwining_for_one_lt`,
  `disproof_fourLevel_concrete_prolongation_points`,
  `nonvacuity_fourLevel_quasiHermitian`.

## Formalization Notes summary

1. In Section `2.2` (`13arev.tex:491-498`), Eq. `psoucin` asserts that $\Theta_\rho =
   \Theta_0 H^\rho$ preserves quasi-Hermiticity whenever $H$ is $\Theta_0$-quasi-Hermitian,
   omitting the requirement that $H$ be invertible and have positive spectrum for odd $\rho$.
2. In Sections `4.1–4.4` and `6` (`13arev.tex:153-158, 923-1023, 1416-1438`), for all $\rho \in
   \mathbb{N}$ and $|t| > 1$, the two-level metric `twoLevelMetric ρ t` is complex-symmetric
   rather than Hermitian (`¬ IsHermitian`, `¬ PosDef`), fails conjugate-transpose intertwining,
   and vanishes in determinant at $|t| = 2$ for $\rho \ge 1$.
3. In Sections `5.2` and `6` (`13arev.tex:1344-1385, 1416-1438`), for all $\rho \in \mathbb{N}$
   and $|t| > 1$, `fourLevelH t` fails conjugate-transpose intertwining with `fourLevelMetric ρ t`
   and hence is neither weakly pseudo-Hermitian, pseudo-Hermitian, nor quasi-Hermitian with
   respect to `fourLevelMetric ρ t`, even at concrete parameters in $(1, t_\rho)$ where all four
   roots of the real characteristic polynomial `fourLevelRealCharpoly₁`..`₃` remain strictly
   positive.
-/

public section

namespace Papers.arxiv_2408_02491

open Matrix Polynomial PaperLib PaperLib.Matrix
open scoped ComplexOrder

/-! ### Part 1: Section 2.2 Disproofs and Standing-Hypothesis Non-Vacuity -/

section Section2Errata

/-- A genuinely non-Hermitian $\Theta_0$-quasi-Hermitian Hamiltonian ($H \neq H^*$,
$\Theta_0 \neq I$) with a zero eigenvalue fails to be invertible, so $\Theta_1 = \Theta_0 H$ is
singular and fails both pseudo-Hermiticity and quasi-Hermiticity. -/
theorem disproof_section2_hamiltonianMetric_zero_eigenvalue :
    let H : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 1 0 0
    let Θ₀ : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 1 1 2
    ¬ H.IsHermitian ∧ Θ₀ ≠ 1 ∧ H.IsQuasiHermitianWith Θ₀ ∧
      ¬ H.IsPseudoHermitianWith (hamiltonianMetric Θ₀ H 1) ∧
      ¬ H.IsQuasiHermitianWith (hamiltonianMetric Θ₀ H 1) := by
  intro H Θ₀
  have hnotHerm : ¬ H.IsHermitian := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [H, Matrix.conjTranspose_apply] at h01
  have hΘne : Θ₀ ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [Θ₀] at h01
  have hPos0 : Θ₀.PosDef := by
    have hmat : Θ₀ = mat2 ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) := by
      simp [Θ₀]
    rw [hmat]
    exact posDef_mat2_real_of_pos (by norm_num) (by norm_num)
  have hint : Hᴴ * Θ₀ = Θ₀ * H := by
    rw [show H = mat2 1 1 0 0 from rfl, show Θ₀ = mat2 1 1 1 2 from rfl,
      mat2_conjTranspose, mat2_mul, mat2_mul]
    norm_num
  have hQH0 : H.IsQuasiHermitianWith Θ₀ :=
    Matrix.isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq.mpr ⟨hPos0, hint⟩
  have hM1 : hamiltonianMetric Θ₀ H 1 = mat2 1 1 1 1 := by
    rw [hamiltonianMetric_def, pow_one, show Θ₀ = mat2 1 1 1 2 from rfl,
      show H = mat2 1 1 0 0 from rfl, mat2_mul]
    norm_num
  have hdet0 : (hamiltonianMetric Θ₀ H 1).det = 0 := by rw [hM1, mat2_det]; norm_num
  have hnotUnit : ¬ IsUnit (hamiltonianMetric Θ₀ H 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet0]; exact not_isUnit_zero
  have hnotPH : ¬ H.IsPseudoHermitianWith (hamiltonianMetric Θ₀ H 1) :=
    fun h ↦ hnotUnit h.isUnit
  exact ⟨hnotHerm, hΘne, hQH0, hnotPH, fun h ↦ hnotPH h.isPseudoHermitianWith⟩

/-- An invertible genuinely non-Hermitian $\Theta_0$-quasi-Hermitian Hamiltonian ($H \neq H^*$,
$\Theta_0 \neq I$) with a negative eigenvalue produces an indefinite metric $\Theta_1 = \Theta_0 H$
that is not positive definite and fails quasi-Hermiticity. -/
theorem disproof_section2_hamiltonianMetric_negative_eigenvalue :
    let H : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 2 0 (-1)
    let Θ₀ : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 1 1 2
    ¬ H.IsHermitian ∧ Θ₀ ≠ 1 ∧ H.IsQuasiHermitianWith Θ₀ ∧ IsUnit H ∧
      ¬ (hamiltonianMetric Θ₀ H 1).PosDef ∧
      ¬ H.IsQuasiHermitianWith (hamiltonianMetric Θ₀ H 1) := by
  intro H Θ₀
  have hnotHerm : ¬ H.IsHermitian := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [H, Matrix.conjTranspose_apply] at h01
  have hΘne : Θ₀ ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [Θ₀] at h01
  have hPos0 : Θ₀.PosDef := by
    have hmat : Θ₀ = mat2 ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) := by
      simp [Θ₀]
    rw [hmat]
    exact posDef_mat2_real_of_pos (by norm_num) (by norm_num)
  have hint : Hᴴ * Θ₀ = Θ₀ * H := by
    rw [show H = mat2 1 2 0 (-1) from rfl, show Θ₀ = mat2 1 1 1 2 from rfl,
      mat2_conjTranspose, mat2_mul, mat2_mul]
    norm_num
  have hQH0 : H.IsQuasiHermitianWith Θ₀ :=
    Matrix.isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq.mpr ⟨hPos0, hint⟩
  have hunit : IsUnit H := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : H.det = -1 := by simp [H, mat2_det]
    rw [hdet]; exact isUnit_one.neg
  have hM1 : hamiltonianMetric Θ₀ H 1 = mat2 1 1 1 0 := by
    rw [hamiltonianMetric_def, pow_one, show Θ₀ = mat2 1 1 1 2 from rfl,
      show H = mat2 1 2 0 (-1) from rfl, mat2_mul]
    norm_num
  have hnotPos : ¬ (hamiltonianMetric Θ₀ H 1).PosDef := by
    intro hpos; rw [hM1] at hpos
    let v : Fin 2 → ℂ := vec2 0 1
    have hlt := hpos.dotProduct_mulVec_pos (vec2_ne_zero_of_right (a := (0 : ℂ)) one_ne_zero)
    have hdot : star v ⬝ᵥ (mat2 (1 : ℂ) 1 1 0 *ᵥ v) = 0 := by
      simp [v, mat2_mulVec, dotProduct, Fin.sum_univ_two]
    rw [hdot] at hlt; exact (lt_irrefl (0 : ℂ)) hlt
  exact ⟨hnotHerm, hΘne, hQH0, hunit, hnotPos, fun h ↦ hnotPos h.posDef_metric⟩

/-- Non-vacuity witness for Hamiltonian-generated metrics: at $t = 1 / 2$, `twoLevelH (1 / 2)` is
non-Hermitian and invertible, quasi-Hermitian with respect to `twoLevelMetric0 (1 / 2)`, and
quasi-Hermitian with respect to `hamiltonianMetric (twoLevelMetric0 (1 / 2)) (twoLevelH (1 / 2)) ρ`
for all $\rho \in \mathbb{N}$. -/
theorem nonvacuity_section2_hamiltonianMetric :
    let H := twoLevelH (1 / 2)
    let Θ₀ := twoLevelMetric0 (1 / 2)
    ¬ H.IsHermitian ∧ IsUnit H ∧ H.IsQuasiHermitianWith Θ₀ ∧
      ∀ ρ : ℕ, H.IsQuasiHermitianWith (hamiltonianMetric Θ₀ H ρ) := by
  intro H Θ₀
  have hnotHerm : ¬ H.IsHermitian := by rw [isHermitian_twoLevelH_iff]; norm_num
  have hunit : IsUnit H := by
    rw [Matrix.isUnit_iff_isUnit_det, twoLevelH_det]
    have hdet_ne : 4 - ((1 / 2 : ℝ) : ℂ) ^ 2 ≠ 0 := by norm_cast; norm_num
    exact hdet_ne.isUnit
  have hQH0 : H.IsQuasiHermitianWith Θ₀ :=
    (isQuasiHermitianWith_twoLevelH_twoLevelMetric0_iff (1 / 2)).mpr (by norm_num)
  have hQH_all : ∀ ρ : ℕ, H.IsQuasiHermitianWith (hamiltonianMetric Θ₀ H ρ) := fun ρ ↦ by
    rw [← twoLevelMetric_def]
    exact (isQuasiHermitianWith_twoLevelH_twoLevelMetric_iff ρ (1 / 2)).mpr (by norm_num)
  exact ⟨hnotHerm, hunit, hQH0, hQH_all⟩

end Section2Errata

/-! ### Part 2: Two-Level Prolongation Disproofs and Concrete Counterexamples -/

section TwoLevelErrata

/-- Universal failure of two-level quasi-Hermiticity prolongation for $|t| > 1$: for every
$\rho \in \mathbb{N}$ and $|t| > 1$, `twoLevelMetric ρ t` fails Hermiticity and positive
definiteness, and `twoLevelH t` fails conjugate-transpose intertwining, weak pseudo-Hermiticity,
pseudo-Hermiticity, and quasi-Hermiticity with respect to `twoLevelMetric ρ t`. -/
theorem disproof_twoLevel_quasiHermitian_prolongation (ρ : ℕ) (t : ℝ) (ht : 1 < |t|) :
    ¬ (twoLevelMetric ρ t).IsHermitian ∧
      ¬ (twoLevelMetric ρ t).PosDef ∧
      (twoLevelH t)ᴴ * twoLevelMetric ρ t ≠ twoLevelMetric ρ t * twoLevelH t ∧
      ¬ (twoLevelH t).IsWeaklyPseudoHermitianWith (twoLevelMetric ρ t) ∧
      ¬ (twoLevelH t).IsPseudoHermitianWith (twoLevelMetric ρ t) ∧
      ¬ (twoLevelH t).IsQuasiHermitianWith (twoLevelMetric ρ t) := by
  have hnotHerm : ¬ (twoLevelMetric ρ t).IsHermitian :=
    not_isHermitian_twoLevelMetric_of_one_lt_abs ρ ht
  have hnotPos : ¬ (twoLevelMetric ρ t).PosDef := fun hpos ↦ hnotHerm hpos.isHermitian
  have hnotInt : (twoLevelH t)ᴴ * twoLevelMetric ρ t ≠ twoLevelMetric ρ t * twoLevelH t := by
    intro hint
    have hH_herm : (twoLevelH t).IsHermitian := (isHermitian_twoLevelH_iff t).mpr ht.le
    rw [hH_herm.eq] at hint
    have htr_int := twoLevelH_transpose_mul_twoLevelMetric ρ t
    have hsub : (twoLevelH t - (twoLevelH t)ᵀ) * twoLevelMetric ρ t = 0 := by
      rw [Matrix.sub_mul, hint, htr_int, sub_self]
    let D : Matrix (Fin 2) (Fin 2) ℂ := twoLevelH t - (twoLevelH t)ᵀ
    have hD_eq : D = mat2 0 (2 * twoLevelSqrt t) (-2 * twoLevelSqrt t) 0 := by
      rw [show D = twoLevelH t - (twoLevelH t)ᵀ by rfl, twoLevelH_def, mat2_transpose, mat2_sub]
      rw [mat2_eq_iff]
      refine ⟨by ring, by ring, by ring, by ring⟩
    have hD_det : D.det = 4 * (1 - (t : ℂ) ^ 2) := by
      rw [hD_eq, mat2_det]
      have hsq := twoLevelSqrt_sq t
      linear_combination 4 * hsq
    have ht2 : 1 < t ^ 2 := by nlinarith [sq_abs t]
    have hD_det_ne : D.det ≠ 0 := by
      rw [hD_det]
      intro h0
      have h1 : (1 - t ^ 2 : ℝ) = 0 := Complex.ofReal_injective (by
        have hc : ((1 - t ^ 2 : ℝ) : ℂ) = 0 := by push_cast; linear_combination h0 / 4
        simpa using hc)
      linarith
    have hD_unit : IsUnit D.det := hD_det_ne.isUnit
    have hM0 : twoLevelMetric ρ t = 0 := by
      calc twoLevelMetric ρ t
          = 1 * twoLevelMetric ρ t := (Matrix.one_mul _).symm
        _ = (D⁻¹ * D) * twoLevelMetric ρ t := by rw [Matrix.nonsing_inv_mul D hD_unit]
        _ = D⁻¹ * (D * twoLevelMetric ρ t) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hsub, Matrix.mul_zero]
    have htr0 : (twoLevelMetric ρ t).trace = 0 := by rw [hM0, Matrix.trace_zero]
    rw [twoLevelMetric_trace] at htr0
    have hB_pos : 0 < twoLevelB ρ t := twoLevelB_pos ρ t
    have hB0 : 2 * twoLevelB ρ t = 0 := Complex.ofReal_injective (by simpa using htr0)
    linarith
  have hnotWPH : ¬ (twoLevelH t).IsWeaklyPseudoHermitianWith (twoLevelMetric ρ t) :=
    fun h ↦ hnotInt h.conjTranspose_mul_eq
  have hnotPH : ¬ (twoLevelH t).IsPseudoHermitianWith (twoLevelMetric ρ t) :=
    fun h ↦ hnotWPH h.isWeaklyPseudoHermitianWith
  have hnotQH : ¬ (twoLevelH t).IsQuasiHermitianWith (twoLevelMetric ρ t) :=
    fun h ↦ hnotPH h.isPseudoHermitianWith
  exact ⟨hnotHerm, hnotPos, hnotInt, hnotWPH, hnotPH, hnotQH⟩

private lemma quad_all_roots_pos_of_factor {p : ℝ[X]} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (hp : p = (X - C r₁) * (X - C r₂)) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ p = (X - C a) * (X - C b)) ∧
      (∀ r : ℝ, p.IsRoot r → 0 < r) := by
  refine ⟨⟨r₁, r₂, h₁, h₂, hp⟩, fun r hr ↦ ?_⟩
  simp only [hp, Polynomial.IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero,
    sub_eq_zero] at hr
  rcases hr with rfl | rfl <;> assumption

/-- Concrete counterexamples inside the claimed two-level prolongation intervals:
1. At $\rho = 1, t = 3 / 2 \in (1, 2)$, `twoLevelRealCharpoly 1 (3 / 2)` has two positive real
   roots, yet `twoLevelMetric 1 (3 / 2)` is neither Hermitian nor a quasi-Hermitianity metric.
2. At $\rho = 1, t = 3 \in (2, \infty)$, `twoLevelMetric 1 3` is invertible yet neither Hermitian
   nor a pseudo-Hermitianity metric (refuting the Krein pseudo-metric claim).
3. At $\rho = 2$ and $\rho = 4$ with $t = 2 \in (0, t_\rho)$, `twoLevelMetric ρ 2` is singular
   (`det = 0`, `¬ IsUnit`, `¬ PosDef`, `¬ IsQuasiHermitianWith`).
4. At $(\rho = 2, t = 5 / 2) \in (2, t_2)$ and $(\rho = 4, t = 3) \in (2, t_4)$, both eigenvalues
   of `twoLevelRealCharpoly` are strictly positive, yet `twoLevelMetric` fails Hermiticity and
   quasi-Hermiticity.
5. At $\rho = 3, t = 3 / 2 \in (1, 2)$, both eigenvalues of `twoLevelRealCharpoly 3 (3 / 2)` are
   strictly positive, yet `twoLevelMetric 3 (3 / 2)` fails Hermiticity and quasi-Hermiticity. -/
theorem disproof_twoLevel_concrete_prolongation_points :
    ((1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧
      (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
        twoLevelRealCharpoly 1 (3 / 2) = (X - C r₁) * (X - C r₂)) ∧
      (∀ r : ℝ, (twoLevelRealCharpoly 1 (3 / 2)).IsRoot r → 0 < r) ∧
      ¬ (twoLevelMetric 1 (3 / 2)).IsHermitian ∧
      ¬ (twoLevelH (3 / 2)).IsQuasiHermitianWith (twoLevelMetric 1 (3 / 2))) ∧
    ((2 : ℝ) < 3 ∧ IsUnit (twoLevelMetric 1 3) ∧
      ¬ (twoLevelMetric 1 3).IsHermitian ∧
      ¬ (twoLevelH 3).IsPseudoHermitianWith (twoLevelMetric 1 3)) ∧
    ((0 : ℝ) < 2 ∧ (2 : ℝ) < t₂ ∧ (2 : ℝ) < t₄ ∧
      (twoLevelMetric 2 2).det = 0 ∧ ¬ IsUnit (twoLevelMetric 2 2) ∧
      ¬ (twoLevelMetric 2 2).PosDef ∧
      ¬ (twoLevelH 2).IsQuasiHermitianWith (twoLevelMetric 2 2) ∧
      (twoLevelMetric 4 2).det = 0 ∧ ¬ IsUnit (twoLevelMetric 4 2) ∧
      ¬ (twoLevelMetric 4 2).PosDef ∧
      ¬ (twoLevelH 2).IsQuasiHermitianWith (twoLevelMetric 4 2)) ∧
    ((2 : ℝ) < 5 / 2 ∧ (5 / 2 : ℝ) < t₂ ∧
      (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
        twoLevelRealCharpoly 2 (5 / 2) = (X - C r₁) * (X - C r₂)) ∧
      (∀ r : ℝ, (twoLevelRealCharpoly 2 (5 / 2)).IsRoot r → 0 < r) ∧
      ¬ (twoLevelMetric 2 (5 / 2)).IsHermitian ∧
      ¬ (twoLevelH (5 / 2)).IsQuasiHermitianWith (twoLevelMetric 2 (5 / 2)) ∧
      (2 : ℝ) < 3 ∧ (3 : ℝ) < t₄ ∧
      (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
        twoLevelRealCharpoly 4 3 = (X - C r₁) * (X - C r₂)) ∧
      (∀ r : ℝ, (twoLevelRealCharpoly 4 3).IsRoot r → 0 < r) ∧
      ¬ (twoLevelMetric 4 3).IsHermitian ∧
      ¬ (twoLevelH 3).IsQuasiHermitianWith (twoLevelMetric 4 3)) ∧
    ((1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧
      (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
        twoLevelRealCharpoly 3 (3 / 2) = (X - C r₁) * (X - C r₂)) ∧
      (∀ r : ℝ, (twoLevelRealCharpoly 3 (3 / 2)).IsRoot r → 0 < r) ∧
      ¬ (twoLevelMetric 3 (3 / 2)).IsHermitian ∧
      ¬ (twoLevelH (3 / 2)).IsQuasiHermitianWith (twoLevelMetric 3 (3 / 2))) := by
  have h1 := disproof_twoLevel_quasiHermitian_prolongation 1 (3 / 2) (by norm_num)
  have h1_roots := quad_all_roots_pos_of_factor (by norm_num : (0 : ℝ) < 4 - (3 / 2) ^ 2)
    (by norm_num : (0 : ℝ) < (3 / 2 : ℝ) ^ 2) (twoLevelRealCharpoly_one (3 / 2))
  have h13 := disproof_twoLevel_quasiHermitian_prolongation 1 3 (by norm_num)
  have h13_unit : IsUnit (twoLevelMetric 1 3) := by
    rw [Matrix.isUnit_iff_isUnit_det, twoLevelMetric_det]
    have hdet_ne : (((3 : ℝ) ^ 2 * (4 - (3 : ℝ) ^ 2) ^ 1 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; norm_num
    exact hdet_ne.isUnit
  have h22 := disproof_twoLevel_quasiHermitian_prolongation 2 2 (by norm_num)
  have h22_det : (twoLevelMetric 2 2).det = 0 :=
    twoLevelMetric_det_two_eq_zero (by decide) (by norm_num)
  have h22_notUnit : ¬ IsUnit (twoLevelMetric 2 2) := by
    rw [Matrix.isUnit_iff_isUnit_det, h22_det]; exact not_isUnit_zero
  have h42 := disproof_twoLevel_quasiHermitian_prolongation 4 2 (by norm_num)
  have h42_det : (twoLevelMetric 4 2).det = 0 :=
    twoLevelMetric_det_two_eq_zero (by decide) (by norm_num)
  have h42_notUnit : ¬ IsUnit (twoLevelMetric 4 2) := by
    rw [Matrix.isUnit_iff_isUnit_det, h42_det]; exact not_isUnit_zero
  have h25 := disproof_twoLevel_quasiHermitian_prolongation 2 (5 / 2) (by norm_num)
  obtain ⟨a2, b2, ha2, hb2, hfac2⟩ :=
    twoLevelRealCharpoly_two_pos_of_mem_unfolding (t := 5 / 2)
      (Or.inr ⟨by norm_num, by linarith [t₂_bounds.1]⟩)
  have h25_roots := quad_all_roots_pos_of_factor ha2 hb2 hfac2
  have h43 := disproof_twoLevel_quasiHermitian_prolongation 4 3 (by norm_num)
  obtain ⟨a4, b4, ha4, hb4, hfac4⟩ :=
    twoLevelRealCharpoly_four_pos_of_mem_unfolding (t := 3)
      (Or.inr ⟨by norm_num, by linarith [t₄_bounds.1]⟩)
  have h43_roots := quad_all_roots_pos_of_factor ha4 hb4 hfac4
  have h3 := disproof_twoLevel_quasiHermitian_prolongation 3 (3 / 2) (by norm_num)
  obtain ⟨hp3, hm3⟩ := (twoLevelRealCharpoly_three_roots_pos_iff (3 / 2)).mpr (by norm_num)
  have h3_roots := quad_all_roots_pos_of_factor hp3 hm3 (twoLevelRealCharpoly_three_factor (3 / 2))
  refine ⟨⟨by norm_num, by norm_num, h1_roots.1, h1_roots.2, h1.1, h1.2.2.2.2.2⟩,
    ⟨by norm_num, h13_unit, h13.1, h13.2.2.2.2.1⟩,
    ⟨by norm_num, by linarith [t₂_bounds.1], by linarith [t₄_bounds.1],
      h22_det, h22_notUnit, h22.2.1, h22.2.2.2.2.2,
      h42_det, h42_notUnit, h42.2.1, h42.2.2.2.2.2⟩,
    ⟨by norm_num, by linarith [t₂_bounds.1], h25_roots.1, h25_roots.2, h25.1, h25.2.2.2.2.2,
      by norm_num, by linarith [t₄_bounds.1], h43_roots.1, h43_roots.2, h43.1, h43.2.2.2.2.2⟩,
    ⟨by norm_num, by norm_num, h3_roots.1, h3_roots.2, h3.1, h3.2.2.2.2.2⟩⟩

/-- Non-vacuity witness for two-level quasi-Hermiticity: at $t = 1 / 2$, `twoLevelH (1 / 2)` is
non-Hermitian and is quasi-Hermitian with respect to `twoLevelMetric ρ (1 / 2)` for every
$\rho \in \mathbb{N}$. -/
theorem nonvacuity_twoLevel_quasiHermitian :
    0 < |(1 / 2 : ℝ)| ∧ |(1 / 2 : ℝ)| ≤ 1 ∧ ¬ (twoLevelH (1 / 2)).IsHermitian ∧
      ∀ ρ : ℕ, (twoLevelH (1 / 2)).IsQuasiHermitianWith (twoLevelMetric ρ (1 / 2)) := by
  refine ⟨by norm_num, by norm_num, ?_, fun ρ ↦ ?_⟩
  · rw [isHermitian_twoLevelH_iff]; norm_num
  · exact (isQuasiHermitianWith_twoLevelH_twoLevelMetric_iff ρ (1 / 2)).mpr (by norm_num)

end TwoLevelErrata

/-! ### Part 3: Four-Level Prolongation Disproofs and Concrete Counterexamples -/

section FourLevelErrata

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl, show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl, show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

private lemma fourLevelH_sub_transpose_det (t : ℝ) :
    (fourLevelH t - (fourLevelH t)ᵀ).det = 144 * (1 - (t : ℂ) ^ 2) ^ 2 := by
  have hD : fourLevelH t - (fourLevelH t)ᵀ =
      let s : ℂ := twoLevelSqrt t
      mat4 0 (2 * sqrt3C * s) 0 0 (-2 * sqrt3C * s) 0 (4 * s) 0
           0 (-4 * s) 0 (2 * sqrt3C * s) 0 0 (-2 * sqrt3C * s) 0 := by
    rw [fourLevelH_def, mat4_transpose]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hD, det_fin_four]
  simp only [mat4_00, mat4_01, mat4_02, mat4_03, mat4_10, mat4_11, mat4_12, mat4_13,
    mat4_20, mat4_21, mat4_22, mat4_23, mat4_30, mat4_31, mat4_32, mat4_33]
  have hsq : twoLevelSqrt t ^ 2 = 1 - (t : ℂ) ^ 2 := twoLevelSqrt_sq t
  have h3 : sqrt3C ^ 2 = 3 := sqrt3C_sq
  ring_nf
  rw [show twoLevelSqrt t ^ 4 = (twoLevelSqrt t ^ 2) ^ 2 by ring, hsq,
    show sqrt3C ^ 4 = (sqrt3C ^ 2) ^ 2 by ring, h3]
  ring

private lemma fourLevelH_pow_ne_zero (ρ : ℕ) (t : ℝ) : (fourLevelH t) ^ ρ ≠ 0 := by
  have hne : ((4 + 3 * t : ℝ) : ℂ) ≠ 0 ∨ ((4 - 3 * t : ℝ) : ℂ) ≠ 0 := by
    by_contra hboth; rw [not_or, not_ne_iff, not_ne_iff] at hboth
    have h1 : (4 + 3 * t : ℝ) = 0 := Complex.ofReal_injective (by simpa using hboth.1)
    have h2 : (4 - 3 * t : ℝ) = 0 := Complex.ofReal_injective (by simpa using hboth.2)
    linarith
  have hpow_eig : ∀ (μ : ℂ) (v : Fin 4 → ℂ), fourLevelH t *ᵥ v = μ • v →
      (fourLevelH t) ^ ρ *ᵥ v = (μ ^ ρ) • v := by
    intro μ v hv; induction ρ with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul,
        mul_comm (μ ^ k) μ, ← pow_succ']
  intro hpow0
  have hfrom : ∀ μ : ℂ, Module.End.HasEigenvalue (fourLevelH t).toLin' μ → μ = 0 := by
    intro μ hμ; obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hmul : fourLevelH t *ᵥ v = μ • v := by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
    have hz : (μ ^ ρ) • v = 0 := by rw [← hpow_eig μ v hmul, hpow0, Matrix.zero_mulVec]
    exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hz).resolve_right hv.2)
  rcases hne with hp | hm
  · exact hp (hfrom _ ((fourLevelH_hasEigenvalue_iff t _).mpr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact hm (hfrom _ ((fourLevelH_hasEigenvalue_iff t _).mpr (Or.inl rfl)))

/-- Universal failure of four-level intertwining and quasi-Hermiticity prolongation for $|t| > 1$:
for every $\rho \in \mathbb{N}$ and $|t| > 1$, `fourLevelH t` fails conjugate-transpose
intertwining with `fourLevelMetric ρ t` and hence is neither weakly pseudo-Hermitian,
pseudo-Hermitian, nor quasi-Hermitian with respect to `fourLevelMetric ρ t`. -/
theorem disproof_fourLevel_intertwining_for_one_lt (ρ : ℕ) (t : ℝ) (ht : 1 < |t|) :
    (fourLevelH t)ᴴ * fourLevelMetric ρ t ≠ fourLevelMetric ρ t * fourLevelH t ∧
      ¬ (fourLevelH t).IsWeaklyPseudoHermitianWith (fourLevelMetric ρ t) ∧
      ¬ (fourLevelH t).IsPseudoHermitianWith (fourLevelMetric ρ t) ∧
      ¬ (fourLevelH t).IsQuasiHermitianWith (fourLevelMetric ρ t) := by
  have hnotInt :
      (fourLevelH t)ᴴ * fourLevelMetric ρ t ≠ fourLevelMetric ρ t * fourLevelH t := by
    intro hint
    have hH_herm : (fourLevelH t).IsHermitian := (isHermitian_fourLevelH_iff t).mpr ht.le
    rw [hH_herm.eq] at hint
    have htr_int := fourLevelH_transpose_mul_fourLevelMetric ρ t
    have hsub : (fourLevelH t - (fourLevelH t)ᵀ) * fourLevelMetric ρ t = 0 := by
      rw [Matrix.sub_mul, hint, htr_int, sub_self]
    let D : Matrix (Fin 4) (Fin 4) ℂ := fourLevelH t - (fourLevelH t)ᵀ
    have ht2 : 1 < t ^ 2 := by nlinarith [sq_abs t]
    have hD_det_ne : D.det ≠ 0 := by
      change (fourLevelH t - (fourLevelH t)ᵀ).det ≠ 0; rw [fourLevelH_sub_transpose_det]
      intro h0
      have hsq0 : ((1 - t ^ 2 : ℝ) ^ 2 : ℂ) = 0 := by push_cast; linear_combination h0 / 144
      have hr : (1 - t ^ 2 : ℝ) ^ 2 = 0 := Complex.ofReal_injective (by simpa using hsq0)
      nlinarith [sq_eq_zero_iff.mp hr]
    have hD_unit : IsUnit D.det := hD_det_ne.isUnit
    have hM0 : fourLevelMetric ρ t = 0 := by
      calc fourLevelMetric ρ t
          = 1 * fourLevelMetric ρ t := (Matrix.one_mul _).symm
        _ = (D⁻¹ * D) * fourLevelMetric ρ t := by rw [Matrix.nonsing_inv_mul D hD_unit]
        _ = D⁻¹ * (D * fourLevelMetric ρ t) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hsub, Matrix.mul_zero]
    have ht0 : t ≠ 0 := fun h ↦ by rw [h, abs_zero] at ht; linarith
    have hM0_det_ne : (fourLevelMetric0 t).det ≠ 0 := by
      rw [fourLevelMetric0_det]; exact pow_ne_zero 12 (Complex.ofReal_ne_zero.mpr ht0)
    have hM0_unit : IsUnit (fourLevelMetric0 t).det := hM0_det_ne.isUnit
    have hmul0 : fourLevelMetric0 t * (fourLevelH t) ^ ρ = 0 := by
      simpa [fourLevelMetric_def, hamiltonianMetric_def] using hM0
    have hHpow0 : (fourLevelH t) ^ ρ = 0 := by
      calc (fourLevelH t) ^ ρ
          = 1 * (fourLevelH t) ^ ρ := (Matrix.one_mul _).symm
        _ = ((fourLevelMetric0 t)⁻¹ * fourLevelMetric0 t) * (fourLevelH t) ^ ρ := by
          rw [Matrix.nonsing_inv_mul _ hM0_unit]
        _ = (fourLevelMetric0 t)⁻¹ * (fourLevelMetric0 t * (fourLevelH t) ^ ρ) :=
          Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hmul0, Matrix.mul_zero]
    exact fourLevelH_pow_ne_zero ρ t hHpow0
  have hnotWPH : ¬ (fourLevelH t).IsWeaklyPseudoHermitianWith (fourLevelMetric ρ t) :=
    fun h ↦ hnotInt h.conjTranspose_mul_eq
  have hnotPH : ¬ (fourLevelH t).IsPseudoHermitianWith (fourLevelMetric ρ t) :=
    fun h ↦ hnotWPH h.isWeaklyPseudoHermitianWith
  have hnotQH : ¬ (fourLevelH t).IsQuasiHermitianWith (fourLevelMetric ρ t) :=
    fun h ↦ hnotPH h.isPseudoHermitianWith
  exact ⟨hnotInt, hnotWPH, hnotPH, hnotQH⟩

private lemma all_roots_pos_of_four_distinct_pos_roots {p : ℝ[X]} (hp : p.natDegree = 4)
    {r₁ r₂ r₃ r₄ : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃) (h₃₄ : r₃ < r₄)
    (hroot₁ : p.IsRoot r₁) (hroot₂ : p.IsRoot r₂) (hroot₃ : p.IsRoot r₃)
    (hroot₄ : p.IsRoot r₄) : ∀ r : ℝ, p.IsRoot r → 0 < r := by
  intro r hr
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp
  by_contra hle
  let f : Fin 5 → ℝ := fun i ↦ match i with
    | 0 => r | 1 => r₁ | 2 => r₂ | 3 => r₃ | 4 => r₄
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢ <;>
      exact absurd hij (by linarith)
  have hsub : Finset.univ.image f ⊆ p.roots.toFinset := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hp_ne]
    fin_cases i <;> simp only [f] <;> assumption
  have h5 : 5 ≤ p.roots.toFinset.card := by
    simpa [Finset.card_image_of_injective _ hf_inj] using Finset.card_le_card hsub
  have hle4 : p.roots.toFinset.card ≤ 4 :=
    (Multiset.toFinset_card_le p.roots).trans (hp ▸ Polynomial.card_roots' p)
  omega

/-- Concrete counterexamples inside the claimed four-level prolongation intervals $(1, t_\rho)$:
at $(\rho = 1, t = 201 / 200)$, $(\rho = 2, t = 103 / 100)$, and $(\rho = 3, t = 27 / 25)$, all
four roots of the real quartic characteristic polynomial `fourLevelRealCharpoly₁, ₂, ₃` are
strictly positive and the polynomial splits over $\mathbb{R}$, yet `fourLevelMetric ρ t` is
neither Hermitian nor a quasi-Hermitianity metric for `fourLevelH t`. Moreover, each point lies
strictly inside $(1, t_\rho)$ for the critical discriminant-vanishing thresholds $t_1, t_2, t_3$.
-/
theorem disproof_fourLevel_concrete_prolongation_points :
    ((fourLevelRealCharpoly₁ (201 / 200)).Splits ∧
      (∀ r : ℝ, (fourLevelRealCharpoly₁ (201 / 200)).IsRoot r → 0 < r) ∧
      ¬ (fourLevelMetric 1 (201 / 200)).IsHermitian ∧
      ¬ (fourLevelH (201 / 200)).IsQuasiHermitianWith (fourLevelMetric 1 (201 / 200))) ∧
    ((fourLevelRealCharpoly₂ (103 / 100)).Splits ∧
      (∀ r : ℝ, (fourLevelRealCharpoly₂ (103 / 100)).IsRoot r → 0 < r) ∧
      ¬ (fourLevelMetric 2 (103 / 100)).IsHermitian ∧
      ¬ (fourLevelH (103 / 100)).IsQuasiHermitianWith (fourLevelMetric 2 (103 / 100))) ∧
    ((fourLevelRealCharpoly₃ (27 / 25)).Splits ∧
      (∀ r : ℝ, (fourLevelRealCharpoly₃ (27 / 25)).IsRoot r → 0 < r) ∧
      ¬ (fourLevelMetric 3 (27 / 25)).IsHermitian ∧
      ¬ (fourLevelH (27 / 25)).IsQuasiHermitianWith (fourLevelMetric 3 (27 / 25))) ∧
    (∃ t₁ t₂ t₃ : ℝ,
      (201 / 200 : ℝ) ∈ Set.Ioo 1 t₁ ∧
      (103 / 100 : ℝ) ∈ Set.Ioo 1 t₂ ∧
      (27 / 25 : ℝ) ∈ Set.Ioo 1 t₃ ∧
      (fourLevelRealCharpoly₁ t₁).quarticPolyDisc = 0 ∧
      (fourLevelRealCharpoly₂ t₂).quarticPolyDisc = 0 ∧
      (fourLevelRealCharpoly₃ t₃).quarticPolyDisc = 0) := by
  obtain ⟨r₁, r₂, r₃, r₄, hr₁, h₁₂, h₂₃, h₃₄, hrt₁, hrt₂, hrt₃, hrt₄, hsp₁, _⟩ :=
    fourLevelRealCharpoly₁_four_pos_roots_of_mem_Icc ⟨by norm_num, le_rfl⟩
  have hpos₁ := all_roots_pos_of_four_distinct_pos_roots
    (fourLevelRealCharpoly₁_def (201 / 200) ▸
      Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _)
    hr₁ h₁₂ h₂₃ h₃₄ hrt₁ hrt₂ hrt₃ hrt₄
  have hnh₁ := not_isHermitian_fourLevelMetric_one_of_one_lt_abs (t := 201 / 200) (by norm_num)
  have hnqh₁ := (disproof_fourLevel_intertwining_for_one_lt 1 (201 / 200) (by norm_num)).2.2.2
  obtain ⟨s₁, s₂, s₃, s₄, hs₁, hs₁₂, hs₂₃, hs₃₄, hsrt₁, hsrt₂, hsrt₃, hsrt₄, hsp₂, _⟩ :=
    fourLevelRealCharpoly₂_four_pos_roots_of_mem_Icc ⟨by norm_num, le_rfl⟩
  have hpos₂ := all_roots_pos_of_four_distinct_pos_roots
    (fourLevelRealCharpoly₂_def (103 / 100) ▸
      Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _)
    hs₁ hs₁₂ hs₂₃ hs₃₄ hsrt₁ hsrt₂ hsrt₃ hsrt₄
  have hnh₂ := not_isHermitian_fourLevelMetric_two_of_one_lt_abs (t := 103 / 100) (by norm_num)
  have hnqh₂ := (disproof_fourLevel_intertwining_for_one_lt 2 (103 / 100) (by norm_num)).2.2.2
  obtain ⟨u₁, u₂, u₃, u₄, hu₁, hu₁₂, hu₂₃, hu₃₄, hurt₁, hurt₂, hurt₃, hurt₄, hsp₃, _⟩ :=
    fourLevelRealCharpoly₃_four_pos_roots_of_mem_Icc ⟨by norm_num, le_rfl⟩
  have hpos₃ := all_roots_pos_of_four_distinct_pos_roots
    (fourLevelRealCharpoly₃_def (27 / 25) ▸
      Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _)
    hu₁ hu₁₂ hu₂₃ hu₃₄ hurt₁ hurt₂ hurt₃ hurt₄
  have hnh₃ := not_isHermitian_fourLevelMetric_three_of_one_lt_abs (t := 27 / 25) (by norm_num)
  have hnqh₃ := (disproof_fourLevel_intertwining_for_one_lt 3 (27 / 25) (by norm_num)).2.2.2
  obtain ⟨t₁, t₂, t₃, _, _, _, _, ht₁, ht₂, ht₃, hd₁, hd₂, hd₃⟩ :=
    exists_fourLevelCriticalThresholds
  refine ⟨⟨hsp₁, hpos₁, hnh₁, hnqh₁⟩, ⟨hsp₂, hpos₂, hnh₂, hnqh₂⟩, ⟨hsp₃, hpos₃, hnh₃, hnqh₃⟩,
    ⟨t₁, t₂, t₃, ⟨by norm_num, ht₁.1⟩, ⟨by norm_num, ht₂.1⟩, ⟨by norm_num, ht₃.1⟩,
      hd₁, hd₂, hd₃⟩⟩

/-- Non-vacuity witness for four-level quasi-Hermiticity: at $t = 1 / 2$, `fourLevelH (1 / 2)` is
non-Hermitian and is quasi-Hermitian with respect to `fourLevelMetric ρ (1 / 2)` for every
$\rho \in \mathbb{N}$. -/
theorem nonvacuity_fourLevel_quasiHermitian :
    ¬ (fourLevelH (1 / 2)).IsHermitian ∧
      ∀ ρ : ℕ, (fourLevelH (1 / 2)).IsQuasiHermitianWith (fourLevelMetric ρ (1 / 2)) := by
  refine ⟨?_, fun ρ ↦ isQuasiHermitianWith_fourLevelH_fourLevelMetric (by norm_num) (by norm_num)⟩
  rw [isHermitian_fourLevelH_iff]
  norm_num

end FourLevelErrata

end Papers.arxiv_2408_02491
