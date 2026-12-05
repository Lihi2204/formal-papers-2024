module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v1), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00910.Theorem11
public import Papers.arxiv_2409_00910.Theorem12

/-!
# Appendix A: 5-Dimensional Myers–Perry–(A)dS Horizons and Joint Domain Witnesses

This module formalizes Appendix A of `arXiv:2409.00910v1`:
1. **Mass positivity constraint (Eq. (A.2))**: positivity of $\mu$ for sub-extremal horizons.
2. **Smallest positive root $r_*$ (Eq. (A.4), line 566)**: characterization of the smallest
   positive root $r_* = \sqrt{2 / (2 + \sqrt{4 - 2\Lambda})}$ of $\kappa(r) = 0$ for
   $\Lambda \le 2$, specialization $r_* = 1/\sqrt{2}$ at $\Lambda = 0$, and nonnegativity of
   $\kappa$ and $4 - \Lambda r_+^2 \ge 2 / r_+^2 > 0$ on $r_* \le r_+ \le 1$.
3. **Sub-extremal & extreme horizon families (Eq. (A.4)–(A.6))**: verification that
   the explicit one-parameter Myers–Perry–(A)dS near-horizon data solves Eq. (1.1) on
   `TauCeti.SU2`.
4. **Joint non-vacuity instantiations**: concrete verification of all hypotheses and conclusions of
   both Theorem 1.1 (`theorem1_1_normalForm`, `theorem1_1`) and Theorem 1.2
   (`theorem1_2_sufficient_milnorDiag`, `theorem1_2_sufficient_general`,
   `theorem1_2_sufficient_general_of_leftInvariant_B`) on genuine Myers–Perry horizons.

## Main declarations

* `Papers.arxiv_2409_00910.myersPerryAdS_mass_constraint`: Eq. (A.2).
* `Papers.arxiv_2409_00910.myersPerryAdSRoot`,
  `Papers.arxiv_2409_00910.myersPerryAdS_smallest_pos_root`: smallest positive root $r_*$ of
  $\kappa$ and well-definedness on $r_* \le r_+ \le 1$.
* `Papers.arxiv_2409_00910.myersPerryAdS_nearHorizon_isSolution`,
  `Papers.arxiv_2409_00910.myersPerryAdS_extreme_isSolution`: Eq. (A.4)–(A.6)
  solutions on `TauCeti.SU2`.
* `Papers.arxiv_2409_00910.myersPerryAdS_extreme_satisfies_theorem1_1`,
  `Papers.arxiv_2409_00910.myersPerryAdS_nearHorizon_satisfies_theorem1_2`: joint domain
  witnesses for Theorems 1.1 and 1.2.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v1`):
* Appendix A (Eq. (A.2), Eq. (A.4)–(A.6), lines 548–579): all declarations above.
-/

public section

open Bundle CovariantDerivative Manifold Matrix VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section AbstractLieHelpers

private theorem myersPerryAdS_nh_alg_abstract
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L) {r_plus Λ κ k b₁ b₂ b₃ : ℝ}
    (hr0 : 0 < r_plus)
    (hm_mil : LieAlgebra.IsMilnorBasis E (2 * r_plus / r_plus) (2 * r_plus / r_plus)
      (2 / (r_plus * r_plus)))
    (hric : LieAlgebra.metricRicci (E 0) (E 0) = ricciEigenvalue₁ r_plus r_plus ∧
      LieAlgebra.metricRicci (E 1) (E 1) = ricciEigenvalue₂ r_plus r_plus ∧
      LieAlgebra.metricRicci (E 2) (E 2) = ricciEigenvalue₃ r_plus r_plus)
    (hκ : κ = ((4 - Λ * r_plus ^ 2) * r_plus ^ 2 - 2) / (2 * r_plus ^ 2))
    (hk : k ^ 2 = 4 / r_plus ^ 2 * ((4 - Λ * r_plus ^ 2) * (1 - r_plus ^ 2)))
    (hb₁ : b₁ = 2 / r_plus ^ 2) (hb₂ : b₂ = 2 / r_plus ^ 2)
    (hb₃ : b₃ = 2 / r_plus ^ 2 * (2 * r_plus ^ 2 - 1))
    (B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : L, B₀ u v = B₀ v u)
    (hB_vals : ∀ u v : L,
      B₀ u v = b₁ * (⟪E 0, u⟫ * ⟪E 0, v⟫) + b₂ * (⟪E 1, u⟫ * ⟪E 1, v⟫) +
        b₃ * (⟪E 2, u⟫ * ⟪E 2, v⟫)) :
    IsAlgebraicNearHorizon (k • E 2) 2 Λ κ B₀ := by
  have hr_ne : r_plus ≠ 0 := hr0.ne'
  have hlie0 : ∀ u v : L, algLieDerivMetric (k • E 2) u v = 0 := by
    refine algLieDerivMetric_eq_zero_of_milnor E hr0 hr0 hm_mil (k • E 2) ?_ ?_ ?_
    · rw [real_inner_smul_left, E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), mul_zero,
        zero_mul]
    · rw [real_inner_smul_left, E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), mul_zero,
        zero_mul]
    · rw [sub_self, mul_zero]
  refine isAlgebraicNearHorizon_of_orthonormalBasis E (k • E 2) 2 Λ κ B₀ two_ne_zero hB_symm
    fun i j ↦ ?_
  rw [hlie0 (E i) (E j), mul_zero, add_zero]
  by_cases hij : i = j
  · subst hij
    rw [E.inner_eq_one]
    fin_cases i <;> dsimp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · rw [hric.1, ricciEigenvalue₁_def, real_inner_smul_left,
        E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), mul_zero, hB_vals, E.inner_eq_one,
        E.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0),
        E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), hκ, hb₁]
      simp only [mul_zero, add_zero, mul_one]
      field_simp [hr_ne]; ring
    · rw [hric.2.1, ricciEigenvalue₂_def, real_inner_smul_left,
        E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), mul_zero, hB_vals, E.inner_eq_one,
        E.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
        E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), hκ, hb₂]
      simp only [mul_zero, zero_add, add_zero, mul_one]
      field_simp [hr_ne]; ring
    · rw [hric.2.2, ricciEigenvalue₃_def, real_inner_smul_left,
        E.inner_eq_one, mul_one, hB_vals, E.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2),
        E.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2), E.inner_eq_one, hκ, hb₃]
      have hk' : k * k = 4 / r_plus ^ 2 * ((4 - Λ * r_plus ^ 2) * (1 - r_plus ^ 2)) := by
        simpa [sq] using hk
      simp only [mul_zero, zero_add, mul_one]
      rw [hk']
      field_simp [hr_ne]; ring
  · rw [hm_mil.metricRicci_eq_zero_of_ne hij, E.inner_eq_zero hij, hB_vals,
      real_inner_smul_left, real_inner_smul_left]
    simp_rw [E.inner_eq_ite]
    fin_cases i <;> fin_cases j <;> simp_all

private theorem myersPerryAdS_ext_alg_abstract
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L) {r_plus Λ k : ℝ}
    (hr0 : 0 < r_plus)
    (hm_mil : LieAlgebra.IsMilnorBasis E (2 * r_plus / r_plus) (2 * r_plus / r_plus)
      (2 / (r_plus * r_plus)))
    (hric : LieAlgebra.metricRicci (E 0) (E 0) = ricciEigenvalue₁ r_plus r_plus ∧
      LieAlgebra.metricRicci (E 1) (E 1) = ricciEigenvalue₂ r_plus r_plus ∧
      LieAlgebra.metricRicci (E 2) (E 2) = ricciEigenvalue₃ r_plus r_plus)
    (hΛ : Λ = 4 / r_plus ^ 2 - 2 / r_plus ^ 4)
    (hk : k ^ 2 = 8 / r_plus ^ 4 * (1 - r_plus ^ 2)) :
    IsAlgebraicNearHorizon (k • E 2) 2 Λ 0 0 := by
  have hr_ne : r_plus ≠ 0 := hr0.ne'
  have hlie0 : ∀ u v : L, algLieDerivMetric (k • E 2) u v = 0 := by
    refine algLieDerivMetric_eq_zero_of_milnor E hr0 hr0 hm_mil (k • E 2) ?_ ?_ ?_
    · rw [real_inner_smul_left, E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), mul_zero,
        zero_mul]
    · rw [real_inner_smul_left, E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), mul_zero,
        zero_mul]
    · rw [sub_self, mul_zero]
  refine isAlgebraicNearHorizon_of_orthonormalBasis E (k • E 2) 2 Λ 0 0 two_ne_zero
    (fun _ _ ↦ rfl) fun i j ↦ ?_
  rw [hlie0 (E i) (E j), mul_zero, add_zero]
  by_cases hij : i = j
  · subst hij
    rw [E.inner_eq_one]
    fin_cases i <;> dsimp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · rw [hric.1, ricciEigenvalue₁_def, real_inner_smul_left,
        E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), mul_zero,
        LinearMap.zero_apply, LinearMap.zero_apply, mul_zero, add_zero, hΛ]
      field_simp [hr_ne]; ring
    · rw [hric.2.1, ricciEigenvalue₂_def, real_inner_smul_left,
        E.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), mul_zero,
        LinearMap.zero_apply, LinearMap.zero_apply, mul_zero, add_zero, hΛ]
      field_simp [hr_ne]; ring
    · rw [hric.2.2, ricciEigenvalue₃_def, real_inner_smul_left,
        E.inner_eq_one, mul_one, LinearMap.zero_apply, LinearMap.zero_apply, mul_zero,
        add_zero, hΛ]
      have hk' : k * k = 8 / r_plus ^ 4 * (1 - r_plus ^ 2) := by simpa [sq] using hk
      rw [hk']
      field_simp [hr_ne]; ring
  · rw [hm_mil.metricRicci_eq_zero_of_ne hij, E.inner_eq_zero hij, LinearMap.zero_apply,
      LinearMap.zero_apply, real_inner_smul_left, real_inner_smul_left]
    simp_rw [E.inner_eq_ite]
    fin_cases i <;> fin_cases j <;> simp_all

private theorem diag_bilin_orth_scalar
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : OrthonormalBasis (Fin 3) ℝ H) {b₀ b₃ : ℝ} {u v : H} (hu : ⟪E 2, u⟫ = 0) :
    b₀ * (⟪E 0, u⟫ * ⟪E 0, v⟫) + b₀ * (⟪E 1, u⟫ * ⟪E 1, v⟫) +
        b₃ * (⟪E 2, u⟫ * ⟪E 2, v⟫) =
      b₀ * ⟪u, v⟫ := by
  have huv : ⟪u, v⟫ = ⟪E 0, u⟫ * ⟪E 0, v⟫ + ⟪E 1, u⟫ * ⟪E 1, v⟫ + ⟪E 2, u⟫ * ⟪E 2, v⟫ := by
    conv_lhs => rw [← E.sum_repr' u, Fin.sum_univ_three]
    simp only [inner_add_left, real_inner_smul_left]
  rw [huv, hu]
  ring

end AbstractLieHelpers

section AppendixAMyersPerry

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

/-- **Appendix A (Eq. (A.2))**: mass parameter positivity constraint for 5-dimensional
Myers–Perry–(A)dS black holes. -/
theorem myersPerryAdS_mass_constraint {r_plus a Λ : ℝ}
    (hr : 0 < r_plus) (hΛ : 0 < 4 - Λ * r_plus ^ 2)
    (hden : 0 < 4 * r_plus ^ 2 - a ^ 2 * (4 - Λ * r_plus ^ 2)) :
    0 < r_plus ^ 4 * (4 - Λ * r_plus ^ 2) /
      (2 * (4 * r_plus ^ 2 - a ^ 2 * (4 - Λ * r_plus ^ 2))) := by
  have hnum : 0 < r_plus ^ 4 * (4 - Λ * r_plus ^ 2) := mul_pos (pow_pos hr 4) hΛ
  have hden2 : 0 < 2 * (4 * r_plus ^ 2 - a ^ 2 * (4 - Λ * r_plus ^ 2)) := by linarith
  exact div_pos hnum hden2

/-- Explicit formula $r_*(\Lambda) = \sqrt{2 / (2 + \sqrt{4 - 2\Lambda})}$ for the smallest
positive root of $\kappa(r) = \frac{(4 - \Lambda r^2)r^2 - 2}{2 r^2} = 0$ when $\Lambda \le 2$
(Appendix A, line 566). -/
@[expose]
def myersPerryAdSRoot (Λ : ℝ) : ℝ :=
  Real.sqrt (2 / (2 + Real.sqrt (4 - 2 * Λ)))

theorem myersPerryAdSRoot_def (Λ : ℝ) :
    myersPerryAdSRoot Λ = Real.sqrt (2 / (2 + Real.sqrt (4 - 2 * Λ))) :=
  rfl

/-- **Appendix A (Eq. (A.4), line 566)**: for any $\Lambda \le 2$,
$r_* = \mathrm{myersPerryAdSRoot}\;\Lambda$ lies in $(0, 1]$, is the smallest positive root of
$\kappa(r) = \frac{(4 - \Lambda r^2)r^2 - 2}{2 r^2} = 0$, equals $1/\sqrt{2}$ when $\Lambda = 0$,
and on the parameter interval $r_* \le r_+ \le 1$ guarantees $\kappa \ge 0$ and
$4 - \Lambda r_+^2 \ge \frac{2}{r_+^2} > 0$. -/
theorem myersPerryAdS_smallest_pos_root {Λ : ℝ} (hΛ : Λ ≤ 2) :
    let r_star := myersPerryAdSRoot Λ
    0 < r_star ∧ r_star ≤ 1 ∧
      ((4 - Λ * r_star ^ 2) * r_star ^ 2 - 2) / (2 * r_star ^ 2) = 0 ∧
      (Λ = 0 → r_star = 1 / Real.sqrt 2) ∧
      (∀ r : ℝ, 0 < r → ((4 - Λ * r ^ 2) * r ^ 2 - 2) / (2 * r ^ 2) = 0 → r_star ≤ r) ∧
      (∀ r_plus : ℝ, r_star ≤ r_plus → r_plus ≤ 1 →
        0 ≤ ((4 - Λ * r_plus ^ 2) * r_plus ^ 2 - 2) / (2 * r_plus ^ 2) ∧
          2 / r_plus ^ 2 ≤ 4 - Λ * r_plus ^ 2 ∧ 0 < 4 - Λ * r_plus ^ 2) := by
  intro r_star
  let s : ℝ := Real.sqrt (4 - 2 * Λ)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 4 - 2 * Λ := Real.sq_sqrt (by linarith)
  have h2Λ : 2 * Λ = (2 + s) * (2 - s) := by linarith
  have hfac (u : ℝ) :
      2 * ((4 - Λ * u) * u - 2) = ((2 + s) * u - 2) * (2 - (2 - s) * u) := by
    calc
      2 * ((4 - Λ * u) * u - 2) = 8 * u - (2 * Λ) * u ^ 2 - 4 := by ring
      _ = 8 * u - (2 + s) * (2 - s) * u ^ 2 - 4 := by rw [h2Λ]
      _ = ((2 + s) * u - 2) * (2 - (2 - s) * u) := by ring
  have hden_pos : 0 < 2 + s := by linarith
  have hu_pos : 0 < 2 / (2 + s) := div_pos zero_lt_two hden_pos
  have hu_le_one : 2 / (2 + s) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hr_pos : 0 < r_star := Real.sqrt_pos.mpr hu_pos
  have hr_le_one : r_star ≤ 1 := Real.sqrt_le_one.mpr hu_le_one
  have hr_sq : r_star ^ 2 = 2 / (2 + s) := Real.sq_sqrt hu_pos.le
  have hroot_zero : ((4 - Λ * r_star ^ 2) * r_star ^ 2 - 2) / (2 * r_star ^ 2) = 0 := by
    have hf1 : (2 + s) * r_star ^ 2 - 2 = 0 := by
      rw [hr_sq, mul_div_cancel₀ _ hden_pos.ne', sub_self]
    have h2 : 2 * ((4 - Λ * r_star ^ 2) * r_star ^ 2 - 2) = 0 := by
      rw [hfac, hf1, zero_mul]
    have hnum : (4 - Λ * r_star ^ 2) * r_star ^ 2 - 2 = 0 := by linarith
    rw [hnum, zero_div]
  have hΛ0 : Λ = 0 → r_star = 1 / Real.sqrt 2 := by
    intro h
    dsimp only [r_star, myersPerryAdSRoot]
    rw [h, mul_zero, sub_zero]
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs4]
    have hdiv : (2 : ℝ) / (2 + 2) = 1 / 2 := by norm_num
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsmallest : ∀ r : ℝ, 0 < r →
      ((4 - Λ * r ^ 2) * r ^ 2 - 2) / (2 * r ^ 2) = 0 → r_star ≤ r := by
    intro r hr hκ
    have hden_r : 2 * r ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hr.ne')
    have hnum : (4 - Λ * r ^ 2) * r ^ 2 - 2 = 0 := (div_eq_zero_iff.mp hκ).resolve_right hden_r
    have hmul : ((2 + s) * r ^ 2 - 2) * (2 - (2 - s) * r ^ 2) = 0 := by
      rw [← hfac, hnum, mul_zero]
    have hsq_le : r_star ^ 2 ≤ r ^ 2 := by
      rcases mul_eq_zero.mp hmul with hf | hf
      · have heq : r ^ 2 = 2 / (2 + s) := eq_div_of_mul_eq hden_pos.ne' (by linarith)
        rw [hr_sq, heq]
      · have h2m : (2 - s) * r ^ 2 = 2 := by linarith
        have h2ms_pos : 0 < 2 - s := by
          by_contra hle
          push Not at hle
          have hnonpos : (2 - s) * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg r)
          linarith
        have heq : r ^ 2 = 2 / (2 - s) := eq_div_of_mul_eq h2ms_pos.ne' (by linarith)
        rw [hr_sq, heq]
        exact div_le_div_of_nonneg_left zero_le_two h2ms_pos (by linarith)
    nlinarith [sq_nonneg (r - r_star)]
  have hinterval : ∀ r_plus : ℝ, r_star ≤ r_plus → r_plus ≤ 1 →
      0 ≤ ((4 - Λ * r_plus ^ 2) * r_plus ^ 2 - 2) / (2 * r_plus ^ 2) ∧
        2 / r_plus ^ 2 ≤ 4 - Λ * r_plus ^ 2 ∧ 0 < 4 - Λ * r_plus ^ 2 := by
    intro r_plus hlo hhi
    have hrp_pos : 0 < r_plus := lt_of_lt_of_le hr_pos hlo
    have hrp_sq_pos : 0 < r_plus ^ 2 := sq_pos_of_pos hrp_pos
    have hsq_lo : r_star ^ 2 ≤ r_plus ^ 2 := by nlinarith
    have hsq_hi : r_plus ^ 2 ≤ 1 := by nlinarith
    have hf1 : 0 ≤ (2 + s) * r_plus ^ 2 - 2 := by
      have h1 : (2 + s) * r_star ^ 2 - 2 = 0 := by
        rw [hr_sq, mul_div_cancel₀ _ hden_pos.ne', sub_self]
      nlinarith
    have hf2 : 0 ≤ 2 - (2 - s) * r_plus ^ 2 := by
      have hid : 2 - (2 - s) * r_plus ^ 2 = s * r_plus ^ 2 + 2 * (1 - r_plus ^ 2) := by ring
      rw [hid]
      exact add_nonneg (mul_nonneg hs_nonneg hrp_sq_pos.le) (mul_nonneg zero_le_two (by linarith))
    have hnum_nonneg : 0 ≤ (4 - Λ * r_plus ^ 2) * r_plus ^ 2 - 2 := by
      have hprod := mul_nonneg hf1 hf2
      rw [← hfac] at hprod
      linarith
    have hκ_nonneg : 0 ≤ ((4 - Λ * r_plus ^ 2) * r_plus ^ 2 - 2) / (2 * r_plus ^ 2) :=
      div_nonneg hnum_nonneg (by positivity)
    have h4Λ_ge : 2 / r_plus ^ 2 ≤ 4 - Λ * r_plus ^ 2 := (div_le_iff₀ hrp_sq_pos).mpr (by linarith)
    have h4Λ_pos : 0 < 4 - Λ * r_plus ^ 2 := lt_of_lt_of_le (div_pos zero_lt_two hrp_sq_pos) h4Λ_ge
    exact ⟨hκ_nonneg, h4Λ_ge, h4Λ_pos⟩
  exact ⟨hr_pos, hr_le_one, hroot_zero, hΛ0, hsmallest, hinterval⟩

private theorem myersPerryAdS_nh_param {r_plus Λ κ k b₁ b₂ b₃ : ℝ} (hr0 : 0 < r_plus)
    (hκ : κ = ((4 - Λ * r_plus ^ 2) * r_plus ^ 2 - 2) / (2 * r_plus ^ 2))
    (hk : k ^ 2 = 4 / r_plus ^ 2 * ((4 - Λ * r_plus ^ 2) * (1 - r_plus ^ 2)))
    (hb₁ : b₁ = 2 / r_plus ^ 2) (hb₂ : b₂ = 2 / r_plus ^ 2)
    (hb₃ : b₃ = 2 / r_plus ^ 2 * (2 * r_plus ^ 2 - 1)) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hr0.ne' hr0.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hr0.ne' hr0.ne')
    let E := su2ParamMilnorBasis hr0 hr0
    let B₀ := su2MilnorDiagBilin hr0 hr0 b₁ b₂ b₃
    IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField (k • E 2)) 2 Λ κ (su2LeftInvariantTensor B₀) := by
  intro _ _ E B₀
  have hL : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hr0.ne' hr0.ne'
  refine (isNearHorizonGeometry_mulInvariant_iff hL (k • E 2) 2 Λ κ
    (su2LeftInvariantTensor B₀) (su2LeftInvariantTensor_leftInv B₀)).mpr ?_
  rw [su2LeftInvariantTensor_at_one]
  have hB_symm : ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2), B₀ u v = B₀ v u :=
    su2MilnorDiagBilin_symm hr0 hr0 b₁ b₂ b₃
  have hB_vals : ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      B₀ u v = b₁ * (⟪E 0, u⟫ * ⟪E 0, v⟫) + b₂ * (⟪E 1, u⟫ * ⟪E 1, v⟫) +
        b₃ * (⟪E 2, u⟫ * ⟪E 2, v⟫) :=
    fun u v ↦ su2MilnorDiagBilin_apply hr0 hr0 b₁ b₂ b₃ u v
  let _ := LieAlgebra.normedLieRingTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have _ := LieAlgebra.finiteDimensionalTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have hhm := su2ParamMilnorBasis_isMilnor hr0 hr0
  have hric := su2ParamMilnorBasis_metricRicci hr0 hr0
  dsimp only at hhm hric
  exact myersPerryAdS_nh_alg_abstract E hr0 hhm hric hκ hk hb₁ hb₂ hb₃ B₀ hB_symm hB_vals

/-- **Appendix A (Eq. (A.4))**: the explicit one-parameter family of 5-dimensional
Myers–Perry–(A)dS horizon data ($m = 2$, $\gamma = r_+^2((\sigma^1)^2 + (\sigma^2)^2) +
(\sigma^3)^2$, $\kappa = \frac{(4 - \Lambda r_+^2)r_+^2 - 2}{2 r_+^2}$,
$B = 2((\sigma^1)^2 + (\sigma^2)^2) + \frac{2}{r_+^2}(2 r_+^2 - 1)(\sigma^3)^2$,
$X = \frac{2}{r_+}\sqrt{(4 - \Lambda r_+^2)(1 - r_+^2)}\,E_3$) solves the near-horizon geometry
equation Eq. (1.1) on `TauCeti.SU2`. -/
theorem myersPerryAdS_nearHorizon_isSolution {r_plus Λ : ℝ}
    (hr0 : 0 < r_plus) (hr1 : r_plus ≤ 1)
    (hκ_nonneg : 0 ≤ ((4 - Λ * r_plus ^ 2) * r_plus ^ 2 - 2) / (2 * r_plus ^ 2)) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hr0.ne' hr0.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hr0.ne' hr0.ne')
    let E := su2ParamMilnorBasis hr0 hr0
    let κ := ((4 - Λ * r_plus ^ 2) * r_plus ^ 2 - 2) / (2 * r_plus ^ 2)
    let k := 2 / r_plus * Real.sqrt ((4 - Λ * r_plus ^ 2) * (1 - r_plus ^ 2))
    let B₀ := su2MilnorDiagBilin hr0 hr0
      (2 / r_plus ^ 2) (2 / r_plus ^ 2) (2 / r_plus ^ 2 * (2 * r_plus ^ 2 - 1))
    0 < 4 - Λ * r_plus ^ 2 ∧
      IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
        (mulInvariantVectorField (k • E 2)) 2 Λ κ (su2LeftInvariantTensor B₀) := by
  intro _ _ E κ k B₀
  have hr_sq_pos : 0 < r_plus ^ 2 := sq_pos_of_pos hr0
  have h4Λ_pos : 0 < 4 - Λ * r_plus ^ 2 := by
    have hnum_nonneg : 0 ≤ (4 - Λ * r_plus ^ 2) * r_plus ^ 2 - 2 := by
      rcases div_nonneg_iff.mp hκ_nonneg with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    nlinarith
  have h1mr_nonneg : 0 ≤ 1 - r_plus ^ 2 := by nlinarith
  have hksq : k ^ 2 = 4 / r_plus ^ 2 * ((4 - Λ * r_plus ^ 2) * (1 - r_plus ^ 2)) := by
    dsimp only [k]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg h4Λ_pos.le h1mr_nonneg)]
    ring
  exact ⟨h4Λ_pos, myersPerryAdS_nh_param hr0 rfl hksq rfl rfl rfl⟩

/-- **Appendix A (Eq. (A.5)–(A.6))**: setting $\kappa = 0$ in Eq. (A.4)
gives $\Lambda = \frac{4}{r_+^2} - \frac{2}{r_+^4}$ and
$X = \pm \frac{2\sqrt{2(1 - r_+^2)}}{r_+^2} E_3$, yielding a concrete extreme near-horizon
geometry solution on `TauCeti.SU2` (`IsNearHorizonGeometry ... 2 Λ 0 (fun _ ↦ 0)`). -/
theorem myersPerryAdS_extreme_isSolution {r_plus : ℝ} (hr0 : 0 < r_plus) (hr1 : r_plus ≤ 1)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hr0.ne' hr0.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hr0.ne' hr0.ne')
    let E := su2ParamMilnorBasis hr0 hr0
    let Λ := 4 / r_plus ^ 2 - 2 / r_plus ^ 4
    let k := s * (2 * Real.sqrt (2 * (1 - r_plus ^ 2)) / r_plus ^ 2)
    IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField (k • E 2)) 2 Λ 0 (fun _ ↦ 0) := by
  intro _ _ E Λ k
  have hr_ne : r_plus ≠ 0 := hr0.ne'
  have h1mr_nonneg : 0 ≤ 1 - r_plus ^ 2 := by nlinarith
  have hssq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hksq : k ^ 2 = 8 / r_plus ^ 4 * (1 - r_plus ^ 2) := by
    dsimp only [k]
    rw [mul_pow, hssq, one_mul, div_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg (by norm_num) h1mr_nonneg)]
    field_simp [hr_ne]; ring
  have hL : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hr_ne hr_ne
  refine (isNearHorizonGeometry_mulInvariant_iff hL (k • E 2) 2 Λ 0 (fun _ ↦ 0)
    (fun _ _ _ ↦ rfl)).mpr ?_
  let _ := LieAlgebra.normedLieRingTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have _ := LieAlgebra.finiteDimensionalTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have hhm := su2ParamMilnorBasis_isMilnor hr0 hr0
  have hric := su2ParamMilnorBasis_metricRicci hr0 hr0
  dsimp only at hhm hric
  exact myersPerryAdS_ext_alg_abstract E hr0 hhm hric rfl hksq

/-- **Joint domain non-vacuity witness for Theorem 1.1 (`theorem1_1_normalForm` & `theorem1_1`)**:
the asymptotically flat extreme Myers–Perry horizon ($r_+ = 1/\sqrt{2}$, $\Lambda = 0$, $m = 2$,
$k = 4 \ne 0$) satisfies every hypothesis and conclusion of `theorem1_1_normalForm` and
`theorem1_1` on `TauCeti.SU2`. -/
theorem myersPerryAdS_extreme_satisfies_theorem1_1 :
    let r_plus : ℝ := 1 / Real.sqrt 2
    have hr0 : 0 < r_plus := by positivity
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hr0.ne' hr0.ne').toRiemannianMetric⟩
    let E := su2ParamMilnorBasis hr0 hr0
    let X : Π g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g :=
      mulInvariantVectorField ((4 : ℝ) • E 2)
    X 1 ≠ 0 ∧
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
      IsBergerSphereMetric (su2ParamMetric hr0.ne' hr0.ne') ∧
      ∃ Φ : TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2,
        Function.Injective (fun g : TauCeti.SU2 ↦ Φ (g, 1)) ∧
          Function.Injective (fun z : Circle ↦ Φ (1, z)) ∧
          ∀ (g : TauCeti.SU2) (z : Circle), Commute (Φ (g, 1)) (Φ (1, z)) := by
  intro r_plus hr0 _ E X
  have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hr0.ne' hr0.ne')
  have hr1 : r_plus ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two)]
    have h1 : (1 : ℝ) ≤ 2 := by norm_num
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
  have hr_sq : r_plus ^ 2 = 1 / 2 := by
    dsimp only [r_plus]
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hk_eq : 1 * (2 * Real.sqrt (2 * (1 - r_plus ^ 2)) / r_plus ^ 2) = 4 := by
    rw [one_mul, hr_sq]
    have h2 : 2 * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
    rw [h2, Real.sqrt_one]
    norm_num
  have hsol := myersPerryAdS_extreme_isSolution hr0 hr1 1 (Or.inl rfl)
  dsimp only at hsol
  have ht1 := theorem1_1_normalForm hr0 hr1 hr0 hr1 (by norm_num : (0 : ℝ) < 2) _ hsol
  have ht1_gen := theorem1_1 (su2ParamMetric hr0.ne' hr0.ne')
    (su2ParamMetric_inner_mfderiv_mul_left hr0.ne' hr0.ne') (by norm_num : (0 : ℝ) < 2) _ hsol
  have hX_ne : X 1 ≠ 0 := by
    dsimp only [X]
    rw [mulInvariantVectorField_one]
    exact smul_ne_zero (by norm_num) (orthonormalBasis_ne_zero E 2)
  have hkill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X := by
    have h := ht1_gen.2.1
    rwa [hk_eq] at h
  exact ⟨hX_ne, hkill, ht1_gen.2.2.1, ht1.2.2.2.2.2⟩

private theorem myersPerryAdS_4_5_nh (r_plus : ℝ) (hrp : r_plus = 4 / 5) (hr0 : 0 < r_plus) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hr0.ne' hr0.ne').toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hr0.ne' hr0.ne')
    let E := su2ParamMilnorBasis hr0 hr0
    let X : Π g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g :=
      mulInvariantVectorField ((3 : ℝ) • E 2)
    let B₀ := su2MilnorDiagBilin hr0 hr0 (25 / 8) (25 / 8) (7 / 8)
    IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X 2 0 (7 / 16) (su2LeftInvariantTensor B₀) := by
  intro _ _ E X B₀
  subst hrp
  exact myersPerryAdS_nh_param hr0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private theorem myersPerryAdS_4_5_diag (r_plus : ℝ) (hr0 : 0 < r_plus) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hr0.ne' hr0.ne').toRiemannianMetric⟩
    let E := su2ParamMilnorBasis hr0 hr0
    let B₀ := su2MilnorDiagBilin hr0 hr0 (25 / 8) (25 / 8) (7 / 8)
    ∀ a b : Fin 3, a ≠ b → su2LeftInvariantTensor B₀ 1 (E a) (E b) = 0 := by
  intro _ E B₀ a b hab
  rw [su2LeftInvariantTensor_one]
  dsimp only [B₀, E]
  rw [su2MilnorDiagBilin_apply]
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | simp [(su2ParamMilnorBasis hr0 hr0).inner_eq_ite]

private theorem myersPerryAdS_4_5_rep (r_plus : ℝ) (hr0 : 0 < r_plus) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hr0.ne' hr0.ne').toRiemannianMetric⟩
    let E := su2ParamMilnorBasis hr0 hr0
    let X : Π g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g :=
      mulInvariantVectorField ((3 : ℝ) • E 2)
    let B₀ := su2MilnorDiagBilin hr0 hr0 (25 / 8) (25 / 8) (7 / 8)
    ∃ b₀ : ℝ, ∀ u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      (su2ParamMetric hr0.ne' hr0.ne').inner 1 (X 1) u = 0 →
        ∀ v, su2LeftInvariantTensor B₀ 1 u v =
          b₀ * (su2ParamMetric hr0.ne' hr0.ne').inner 1 u v := by
  intro _ E X B₀
  refine ⟨25 / 8, fun u hu v ↦ ?_⟩
  have hi (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      (su2ParamMetric hr0.ne' hr0.ne').inner 1 a c = ⟪a, c⟫ :=
    (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle
      (su2ParamMetric hr0.ne' hr0.ne') 1 a c).symm
  dsimp only [X] at hu
  rw [hi, mulInvariantVectorField_one, real_inner_smul_left] at hu
  have hu2 : ⟪E 2, u⟫ = 0 := (mul_eq_zero.mp hu).resolve_left (by norm_num)
  rw [hi, su2LeftInvariantTensor_one]
  dsimp only [B₀]
  rw [su2MilnorDiagBilin_apply]
  exact diag_bilin_orth_scalar (su2ParamMilnorBasis hr0 hr0) (by simpa only [E] using hu2)

/-- **Joint domain non-vacuity witness for Theorem 1.2 (`theorem1_2_sufficient_milnorDiag`,
`theorem1_2_sufficient_general`, `theorem1_2_sufficient_general_of_leftInvariant_B`)**:
the sub-extremal flat Myers–Perry horizon ($r_+ = 4/5 > r_* = 1/\sqrt{2}$, $\Lambda = 0$,
$m = 2$, $\kappa = 7/16 \ne 0$, $k = 3 \ne 0$) jointly satisfies all hypotheses and conclusions of
all three sufficiency theorems in `Theorem12.lean`. -/
theorem myersPerryAdS_nearHorizon_satisfies_theorem1_2 :
    let r_plus : ℝ := 4 / 5
    have hr0 : 0 < r_plus := by norm_num
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hr0.ne' hr0.ne').toRiemannianMetric⟩
    let E := su2ParamMilnorBasis hr0 hr0
    let X : Π g : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) g :=
      mulInvariantVectorField ((3 : ℝ) • E 2)
    let B₀ := su2MilnorDiagBilin hr0 hr0 (25 / 8) (25 / 8) (7 / 8)
    IsNearHorizonGeometry 𝓘(ℝ, su2ModelSpace) X 2 0 (7 / 16) (su2LeftInvariantTensor B₀) ∧
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X ∧
      IsBergerSphereMetric (su2ParamMetric hr0.ne' hr0.ne') ∧
      ∃ Φ : TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2,
        Function.Injective (fun g : TauCeti.SU2 ↦ Φ (g, 1)) ∧
          Function.Injective (fun z : Circle ↦ Φ (1, z)) ∧
          ∀ (g : TauCeti.SU2) (z : Circle), Commute (Φ (g, 1)) (Φ (1, z)) := by
  intro r_plus hr0 _ E X B₀
  have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hr0.ne' hr0.ne')
  have hr1 : r_plus ≤ 1 := by norm_num
  have hnh := myersPerryAdS_4_5_nh r_plus rfl hr0
  have hmil := theorem1_2_sufficient_milnorDiag hr0 hr1 hr0 hr1 (by norm_num : (3 : ℝ) ≠ 0) 2
    (su2LeftInvariantTensor B₀) (su2LeftInvariantTensor_leftInv B₀) hnh
    (myersPerryAdS_4_5_diag r_plus hr0)
  have hX_ne : X (1 : TauCeti.SU2) ≠ 0 := by
    dsimp only [X]
    rw [mulInvariantVectorField_one]
    exact smul_ne_zero (by norm_num) (orthonormalBasis_ne_zero E 2)
  have hX_linv : ∀ g : TauCeti.SU2, X g = mulInvariantVectorField (X 1) g := fun g ↦ by
    dsimp only [X]
    rw [mulInvariantVectorField_one]
  have hgen := theorem1_2_sufficient_general (su2ParamMetric hr0.ne' hr0.ne')
    (su2ParamMetric_inner_mfderiv_mul_left hr0.ne' hr0.ne') X hX_linv hX_ne
    (su2LeftInvariantTensor B₀) (su2LeftInvariantTensor_leftInv B₀) hnh
    (myersPerryAdS_4_5_rep r_plus hr0)
  have hgen_li := theorem1_2_sufficient_general_of_leftInvariant_B
    (su2ParamMetric hr0.ne' hr0.ne') (su2ParamMetric_inner_mfderiv_mul_left hr0.ne' hr0.ne')
    (by norm_num : (2 : ℝ) ≠ 0) X hX_ne (su2LeftInvariantTensor B₀)
    (su2LeftInvariantTensor_leftInv B₀) hnh (myersPerryAdS_4_5_rep r_plus hr0)
  exact ⟨hnh, hgen_li.2.1, hgen.2.1, hmil.2.2.2⟩

end AppendixAMyersPerry

end Papers.arxiv_2409_00910
