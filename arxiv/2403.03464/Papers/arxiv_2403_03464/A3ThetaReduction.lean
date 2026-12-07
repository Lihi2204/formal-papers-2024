module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.A3RootSystem
public import Papers.arxiv_2403_03464.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum

/-!
# Level-2 Weyl–Kac Theta Reduction for $(\widehat{\mathfrak{sl}}_4)_2$

This module proves the level-$(4, 2) \to (6, 12)$ affine theta-product decomposition for the
$A_3 \cong D_3$ root system constructed in `Papers.arxiv_2403_03464.A3RootSystem`, reducing the
3-variable Weyl–Kac character equations for $(\widehat{\mathfrak{sl}}_4)_2$ string functions to
explicit finite combinations of 1-variable level-12 theta constants.

## Main declarations

* `Papers.arxiv_2403_03464.theta12`, `Papers.arxiv_2403_03464.theta12Sign`,
  `Papers.arxiv_2403_03464.affineThetaFunction_a3_twelve_zero`: one-variable level-12 theta
  constants and the exact 3D $D_3$ factorization of `affineThetaFunction a3Base 12 v τ 0`.
* `Papers.arxiv_2403_03464.a3ThetaKernel`,
  `Papers.arxiv_2403_03464.weylKacDenominator_mul_sum_level2_eq`: exact product decomposition
  multiplying `weylKacDenominator a3Base τ η` by any $2 D_3$-periodic linear combination of
  level-2 theta functions into level-6 theta functions with level-12 theta-kernel coefficients.
* `Papers.arxiv_2403_03464.IsStrictlyDominantLevel6`,
  `Papers.arxiv_2403_03464.exists_wall_or_strictlyDominantLevel6`,
  `Papers.arxiv_2403_03464.alcove_unique_level6`: complete $W(D_3) \ltimes 6 D_3$ orbit
  classification and alcove uniqueness on $P_{\mathrm{wt}} / 6 D_3$.
* `Papers.arxiv_2403_03464.weylKacDenominator_mul_sum_even_coset`,
  `Papers.arxiv_2403_03464.weylKacDenominator_mul_sum_omega0_coset`: specialization of the
  product identity to the $D_3$ and $\omega_0 + D_3$ cosets, yielding linear combinations of the
  level-2 Weyl–Kac numerators `a3Weight2000`, `a3Weight0020`, `a3Weight0101`, `a3Weight1100`, and
  `a3Weight0011`. Explicit level-12 theta-constant evaluations of the kernels live in
  `Papers.arxiv_2403_03464.A3ThetaKernels`.

## Source correspondence

* Section 2.4 (`\ref{th:sl4strfun}`): analytic Weyl–Kac character reduction for
  $(\widehat{\mathfrak{sl}}_4)_2$ string functions via level-12 theta constants.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03464

open PaperLib
open scoped Pointwise

private noncomputable abbrev A3LR := AffineKacMoody.longRootSublattice a3Base
private noncomputable abbrev A3WT := AffineKacMoody.finiteWeightLattice a3Base
private abbrev A3Mod (k : ℤ) := AffineKacMoody.WeightLatticeModScaledLongRoot a3Base k

/-! ### 1. One-Variable Level-12 Theta Constants and 3D Factorization -/

/-- One-variable level-12 theta constant
$\theta_{12}(a; \tau) = \sum_{n \in \mathbb{Z}} q^{(a + 12n)^2 / 24}$. -/
noncomputable def theta12 (a : ℚ) (τ : UpperHalfPlane) : ℂ :=
  ∑' n : ℤ, qPow (((a + 12 * (n : ℚ)) ^ 2) / 24) τ

lemma theta12_def (a : ℚ) (τ : UpperHalfPlane) :
    theta12 a τ = ∑' n : ℤ, qPow (((a + 12 * (n : ℚ)) ^ 2) / 24) τ := by rfl

/-- Alternating one-variable level-12 theta constant
$\theta_{12}^{\pm}(a; \tau) = \sum_{n \in \mathbb{Z}} (-1)^n q^{(a + 12n)^2 / 24}$. -/
noncomputable def theta12Sign (a : ℚ) (τ : UpperHalfPlane) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * qPow (((a + 12 * (n : ℚ)) ^ 2) / 24) τ

lemma theta12Sign_def (a : ℚ) (τ : UpperHalfPlane) :
    theta12Sign a τ =
      ∑' n : ℤ, (-1 : ℂ) ^ n * qPow (((a + 12 * (n : ℚ)) ^ 2) / 24) τ := by rfl

private lemma neg_one_zpow_eq_ite (k : ℤ) : (-1 : ℂ) ^ k = if Even k then 1 else -1 := by
  rcases Int.even_or_odd k with hk | hk
  · simp only [hk, ↓reduceIte]; obtain ⟨m, rfl⟩ := hk
    rw [show m + m = 2 * m by omega, zpow_mul]; norm_num
  · simp only [Int.not_even_iff_odd.mpr hk, ↓reduceIte]; obtain ⟨m, rfl⟩ := hk
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]; simp

private lemma norm_neg_one_zpow (k : ℤ) : ‖(-1 : ℂ) ^ k‖ = 1 := by
  rw [neg_one_zpow_eq_ite]; split_ifs <;> simp

private lemma real_quad_bound {a : ℝ} (ha : 0 < a) (μ B : ℝ) {m : ℝ} (hm : 0 < m) (n : ℤ) :
    -a * (μ + m * (n : ℝ)) ^ 2 + B * (μ + m * (n : ℝ)) ≤
      (B ^ 2 / (2 * a) + (a / 2) * μ ^ 2) - (a * m ^ 2 / 4) * |(n : ℝ)| := by
  set x : ℝ := μ + m * (n : ℝ)
  have h1 : B * x ≤ (a / 2) * x ^ 2 + B ^ 2 / (2 * a) := by
    have hEq : (a / 2) * x ^ 2 + B ^ 2 / (2 * a) - B * x = (a * x - B) ^ 2 / (2 * a) := by
      have ha_ne : a ≠ 0 := ha.ne'; field_simp [ha_ne]; ring
    rw [← sub_nonneg, hEq]; exact div_nonneg (sq_nonneg _) (by positivity)
  have h2 : (m * (n : ℝ)) ^ 2 ≤ 2 * x ^ 2 + 2 * μ ^ 2 := by
    have hmn : m * (n : ℝ) = x - μ := by simp [x]
    rw [hmn]; nlinarith [sq_nonneg (x + μ)]
  have h3 : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    have hnat : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self n.natAbs)
    have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by simp [Int.cast_abs]
    rw [← sq_abs (n : ℝ), habs]; exact hnat
  have h4 : (a * m ^ 2 / 4) * |(n : ℝ)| ≤ (a / 4) * (m * (n : ℝ)) ^ 2 := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ a * m ^ 2 / 4 by positivity)
    linarith
  nlinarith

private lemma summable_norm_theta12_term (a : ℚ) (τ : UpperHalfPlane) :
    Summable fun n : ℤ ↦ ‖qPow (((a + 12 * (n : ℚ)) ^ 2) / 24) τ‖ := by
  have ha_pos : 0 < Real.pi * τ.im / 12 := by have := τ.coe_im_pos; positivity
  have hδ_pos : 0 < (Real.pi * τ.im / 12) * 12 ^ 2 / 4 := by positivity
  let C : ℝ := 0 ^ 2 / (2 * (Real.pi * τ.im / 12)) + ((Real.pi * τ.im / 12) / 2) * (a : ℝ) ^ 2
  have hmaj : Summable fun n : ℤ ↦
      Real.exp C * Real.exp (-(((Real.pi * τ.im / 12) * 12 ^ 2 / 4) * |(n : ℝ)|)) :=
    (TauCeti.summable_exp_neg_mul_abs_int hδ_pos).mul_left (Real.exp C)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  rw [norm_qPow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hle := real_quad_bound ha_pos (a : ℝ) 0 (by norm_num : (0 : ℝ) < 12) n
  have hrew : -2 * Real.pi * ((((a + 12 * (n : ℚ)) ^ 2 / 24 : ℚ) : ℝ)) * (τ : ℂ).im =
      -(Real.pi * τ.im / 12) * ((a : ℝ) + 12 * (n : ℝ)) ^ 2 := by
    push_cast; rw [UpperHalfPlane.coe_im]; ring
  rw [hrew]; dsimp only [C]; linarith [hle]

/-- Absolute summability of the defining series of `theta12`. -/
theorem summable_theta12_term (a : ℚ) (τ : UpperHalfPlane) :
    Summable fun n : ℤ ↦ qPow (((a + 12 * (n : ℚ)) ^ 2) / 24) τ :=
  (summable_norm_theta12_term a τ).of_norm

private lemma summable_norm_theta12Sign_term (a : ℚ) (τ : UpperHalfPlane) :
    Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * qPow (((a + 12 * (n : ℚ)) ^ 2) / 24) τ‖ :=
  (summable_norm_theta12_term a τ).congr fun n ↦ by rw [norm_mul, norm_neg_one_zpow, one_mul]

/-- Absolute summability of the defining series of `theta12Sign`. -/
theorem summable_theta12Sign_term (a : ℚ) (τ : UpperHalfPlane) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * qPow (((a + 12 * (n : ℚ)) ^ 2) / 24) τ :=
  (summable_norm_theta12Sign_term a τ).of_norm

/-- Evenness of `theta12`: $\theta_{12}(-a; \tau) = \theta_{12}(a; \tau)$. -/
theorem theta12_neg (a : ℚ) (τ : UpperHalfPlane) : theta12 (-a) τ = theta12 a τ := by
  rw [theta12_def, theta12_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  congr 1; simp only [Equiv.neg_apply, Int.cast_neg]; ring

/-- Periodicity of `theta12` by integer multiples of $12$:
$\theta_{12}(a + 12k; \tau) = \theta_{12}(a; \tau)$. -/
theorem theta12_add_zsmul_twelve (a : ℚ) (k : ℤ) (τ : UpperHalfPlane) :
    theta12 (a + 12 * (k : ℚ)) τ = theta12 a τ := by
  rw [theta12_def, theta12_def, ← (Equiv.addRight (-k)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  congr 1; simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg]; ring

/-- Periodicity of `theta12`: $\theta_{12}(a + 12; \tau) = \theta_{12}(a; \tau)$. -/
theorem theta12_add_twelve (a : ℚ) (τ : UpperHalfPlane) : theta12 (a + 12) τ = theta12 a τ := by
  simpa using theta12_add_zsmul_twelve a 1 τ

/-- Periodicity of `theta12`: $\theta_{12}(a - 12; \tau) = \theta_{12}(a; \tau)$. -/
theorem theta12_sub_twelve (a : ℚ) (τ : UpperHalfPlane) : theta12 (a - 12) τ = theta12 a τ := by
  simpa [sub_eq_add_neg] using theta12_add_zsmul_twelve a (-1) τ

/-- Evenness of `theta12Sign`: $\theta_{12}^{\pm}(-a; \tau) = \theta_{12}^{\pm}(a; \tau)$. -/
theorem theta12Sign_neg (a : ℚ) (τ : UpperHalfPlane) : theta12Sign (-a) τ = theta12Sign a τ := by
  rw [theta12Sign_def, theta12Sign_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, neg_one_zpow_neg, Int.cast_neg]; congr 2; ring

/-- Anti-periodicity of `theta12Sign` by integer multiples of $12$:
$\theta_{12}^{\pm}(a + 12k; \tau) = (-1)^k \theta_{12}^{\pm}(a; \tau)$. -/
theorem theta12Sign_add_zsmul_twelve (a : ℚ) (k : ℤ) (τ : UpperHalfPlane) :
    theta12Sign (a + 12 * (k : ℚ)) τ = (-1 : ℂ) ^ k * theta12Sign a τ := by
  rw [theta12Sign_def, theta12Sign_def, ← tsum_mul_left, ← (Equiv.addRight (-k)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg]
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_neg, mul_comm ((-1 : ℂ) ^ n),
    mul_assoc]
  congr 2; ring_nf

/-- Anti-periodicity of `theta12Sign`:
$\theta_{12}^{\pm}(a + 12; \tau) = -\theta_{12}^{\pm}(a; \tau)$. -/
theorem theta12Sign_add_twelve (a : ℚ) (τ : UpperHalfPlane) :
    theta12Sign (a + 12) τ = -theta12Sign a τ := by
  simpa using theta12Sign_add_zsmul_twelve a 1 τ

/-- Anti-periodicity of `theta12Sign`:
$\theta_{12}^{\pm}(a - 12; \tau) = -\theta_{12}^{\pm}(a; \tau)$. -/
theorem theta12Sign_sub_twelve (a : ℚ) (τ : UpperHalfPlane) :
    theta12Sign (a - 12) τ = -theta12Sign a τ := by
  simpa [sub_eq_add_neg] using theta12Sign_add_zsmul_twelve a (-1) τ

/-- Vanishing of `theta12Sign` at $a = 6$: $\theta_{12}^{\pm}(6; \tau) = 0$. -/
theorem theta12Sign_six (τ : UpperHalfPlane) : theta12Sign 6 τ = 0 := by
  have h1 : theta12Sign 6 τ = theta12Sign (-6) τ := (theta12Sign_neg 6 τ).symm
  have h2 : theta12Sign (-6) τ = -theta12Sign 6 τ := by
    simpa [show (6 : ℚ) - 12 = -6 by norm_num] using theta12Sign_sub_twelve 6 τ
  exact (mul_eq_zero.mp (show (2 : ℂ) * theta12Sign 6 τ = 0 by
    linear_combination h1.trans h2)).resolve_left two_ne_zero

private def fin3IntEquiv : (Fin 3 → ℤ) ≃ (ℤ × ℤ) × ℤ where
  toFun n := ((n 0, n 1), n 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv n := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, c⟩; rfl

private lemma summable_prod3 {α : Type*} [NormedRing α] [CompleteSpace α] {f₀ f₁ f₂ : ℤ → α}
    (h₀ : Summable fun n ↦ ‖f₀ n‖) (h₁ : Summable fun n ↦ ‖f₁ n‖)
    (h₂ : Summable fun n ↦ ‖f₂ n‖) :
    Summable fun n : Fin 3 → ℤ ↦ f₀ (n 0) * f₁ (n 1) * f₂ (n 2) := by
  have h01 := h₀.mul_of_nonneg h₁ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have h012 := h01.mul_of_nonneg h₂ (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _ ↦ norm_nonneg _)
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (h012.comp_injective fin3IntEquiv.injective)).of_norm
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

private lemma tsum_prod3 {f₀ f₁ f₂ : ℤ → ℂ}
    (h₀ : Summable fun n ↦ ‖f₀ n‖) (h₁ : Summable fun n ↦ ‖f₁ n‖)
    (h₂ : Summable fun n ↦ ‖f₂ n‖) :
    (∑' n : Fin 3 → ℤ, f₀ (n 0) * f₁ (n 1) * f₂ (n 2)) =
      (∑' n : ℤ, f₀ n) * (∑' n : ℤ, f₁ n) * (∑' n : ℤ, f₂ n) := by
  have h01 : Summable fun p : ℤ × ℤ ↦ ‖f₀ p.1 * f₁ p.2‖ := by
    simpa only [norm_mul] using h₀.mul_of_nonneg h₁ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have h012 : Summable fun p : (ℤ × ℤ) × ℤ ↦ ‖(f₀ p.1.1 * f₁ p.1.2) * f₂ p.2‖ := by
    simpa only [norm_mul] using h01.mul_of_nonneg h₂ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  rw [← fin3IntEquiv.symm.tsum_eq]
  change (∑' p : (ℤ × ℤ) × ℤ, (f₀ p.1.1 * f₁ p.1.2) * f₂ p.2) = _
  rw [← h01.of_norm.tsum_mul_tsum h₂.of_norm h012.of_norm,
    ← h₀.of_norm.tsum_mul_tsum h₁.of_norm h01.of_norm]

private def d3EvenSet : Set (Fin 3 → ℤ) := {n | Even (n 0 + n 1 + n 2)}

private noncomputable def d3LongRootEquiv : d3EvenSet ≃ A3LR :=
  Equiv.ofBijective
    (fun n ↦ ⟨fun j ↦ (n.1 j : ℚ), (mem_longRootSublattice_a3_iff _).mpr ⟨n.1, fun _ ↦ rfl, n.2⟩⟩)
    ⟨fun _ _ h ↦ by ext j; exact Int.cast_injective (congrFun (congrArg Subtype.val h) j),
     fun γ ↦ by
      obtain ⟨n, hn, hev⟩ := (mem_longRootSublattice_a3_iff γ.1).mp γ.2
      exact ⟨⟨n, hev⟩, Subtype.ext (funext fun j ↦ (hn j).symm)⟩⟩

private lemma d3LongRootEquiv_coe (n : d3EvenSet) (j : Fin 3) :
    ((d3LongRootEquiv n : Fin 3 → ℚ) j) = (n.1 j : ℚ) := rfl

/-- Exact 3D factorization of the $A_3$ level-12 affine theta constant at $\eta = 0$:
$$\Theta_{v, 12}(\tau, 0) = \frac{1}{2}\left(
  \theta_{12}(v_0; \tau)\theta_{12}(v_1; \tau)\theta_{12}(v_2; \tau) +
  \theta_{12}^{\pm}(v_0; \tau)\theta_{12}^{\pm}(v_1; \tau)\theta_{12}^{\pm}(v_2; \tau)
\right).$$ -/
theorem affineThetaFunction_a3_twelve_zero (v : Fin 3 → ℚ) (τ : UpperHalfPlane) :
    AffineKacMoody.affineThetaFunction a3Base 12 v τ 0 =
      (theta12 (v 0) τ * theta12 (v 1) τ * theta12 (v 2) τ +
       theta12Sign (v 0) τ * theta12Sign (v 1) τ * theta12Sign (v 2) τ) / 2 := by
  classical
  let f : Fin 3 → ℤ → ℂ := fun j n ↦ qPow (((v j + 12 * (n : ℚ)) ^ 2) / 24) τ
  let g : Fin 3 → ℤ → ℂ := fun j n ↦ (-1 : ℂ) ^ n * f j n
  have hf_sum := summable_prod3 (summable_norm_theta12_term (v 0) τ)
    (summable_norm_theta12_term (v 1) τ) (summable_norm_theta12_term (v 2) τ)
  have hg_sum := summable_prod3 (summable_norm_theta12Sign_term (v 0) τ)
    (summable_norm_theta12Sign_term (v 1) τ) (summable_norm_theta12Sign_term (v 2) τ)
  change _ = ((∑' n, f 0 n) * (∑' n, f 1 n) * (∑' n, f 2 n) +
    (∑' n, g 0 n) * (∑' n, g 1 n) * (∑' n, g 2 n)) / 2
  rw [← tsum_prod3 (summable_norm_theta12_term (v 0) τ) (summable_norm_theta12_term (v 1) τ)
        (summable_norm_theta12_term (v 2) τ),
    ← tsum_prod3 (summable_norm_theta12Sign_term (v 0) τ) (summable_norm_theta12Sign_term (v 1) τ)
        (summable_norm_theta12Sign_term (v 2) τ),
    ← hf_sum.tsum_add hg_sum, ← tsum_div_const]
  have hterm (n : Fin 3 → ℤ) :
      (f 0 (n 0) * f 1 (n 1) * f 2 (n 2) + g 0 (n 0) * g 1 (n 1) * g 2 (n 2)) / 2 =
        d3EvenSet.indicator (fun m ↦ f 0 (m 0) * f 1 (m 1) * f 2 (m 2)) n := by
    have hg_eq : g 0 (n 0) * g 1 (n 1) * g 2 (n 2) =
        (-1 : ℂ) ^ (n 0 + n 1 + n 2) * (f 0 (n 0) * f 1 (n 1) * f 2 (n 2)) := by
      simp only [g, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
    rw [hg_eq, neg_one_zpow_eq_ite]
    by_cases h : Even (n 0 + n 1 + n 2)
    · simp only [h, ↓reduceIte, Set.indicator_of_mem (show n ∈ d3EvenSet from h)]; ring
    · simp only [h, ↓reduceIte, Set.indicator_of_notMem (show n ∉ d3EvenSet from h)]; ring
  rw [tsum_congr hterm, ← tsum_subtype d3EvenSet (fun m ↦ f 0 (m 0) * f 1 (m 1) * f 2 (m 2)),
    AffineKacMoody.affineThetaFunction_def, ← d3LongRootEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hcoord (j : Fin 3) :
      (v + (12 : ℤ) • (d3LongRootEquiv n : Fin 3 → ℚ)) j = v j + 12 * (n.1 j : ℚ) := by
    simp [d3LongRootEquiv_coe]
  simp only [AffineKacMoody.coweightPairingComplex_zero_right, mul_zero, add_zero,
    normalizedRootForm_a3, Fin.sum_univ_three, hcoord, f, qPow_def, ← Complex.exp_add]
  congr 1; push_cast; ring

/-! ### 2. Exact Level-$(4, 2) \to (6, 12)$ Weyl–Kac Product Reduction -/

/-- The 24-term level-12 theta kernel appearing as the coefficient of $\Theta_{\nu, 6}(\tau, \eta)$
in the product $A_{\bar{\rho}, 4}(\tau, \eta) \sum_{q} c(q) \Theta_{q, 2}(\tau, \eta)$:
$$K_c(\nu; \tau) = \sum_{w \in W(D_3)} \det(w)\, c(\nu - w\bar{\rho})\,
  \Theta_{3 w\bar{\rho} - 2\nu,\, 12}(\tau, 0).$$ -/
noncomputable def a3ThetaKernel (c : (Fin 3 → ℚ) → ℂ) (ν : Fin 3 → ℚ)
    (τ : UpperHalfPlane) : ℂ :=
  ∑ w ∈ @Finset.univ _ (AffineKacMoody.fintypeWeylGroup (P := a3RootPairing)),
    ((TauCeti.weylSign a3RootPairing a3Base w : ℤ) : ℂ) *
      c (ν - w • TauCeti.weylVector a3RootPairing a3Base) *
      AffineKacMoody.affineThetaFunction a3Base 12
        ((3 : ℤ) • (w • TauCeti.weylVector a3RootPairing a3Base) - (2 : ℤ) • ν) τ 0

lemma a3ThetaKernel_def (c : (Fin 3 → ℚ) → ℂ) (ν : Fin 3 → ℚ) (τ : UpperHalfPlane) :
    a3ThetaKernel c ν τ =
      ∑ w ∈ @Finset.univ _ (AffineKacMoody.fintypeWeylGroup (P := a3RootPairing)),
        ((TauCeti.weylSign a3RootPairing a3Base w : ℤ) : ℂ) *
          c (ν - w • TauCeti.weylVector a3RootPairing a3Base) *
          AffineKacMoody.affineThetaFunction a3Base 12
            ((3 : ℤ) • (w • TauCeti.weylVector a3RootPairing a3Base) - (2 : ℤ) • ν) τ 0 := by rfl

private noncomputable def a3ThetaTerm (m : ℤ) (x : Fin 3 → ℚ) (τ : UpperHalfPlane)
    (η : a3Base.support → ℂ) : ℂ :=
  Complex.exp
    ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
        ((AffineKacMoody.normalizedRootForm a3Base x x : ℚ) : ℂ) +
      (2 * Real.pi * Complex.I) * AffineKacMoody.coweightPairingComplex a3Base x η)

private lemma a3ThetaTerm_four_mul_two (u v : Fin 3 → ℚ) (τ : UpperHalfPlane)
    (η : a3Base.support → ℂ) :
    a3ThetaTerm 4 u τ η * a3ThetaTerm 2 v τ η =
      a3ThetaTerm 12 (u - (2 : ℤ) • v) τ 0 * a3ThetaTerm 6 (u + v) τ η := by
  have hsub (j : Fin 3) : (u - (2 : ℤ) • v) j = u j - 2 * v j := by simp
  have hadd (j : Fin 3) : (u + v) j = u j + v j := rfl
  simp only [a3ThetaTerm, ← Complex.exp_add, AffineKacMoody.coweightPairingComplex_zero_right,
    AffineKacMoody.coweightPairingComplex_add_left, normalizedRootForm_a3, Fin.sum_univ_three,
    hsub, hadd]
  congr 1; push_cast; ring

private lemma coweightPairingComplex_a3_im_decomp (η : a3Base.support → ℂ) :
    ∃ B : Fin 3 → ℝ, ∀ x : Fin 3 → ℚ,
      ((2 * Real.pi * Complex.I) * AffineKacMoody.coweightPairingComplex a3Base x η).re =
        B 0 * (x 0 : ℝ) + B 1 * (x 1 : ℝ) + B 2 * (x 2 : ℝ) := by
  let e : Fin 3 ≃ a3Base.support := a3Realisation.rootPairingBaseEquiv
  let b : Fin 3 → ℝ := fun j ↦ -2 * Real.pi * (η (e j)).im
  refine ⟨![b 1, b 0 - b 1 + b 2, -b 0 + b 2], fun x ↦ ?_⟩
  rw [AffineKacMoody.coweightPairingComplex_def,
    ← Fintype.sum_equiv e (fun j ↦ η (e j) * ((a3RootPairing.coroot' (e j) x : ℚ) : ℂ))
      (fun i ↦ η i * ((a3RootPairing.coroot' i x : ℚ) : ℂ)) (fun _ ↦ rfl),
    Finset.mul_sum, Complex.re_sum, Fin.sum_univ_three]
  have hcor (j : Fin 3) :
      a3RootPairing.coroot' (e j) x =
        x 0 * a3SimpleRoot j 0 + x 1 * a3SimpleRoot j 1 + x 2 * a3SimpleRoot j 2 := by
    change a3RootPairing.toLinearMap x (a3RootPairing.coroot (e j)) = _
    rw [CartanMatrix.Realisation.toRootPairing_toLinearMap,
      CartanMatrix.Realisation.toRootPairing_coroot,
      CartanMatrix.Realisation.val_rootPairingBaseEquiv_apply]
    change dotProduct x (a3SimpleRoot j) = _
    simp [dotProduct, Fin.sum_univ_three]
  have hterm (j : Fin 3) :
      ((2 * Real.pi * Complex.I) * (η (e j) * ((a3RootPairing.coroot' (e j) x : ℚ) : ℂ))).re =
        b j * ((a3RootPairing.coroot' (e j) x : ℚ) : ℝ) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.ratCast_re, Complex.ratCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one, b]
    ring
  rw [hterm 0, hterm 1, hterm 2, hcor 0, hcor 1, hcor 2,
    a3SimpleRoot_zero, a3SimpleRoot_one, a3SimpleRoot_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, mul_one, mul_neg, zero_add, add_zero, Rat.cast_add, Rat.cast_neg]
  ring

private lemma summable_norm_a3ThetaTerm {m : ℤ} (hm : 1 ≤ m) (μ : Fin 3 → ℚ)
    (τ : UpperHalfPlane) (η : a3Base.support → ℂ) :
    Summable fun γ : A3LR ↦ ‖a3ThetaTerm m (μ + m • (γ : Fin 3 → ℚ)) τ η‖ := by
  obtain ⟨B, hB⟩ := coweightPairingComplex_a3_im_decomp η
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show (0 : ℤ) < m by omega)
  set a : ℝ := Real.pi * τ.im / (m : ℝ)
  have ha_pos : 0 < a := div_pos (mul_pos Real.pi_pos τ.coe_im_pos) hm_pos
  set δ : ℝ := a * (m : ℝ) ^ 2 / 4
  have hδ_pos : 0 < δ := by positivity
  let C : Fin 3 → ℝ := fun j ↦ B j ^ 2 / (2 * a) + (a / 2) * (μ j : ℝ) ^ 2
  let fac : Fin 3 → ℤ → ℝ := fun j n ↦ Real.exp (C j) * Real.exp (-(δ * |(n : ℝ)|))
  have hfac_norm (j : Fin 3) : Summable fun n ↦ ‖fac j n‖ :=
    ((TauCeti.summable_exp_neg_mul_abs_int hδ_pos).mul_left (Real.exp (C j))).congr fun _ ↦
      (Real.norm_of_nonneg (by positivity)).symm
  let emb : A3LR → (Fin 3 → ℤ) := fun γ ↦ (d3LongRootEquiv.symm γ).1
  have hemb_coe (γ : A3LR) (j : Fin 3) : ((γ : Fin 3 → ℚ) j) = (emb γ j : ℚ) := by
    rw [← d3LongRootEquiv_coe (d3LongRootEquiv.symm γ), d3LongRootEquiv.apply_symm_apply]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ ?_)
    ((summable_prod3 (hfac_norm 0) (hfac_norm 1) (hfac_norm 2)).comp_injective
      fun _ _ h ↦ d3LongRootEquiv.symm.injective (Subtype.ext h))
  have hcoord (j : Fin 3) : (μ + m • (γ : Fin 3 → ℚ)) j = μ j + (m : ℚ) * (emb γ j : ℚ) := by
    simp [hemb_coe]
  rw [a3ThetaTerm, Complex.norm_exp, Complex.add_re, hB]
  have hqre : ((Real.pi * Complex.I * (τ : ℂ) / (m : ℂ)) *
      ((AffineKacMoody.normalizedRootForm a3Base (μ + m • (γ : Fin 3 → ℚ))
        (μ + m • (γ : Fin 3 → ℚ)) : ℚ) : ℂ)).re =
      -a * (((μ 0 : ℝ) + (m : ℝ) * (emb γ 0 : ℝ)) ^ 2 +
            ((μ 1 : ℝ) + (m : ℝ) * (emb γ 1 : ℝ)) ^ 2 +
            ((μ 2 : ℝ) + (m : ℝ) * (emb γ 2 : ℝ)) ^ 2) := by
    rw [← Complex.ofReal_intCast m, ← Complex.ofReal_ratCast, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im, mul_zero, sub_zero, zero_mul,
      add_zero, mul_one, zero_sub, normalizedRootForm_a3, Fin.sum_univ_three, hcoord, a]
    push_cast; ring
  rw [hqre, hcoord 0, hcoord 1, hcoord 2]
  have h0 := real_quad_bound ha_pos (μ 0 : ℝ) (B 0) hm_pos (emb γ 0)
  have h1 := real_quad_bound ha_pos (μ 1 : ℝ) (B 1) hm_pos (emb γ 1)
  have h2 := real_quad_bound ha_pos (μ 2 : ℝ) (B 2) hm_pos (emb γ 2)
  dsimp only [Function.comp_apply]
  have hexp : fac 0 (emb γ 0) * fac 1 (emb γ 1) * fac 2 (emb γ 2) =
      Real.exp ((C 0 - δ * |(emb γ 0 : ℝ)|) + (C 1 - δ * |(emb γ 1 : ℝ)|) +
        (C 2 - δ * |(emb γ 2 : ℝ)|)) := by
    simp only [fac, sub_eq_add_neg, Real.exp_add]
  rw [hexp]; apply Real.exp_le_exp.mpr; push_cast; dsimp only [C, δ]; linarith [h0, h1, h2]

private lemma longRootSublattice_a3_le_finiteWeightLattice : A3LR ≤ A3WT :=
  (AffineKacMoody.longRootSublattice_le_finiteRootLattice a3Base).trans
    (AffineKacMoody.finiteRootLattice_le_finiteWeightLattice a3Base)

private noncomputable def weightLatticeQuotEquiv (k : ℤ) (hk : 1 ≤ k) :
    A3Mod k × A3LR ≃ A3WT :=
  Equiv.ofBijective
    (fun p ↦ Quotient.out p.1 +
      k • ⟨p.2.1, longRootSublattice_a3_le_finiteWeightLattice p.2.2⟩)
    ⟨fun ⟨q₁, γ₁⟩ ⟨q₂, γ₂⟩ h ↦ by
      have hmem (γ : A3LR) :
          (k • ⟨γ.1, longRootSublattice_a3_le_finiteWeightLattice γ.2⟩ : A3WT) ∈
          (k • A3LR).comap A3WT.subtype := by
        rw [AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
          AddSubgroup.mem_smul_pointwise_iff_exists]
        exact ⟨γ.1, γ.2, rfl⟩
      have hq : q₁ = q₂ := by
        have hmk : (QuotientAddGroup.mk (Quotient.out q₁ +
            k • ⟨γ₁.1, longRootSublattice_a3_le_finiteWeightLattice γ₁.2⟩) : A3Mod k) =
            QuotientAddGroup.mk (Quotient.out q₂ +
            k • ⟨γ₂.1, longRootSublattice_a3_le_finiteWeightLattice γ₂.2⟩) := congrArg _ h
        rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
          (QuotientAddGroup.eq_zero_iff _).mpr (hmem γ₁),
          (QuotientAddGroup.eq_zero_iff _).mpr (hmem γ₂), add_zero, add_zero] at hmk
        exact (Quotient.out_eq q₁).symm.trans (hmk.trans (Quotient.out_eq q₂))
      subst hq
      have hγ : k • (γ₁ : Fin 3 → ℚ) = k • (γ₂ : Fin 3 → ℚ) := by
        simpa using congrArg Subtype.val (add_left_cancel h)
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at hγ
      exact Prod.ext rfl (Subtype.ext
        (smul_right_injective (Fin 3 → ℚ) (Int.cast_ne_zero.mpr (by omega : k ≠ 0)) hγ)),
     fun x ↦ by
      let q : A3Mod k := QuotientAddGroup.mk x
      have hEq : (QuotientAddGroup.mk (Quotient.out q) : A3Mod k) = QuotientAddGroup.mk x :=
        Quotient.out_eq q
      rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
        AddSubgroup.mem_smul_pointwise_iff_exists] at hEq
      obtain ⟨γ, hγ, hval⟩ := hEq
      refine ⟨⟨q, ⟨γ, hγ⟩⟩, Subtype.ext ?_⟩
      change ((Quotient.out q : A3WT) : Fin 3 → ℚ) + k • γ = (x : Fin 3 → ℚ)
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at hval
      exact (eq_add_of_neg_add_eq hval.symm).symm⟩

private lemma sum_quot_mul_theta_eq_tsum {k m₁ m₂ : ℤ} (hk : 1 ≤ k) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (α : A3Mod k → ℂ) (μ₁ μ₂ : A3Mod k → Fin 3 → ℚ)
    (τ : UpperHalfPlane) (η₁ η₂ : a3Base.support → ℂ) :
    (∑ q ∈ @Finset.univ _ (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base hk),
      α q * (AffineKacMoody.affineThetaFunction a3Base m₁ (μ₁ q) τ η₁ *
        AffineKacMoody.affineThetaFunction a3Base m₂ (μ₂ q) τ η₂)) =
    ∑' p : (A3Mod k × A3LR) × A3LR,
      α p.1.1 * (a3ThetaTerm m₁ (μ₁ p.1.1 + m₁ • (p.2 : Fin 3 → ℚ)) τ η₁ *
        a3ThetaTerm m₂ (μ₂ p.1.1 + m₂ • (p.1.2 : Fin 3 → ℚ)) τ η₂) := by
  classical
  let _ : Fintype (A3Mod k) := AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base hk
  let F : (A3Mod k × A3LR) × A3LR → ℂ := fun p ↦
    α p.1.1 * (a3ThetaTerm m₁ (μ₁ p.1.1 + m₁ • (p.2 : Fin 3 → ℚ)) τ η₁ *
      a3ThetaTerm m₂ (μ₂ p.1.1 + m₂ • (p.1.2 : Fin 3 → ℚ)) τ η₂)
  have hpair (q : A3Mod k) : Summable fun p : A3LR × A3LR ↦ F ((q, p.1), p.2) := by
    have h1 := summable_norm_a3ThetaTerm hm₁ (μ₁ q) τ η₁
    have h2 := summable_norm_a3ThetaTerm hm₂ (μ₂ q) τ η₂
    have hprod : Summable fun p : A3LR × A3LR ↦
        ‖a3ThetaTerm m₁ (μ₁ q + m₁ • (p.2 : Fin 3 → ℚ)) τ η₁ *
          a3ThetaTerm m₂ (μ₂ q + m₂ • (p.1 : Fin 3 → ℚ)) τ η₂‖ := by
      simpa only [norm_mul, mul_comm (‖a3ThetaTerm m₁ _ _ _‖)] using
        h2.mul_of_nonneg h1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    exact hprod.of_norm.mul_left (α q)
  have hstep1 : (∑ q, α q * (AffineKacMoody.affineThetaFunction a3Base m₁ (μ₁ q) τ η₁ *
      AffineKacMoody.affineThetaFunction a3Base m₂ (μ₂ q) τ η₂)) =
      ∑ q, ∑' p : A3LR × A3LR, F ((q, p.1), p.2) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 := summable_norm_a3ThetaTerm hm₁ (μ₁ q) τ η₁
    have h2 := summable_norm_a3ThetaTerm hm₂ (μ₂ q) τ η₂
    have hprod : Summable fun p : A3LR × A3LR ↦
        a3ThetaTerm m₁ (μ₁ q + m₁ • (p.1 : Fin 3 → ℚ)) τ η₁ *
          a3ThetaTerm m₂ (μ₂ q + m₂ • (p.2 : Fin 3 → ℚ)) τ η₂ :=
      ((h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
        fun p ↦ (norm_mul _ _).symm).of_norm
    rw [AffineKacMoody.affineThetaFunction_def, AffineKacMoody.affineThetaFunction_def]
    change α q * ((∑' γ₁, a3ThetaTerm m₁ _ τ η₁) * (∑' γ₂, a3ThetaTerm m₂ _ τ η₂)) = _
    rw [h1.of_norm.tsum_mul_tsum h2.of_norm hprod, ← tsum_mul_left, ← (Equiv.prodComm _ _).tsum_eq]
    rfl
  let eAssoc := Equiv.prodAssoc (A3Mod k) A3LR A3LR
  have hsum' : Summable (F ∘ eAssoc.symm) := by
    let g : A3Mod k → A3Mod k × (A3LR × A3LR) → ℂ :=
      fun q c ↦ if c.1 = q then F ((q, c.2.1), c.2.2) else 0
    have hg (q : A3Mod k) : Summable (g q) :=
      ((Prod.mk_right_injective q).summable_iff fun c hc ↦
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨c.2, Prod.ext h.symm rfl⟩ hc).mp
        ((hpair q).congr fun p ↦ by simp)
    exact (summable_sum fun q (_ : q ∈ Finset.univ) ↦ hg q).congr fun c ↦ by simp [g, eAssoc]
  rw [hstep1, ← eAssoc.symm.tsum_eq]
  change (∑ q, ∑' p, (F ∘ eAssoc.symm) (q, p)) = ∑' c, (F ∘ eAssoc.symm) c
  rw [hsum'.tsum_prod' hpair, tsum_fintype]

private lemma weylKac_single_w_product
    (w : a3RootPairing.weylGroup) (τ : UpperHalfPlane) (η : a3Base.support → ℂ)
    (c : (Fin 3 → ℚ) → ℂ) (hc_per : ∀ v γ, γ ∈ A3LR → c (v + (2 : ℤ) • γ) = c v) :
    AffineKacMoody.affineThetaFunction a3Base 4
        (w • TauCeti.weylVector a3RootPairing a3Base) τ η *
      (∑ q ∈ @Finset.univ _
          (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 2)),
        c ((Quotient.out q : A3WT) : Fin 3 → ℚ) *
          AffineKacMoody.affineThetaFunction a3Base 2 ((Quotient.out q : A3WT) : Fin 3 → ℚ) τ η) =
    ∑ ν ∈ @Finset.univ _
        (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 6)),
      (c (((Quotient.out ν : A3WT) : Fin 3 → ℚ) - w • TauCeti.weylVector a3RootPairing a3Base) *
        AffineKacMoody.affineThetaFunction a3Base 12
          ((3 : ℤ) • (w • TauCeti.weylVector a3RootPairing a3Base) -
            (2 : ℤ) • ((Quotient.out ν : A3WT) : Fin 3 → ℚ)) τ 0) *
      AffineKacMoody.affineThetaFunction a3Base 6 ((Quotient.out ν : A3WT) : Fin 3 → ℚ) τ η := by
  set ρw : Fin 3 → ℚ := w • TauCeti.weylVector a3RootPairing a3Base
  have hρw_wt : ρw ∈ A3WT :=
    AffineKacMoody.weylGroup_smul_mem_finiteWeightLattice a3Base w (by
      rw [a3Base_weylVector, mem_finiteWeightLattice_a3_iff]
      exact Or.inl ⟨![2, 1, 0], fun j ↦ by fin_cases j <;> simp⟩)
  let ρw_sub : A3WT := ⟨ρw, hρw_wt⟩
  let incl := AddSubgroup.inclusion longRootSublattice_a3_le_finiteWeightLattice
  let e₂ := weightLatticeQuotEquiv 2 (by omega)
  let e₆ := weightLatticeQuotEquiv 6 (by omega)
  let S : A3WT × A3LR ≃ A3WT × A3LR :=
    { toFun := fun p ↦ (p.1 + ρw_sub + (4 : ℤ) • incl p.2, p.2)
      invFun := fun p ↦ (p.1 - ρw_sub - (4 : ℤ) • incl p.2, p.2)
      left_inv := fun p ↦ by ext <;> simp; ring
      right_inv := fun p ↦ by ext <;> simp; ring }
  let T : (A3Mod 6 × A3LR) × A3LR ≃ (A3Mod 6 × A3LR) × A3LR :=
    { toFun := fun p ↦ (p.1, p.2 - p.1.2)
      invFun := fun p ↦ (p.1, p.1.2 + p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  let Φ := (e₂.prodCongr (Equiv.refl _)).trans
    (S.trans ((e₆.symm.prodCongr (Equiv.refl _)).trans T))
  rw [Finset.mul_sum]
  have hLHS : (∑ q ∈ @Finset.univ _
        (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 2)),
      AffineKacMoody.affineThetaFunction a3Base 4 ρw τ η *
        (c ((Quotient.out q : A3WT) : Fin 3 → ℚ) *
          AffineKacMoody.affineThetaFunction a3Base 2 ((Quotient.out q : A3WT) : Fin 3 → ℚ) τ η)) =
      ∑ q ∈ @Finset.univ _
        (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 2)),
      c ((Quotient.out q : A3WT) : Fin 3 → ℚ) *
        (AffineKacMoody.affineThetaFunction a3Base 4 ρw τ η *
          AffineKacMoody.affineThetaFunction a3Base 2 ((Quotient.out q : A3WT) : Fin 3 → ℚ) τ η) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRHS : (∑ ν ∈ @Finset.univ _
        (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 6)),
      (c (((Quotient.out ν : A3WT) : Fin 3 → ℚ) - ρw) *
        AffineKacMoody.affineThetaFunction a3Base 12
          ((3 : ℤ) • ρw - (2 : ℤ) • ((Quotient.out ν : A3WT) : Fin 3 → ℚ)) τ 0) *
      AffineKacMoody.affineThetaFunction a3Base 6 ((Quotient.out ν : A3WT) : Fin 3 → ℚ) τ η) =
      ∑ ν ∈ @Finset.univ _
        (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 6)),
      c (((Quotient.out ν : A3WT) : Fin 3 → ℚ) - ρw) *
        (AffineKacMoody.affineThetaFunction a3Base 12
          ((3 : ℤ) • ρw - (2 : ℤ) • ((Quotient.out ν : A3WT) : Fin 3 → ℚ)) τ 0 *
        AffineKacMoody.affineThetaFunction a3Base 6 ((Quotient.out ν : A3WT) : Fin 3 → ℚ) τ η) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLHS, hRHS,
    sum_quot_mul_theta_eq_tsum (by omega : (1 : ℤ) ≤ 2) (by omega) (by omega),
    sum_quot_mul_theta_eq_tsum (by omega : (1 : ℤ) ≤ 6) (by omega) (by omega),
    ← Φ.symm.tsum_eq]
  refine tsum_congr fun ⟨⟨ν, G⟩, h⟩ ↦ ?_
  set qγ := e₂.symm (e₆ (ν, G) - ρw_sub - (4 : ℤ) • incl (G + h))
  have hΦ : Φ.symm ((ν, G), h) = (qγ, G + h) := rfl
  have he₂_val : ((Quotient.out qγ.1 : A3WT) : Fin 3 → ℚ) + (2 : ℤ) • (qγ.2 : Fin 3 → ℚ) =
      ((Quotient.out ν : A3WT) : Fin 3 → ℚ) - ρw +
        (2 : ℤ) • (G : Fin 3 → ℚ) - (4 : ℤ) • (h : Fin 3 → ℚ) := by
    have h1 : ((e₂ qγ : A3WT) : Fin 3 → ℚ) =
        ((e₆ (ν, G) - ρw_sub - (4 : ℤ) • incl (G + h) : A3WT) : Fin 3 → ℚ) :=
      congrArg Subtype.val (e₂.apply_symm_apply _)
    have h2 : ((e₂ qγ : A3WT) : Fin 3 → ℚ) =
        ((Quotient.out qγ.1 : A3WT) : Fin 3 → ℚ) + (2 : ℤ) • (qγ.2 : Fin 3 → ℚ) := rfl
    have h3 : ((e₆ (ν, G) : A3WT) : Fin 3 → ℚ) =
        ((Quotient.out ν : A3WT) : Fin 3 → ℚ) + (6 : ℤ) • (G : Fin 3 → ℚ) := rfl
    rw [← h2, h1]
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, AddSubgroup.coe_add,
      ρw_sub, incl, AddSubgroup.coe_inclusion, h3]
    ext j; simp; ring
  have hc_eq : c ((Quotient.out qγ.1 : A3WT) : Fin 3 → ℚ) =
      c (((Quotient.out ν : A3WT) : Fin 3 → ℚ) - ρw) := by
    have hvec : ((Quotient.out qγ.1 : A3WT) : Fin 3 → ℚ) =
        (((Quotient.out ν : A3WT) : Fin 3 → ℚ) - ρw) +
          (2 : ℤ) • ((G : Fin 3 → ℚ) - (2 : ℤ) • (h : Fin 3 → ℚ) - (qγ.2 : Fin 3 → ℚ)) := by
      ext j; have hj := congrFun he₂_val j; simp at hj ⊢; linarith
    rw [hvec]; exact hc_per _ _ (sub_mem (sub_mem G.2 (zsmul_mem h.2 2)) qγ.2.2)
  rw [hΦ]; dsimp only; rw [hc_eq, a3ThetaTerm_four_mul_two]
  have hu : (ρw + (4 : ℤ) • ((G + h : A3LR) : Fin 3 → ℚ)) +
      (((Quotient.out qγ.1 : A3WT) : Fin 3 → ℚ) + (2 : ℤ) • (qγ.2 : Fin 3 → ℚ)) =
      ((Quotient.out ν : A3WT) : Fin 3 → ℚ) + (6 : ℤ) • (G : Fin 3 → ℚ) := by
    rw [he₂_val]; ext j; simp; ring
  have hv : (ρw + (4 : ℤ) • ((G + h : A3LR) : Fin 3 → ℚ)) -
      (2 : ℤ) • (((Quotient.out qγ.1 : A3WT) : Fin 3 → ℚ) + (2 : ℤ) • (qγ.2 : Fin 3 → ℚ)) =
      (3 : ℤ) • ρw - (2 : ℤ) • ((Quotient.out ν : A3WT) : Fin 3 → ℚ) +
        (12 : ℤ) • (h : Fin 3 → ℚ) := by
    rw [he₂_val]; ext j; simp; ring
  rw [hu, hv]

/-- Exact level-$(4, 2) \to (6, 12)$ Weyl–Kac theta-product identity for $A_3 \cong D_3$:
for any $2 D_3$-periodic function $c : \mathbb{Q}^3 \to \mathbb{C}$,
$$A_{\bar{\rho}, 4}(\tau, \eta)
  \sum_{q \in P_{\mathrm{wt}} / 2 D_3} c(q)\, \Theta_{q, 2}(\tau, \eta)
  = \sum_{\nu \in P_{\mathrm{wt}} / 6 D_3} K_c(\nu; \tau)\, \Theta_{\nu, 6}(\tau, \eta).$$ -/
theorem weylKacDenominator_mul_sum_level2_eq
    (τ : UpperHalfPlane) (η : a3Base.support → ℂ) (c : (Fin 3 → ℚ) → ℂ)
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v) :
    AffineKacMoody.weylKacDenominator a3Base τ η *
      (∑ q ∈ @Finset.univ _
          (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 2)),
        c ((Quotient.out q : AffineKacMoody.finiteWeightLattice a3Base) : Fin 3 → ℚ) *
          AffineKacMoody.affineThetaFunction a3Base 2
            ((Quotient.out q : AffineKacMoody.finiteWeightLattice a3Base) : Fin 3 → ℚ) τ η) =
    ∑ ν ∈ @Finset.univ _
        (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 6)),
      a3ThetaKernel c
          ((Quotient.out ν : AffineKacMoody.finiteWeightLattice a3Base) : Fin 3 → ℚ) τ *
        AffineKacMoody.affineThetaFunction a3Base 6
          ((Quotient.out ν : AffineKacMoody.finiteWeightLattice a3Base) : Fin 3 → ℚ) τ η := by
  rw [AffineKacMoody.weylKacDenominator_def, AffineKacMoody.weylKacAlternatingSum_def,
    a3Base_dualCoxeterNumber, Finset.sum_mul]
  simp_rw [mul_assoc, weylKac_single_w_product _ τ η c hc_per, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [a3ThetaKernel_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Translation invariance of `a3ThetaKernel c · τ` under $6 D_3$. -/
theorem a3ThetaKernel_add_six_longRoot {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v)
    (ν : Fin 3 → ℚ) {γ : Fin 3 → ℚ} (hγ : γ ∈ AffineKacMoody.longRootSublattice a3Base)
    (τ : UpperHalfPlane) :
    a3ThetaKernel c (ν + (6 : ℤ) • γ) τ = a3ThetaKernel c ν τ := by
  rw [a3ThetaKernel_def, a3ThetaKernel_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hc_eq : c ((ν + (6 : ℤ) • γ) - w • TauCeti.weylVector a3RootPairing a3Base) =
      c (ν - w • TauCeti.weylVector a3RootPairing a3Base) := by
    rw [show (ν + (6 : ℤ) • γ) - w • TauCeti.weylVector a3RootPairing a3Base =
        (ν - w • TauCeti.weylVector a3RootPairing a3Base) + (2 : ℤ) • ((3 : ℤ) • γ) by
      ext j; simp; ring]
    exact hc_per _ _ (zsmul_mem hγ 3)
  have hθ_eq : AffineKacMoody.affineThetaFunction a3Base 12
        ((3 : ℤ) • (w • TauCeti.weylVector a3RootPairing a3Base) - (2 : ℤ) • (ν + (6 : ℤ) • γ))
        τ 0 =
      AffineKacMoody.affineThetaFunction a3Base 12
        ((3 : ℤ) • (w • TauCeti.weylVector a3RootPairing a3Base) - (2 : ℤ) • ν) τ 0 := by
    rw [show (3 : ℤ) • (w • TauCeti.weylVector a3RootPairing a3Base) - (2 : ℤ) • (ν + (6 : ℤ) • γ) =
        ((3 : ℤ) • (w • TauCeti.weylVector a3RootPairing a3Base) - (2 : ℤ) • ν) +
          (12 : ℤ) • (-γ) by ext j; simp; ring]
    exact AffineKacMoody.affineThetaFunction_add_zsmul_longRoot a3Base 12 _ (neg_mem hγ) τ 0
  rw [hc_eq, hθ_eq]

/-- Congruence invariance of `a3ThetaKernel c · τ` modulo $6 D_3$. -/
theorem a3ThetaKernel_eq_of_sub_mem_six_longRoot {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v)
    {ν₁ ν₂ : Fin 3 → ℚ} (h : ν₁ - ν₂ ∈ (6 : ℤ) • AffineKacMoody.longRootSublattice a3Base)
    (τ : UpperHalfPlane) :
    a3ThetaKernel c ν₁ τ = a3ThetaKernel c ν₂ τ := by
  rw [AddSubgroup.mem_smul_pointwise_iff_exists] at h
  obtain ⟨γ, hγ, hEq⟩ := h
  rw [eq_add_of_sub_eq' hEq.symm]
  exact a3ThetaKernel_add_six_longRoot hc_per ν₂ hγ τ

/-- Weyl-group alternation of `a3ThetaKernel`:
$K_c(u \cdot \nu; \tau) = \det(u)\, K_c(\nu; \tau)$ for any $W(D_3)$-invariant $c$. -/
theorem a3ThetaKernel_weylGroup_smul {c : (Fin 3 → ℚ) → ℂ}
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (u : a3RootPairing.weylGroup) (ν : Fin 3 → ℚ) (τ : UpperHalfPlane) :
    a3ThetaKernel c (u • ν) τ =
      ((TauCeti.weylSign a3RootPairing a3Base u : ℤ) : ℂ) * a3ThetaKernel c ν τ := by
  let _ : Fintype a3RootPairing.weylGroup := AffineKacMoody.fintypeWeylGroup (P := a3RootPairing)
  rw [a3ThetaKernel_def, a3ThetaKernel_def, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun w ↦ ?_).symm
  simp only [Equiv.coe_mulLeft]
  have hsub : u • ν - (u * w) • TauCeti.weylVector a3RootPairing a3Base =
      u • (ν - w • TauCeti.weylVector a3RootPairing a3Base) := by
    rw [mul_smul]; exact (map_sub (u : a3RootPairing.Aut).weightEquiv _ _).symm
  have harg : (3 : ℤ) • ((u * w) • TauCeti.weylVector a3RootPairing a3Base) - (2 : ℤ) • (u • ν) =
      u • ((3 : ℤ) • (w • TauCeti.weylVector a3RootPairing a3Base) - (2 : ℤ) • ν) := by
    rw [mul_smul]
    change (3 : ℤ) • (u : a3RootPairing.Aut).weightEquiv _ -
        (2 : ℤ) • (u : a3RootPairing.Aut).weightEquiv _ =
      (u : a3RootPairing.Aut).weightEquiv _
    rw [map_sub, map_zsmul, map_zsmul]
  rw [hsub, hc_weyl u, harg, AffineKacMoody.affineThetaFunction_weylGroup_smul_zero, map_mul,
    Units.val_mul, Int.cast_mul]
  ring

/-- Affine reflection-wall vanishing of `a3ThetaKernel`: if an odd Weyl element fixes $\nu$
modulo $6 D_3$, then $K_c(\nu; \tau) = 0$. -/
theorem a3ThetaKernel_eq_zero_of_odd_fix {c : (Fin 3 → ℚ) → ℂ}
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    {ν : Fin 3 → ℚ} {u : a3RootPairing.weylGroup}
    (hsign : TauCeti.weylSign a3RootPairing a3Base u = -1)
    (hfix : u • ν - ν ∈ (6 : ℤ) • AffineKacMoody.longRootSublattice a3Base)
    (τ : UpperHalfPlane) :
    a3ThetaKernel c ν τ = 0 := by
  have h1 := a3ThetaKernel_eq_of_sub_mem_six_longRoot hc_per hfix τ
  rw [a3ThetaKernel_weylGroup_smul hc_weyl u ν τ, hsign] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
  exact (mul_eq_zero.mp (show (2 : ℂ) * a3ThetaKernel c ν τ = 0 by
    linear_combination h1.symm)).resolve_left two_ne_zero

/-! ### 3. Orbit Classification of $P_{\mathrm{wt}} / 6 D_3$, Alcove Uniqueness, and Coset Sums -/

/-- A weight $\mu \in P_{\mathrm{wt}}$ is strictly dominant at level $6$ if it lies in the open
level-6 fundamental alcove of $D_3$: $\mu_1 - \mu_2 \ge 1$, $\mu_0 - \mu_1 \ge 1$,
$\mu_1 + \mu_2 \ge 1$, and $\mu_0 + \mu_1 \le 5$. -/
def IsStrictlyDominantLevel6 (μ : Fin 3 → ℚ) : Prop :=
  μ ∈ AffineKacMoody.finiteWeightLattice a3Base ∧
  1 ≤ μ 1 - μ 2 ∧ 1 ≤ μ 0 - μ 1 ∧ 1 ≤ μ 1 + μ 2 ∧ μ 0 + μ 1 ≤ 5

private lemma d3SignedPerm_smul_add (g : D3SignedPerm) (x y : Fin 3 → ℚ) :
    g • (x + y) = g • x + g • y := by ext i; simp [mul_add]

private lemma d3SignedPerm_smul_zsmul (g : D3SignedPerm) (k : ℤ) (x : Fin 3 → ℚ) :
    g • (k • x) = k • (g • x) := by ext i; simp; ring

private lemma d3SignedPerm_mem_longRoot {γ : Fin 3 → ℚ} (hγ : γ ∈ A3LR) (g : D3SignedPerm) :
    g • γ ∈ A3LR := by
  rw [← a3WeylGroupEquiv_smul]
  exact AffineKacMoody.weylGroup_smul_mem_longRootSublattice a3Base (a3WeylGroupEquiv g) hγ

private lemma d3SignedPerm_preserves_int_parity {ν : Fin 3 → ℚ} {n : Fin 3 → ℤ}
    (hn : ∀ j, ν j = (n j : ℚ)) (g : D3SignedPerm) :
    ∃ m : Fin 3 → ℤ, (∀ j, (g • ν) j = (m j : ℚ)) ∧
      ((m 0 + m 1 + m 2) % 2 = (n 0 + n 1 + n 2) % 2) := by
  let m : Fin 3 → ℤ := fun j ↦ g.signs j * n (g.perm j)
  refine ⟨m, fun j ↦ by simp [m, hn], ?_⟩
  have hmod (j : Fin 3) : m j % 2 = n (g.perm j) % 2 := by
    simp only [m]; rcases g.signs_eq j with hs | hs <;> simp [hs]
  have hperm : n (g.perm 0) + n (g.perm 1) + n (g.perm 2) = n 0 + n 1 + n 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using
      Fintype.sum_equiv g.perm (fun i ↦ n (g.perm i)) n (fun _ ↦ rfl)
  have := hmod 0; have := hmod 1; have := hmod 2; omega

private lemma d3SignedPerm_preserves_half_parity {ν : Fin 3 → ℚ} {n : Fin 3 → ℤ}
    (hn : ∀ j, ν j = (n j : ℚ) + 1 / 2) (g : D3SignedPerm) :
    ∃ m : Fin 3 → ℤ, (∀ j, (g • ν) j = (m j : ℚ) + 1 / 2) ∧
      ((m 0 + m 1 + m 2) % 2 = (n 0 + n 1 + n 2) % 2) := by
  let m : Fin 3 → ℤ := fun j ↦ if g.signs j = 1 then n (g.perm j) else -n (g.perm j) - 1
  refine ⟨m, fun j ↦ ?_, ?_⟩
  · rcases g.signs_eq j with hs | hs
    · simp [m, hs, hn]
    · simp only [m, hs, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, D3SignedPerm.smul_apply, hn]
      push_cast; ring
  · have hperm : n (g.perm 0) + n (g.perm 1) + n (g.perm 2) = n 0 + n 1 + n 2 := by
      simpa [Fin.sum_univ_three, add_assoc] using
        Fintype.sum_equiv g.perm (fun i ↦ n (g.perm i)) n (fun _ ↦ rfl)
    rcases g.signs_eq 0 with h0 | h0 <;> rcases g.signs_eq 1 with h1 | h1 <;>
      rcases g.signs_eq 2 with h2 | h2
    all_goals
      have hp := g.signs_prod; simp only [h0, h1, h2] at hp
      first | (norm_num at hp; done) |
        (simp only [m, h0, h1, h2, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]; omega)

private lemma exists_sort_d3SignedPerm (x : Fin 3 → ℚ) :
    ∃ g : D3SignedPerm, (g • x) 1 ≤ (g • x) 0 ∧ |(g • x) 2| ≤ (g • x) 1 := by
  have hperm : ∃ a : Fin 6,
      |x (D3SignedPerm.fin6ToPerm a 1)| ≤ |x (D3SignedPerm.fin6ToPerm a 0)| ∧
      |x (D3SignedPerm.fin6ToPerm a 2)| ≤ |x (D3SignedPerm.fin6ToPerm a 1)| := by
    have hp := D3SignedPerm.fin6ToPerm_apply_eq
    by_cases h01 : |x 1| ≤ |x 0|
    · by_cases h12 : |x 2| ≤ |x 1|
      · exact ⟨0, by rw [hp.1]; exact ⟨h01, h12⟩⟩
      · by_cases h02 : |x 2| ≤ |x 0|
        · exact ⟨1, by rw [hp.2.1]; exact ⟨h02, le_of_not_ge h12⟩⟩
        · exact ⟨5, by rw [hp.2.2.2.2.2]; exact ⟨le_of_not_ge h02, h01⟩⟩
    · by_cases h02 : |x 2| ≤ |x 0|
      · exact ⟨2, by rw [hp.2.2.1]; exact ⟨le_of_not_ge h01, h02⟩⟩
      · by_cases h12 : |x 2| ≤ |x 1|
        · exact ⟨4, by rw [hp.2.2.2.2.1]; exact ⟨h12, le_of_not_ge h02⟩⟩
        · exact ⟨3, by rw [hp.2.2.2.1]; exact ⟨le_of_not_ge h12, le_of_not_ge h01⟩⟩
  obtain ⟨a, ha01, ha12⟩ := hperm
  let y : Fin 3 → ℚ := fun i ↦ x (D3SignedPerm.fin6ToPerm a i)
  have hb : ∃ b : Fin 4,
      0 ≤ (D3SignedPerm.fin4ToSigns b 0 : ℚ) * y 0 ∧
      0 ≤ (D3SignedPerm.fin4ToSigns b 1 : ℚ) * y 1 := by
    by_cases hy0 : 0 ≤ y 0 <;> by_cases hy1 : 0 ≤ y 1
    · exact ⟨0, by simp [hy0, hy1]⟩
    · exact ⟨1, by simp [hy0]; linarith⟩
    · exact ⟨2, by simp [hy1]; linarith⟩
    · exact ⟨3, by simp; constructor <;> linarith⟩
  obtain ⟨b, hb0, hb1⟩ := hb
  let g := D3SignedPerm.ofFin6Fin4 (a, b)
  have habs_g (i : Fin 3) : |(g • x) i| = |y i| := by
    simp only [g, D3SignedPerm.smul_apply, D3SignedPerm.ofFin6Fin4_signs,
      D3SignedPerm.ofFin6Fin4_perm, abs_mul]
    rcases (D3SignedPerm.ofFin6Fin4 (a, b)).signs_eq i with hs | hs <;>
      simp only [D3SignedPerm.ofFin6Fin4_signs] at hs <;> simp [hs, y]
  have hg0 : 0 ≤ (g • x) 0 := by simpa [g, y] using hb0
  have hg1 : 0 ≤ (g • x) 1 := by simpa [g, y] using hb1
  refine ⟨g, ?_, ?_⟩
  · rw [← abs_of_nonneg hg0, ← abs_of_nonneg hg1, habs_g 0, habs_g 1]; exact ha01
  · rw [← abs_of_nonneg hg1, habs_g 1, habs_g 2]; exact ha12

/-- Every finite weight $\nu \in P_{\mathrm{wt}}$ either lies on an affine reflection wall
(fixed modulo $6 D_3$ by an odd Weyl element) or is $W(D_3) \ltimes 6 D_3$-equivalent to a
strictly dominant level-6 weight. -/
theorem exists_wall_or_strictlyDominantLevel6 {ν : Fin 3 → ℚ}
    (hν : ν ∈ AffineKacMoody.finiteWeightLattice a3Base) :
    (∃ u : a3RootPairing.weylGroup,
      TauCeti.weylSign a3RootPairing a3Base u = -1 ∧
      u • ν - ν ∈ (6 : ℤ) • AffineKacMoody.longRootSublattice a3Base) ∨
    (∃ (w : a3RootPairing.weylGroup) (μ : Fin 3 → ℚ),
      IsStrictlyDominantLevel6 μ ∧
      w • ν - μ ∈ (6 : ℤ) • AffineKacMoody.longRootSublattice a3Base) := by
  have h2ν : ∃ m : Fin 3 → ℤ, ∀ j, 2 * ν j = (m j : ℚ) := by
    rcases (mem_finiteWeightLattice_a3_iff ν).mp hν with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨fun j ↦ 2 * n j, fun j ↦ by rw [hn j]; push_cast; ring⟩
    · exact ⟨fun j ↦ 2 * n j + 1, fun j ↦ by rw [hn j]; push_cast; ring⟩
  obtain ⟨m, hm⟩ := h2ν
  let k : Fin 3 → ℤ := fun j ↦ (m j + 6) / 12
  let x : Fin 3 → ℚ := fun j ↦ ν j - 6 * (k j : ℚ)
  have hx_bound (j : Fin 3) : -3 ≤ x j ∧ x j ≤ 3 := by
    have hdiv : m j + 6 = 12 * k j + (m j + 6) % 12 := by simp only [k]; omega
    have hq : 2 * x j = (((m j + 6) % 12 - 6 : ℤ) : ℚ) := by
      have hc : ((m j + 6 : ℤ) : ℚ) = ((12 * k j + (m j + 6) % 12 : ℤ) : ℚ) := congrArg _ hdiv
      simp only [x]; push_cast at hc ⊢; linarith [hm j, hc]
    have hlo : (-6 : ℚ) ≤ (((m j + 6) % 12 - 6 : ℤ) : ℚ) := by
      exact_mod_cast (by omega : -6 ≤ (m j + 6) % 12 - 6)
    have hhi : (((m j + 6) % 12 - 6 : ℤ) : ℚ) ≤ 6 := by
      exact_mod_cast (by omega : (m j + 6) % 12 - 6 ≤ 6)
    constructor <;> linarith
  obtain ⟨g, hg01, hg12⟩ := exists_sort_d3SignedPerm x
  have hgx_bound (j : Fin 3) : -3 ≤ (g • x) j ∧ (g • x) j ≤ 3 := by
    rcases hx_bound (g.perm j) with ⟨hlo, hhi⟩
    rcases g.signs_eq j with hs | hs
    · simp only [D3SignedPerm.smul_apply, hs, Int.cast_one, one_mul]; exact ⟨hlo, hhi⟩
    · simp only [D3SignedPerm.smul_apply, hs, Int.cast_neg, Int.cast_one, neg_one_mul]
      constructor <;> linarith
  have hclosed : ∃ (g' : D3SignedPerm) (y : Fin 3 → ℚ),
      y 1 ≤ y 0 ∧ |y 2| ≤ y 1 ∧ y 0 + y 1 ≤ 6 ∧ g' • ν - y ∈ (6 : ℤ) • A3LR := by
    rcases Int.even_or_odd (k 0 + k 1 + k 2) with hk | hk
    · refine ⟨g, g • x, hg01, hg12, by linarith [(hgx_bound 0).2, (hgx_bound 1).2], ?_⟩
      rw [AddSubgroup.mem_smul_pointwise_iff_exists]
      refine ⟨g • (fun j ↦ (k j : ℚ)), d3SignedPerm_mem_longRoot
        ((mem_longRootSublattice_a3_iff _).mpr ⟨k, fun _ ↦ rfl, hk⟩) g, ?_⟩
      ext j; simp only [Pi.smul_apply, zsmul_eq_mul, Pi.sub_apply, D3SignedPerm.smul_apply, x]; ring
    · let flip02 : D3SignedPerm := D3SignedPerm.ofFin6Fin4 (0, 2)
      let y : Fin 3 → ℚ := ![6 - (g • x) 0, (g • x) 1, -(g • x) 2]
      have hflip (v : Fin 3 → ℚ) : flip02 • v = ![-v 0, v 1, -v 2] := by
        ext j; fin_cases j <;> simp [flip02]
      refine ⟨flip02.comp g, y,
        by change (g • x) 1 ≤ 6 - (g • x) 0; linarith [(hgx_bound 0).2, (hgx_bound 1).2],
        by change |-(g • x) 2| ≤ (g • x) 1; rwa [abs_neg],
        by change 6 - (g • x) 0 + (g • x) 1 ≤ 6; linarith [hg01], ?_⟩
      have hev_shift : (flip02.comp g) • (fun j ↦ (k j : ℚ)) - ![1, 0, 0] ∈ A3LR := by
        obtain ⟨mk, hmk, hmkpar⟩ :=
          d3SignedPerm_preserves_int_parity (ν := fun j ↦ (k j : ℚ)) (n := k) (fun _ ↦ rfl)
            (flip02.comp g)
        obtain ⟨t, ht⟩ := hk
        rw [mem_longRootSublattice_a3_iff]
        refine ⟨fun j ↦ mk j - (![1, 0, 0] : Fin 3 → ℤ) j,
          fun j ↦ by simp only [Pi.sub_apply, hmk j]; fin_cases j <;> simp,
          ⟨(mk 0 - 1 + mk 1 + mk 2) / 2, by simp; omega⟩⟩
      rw [AddSubgroup.mem_smul_pointwise_iff_exists]
      refine ⟨(flip02.comp g) • (fun j ↦ (k j : ℚ)) - ![1, 0, 0], hev_shift, ?_⟩
      rw [show ν = x + (6 : ℤ) • (fun j ↦ (k j : ℚ)) by ext i; simp [x],
        d3SignedPerm_smul_add, d3SignedPerm_smul_zsmul]
      simp_rw [D3SignedPerm.comp_smul, hflip]
      ext j; fin_cases j <;> simp [y]; ring
  obtain ⟨g', y, hy01, hy12, hysum, hsub⟩ := hclosed
  set w : a3RootPairing.weylGroup := a3WeylGroupEquiv g'
  have hw_sub : w • ν - y ∈ (6 : ℤ) • A3LR := by rwa [a3WeylGroupEquiv_smul]
  have hy_wt : y ∈ A3WT := by
    rw [AddSubgroup.mem_smul_pointwise_iff_exists] at hw_sub
    obtain ⟨γ, hγ, hEq⟩ := hw_sub
    rw [show y = w • ν - (6 : ℤ) • γ by ext j; have := congrFun hEq j; simp at this ⊢; linarith]
    exact sub_mem (AffineKacMoody.weylGroup_smul_mem_finiteWeightLattice a3Base w hν)
      (zsmul_mem (longRootSublattice_a3_le_finiteWeightLattice hγ) 6)
  have hconj (r : D3SignedPerm) (hr : r.sign = -1) (hrfix : r • y - y ∈ (6 : ℤ) • A3LR) :
      ∃ u : a3RootPairing.weylGroup,
        TauCeti.weylSign a3RootPairing a3Base u = -1 ∧ u • ν - ν ∈ (6 : ℤ) • A3LR := by
    refine ⟨w⁻¹ * a3WeylGroupEquiv r * w, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv]
      simp_rw [weylSign_a3WeylGroupEquiv]
      rw [hr]
      rcases Int.units_eq_one_or (TauCeti.weylSign a3RootPairing a3Base w) with h | h <;>
        rw [h] <;> decide
    · rw [AddSubgroup.mem_smul_pointwise_iff_exists] at hw_sub hrfix ⊢
      obtain ⟨γ₁, hγ₁, hEq₁⟩ := hw_sub; obtain ⟨γ₂, hγ₂, hEq₂⟩ := hrfix
      refine ⟨w⁻¹ • (a3WeylGroupEquiv r • γ₁ + γ₂ - γ₁),
        AffineKacMoody.weylGroup_smul_mem_longRootSublattice a3Base w⁻¹
          (sub_mem (add_mem (AffineKacMoody.weylGroup_smul_mem_longRootSublattice a3Base _ hγ₁) hγ₂)
            hγ₁), ?_⟩
      have hstep : (6 : ℤ) • (a3WeylGroupEquiv r • γ₁ + γ₂ - γ₁) =
          (a3WeylGroupEquiv r * w) • ν - w • ν := by
        have h1 : w • ν = y + (6 : ℤ) • γ₁ := eq_add_of_sub_eq' hEq₁.symm
        have h2 : (a3WeylGroupEquiv r * w) • ν =
            r • y + (6 : ℤ) • (a3WeylGroupEquiv r • γ₁) := by
          rw [mul_smul, h1]
          change (a3WeylGroupEquiv r : a3RootPairing.Aut).weightEquiv _ = _
          rw [map_add, map_zsmul]
          change a3WeylGroupEquiv r • y + (6 : ℤ) • (a3WeylGroupEquiv r • γ₁) = _
          rw [a3WeylGroupEquiv_smul]
        rw [h2, h1, smul_sub, smul_add, hEq₂]; abel
      have hleft : (6 : ℤ) • (w⁻¹ • (a3WeylGroupEquiv r • γ₁ + γ₂ - γ₁)) =
          w⁻¹ • ((6 : ℤ) • (a3WeylGroupEquiv r • γ₁ + γ₂ - γ₁)) := by
        change _ = (w⁻¹ : a3RootPairing.Aut).weightEquiv _; rw [map_zsmul]; rfl
      rw [hleft, hstep]
      change (w⁻¹ : a3RootPairing.Aut).weightEquiv _ = _
      rw [map_sub]
      change w⁻¹ • ((a3WeylGroupEquiv r * w) • ν) - w⁻¹ • (w • ν) = _
      rw [inv_smul_smul, ← mul_smul, mul_assoc]
  by_cases h1 : y 1 = y 2
  · left; refine hconj (D3SignedPerm.ofFin6Fin4 (1, 0))
      (by rw [D3SignedPerm.sign_def, D3SignedPerm.ofFin6Fin4_perm]; decide) ?_
    rw [show D3SignedPerm.ofFin6Fin4 (1, 0) • y - y = 0 by
      ext j; match j with
      | 0 => simp [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
      | 1 => simp [h1]
      | 2 => simp [h1]]
    exact zero_mem _
  · by_cases h2 : y 0 = y 1
    · left; refine hconj (D3SignedPerm.ofFin6Fin4 (2, 0))
        (by rw [D3SignedPerm.sign_def, D3SignedPerm.ofFin6Fin4_perm]; decide) ?_
      rw [show D3SignedPerm.ofFin6Fin4 (2, 0) • y - y = 0 by
        ext j; match j with
        | 0 => simp [h2]
        | 1 => simp [h2]
        | 2 => simp [show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]]
      exact zero_mem _
    · by_cases h3 : y 1 = -y 2
      · left; refine hconj (D3SignedPerm.ofFin6Fin4 (1, 1))
          (by rw [D3SignedPerm.sign_def, D3SignedPerm.ofFin6Fin4_perm]; decide) ?_
        rw [show D3SignedPerm.ofFin6Fin4 (1, 1) • y - y = 0 by
          ext j; match j with
          | 0 => simp [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide]
          | 1 => simp [h3]
          | 2 => simp [h3]]
        exact zero_mem _
      · by_cases h4 : y 0 + y 1 = 6
        · left; refine hconj (D3SignedPerm.ofFin6Fin4 (2, 3))
            (by rw [D3SignedPerm.sign_def, D3SignedPerm.ofFin6Fin4_perm]; decide) ?_
          rw [AddSubgroup.mem_smul_pointwise_iff_exists]
          refine ⟨![-1, -1, 0], (mem_longRootSublattice_a3_iff _).mpr
            ⟨![-1, -1, 0], fun j ↦ by fin_cases j <;> simp, by simp⟩, ?_⟩
          ext j; match j with
          | 0 => simp; linarith
          | 1 => simp; linarith
          | 2 => simp [show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
        · right
          have hy_int : (∃ z : ℤ, y 1 - y 2 = z) ∧ (∃ z : ℤ, y 0 - y 1 = z) ∧
              (∃ z : ℤ, y 1 + y 2 = z) ∧ (∃ z : ℤ, y 0 + y 1 = z) := by
            rcases (mem_finiteWeightLattice_a3_iff y).mp hy_wt with ⟨n, hn⟩ | ⟨n, hn⟩
            · exact ⟨⟨n 1 - n 2, by simp [hn]⟩, ⟨n 0 - n 1, by simp [hn]⟩,
                ⟨n 1 + n 2, by simp [hn]⟩, ⟨n 0 + n 1, by simp [hn]⟩⟩
            · exact ⟨⟨n 1 - n 2, by simp [hn]⟩, ⟨n 0 - n 1, by simp [hn]⟩,
                ⟨n 1 + n 2 + 1, by simp [hn]; ring⟩, ⟨n 0 + n 1 + 1, by simp [hn]; ring⟩⟩
          have hy12_le : y 2 ≤ y 1 := (le_abs_self (y 2)).trans hy12
          have hy12_ge : -y 2 ≤ y 1 := (neg_le_abs (y 2)).trans hy12
          have hpos_ge_one (q : ℚ) (hz : ∃ z : ℤ, q = z) (hp : 0 < q) : 1 ≤ q := by
            obtain ⟨z, rfl⟩ := hz; have : (0 : ℤ) < z := by exact_mod_cast hp
            exact_mod_cast (show (1 : ℤ) ≤ z by omega)
          refine ⟨w, y, ⟨hy_wt,
            hpos_ge_one _ hy_int.1 (lt_of_le_of_ne (by linarith) fun h0 ↦ h1 (by linarith)),
            hpos_ge_one _ hy_int.2.1 (lt_of_le_of_ne (by linarith) fun h0 ↦ h2 (by linarith)),
            hpos_ge_one _ hy_int.2.2.1
              (lt_of_le_of_ne (by linarith) fun h0 ↦ h3 (by linarith)), ?_⟩,
            hw_sub⟩
          obtain ⟨z, hz⟩ := hy_int.2.2.2
          have : z < 6 := by
            exact_mod_cast (show (z : ℚ) < 6 by rw [← hz]; exact lt_of_le_of_ne hysum h4)
          rw [hz]; exact_mod_cast (show z ≤ 5 by omega)

/-- Alcove uniqueness at level 6 for $A_3 \cong D_3$: distinct strictly dominant level-6 weights
lie in disjoint $W(D_3) \ltimes 6 D_3$-orbits, and each has trivial stabilizer. -/
theorem alcove_unique_level6 {μ₁ μ₂ : Fin 3 → ℚ}
    (h₁ : IsStrictlyDominantLevel6 μ₁) (h₂ : IsStrictlyDominantLevel6 μ₂)
    {w : a3RootPairing.weylGroup} {γ : Fin 3 → ℚ}
    (hγ : γ ∈ AffineKacMoody.longRootSublattice a3Base)
    (hEq : w • μ₁ + (6 : ℤ) • γ = μ₂) :
    μ₁ = μ₂ ∧ w = 1 ∧ γ = 0 := by
  obtain ⟨g, rfl⟩ := a3WeylGroupEquiv.surjective w
  rw [a3WeylGroupEquiv_smul] at hEq
  obtain ⟨n, hn, hev⟩ := (mem_longRootSublattice_a3_iff γ).mp hγ
  have hbound (μ : Fin 3 → ℚ) (hμ : IsStrictlyDominantLevel6 μ) :
      1 ≤ μ 1 ∧ μ 1 ≤ 2 ∧ 2 ≤ μ 0 ∧ μ 0 ≤ 4 ∧ |μ 2| ≤ μ 1 - 1 ∧ |μ 2| ≤ 1 := by
    rcases hμ with ⟨_, h12, h01, h12p, h01s⟩
    have hc1 : |μ 2| ≤ μ 1 - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, hc1, by linarith⟩
  have hb₁ := hbound μ₁ h₁; have hb₂ := hbound μ₂ h₂
  have hcoord (j : Fin 3) : (g • μ₁) j + 6 * (n j : ℚ) = μ₂ j := by
    simpa [hn j] using congrFun hEq j
  have hμ₁_abs (i : Fin 3) : |μ₁ i| ≤ 4 := by
    match i with
    | 0 => rw [abs_of_nonneg (by linarith [hb₁.2.2.1])]; exact hb₁.2.2.2.1
    | 1 => rw [abs_of_nonneg (by linarith [hb₁.1])]; linarith [hb₁.2.1]
    | 2 => linarith [hb₁.2.2.2.2.2]
  have hgx_abs (j : Fin 3) : |(g • μ₁) j| ≤ 4 := by
    change |(g.signs j : ℚ) * μ₁ (g.perm j)| ≤ 4
    rw [abs_mul]; rcases g.signs_eq j with hs | hs <;> simp [hs, hμ₁_abs]
  have hn2 : n 2 = 0 := by
    have h6 : |(6 : ℚ) * (n 2 : ℚ)| ≤ 5 := by
      rw [show (6 : ℚ) * (n 2 : ℚ) = μ₂ 2 - (g • μ₁) 2 by linarith [hcoord 2]]
      exact (abs_sub _ _).trans (by linarith [hb₂.2.2.2.2.2, hgx_abs 2])
    have hz1 : (-5 : ℤ) ≤ 6 * n 2 := by exact_mod_cast (abs_le.mp h6).1
    have hz2 : (6 : ℤ) * n 2 ≤ 5 := by exact_mod_cast (abs_le.mp h6).2
    omega
  have hn1 : n 1 = 0 := by
    have hz_lo : (-3 : ℤ) ≤ 6 * n 1 := by
      exact_mod_cast (show (-3 : ℚ) ≤ 6 * (n 1 : ℚ) by
        linarith [(abs_le.mp (hgx_abs 1)).2, hcoord 1, hb₂.1])
    have hz_hi : (6 : ℤ) * n 1 ≤ 6 := by
      exact_mod_cast (show (6 : ℚ) * (n 1 : ℚ) ≤ 6 by
        linarith [(abs_le.mp (hgx_abs 1)).1, hcoord 1, hb₂.2.1])
    rcases (show n 1 = 0 ∨ n 1 = 1 by omega) with h0 | h1
    · exact h0
    · exfalso
      have hg1 : (g • μ₁) 1 = -4 ∧ μ₂ 1 = 2 := by
        have hc1 : (g • μ₁) 1 + 6 = μ₂ 1 := by simpa [h1] using hcoord 1
        constructor <;> linarith [(abs_le.mp (hgx_abs 1)).1, hb₂.2.1]
      have hμ₂0 : μ₂ 0 = 3 := by linarith [h₂.2.2.1, h₂.2.2.2.2, hg1.2]
      have habs1 : |(g • μ₁) 1| = |μ₁ (g.perm 1)| := by
        change |(g.signs 1 : ℚ) * μ₁ (g.perm 1)| = _
        rw [abs_mul]; rcases g.signs_eq 1 with hs | hs <;> simp [hs]
      have hp1 : g.perm 1 = 0 := by
        by_contra hne
        have hle2 : |μ₁ (g.perm 1)| ≤ 2 := by
          rcases (show g.perm 1 = 1 ∨ g.perm 1 = 2 by have := (g.perm 1).isLt; omega) with h | h <;>
            rw [h]
          · rw [abs_of_nonneg (by linarith [hb₁.1])]; exact hb₁.2.1
          · linarith [hb₁.2.2.2.2.2]
        rw [hg1.1] at habs1; norm_num at habs1; linarith
      have hμ₁0 : μ₁ 0 = 4 := by
        rw [hp1, hg1.1] at habs1; norm_num at habs1
        rw [abs_of_nonneg (by linarith [hb₁.2.2.1])] at habs1; linarith
      have hμ₁1 : μ₁ 1 = 1 := by linarith [hb₁.1, h₁.2.2.2.2, hμ₁0]
      have hμ₁2 : μ₁ 2 = 0 := abs_nonpos_iff.mp (by linarith [hb₁.2.2.2.2.1, hμ₁1])
      have hp0 : g.perm 0 ≠ 0 := fun h ↦
        (show (0 : Fin 3) ≠ 1 by decide) (g.perm.injective (h.trans hp1.symm))
      have hg0_abs : |(g • μ₁) 0| ≤ 1 := by
        change |(g.signs 0 : ℚ) * μ₁ (g.perm 0)| ≤ 1
        rw [abs_mul, show |(g.signs 0 : ℚ)| = 1 by rcases g.signs_eq 0 with hs | hs <;> simp [hs],
          one_mul]
        rcases (show g.perm 0 = 1 ∨ g.perm 0 = 2 by have := (g.perm 0).isLt; omega) with h | h <;>
          rw [h] <;> simp [hμ₁1, hμ₁2]
      have hz0_lo : (2 : ℤ) ≤ 6 * n 0 := by
        exact_mod_cast (show (2 : ℚ) ≤ 6 * (n 0 : ℚ) by
          linarith [(abs_le.mp hg0_abs).2, hcoord 0, hμ₂0])
      have hz0_hi : (6 : ℤ) * n 0 ≤ 4 := by
        exact_mod_cast (show (6 : ℚ) * (n 0 : ℚ) ≤ 4 by
          linarith [(abs_le.mp hg0_abs).1, hcoord 0, hμ₂0])
      omega
  have hn0 : n 0 = 0 := by
    have hev0 : Even (n 0) := by simpa [hn1, hn2] using hev
    have h6 : |(6 : ℚ) * (n 0 : ℚ)| ≤ 8 := by
      rw [show (6 : ℚ) * (n 0 : ℚ) = μ₂ 0 - (g • μ₁) 0 by linarith [hcoord 0]]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by linarith [hb₂.2.2.1])]; linarith [hb₂.2.2.2.1, hgx_abs 0]
    have hz1 : (-8 : ℤ) ≤ 6 * n 0 := by exact_mod_cast (abs_le.mp h6).1
    have hz2 : (6 : ℤ) * n 0 ≤ 8 := by exact_mod_cast (abs_le.mp h6).2
    obtain ⟨t, ht⟩ := hev0; omega
  have hγ0 : γ = 0 := by ext j; rw [hn j]; fin_cases j <;> simp [hn0, hn1, hn2]
  have hgm : g • μ₁ = μ₂ := by simpa [hγ0] using hEq
  have habs_eq (j : Fin 3) : |μ₁ (g.perm j)| = |μ₂ j| := by
    have := congrArg abs (congrFun hgm j); simp only [D3SignedPerm.smul_apply, abs_mul] at this
    rcases g.signs_eq j with hs | hs <;> simpa [hs] using this
  have hstrict (μ : Fin 3 → ℚ) (hμ : IsStrictlyDominantLevel6 μ) :
      |μ 2| < |μ 1| ∧ |μ 1| < |μ 0| := by
    have hb := hbound μ hμ
    rw [abs_of_nonneg (a := μ 1) (by linarith [hb.1]),
      abs_of_nonneg (a := μ 0) (by linarith [hb.2.2.1])]
    exact ⟨by linarith [hb.2.2.2.2.1], by linarith [hμ.2.2.1]⟩
  have hs₁ := hstrict μ₁ h₁; have hs₂ := hstrict μ₂ h₂
  have hp0 : g.perm 0 = 0 := by
    by_contra hne
    have hlt : |μ₁ (g.perm 0)| < |μ₁ 0| := by
      rcases (show g.perm 0 = 1 ∨ g.perm 0 = 2 by have := (g.perm 0).isLt; omega) with h | h <;>
        rw [h] <;> linarith [hs₁.1, hs₁.2]
    have hmax (j : Fin 3) : |μ₂ j| ≤ |μ₂ 0| := by
      match j with | 0 => exact le_rfl | 1 => exact hs₂.2.le | 2 => linarith [hs₂.1, hs₂.2]
    have hle := hmax (g.perm.symm 0)
    rw [← habs_eq (g.perm.symm 0), g.perm.apply_symm_apply, ← habs_eq 0] at hle; linarith
  have hp1 : g.perm 1 = 1 := by
    by_contra hne
    have hp1_ne0 : g.perm 1 ≠ 0 := fun h ↦
      (show (1 : Fin 3) ≠ 0 by decide) (g.perm.injective (h.trans hp0.symm))
    have hp1_2 : g.perm 1 = 2 := by have := (g.perm 1).isLt; omega
    have hp2_1 : g.perm 2 = 1 := by
      have hne0 : g.perm 2 ≠ 0 := fun h ↦
        (show (2 : Fin 3) ≠ 0 by decide) (g.perm.injective (h.trans hp0.symm))
      have hne2 : g.perm 2 ≠ 2 := fun h ↦
        (show (2 : Fin 3) ≠ 1 by decide) (g.perm.injective (h.trans hp1_2.symm))
      have := (g.perm 2).isLt; omega
    have h1' := habs_eq 1; rw [hp1_2] at h1'; have h2' := habs_eq 2; rw [hp2_1] at h2'
    linarith [hs₁.1, hs₂.1]
  have hp2 : g.perm 2 = 2 := by
    have hne0 : g.perm 2 ≠ 0 := fun h ↦
      (show (2 : Fin 3) ≠ 0 by decide) (g.perm.injective (h.trans hp0.symm))
    have hne1 : g.perm 2 ≠ 1 := fun h ↦
      (show (2 : Fin 3) ≠ 1 by decide) (g.perm.injective (h.trans hp1.symm))
    have := (g.perm 2).isLt; omega
  have hsign0 : g.signs 0 = 1 := by
    rcases g.signs_eq 0 with hs | hs
    · exact hs
    · exfalso; have := congrFun hgm 0
      simp only [D3SignedPerm.smul_apply, hs, hp0, Int.cast_neg, Int.cast_one, neg_one_mul] at this
      linarith [hb₁.2.2.1, hb₂.2.2.1]
  have hsign1 : g.signs 1 = 1 := by
    rcases g.signs_eq 1 with hs | hs
    · exact hs
    · exfalso; have := congrFun hgm 1
      simp only [D3SignedPerm.smul_apply, hs, hp1, Int.cast_neg, Int.cast_one, neg_one_mul] at this
      linarith [hb₁.1, hb₂.1]
  have hsign2 : g.signs 2 = 1 := by have := g.signs_prod; rw [hsign0, hsign1] at this; linarith
  have hg1 : g = D3SignedPerm.one := by
    ext i
    · match i with | 0 => simp [hp0] | 1 => simp [hp1] | 2 => simp [hp2]
    · match i with | 0 => simp [hsign0] | 1 => simp [hsign1] | 2 => simp [hsign2]
  have hw1 : a3WeylGroupEquiv g = 1 :=
    RootPairing.weylGroup.ext fun v ↦ by rw [a3WeylGroupEquiv_smul, hg1]; simp
  exact ⟨by simpa [hg1] using hgm, hw1, hγ0⟩

private lemma sum_level6_eq_sum_weylKacAlternatingSum
    (τ : UpperHalfPlane) (η : a3Base.support → ℂ) (c : (Fin 3 → ℚ) → ℂ)
    (hc_per : ∀ v γ, γ ∈ A3LR → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (S : Finset (Fin 3 → ℚ)) (hS_dom : ∀ μ ∈ S, IsStrictlyDominantLevel6 μ)
    (hS_cover : ∀ ν ∈ A3WT, a3ThetaKernel c ν τ ≠ 0 →
      ∃ (w : a3RootPairing.weylGroup) (μ : Fin 3 → ℚ), μ ∈ S ∧ w • ν - μ ∈ (6 : ℤ) • A3LR) :
    ∑ ν ∈ @Finset.univ _
        (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 6)),
      a3ThetaKernel c ((Quotient.out ν : A3WT) : Fin 3 → ℚ) τ *
        AffineKacMoody.affineThetaFunction a3Base 6 ((Quotient.out ν : A3WT) : Fin 3 → ℚ) τ η =
    ∑ μ ∈ S, a3ThetaKernel c μ τ * AffineKacMoody.weylKacAlternatingSum a3Base 6 μ τ η := by
  classical
  let _ : Fintype a3RootPairing.weylGroup := AffineKacMoody.fintypeWeylGroup (P := a3RootPairing)
  let _ : Fintype (A3Mod 6) :=
    AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 6)
  let orbitMap : (μ : S) × a3RootPairing.weylGroup → A3Mod 6 := fun p ↦
    QuotientAddGroup.mk
      ⟨p.2 • p.1.1, AffineKacMoody.weylGroup_smul_mem_finiteWeightLattice a3Base p.2
        (hS_dom p.1.1 p.1.2).1⟩
  have hinj : Function.Injective orbitMap := by
    rintro ⟨⟨μ₁, hμ₁⟩, w₁⟩ ⟨⟨μ₂, hμ₂⟩, w₂⟩ h
    dsimp only [orbitMap] at h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
      AddSubgroup.mem_smul_pointwise_iff_exists] at h
    obtain ⟨γ, hγ, hEq⟩ := h
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at hEq
    have hact : (w₁⁻¹ * w₂) • μ₂ + (6 : ℤ) • (w₁⁻¹ • (-γ)) = μ₁ := by
      have h1 : w₂ • μ₂ + (6 : ℤ) • (-γ) = w₁ • μ₁ := by
        ext j; have := congrFun hEq j; simp at this ⊢; linarith
      have h2 := congrArg (w₁⁻¹ • ·) h1; rw [inv_smul_smul] at h2; rw [← h2]
      change (w₁⁻¹ * w₂) • μ₂ + (6 : ℤ) • (w₁⁻¹ • (-γ)) =
        (w₁⁻¹ : a3RootPairing.Aut).weightEquiv (w₂ • μ₂ + (6 : ℤ) • (-γ))
      rw [map_add, map_zsmul, mul_smul]; rfl
    have huniq := alcove_unique_level6 (hS_dom μ₂ hμ₂) (hS_dom μ₁ hμ₁)
      (AffineKacMoody.weylGroup_smul_mem_longRootSublattice a3Base w₁⁻¹ (neg_mem hγ)) hact
    have hμ : μ₁ = μ₂ := huniq.1.symm
    have hw : w₁ = w₂ := by simpa using (congrArg (w₁ * ·) huniq.2.1).symm
    subst hμ; subst hw; rfl
  let img := Finset.univ.image orbitMap
  have hzero : ∀ q ∈ Finset.univ, q ∉ img →
      a3ThetaKernel c ((Quotient.out q : A3WT) : Fin 3 → ℚ) τ *
        AffineKacMoody.affineThetaFunction a3Base 6
          ((Quotient.out q : A3WT) : Fin 3 → ℚ) τ η = 0 := by
    intro q _ hq; by_contra hne
    obtain ⟨w, μ, hμS, hsub⟩ := hS_cover _ (Quotient.out q).2 (left_ne_zero_of_mul hne)
    apply hq; refine Finset.mem_image.mpr ⟨⟨⟨μ, hμS⟩, w⁻¹⟩, Finset.mem_univ _, ?_⟩
    rw [← Quotient.out_eq q]; dsimp only [orbitMap]
    rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
      AddSubgroup.mem_smul_pointwise_iff_exists]
    rw [AddSubgroup.mem_smul_pointwise_iff_exists] at hsub
    obtain ⟨γ, hγ, hEq⟩ := hsub
    refine ⟨w⁻¹ • γ, AffineKacMoody.weylGroup_smul_mem_longRootSublattice a3Base w⁻¹ hγ, ?_⟩
    have h1 : (6 : ℤ) • (w⁻¹ • γ) = w⁻¹ • ((6 : ℤ) • γ) := by
      change _ = (w⁻¹ : a3RootPairing.Aut).weightEquiv _; rw [map_zsmul]; rfl
    rw [h1, hEq]
    change (w⁻¹ : a3RootPairing.Aut).weightEquiv _ = _
    rw [map_sub]
    change w⁻¹ • (w • ((Quotient.out q : A3WT) : Fin 3 → ℚ)) - w⁻¹ • μ = _
    rw [inv_smul_smul, AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
  rw [← Finset.sum_subset (Finset.subset_univ img) hzero, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  have hterm (p : (μ : S) × a3RootPairing.weylGroup) :
      a3ThetaKernel c ((Quotient.out (orbitMap p) : A3WT) : Fin 3 → ℚ) τ *
        AffineKacMoody.affineThetaFunction a3Base 6
          ((Quotient.out (orbitMap p) : A3WT) : Fin 3 → ℚ) τ η =
      a3ThetaKernel c p.1.1 τ *
        (((TauCeti.weylSign a3RootPairing a3Base p.2 : ℤ) : ℂ) *
          AffineKacMoody.affineThetaFunction a3Base 6 (p.2 • p.1.1) τ η) := by
    have hsub : ((Quotient.out (orbitMap p) : A3WT) : Fin 3 → ℚ) -
        p.2 • p.1.1 ∈ (6 : ℤ) • A3LR := by
      have hq : (QuotientAddGroup.mk ⟨p.2 • p.1.1, _⟩ : A3Mod 6) =
          QuotientAddGroup.mk (Quotient.out (orbitMap p)) := (Quotient.out_eq (orbitMap p)).symm
      rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
        AddSubgroup.mem_smul_pointwise_iff_exists] at hq
      obtain ⟨γ, hγ, hEq⟩ := hq
      rw [AddSubgroup.mem_smul_pointwise_iff_exists]
      refine ⟨γ, hγ, ?_⟩; simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at hEq
      rw [hEq]; abel
    rw [a3ThetaKernel_eq_of_sub_mem_six_longRoot hc_per hsub τ,
      a3ThetaKernel_weylGroup_smul hc_weyl p.2 p.1.1 τ,
      AffineKacMoody.affineThetaFunction_eq_of_sub_mem_zsmul_longRoot a3Base 6 hsub τ η]
    ring
  simp_rw [hterm]
  rw [Fintype.sum_sigma, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  dsimp only; rw [← Finset.mul_sum, AffineKacMoody.weylKacAlternatingSum_def]

private lemma exists_d3_c_ne_zero {c : (Fin 3 → ℚ) → ℂ} {ν : Fin 3 → ℚ} {τ : UpperHalfPlane}
    (hν : ν ∈ A3WT) (hne : a3ThetaKernel c ν τ ≠ 0) :
    ∃ g : D3SignedPerm, ν - g • ![2, 1, 0] ∈ A3WT ∧ c (ν - g • ![2, 1, 0]) ≠ 0 := by
  have hterm : ∃ w : a3RootPairing.weylGroup,
      c (ν - w • TauCeti.weylVector a3RootPairing a3Base) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (by rw [a3ThetaKernel_def]; exact Finset.sum_eq_zero fun w _ ↦ by simp [hall w])
  obtain ⟨w, hw⟩ := hterm; obtain ⟨g, rfl⟩ := a3WeylGroupEquiv.surjective w
  have hwt : ν - a3WeylGroupEquiv g • TauCeti.weylVector a3RootPairing a3Base ∈ A3WT :=
    sub_mem hν (AffineKacMoody.weylGroup_smul_mem_finiteWeightLattice a3Base _
      (by rw [a3Base_weylVector, mem_finiteWeightLattice_a3_iff]
          exact Or.inl ⟨![2, 1, 0], fun j ↦ by fin_cases j <;> simp⟩))
  rw [a3WeylGroupEquiv_smul, a3Base_weylVector] at hw hwt
  exact ⟨g, hwt, hw⟩

/-- Even-coset ($D_3$) specialization of the level-2 Weyl–Kac theta reduction:
if $c$ is $2 D_3$-periodic, $W(D_3)$-invariant, and supported on $D_3$, then multiplying
$\sum_q c(q) \Theta_{q, 2}$ by the Weyl–Kac denominator produces a linear combination of the
three even-coset level-2 Weyl–Kac numerators `a3Weight2000`, `a3Weight0020`, `a3Weight0101`. -/
theorem weylKacDenominator_mul_sum_even_coset
    (τ : UpperHalfPlane) (η : a3Base.support → ℂ) (c : (Fin 3 → ℚ) → ℂ)
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (hc_supp : ∀ v ∈ AffineKacMoody.finiteWeightLattice a3Base,
      v ∉ AffineKacMoody.longRootSublattice a3Base → c v = 0) :
    AffineKacMoody.weylKacDenominator a3Base τ η *
      (∑ q ∈ @Finset.univ _
          (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 2)),
        c ((Quotient.out q : AffineKacMoody.finiteWeightLattice a3Base) : Fin 3 → ℚ) *
          AffineKacMoody.affineThetaFunction a3Base 2
            ((Quotient.out q : AffineKacMoody.finiteWeightLattice a3Base) : Fin 3 → ℚ) τ η) =
    a3ThetaKernel c ![2, 1, 0] τ * AffineKacMoody.weylKacNumerator a3Base 2 a3Weight2000 τ η +
    a3ThetaKernel c ![4, 1, 0] τ * AffineKacMoody.weylKacNumerator a3Base 2 a3Weight0020 τ η +
    a3ThetaKernel c ![3, 2, 0] τ * AffineKacMoody.weylKacNumerator a3Base 2 a3Weight0101 τ η := by
  rw [weylKacDenominator_mul_sum_level2_eq τ η c hc_per]
  let S : Finset (Fin 3 → ℚ) := {![2, 1, 0], ![4, 1, 0], ![3, 2, 0]}
  have hS_dom : ∀ μ ∈ S, IsStrictlyDominantLevel6 μ := by
    intro μ hμ; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl | rfl
    · exact ⟨(mem_finiteWeightLattice_a3_iff _).mpr
        (Or.inl ⟨![2, 1, 0], fun j ↦ by fin_cases j <;> simp⟩),
        by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨(mem_finiteWeightLattice_a3_iff _).mpr
        (Or.inl ⟨![4, 1, 0], fun j ↦ by fin_cases j <;> simp⟩),
        by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨(mem_finiteWeightLattice_a3_iff _).mpr
        (Or.inl ⟨![3, 2, 0], fun j ↦ by fin_cases j <;> simp⟩),
        by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hS_cover : ∀ ν ∈ A3WT, a3ThetaKernel c ν τ ≠ 0 →
      ∃ (w : a3RootPairing.weylGroup) (μ : Fin 3 → ℚ), μ ∈ S ∧ w • ν - μ ∈ (6 : ℤ) • A3LR := by
    intro ν hν hne
    have hν_odd : ∃ n : Fin 3 → ℤ, (∀ j, ν j = (n j : ℚ)) ∧ (n 0 + n 1 + n 2) % 2 = 1 := by
      obtain ⟨g, hdiff_wt, hw⟩ := exists_d3_c_ne_zero hν hne
      have hdiff_lr : ν - g • ![2, 1, 0] ∈ A3LR := by
        by_contra hnot; exact hw (hc_supp _ hdiff_wt hnot)
      obtain ⟨d, hd, ⟨t, ht⟩⟩ := (mem_longRootSublattice_a3_iff _).mp hdiff_lr
      obtain ⟨m, hm, hmpar⟩ := d3SignedPerm_preserves_int_parity (ν := ![2, 1, 0]) (n := ![2, 1, 0])
        (fun j ↦ by fin_cases j <;> simp) g
      refine ⟨fun j ↦ d j + m j, fun j ↦ ?_, by simp at hmpar; dsimp only; omega⟩
      have := hd j; simp only [Pi.sub_apply] at this; rw [hm j] at this; push_cast; linarith
    rcases exists_wall_or_strictlyDominantLevel6 hν with ⟨u, hsign, hfix⟩ | ⟨w, μ, hμ, hsub⟩
    · exact absurd (a3ThetaKernel_eq_zero_of_odd_fix hc_per hc_weyl hsign hfix τ) hne
    · refine ⟨w, μ, ?_, hsub⟩
      obtain ⟨g, rfl⟩ := a3WeylGroupEquiv.surjective w
      rw [a3WeylGroupEquiv_smul, AddSubgroup.mem_smul_pointwise_iff_exists] at hsub
      obtain ⟨n, hn, hnodd⟩ := hν_odd
      obtain ⟨m, hm, hmpar⟩ := d3SignedPerm_preserves_int_parity hn g
      obtain ⟨γ, hγ, hEq⟩ := hsub; obtain ⟨k, hk, _⟩ := (mem_longRootSublattice_a3_iff γ).mp hγ
      let a : Fin 3 → ℤ := fun j ↦ m j - 6 * k j
      have hμ_int (j : Fin 3) : μ j = (a j : ℚ) := by
        have := congrFun hEq j; have h6 : ((6 : ℤ) • γ) j = 6 * (k j : ℚ) := by simp [hk j]
        simp only [Pi.sub_apply, hm j, h6] at this; simp only [a]; push_cast; linarith
      have hdom := hμ.2; rw [hμ_int 0, hμ_int 1, hμ_int 2] at hdom
      have h12 : 1 ≤ a 1 - a 2 := by exact_mod_cast hdom.1
      have h01 : 1 ≤ a 0 - a 1 := by exact_mod_cast hdom.2.1
      have h12p : 1 ≤ a 1 + a 2 := by exact_mod_cast hdom.2.2.1
      have h01s : a 0 + a 1 ≤ 5 := by exact_mod_cast hdom.2.2.2
      have hodd : (a 0 + a 1 + a 2) % 2 = 1 := by simp only [a]; omega
      have hcases : (a 0 = 2 ∧ a 1 = 1 ∧ a 2 = 0) ∨ (a 0 = 4 ∧ a 1 = 1 ∧ a 2 = 0) ∨
          (a 0 = 3 ∧ a 1 = 2 ∧ a 2 = 0) := by omega
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · left; ext j; fin_cases j <;> simp [hμ_int, h0, h1, h2]
      · right; left; ext j; fin_cases j <;> simp [hμ_int, h0, h1, h2]
      · right; right; ext j; fin_cases j <;> simp [hμ_int, h0, h1, h2]
  rw [sum_level6_eq_sum_weylKacAlternatingSum τ η c hc_per hc_weyl S hS_dom hS_cover]
  have hne1 : (![2, 1, 0] : Fin 3 → ℚ) ∉ ({![4, 1, 0], ![3, 2, 0]} : Finset (Fin 3 → ℚ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congrFun h 0; norm_num at this,
           fun h ↦ by have := congrFun h 0; norm_num at this⟩
  have hne2 : (![4, 1, 0] : Fin 3 → ℚ) ≠ ![3, 2, 0] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  simp only [S, Finset.sum_insert hne1, Finset.sum_pair hne2,
    AffineKacMoody.weylKacNumerator_def, a3Base_dualCoxeterNumber, a3Base_weylVector,
    a3Weight2000_finitePart, a3Weight0020_finitePart, a3Weight0101_finitePart]
  rw [show (![0, 0, 0] : Fin 3 → ℚ) + ![2, 1, 0] = ![2, 1, 0] by ext j; fin_cases j <;> norm_num,
    show (![2, 0, 0] : Fin 3 → ℚ) + ![2, 1, 0] = ![4, 1, 0] by ext j; fin_cases j <;> norm_num,
    show (![1, 1, 0] : Fin 3 → ℚ) + ![2, 1, 0] = ![3, 2, 0] by ext j; fin_cases j <;> norm_num,
    show (2 : ℤ) + 4 = 6 by norm_num]; ring

/-- $\omega_0$-coset specialization of the level-2 Weyl–Kac theta reduction:
if $c$ is $2 D_3$-periodic, $W(D_3)$-invariant, and supported on $\omega_0 + D_3$, then multiplying
$\sum_q c(q) \Theta_{q, 2}$ by the Weyl–Kac denominator produces a linear combination of the
two $\omega_0$-coset level-2 Weyl–Kac numerators `a3Weight1100` and `a3Weight0011`. -/
theorem weylKacDenominator_mul_sum_omega0_coset
    (τ : UpperHalfPlane) (η : a3Base.support → ℂ) (c : (Fin 3 → ℚ) → ℂ)
    (hc_per : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base → c (v + (2 : ℤ) • γ) = c v)
    (hc_weyl : ∀ (w : a3RootPairing.weylGroup) v, c (w • v) = c v)
    (hc_supp : ∀ v ∈ AffineKacMoody.finiteWeightLattice a3Base,
      v - ![1 / 2, 1 / 2, -1 / 2] ∉ AffineKacMoody.longRootSublattice a3Base → c v = 0) :
    AffineKacMoody.weylKacDenominator a3Base τ η *
      (∑ q ∈ @Finset.univ _
          (AffineKacMoody.fintypeWeightLatticeModScaledLongRoot a3Base (by omega : (1 : ℤ) ≤ 2)),
        c ((Quotient.out q : AffineKacMoody.finiteWeightLattice a3Base) : Fin 3 → ℚ) *
          AffineKacMoody.affineThetaFunction a3Base 2
            ((Quotient.out q : AffineKacMoody.finiteWeightLattice a3Base) : Fin 3 → ℚ) τ η) =
    a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ *
        AffineKacMoody.weylKacNumerator a3Base 2 a3Weight1100 τ η +
    a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ *
        AffineKacMoody.weylKacNumerator a3Base 2 a3Weight0011 τ η := by
  rw [weylKacDenominator_mul_sum_level2_eq τ η c hc_per]
  let S : Finset (Fin 3 → ℚ) := {![5 / 2, 3 / 2, -1 / 2], ![7 / 2, 3 / 2, 1 / 2]}
  have hS_dom : ∀ μ ∈ S, IsStrictlyDominantLevel6 μ := by
    intro μ hμ; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl
    · exact ⟨(mem_finiteWeightLattice_a3_iff _).mpr
        (Or.inr ⟨![2, 1, -1], fun j ↦ by fin_cases j <;> norm_num⟩),
        by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨(mem_finiteWeightLattice_a3_iff _).mpr
        (Or.inr ⟨![3, 1, 0], fun j ↦ by fin_cases j <;> norm_num⟩),
        by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hS_cover : ∀ ν ∈ A3WT, a3ThetaKernel c ν τ ≠ 0 →
      ∃ (w : a3RootPairing.weylGroup) (μ : Fin 3 → ℚ), μ ∈ S ∧ w • ν - μ ∈ (6 : ℤ) • A3LR := by
    intro ν hν hne
    have hν_even : ∃ n : Fin 3 → ℤ, (∀ j, ν j = (n j : ℚ) + 1 / 2) ∧ (n 0 + n 1 + n 2) % 2 = 0 := by
      obtain ⟨g, hdiff_wt, hw⟩ := exists_d3_c_ne_zero hν hne
      have hdiff_lr : ν - g • ![2, 1, 0] - ![1 / 2, 1 / 2, -1 / 2] ∈ A3LR := by
        by_contra hnot; exact hw (hc_supp _ hdiff_wt hnot)
      obtain ⟨d, hd, ⟨t, ht⟩⟩ := (mem_longRootSublattice_a3_iff _).mp hdiff_lr
      obtain ⟨m, hm, hmpar⟩ := d3SignedPerm_preserves_int_parity (ν := ![2, 1, 0]) (n := ![2, 1, 0])
        (fun j ↦ by fin_cases j <;> simp) g
      refine ⟨fun j ↦ d j + m j + (![0, 0, -1] : Fin 3 → ℤ) j, fun j ↦ ?_,
        by simp at hmpar ⊢; omega⟩
      have := hd j; simp only [Pi.sub_apply] at this; rw [hm j] at this
      fin_cases j <;> simp at this ⊢ <;> linarith
    rcases exists_wall_or_strictlyDominantLevel6 hν with ⟨u, hsign, hfix⟩ | ⟨w, μ, hμ, hsub⟩
    · exact absurd (a3ThetaKernel_eq_zero_of_odd_fix hc_per hc_weyl hsign hfix τ) hne
    · refine ⟨w, μ, ?_, hsub⟩
      obtain ⟨g, rfl⟩ := a3WeylGroupEquiv.surjective w
      rw [a3WeylGroupEquiv_smul, AddSubgroup.mem_smul_pointwise_iff_exists] at hsub
      obtain ⟨n, hn, hneven⟩ := hν_even
      obtain ⟨m, hm, hmpar⟩ := d3SignedPerm_preserves_half_parity hn g
      obtain ⟨γ, hγ, hEq⟩ := hsub; obtain ⟨k, hk, _⟩ := (mem_longRootSublattice_a3_iff γ).mp hγ
      let a : Fin 3 → ℤ := fun j ↦ m j - 6 * k j
      have hμ_half (j : Fin 3) : μ j = (a j : ℚ) + 1 / 2 := by
        have := congrFun hEq j; have h6 : ((6 : ℤ) • γ) j = 6 * (k j : ℚ) := by simp [hk j]
        simp only [Pi.sub_apply, hm j, h6] at this; simp only [a]; push_cast; linarith
      have hdom := hμ.2; rw [hμ_half 0, hμ_half 1, hμ_half 2] at hdom
      have h12 : 1 ≤ a 1 - a 2 := by
        exact_mod_cast (show (1 : ℚ) ≤ a 1 - a 2 by linarith [hdom.1])
      have h01 : 1 ≤ a 0 - a 1 := by
        exact_mod_cast (show (1 : ℚ) ≤ a 0 - a 1 by linarith [hdom.2.1])
      have h12p : 0 ≤ a 1 + a 2 := by
        exact_mod_cast (show (0 : ℚ) ≤ a 1 + a 2 by linarith [hdom.2.2.1])
      have h01s : a 0 + a 1 ≤ 4 := by
        exact_mod_cast (show (a 0 : ℚ) + a 1 ≤ 4 by linarith [hdom.2.2.2])
      have hev : (a 0 + a 1 + a 2) % 2 = 0 := by simp only [a]; omega
      have hcases : (a 0 = 2 ∧ a 1 = 1 ∧ a 2 = -1) ∨ (a 0 = 3 ∧ a 1 = 1 ∧ a 2 = 0) := by omega
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · left; ext j; fin_cases j <;> simp [hμ_half, h0, h1, h2] <;> norm_num
      · right; ext j; fin_cases j <;> simp [hμ_half, h0, h1, h2] <;> norm_num
  rw [sum_level6_eq_sum_weylKacAlternatingSum τ η c hc_per hc_weyl S hS_dom hS_cover]
  have hne : (![5 / 2, 3 / 2, -1 / 2] : Fin 3 → ℚ) ≠ ![7 / 2, 3 / 2, 1 / 2] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  simp only [S, Finset.sum_pair hne, AffineKacMoody.weylKacNumerator_def, a3Base_dualCoxeterNumber,
    a3Base_weylVector, a3Weight1100_finitePart, a3Weight0011_finitePart]
  rw [show (![1 / 2, 1 / 2, -1 / 2] : Fin 3 → ℚ) + ![2, 1, 0] = ![5 / 2, 3 / 2, -1 / 2] by
      ext j; fin_cases j <;> norm_num,
    show (![3 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) + ![2, 1, 0] = ![7 / 2, 3 / 2, 1 / 2] by
      ext j; fin_cases j <;> norm_num,
    show (2 : ℤ) + 4 = 6 by norm_num]

end Papers.arxiv_2403_03464
