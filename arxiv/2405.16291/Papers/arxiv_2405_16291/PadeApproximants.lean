module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16291.BoundaryConditions

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Diagonal Padé Vieta Identities, Scaled Coefficients, and Positivity

Formalizes the exact Vieta trigonometric identities for the diagonal Padé rational approximants
$R_K^{(1/2)}(z)$ and $R_K^{(-1/2)}(z)$ and the scaled temporal-discretization weights and
positivity bounds for Samardhi Yadav and Vishal Vaibhav, *"Transparent boundary condition and its
high frequency approximation for the Schrödinger equation on a rectangular computational domain"*
(`arXiv:2405.16291v1`), under standard Lean axioms.

## Main declarations

* **Exact Vieta trigonometric identity and unconditional positivity of $d_0$**:
  `padeEta_sq_injective`, `sum_padeEta_sq`, `sum_padeBk_div_padeEta_sq`, `padeD0_eq`, and
  `padeD0_pos`, proving $\sum_{k=1}^K \tan^2\left(\frac{k\pi}{2K+1}\right) = K(2K+1)$ and
  $d_0 = \frac{1}{2K+1} > 0$ for all $K \in \mathbb{N}$.
* **Scaled Padé temporal coefficients and unconditional positivity of $\varpi^{(\pm 1/2)}$**:
  `padeBarEta`, `padeGKEntry`, `padeHKEntry`, `padeBarB0`, `padeBarBk`, `padeBarD0`, `padeBarDk`,
  `cpGammaPos`, `cpGammaNeg`, `cpVarphiPos`, `cpVarphiNeg`, `padeGKEntry_eq_avg_padeHKEntry`,
  `padeGKEntry_ne_padeHKEntry`, `abs_padeHKEntry_lt_one`, `cpVarphiPos_eq_padeSqrtApprox`,
  `cpVarphiNeg_eq_cpVarphiPos`, `padeD0_le_padeSqrtApprox_ofReal_re`, `cpVarphiPos_ge_div`,
  `cpVarphiPos_pos`, and `cpVarphiNeg_pos`.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 2.3 (`\eqref{eq:sqrt-pade}`,
  lines 675–683) and Section 4.2, Equations `(64)`–`(81)` (lines 1293–1855): reciprocal residue
  $d_0$, scaled Padé factors $\mathcal{G}_K$, $\mathcal{H}_K$, and effective boundary weights
  $\varpi^{(1/2)} = \varpi^{(-1/2)} = R_K^{(1/2)}(\rho)/\sqrt{\rho}$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped BigOperators Interval Topology

namespace Papers.arxiv_2405_16291

/-! ### 1. Exact Vieta Trigonometric Identity and Unconditional Positivity of `padeD0` -/

/-- Monic degree-$K$ polynomial $Q_K(X) = \sum_{m=0}^K (-1)^{K+m} \binom{2K+1}{2m+1} X^m$ whose
roots are the $K$ squared Padé poles $\eta_k^2 = \tan^2\left(\frac{(k+1)\pi}{2K+1}\right)$. -/
private def padeMonicPoly (K : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range (K + 1),
    Polynomial.C ((-1 : ℝ) ^ (K + m) * (Nat.choose (2 * K + 1) (2 * m + 1) : ℝ)) *
      Polynomial.X ^ m

private lemma coeff_padeMonicPoly (K j : ℕ) :
    (padeMonicPoly K).coeff j =
      if j ≤ K then (-1 : ℝ) ^ (K + j) * (Nat.choose (2 * K + 1) (2 * j + 1) : ℝ) else 0 := by
  rw [padeMonicPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        mul_one]
    · intro m _ hmj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (absurd · hmj.symm), mul_zero]
    · intro hj_mem
      exact False.elim (hj_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hmj : j ≠ m := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (absurd · hmj), mul_zero]

private lemma coeff_padeMonicPoly_self (K : ℕ) : (padeMonicPoly K).coeff K = 1 := by
  rw [coeff_padeMonicPoly, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hpow : (-1 : ℝ) ^ (K + K) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hpow, Nat.choose_self, Nat.cast_one, mul_one]

private lemma natDegree_padeMonicPoly (K : ℕ) : (padeMonicPoly K).natDegree = K := by
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    rw [coeff_padeMonicPoly]
    simp [not_le.mpr hj]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_padeMonicPoly_self]
    exact one_ne_zero

private lemma monic_padeMonicPoly (K : ℕ) : (padeMonicPoly K).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_padeMonicPoly, coeff_padeMonicPoly_self]

private lemma nextCoeff_padeMonicPoly {K : ℕ} (hK : 0 < K) :
    (padeMonicPoly K).nextCoeff = -((K : ℝ) * (2 * (K : ℝ) + 1)) := by
  have hdeg : (padeMonicPoly K).natDegree = K := natDegree_padeMonicPoly K
  have hdeg_pos : 0 < (padeMonicPoly K).natDegree := by omega
  rw [Polynomial.nextCoeff_of_natDegree_pos hdeg_pos, hdeg, coeff_padeMonicPoly]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  simp only [Nat.add_one_sub_one, Nat.le_succ, ↓reduceIte]
  have hpow : (-1 : ℝ) ^ (n + 1 + n) = -1 := by
    rw [show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hchoose_symm : Nat.choose (2 * (n + 1) + 1) (2 * n + 1) =
      Nat.choose (2 * (n + 1) + 1) 2 := by
    have hsub : 2 * n + 1 = (2 * (n + 1) + 1) - 2 := by omega
    rw [hsub]
    exact Nat.choose_symm (by omega)
  have hchoose_two : Nat.choose (2 * (n + 1) + 1) 2 = (n + 1) * (2 * (n + 1) + 1) := by
    rw [Nat.choose_two_right]
    have hmul : (2 * (n + 1) + 1) * (2 * (n + 1) + 1 - 1) =
        2 * ((n + 1) * (2 * (n + 1) + 1)) := by
      have h1 : 2 * (n + 1) + 1 - 1 = 2 * (n + 1) := by omega
      rw [h1]
      ring
    rw [hmul, Nat.mul_div_right _ two_pos]
  rw [hpow, hchoose_symm, hchoose_two]
  push_cast
  ring

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range (2 * n), f j =
      ∑ m ∈ Finset.range n, (f (2 * m) + f (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

private lemma im_one_add_I_mul_pow (K : ℕ) (t : ℝ) :
    ((1 + Complex.I * (t : ℂ)) ^ (2 * K + 1)).im =
      t * ∑ m ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ m * (Nat.choose (2 * K + 1) (2 * m + 1) : ℝ) * (t ^ 2) ^ m := by
  rw [add_comm (1 : ℂ), add_pow]
  have hrng : 2 * K + 1 + 1 = 2 * (K + 1) := by omega
  rw [hrng, sum_range_two_mul, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have heven : (Complex.I * (t : ℂ)) ^ (2 * m) = (((-1 : ℝ) ^ m * t ^ (2 * m) : ℝ) : ℂ) := by
    rw [mul_pow, pow_mul, Complex.I_sq]
    push_cast
    ring
  have hodd : (Complex.I * (t : ℂ)) ^ (2 * m + 1) =
      Complex.I * (((-1 : ℝ) ^ m * t * (t ^ 2) ^ m : ℝ) : ℂ) := by
    rw [pow_succ, heven]
    push_cast
    ring
  simp only [one_pow, mul_one, Complex.add_im]
  have him_even : (((-1 : ℝ) ^ m * t ^ (2 * m) : ℝ) *
      (Nat.choose (2 * K + 1) (2 * m) : ℂ)).im = 0 := by
    have hc : (((-1 : ℝ) ^ m * t ^ (2 * m) : ℝ) : ℂ) *
        (Nat.choose (2 * K + 1) (2 * m) : ℂ) =
        (((-1 : ℝ) ^ m * t ^ (2 * m) * (Nat.choose (2 * K + 1) (2 * m) : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_im]
  have him_odd : ((Complex.I * (((-1 : ℝ) ^ m * t * (t ^ 2) ^ m : ℝ) : ℂ)) *
      (Nat.choose (2 * K + 1) (2 * m + 1) : ℂ)).im =
      t * ((-1 : ℝ) ^ m * (Nat.choose (2 * K + 1) (2 * m + 1) : ℝ) * (t ^ 2) ^ m) := by
    have hc : (Complex.I * (((-1 : ℝ) ^ m * t * (t ^ 2) ^ m : ℝ) : ℂ)) *
        (Nat.choose (2 * K + 1) (2 * m + 1) : ℂ) =
        (((t * ((-1 : ℝ) ^ m * (Nat.choose (2 * K + 1) (2 * m + 1) : ℝ) *
          (t ^ 2) ^ m) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hc, Complex.mul_I_im, Complex.ofReal_re]
  rw [heven, hodd, him_even, him_odd, zero_add]

private lemma isRoot_padeMonicPoly (K : ℕ) (k : Fin K) :
    Polynomial.IsRoot (padeMonicPoly K) ((padeEta K k) ^ 2) := by
  set θ : ℝ := padeTheta K k
  set η : ℝ := padeEta K k
  have hθ_pos : 0 < θ := padeTheta_pos K k
  have hθ_lt : θ < Real.pi / 2 := padeTheta_lt_pi_div_two K k
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hcos_c_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hexp_eq : (Real.cos θ : ℂ) * (1 + Complex.I * (η : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hη : η = Real.sin θ / Real.cos θ := by
      rw [show η = padeEta K k from rfl, padeEta_def, Real.tan_eq_sin_div_cos]
    rw [hη, Complex.ofReal_div]
    field_simp [hcos_c_ne]
  have hpow := congrArg (· ^ (2 * K + 1)) hexp_eq
  rw [mul_pow, ← Complex.exp_nat_mul] at hpow
  have harg : ((2 * K + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
      ((((2 * K + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg] at hpow
  have him := congrArg Complex.im hpow
  rw [← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
    im_one_add_I_mul_pow] at him
  have hsin : Real.sin (((2 * K + 1 : ℕ) : ℝ) * θ) = 0 := by
    have hmul : ((2 * K + 1 : ℕ) : ℝ) * θ = ((k.val + 1 : ℕ) : ℝ) * Real.pi := by
      rw [show θ = padeTheta K k from rfl, padeTheta_def]
      have hden : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hden]
    rw [hmul]
    exact Real.sin_nat_mul_pi (k.val + 1)
  rw [hsin] at him
  have hcos_pow_ne : Real.cos θ ^ (2 * K + 1) ≠ 0 := pow_ne_zero _ hcos_pos.ne'
  have hη_ne : η ≠ 0 := padeEta_ne_zero K k
  have hsum_zero : ∑ m ∈ Finset.range (K + 1),
      (-1 : ℝ) ^ m * (Nat.choose (2 * K + 1) (2 * m + 1) : ℝ) * (η ^ 2) ^ m = 0 := by
    rcases mul_eq_zero.mp him with hc | hrest
    · exact absurd hc hcos_pow_ne
    · rcases mul_eq_zero.mp hrest with hη0 | hs0
      · exact absurd hη0 hη_ne
      · exact hs0
  rw [Polynomial.IsRoot.def, padeMonicPoly, Polynomial.eval_finsetSum]
  have hrewrite : (∑ m ∈ Finset.range (K + 1),
      Polynomial.eval (η ^ 2)
        (Polynomial.C ((-1 : ℝ) ^ (K + m) * (Nat.choose (2 * K + 1) (2 * m + 1) : ℝ)) *
          Polynomial.X ^ m)) =
      (-1 : ℝ) ^ K * ∑ m ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ m * (Nat.choose (2 * K + 1) (2 * m + 1) : ℝ) * (η ^ 2) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      pow_add]
    ring
  rw [hrewrite, hsum_zero, mul_zero]

/-- The squared Padé pole map `k ↦ (padeEta K k)²` is strictly injective on `Fin K`. -/
theorem padeEta_sq_injective (K : ℕ) :
    Function.Injective (fun k : Fin K ↦ (padeEta K k) ^ 2) := by
  intro k₁ k₂ hsq
  have h1_nn : 0 ≤ padeEta K k₁ := (padeEta_pos K k₁).le
  have h2_nn : 0 ≤ padeEta K k₂ := (padeEta_pos K k₂).le
  have hη : padeEta K k₁ = padeEta K k₂ := (sq_eq_sq₀ h1_nn h2_nn).mp hsq
  rw [padeEta_def, padeEta_def] at hη
  have hmem1 : padeTheta K k₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [padeTheta_pos K k₁, Real.pi_pos], padeTheta_lt_pi_div_two K k₁⟩
  have hmem2 : padeTheta K k₂ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [padeTheta_pos K k₂, Real.pi_pos], padeTheta_lt_pi_div_two K k₂⟩
  have hθ : padeTheta K k₁ = padeTheta K k₂ :=
    Real.strictMonoOn_tan.injOn hmem1 hmem2 hη
  rw [padeTheta_def, padeTheta_def] at hθ
  have hden : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hval_r : (k₁.val : ℝ) = (k₂.val : ℝ) := by
    have hm := (div_eq_div_iff hden hden).mp hθ
    have hm' : ((k₁.val : ℝ) + 1) * Real.pi = ((k₂.val : ℝ) + 1) * Real.pi :=
      mul_right_cancel₀ hden hm
    have hm'' := mul_right_cancel₀ hpi hm'
    linarith
  exact Fin.ext (Nat.cast_injective hval_r)

/-- **Vieta trigonometric identity for diagonal Padé poles**:
for every $K \in \mathbb{N}$,
$$\sum_{k=1}^K \eta_k^2 = \sum_{k=1}^K \tan^2\left(\frac{k\pi}{2K+1}\right) = K(2K + 1).$$ -/
theorem sum_padeEta_sq (K : ℕ) :
    ∑ k : Fin K, (padeEta K k) ^ 2 = (K : ℝ) * (2 * (K : ℝ) + 1) := by
  rcases eq_or_ne K 0 with rfl | hK0
  · simp
  · have hK : 0 < K := Nat.pos_of_ne_zero hK0
    let R : ℝ[X] := ∏ k : Fin K, (Polynomial.X - Polynomial.C ((padeEta K k) ^ 2))
    have hdvd : R ∣ padeMonicPoly K :=
      Fintype.prod_dvd_of_coprime
        (Polynomial.pairwise_coprime_X_sub_C (padeEta_sq_injective K))
        (fun k ↦ Polynomial.dvd_iff_isRoot.mpr (isRoot_padeMonicPoly K k))
    have hR_monic : R.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
    have hR_deg : R.natDegree = K := by
      dsimp only [R]
      rw [Polynomial.natDegree_prod_of_monic Finset.univ
        (fun k ↦ Polynomial.X - Polynomial.C ((padeEta K k) ^ 2))
        fun k _ ↦ Polynomial.monic_X_sub_C _]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    have hQ_eq_R : padeMonicPoly K = R :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le hR_monic (monic_padeMonicPoly K) hdvd
        (by rw [natDegree_padeMonicPoly, hR_deg])
    have hnext := congrArg Polynomial.nextCoeff hQ_eq_R
    rw [nextCoeff_padeMonicPoly hK, Polynomial.prod_X_sub_C_nextCoeff] at hnext
    linarith

/-- Closed-form sum $\sum_{k=1}^K \frac{b_k}{\eta_k^2} = \frac{4K(K+1)}{2K+1}$ for all
$K \in \mathbb{N}$. -/
theorem sum_padeBk_div_padeEta_sq (K : ℕ) :
    ∑ k : Fin K, padeBk K k / (padeEta K k) ^ 2 =
      4 * (K : ℝ) * ((K : ℝ) + 1) / (2 * (K : ℝ) + 1) := by
  have hterm : ∀ k : Fin K,
      padeBk K k / (padeEta K k) ^ 2 = 2 * (1 + (padeEta K k) ^ 2) / (2 * (K : ℝ) + 1) := by
    intro k
    rw [padeBk_def]
    have hη : padeEta K k ≠ 0 := padeEta_ne_zero K k
    field_simp [hη]
  simp_rw [hterm, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hsum : (∑ k : Fin K, 2 * (1 + (padeEta K k) ^ 2)) =
      2 * ((K : ℝ) + ∑ k : Fin K, (padeEta K k) ^ 2) := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum, sum_padeEta_sq]
  ring

/-- **Exact closed-form evaluation of `padeD0`**:
for every $K \in \mathbb{N}$, $d_0 = b_0 - \sum_{k=1}^K \frac{b_k}{\eta_k^2} = \frac{1}{2K + 1}$. -/
@[simp, grind =]
theorem padeD0_eq (K : ℕ) : padeD0 K = 1 / (2 * (K : ℝ) + 1) := by
  rw [padeD0_def, padeB0_def, sum_padeBk_div_padeEta_sq]
  have hden : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- **Unconditional strict positivity of `padeD0`**: $d_0 = \frac{1}{2K + 1} > 0$ for all $K$. -/
theorem padeD0_pos (K : ℕ) : 0 < padeD0 K := by
  rw [padeD0_eq]
  positivity

/-! ### 2. Scaled Conventional/Novel Padé Coefficients and Unconditional Positivity -/

/-- Scaled Padé pole parameter $\bar{\eta}_k = \eta_k / \sqrt{\rho}$. -/
noncomputable def padeBarEta (K : ℕ) (ρ : ℝ) (k : Fin K) : ℝ :=
  padeEta K k / Real.sqrt ρ

/-- Explicit unfolding of `padeBarEta`. -/
lemma padeBarEta_def (K : ℕ) (ρ : ℝ) (k : Fin K) :
    padeBarEta K ρ k = padeEta K k / Real.sqrt ρ := rfl

/-- Strict positivity of $\bar{\eta}_k$ for $\rho > 0$. -/
theorem padeBarEta_pos {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin K) :
    0 < padeBarEta K ρ k := by
  rw [padeBarEta_def]
  exact div_pos (padeEta_pos K k) (Real.sqrt_pos.mpr hρ)

/-- Diagonal entry $\frac{1}{1 + \bar{\eta}_k^2}$ of $\mathcal{G}_K$. -/
noncomputable def padeGKEntry (K : ℕ) (ρ : ℝ) (k : Fin K) : ℝ :=
  1 / (1 + (padeBarEta K ρ k) ^ 2)

/-- Explicit unfolding of `padeGKEntry`. -/
lemma padeGKEntry_def (K : ℕ) (ρ : ℝ) (k : Fin K) :
    padeGKEntry K ρ k = 1 / (1 + (padeBarEta K ρ k) ^ 2) := rfl

/-- Strict positivity of `padeGKEntry`. -/
theorem padeGKEntry_pos (K : ℕ) (ρ : ℝ) (k : Fin K) : 0 < padeGKEntry K ρ k := by
  rw [padeGKEntry_def]
  positivity

/-- Upper bound `padeGKEntry K ρ k ≤ 1`. -/
theorem padeGKEntry_le_one (K : ℕ) (ρ : ℝ) (k : Fin K) : padeGKEntry K ρ k ≤ 1 := by
  rw [padeGKEntry_def]
  exact div_le_one_of_le₀ (by linarith [sq_nonneg (padeBarEta K ρ k)]) (by positivity)

/-- Diagonal entry $\frac{1 - \bar{\eta}_k^2}{1 + \bar{\eta}_k^2}$ of $\mathcal{H}_K$ in
trapezoidal Padé time-stepping. -/
noncomputable def padeHKEntry (K : ℕ) (ρ : ℝ) (k : Fin K) : ℝ :=
  (1 - (padeBarEta K ρ k) ^ 2) / (1 + (padeBarEta K ρ k) ^ 2)

/-- Explicit unfolding of `padeHKEntry`. -/
lemma padeHKEntry_def (K : ℕ) (ρ : ℝ) (k : Fin K) :
    padeHKEntry K ρ k = (1 - (padeBarEta K ρ k) ^ 2) / (1 + (padeBarEta K ρ k) ^ 2) := rfl

/-- Midpoint identity $\frac{1 + \mathcal{H}_{K,k}}{2} = \mathcal{G}_{K,k}$ linking trapezoidal
full-step and half-step Padé auxiliary updates. -/
theorem padeGKEntry_eq_avg_padeHKEntry (K : ℕ) (ρ : ℝ) (k : Fin K) :
    (1 + padeHKEntry K ρ k) / 2 = padeGKEntry K ρ k := by
  rw [padeHKEntry_def, padeGKEntry_def]
  have hden : 1 + (padeBarEta K ρ k) ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Non-degeneracy $\mathcal{G}_{K,k} \ne \mathcal{H}_{K,k}$ for all $\rho > 0$. -/
theorem padeGKEntry_ne_padeHKEntry {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin K) :
    padeGKEntry K ρ k ≠ padeHKEntry K ρ k := by
  rw [padeGKEntry_def, padeHKEntry_def]
  intro heq
  have hden : 1 + (padeBarEta K ρ k) ^ 2 ≠ 0 := by positivity
  have hnum := (div_eq_div_iff hden hden).mp heq
  have hsq_pos : 0 < (padeBarEta K ρ k) ^ 2 := sq_pos_of_pos (padeBarEta_pos hρ k)
  nlinarith

/-- Strict A-stability contraction bound $|\mathcal{H}_{K,k}| < 1$ for all $\rho > 0$. -/
theorem abs_padeHKEntry_lt_one {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin K) :
    |padeHKEntry K ρ k| < 1 := by
  rw [padeHKEntry_def, abs_div, abs_of_pos (by positivity : 0 < 1 + (padeBarEta K ρ k) ^ 2),
    div_lt_one (by positivity)]
  have hsq_pos : 0 < (padeBarEta K ρ k) ^ 2 := sq_pos_of_pos (padeBarEta_pos hρ k)
  rw [abs_lt]
  constructor <;> linarith

/-- Scaled Padé leading coefficient $\bar{b}_0 = b_0 / \sqrt{\rho}$. -/
noncomputable def padeBarB0 (K : ℕ) (ρ : ℝ) : ℝ := padeB0 K / Real.sqrt ρ

/-- Explicit unfolding of `padeBarB0`. -/
lemma padeBarB0_def (K : ℕ) (ρ : ℝ) : padeBarB0 K ρ = padeB0 K / Real.sqrt ρ := rfl

/-- Strict positivity of `padeBarB0` for $\rho > 0$. -/
theorem padeBarB0_pos {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) : 0 < padeBarB0 K ρ := by
  rw [padeBarB0_def]
  exact div_pos (padeB0_pos K) (Real.sqrt_pos.mpr hρ)

/-- Scaled Padé weight $\bar{b}_k = b_k / \sqrt{\rho}$. -/
noncomputable def padeBarBk (K : ℕ) (ρ : ℝ) (k : Fin K) : ℝ := padeBk K k / Real.sqrt ρ

/-- Explicit unfolding of `padeBarBk`. -/
lemma padeBarBk_def (K : ℕ) (ρ : ℝ) (k : Fin K) :
    padeBarBk K ρ k = padeBk K k / Real.sqrt ρ := rfl

/-- Strict positivity of `padeBarBk` for $\rho > 0$. -/
theorem padeBarBk_pos {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin K) : 0 < padeBarBk K ρ k := by
  rw [padeBarBk_def]
  exact div_pos (padeBk_pos K k) (Real.sqrt_pos.mpr hρ)

/-- Scaled reciprocal Padé leading coefficient $\bar{d}_0 = d_0 \sqrt{\rho}$. -/
noncomputable def padeBarD0 (K : ℕ) (ρ : ℝ) : ℝ := padeD0 K * Real.sqrt ρ

/-- Explicit unfolding of `padeBarD0`. -/
lemma padeBarD0_def (K : ℕ) (ρ : ℝ) : padeBarD0 K ρ = padeD0 K * Real.sqrt ρ := rfl

/-- Strict positivity of `padeBarD0` for $\rho > 0$. -/
theorem padeBarD0_pos {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) : 0 < padeBarD0 K ρ := by
  rw [padeBarD0_def]
  exact mul_pos (padeD0_pos K) (Real.sqrt_pos.mpr hρ)

/-- Scaled reciprocal Padé weight $\bar{d}_k = d_k \sqrt{\rho}$. -/
noncomputable def padeBarDk (K : ℕ) (ρ : ℝ) (k : Fin K) : ℝ := padeDk K k * Real.sqrt ρ

/-- Explicit unfolding of `padeBarDk`. -/
lemma padeBarDk_def (K : ℕ) (ρ : ℝ) (k : Fin K) :
    padeBarDk K ρ k = padeDk K k * Real.sqrt ρ := rfl

/-- Strict negativity of `padeBarDk` for $\rho > 0$. -/
theorem padeBarDk_neg {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin K) : padeBarDk K ρ k < 0 := by
  rw [padeBarDk_def]
  exact mul_neg_of_neg_of_pos (padeDk_neg K k) (Real.sqrt_pos.mpr hρ)

/-- Positive-exponent discrete Padé mode weight
$\Gamma_k^{(1/2)} = \frac{\bar{b}_k}{1 + \bar{\eta}_k^2}$. -/
noncomputable def cpGammaPos (K : ℕ) (ρ : ℝ) (k : Fin K) : ℝ :=
  padeBarBk K ρ k * padeGKEntry K ρ k

/-- Explicit unfolding of `cpGammaPos`. -/
lemma cpGammaPos_def (K : ℕ) (ρ : ℝ) (k : Fin K) :
    cpGammaPos K ρ k = padeBarBk K ρ k * padeGKEntry K ρ k := rfl

/-- Strict positivity of `cpGammaPos` for $\rho > 0$. -/
theorem cpGammaPos_pos {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin K) : 0 < cpGammaPos K ρ k := by
  rw [cpGammaPos_def]
  exact mul_pos (padeBarBk_pos hρ k) (padeGKEntry_pos K ρ k)

/-- Negative-exponent discrete Padé mode weight
$\Gamma_k^{(-1/2)} = \frac{\bar{d}_k}{1 + \bar{\eta}_k^2}$. -/
noncomputable def cpGammaNeg (K : ℕ) (ρ : ℝ) (k : Fin K) : ℝ :=
  padeBarDk K ρ k * padeGKEntry K ρ k

/-- Explicit unfolding of `cpGammaNeg`. -/
lemma cpGammaNeg_def (K : ℕ) (ρ : ℝ) (k : Fin K) :
    cpGammaNeg K ρ k = padeBarDk K ρ k * padeGKEntry K ρ k := rfl

/-- Strict negativity of `cpGammaNeg` for $\rho > 0$. -/
theorem cpGammaNeg_neg {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (k : Fin K) : cpGammaNeg K ρ k < 0 := by
  rw [cpGammaNeg_def]
  exact mul_neg_of_neg_of_pos (padeBarDk_neg hρ k) (padeGKEntry_pos K ρ k)

/-- Effective discrete Padé boundary coefficient
$\varpi^{(1/2)} = \bar{b}_0 - \frac{1}{\rho}\sum_{k=1}^K \Gamma_k^{(1/2)}$. -/
noncomputable def cpVarphiPos (K : ℕ) (ρ : ℝ) : ℝ :=
  padeBarB0 K ρ - (1 / ρ) * ∑ k : Fin K, cpGammaPos K ρ k

/-- Explicit unfolding of `cpVarphiPos`. -/
lemma cpVarphiPos_def (K : ℕ) (ρ : ℝ) :
    cpVarphiPos K ρ = padeBarB0 K ρ - (1 / ρ) * ∑ k : Fin K, cpGammaPos K ρ k := rfl

/-- Effective reciprocal discrete Padé boundary coefficient
$\varpi^{(-1/2)} = \frac{\bar{d}_0}{\rho} - \frac{1}{\rho}\sum_{k=1}^K \Gamma_k^{(-1/2)}$. -/
noncomputable def cpVarphiNeg (K : ℕ) (ρ : ℝ) : ℝ :=
  padeBarD0 K ρ / ρ - (1 / ρ) * ∑ k : Fin K, cpGammaNeg K ρ k

/-- Explicit unfolding of `cpVarphiNeg`. -/
lemma cpVarphiNeg_def (K : ℕ) (ρ : ℝ) :
    cpVarphiNeg K ρ = padeBarD0 K ρ / ρ - (1 / ρ) * ∑ k : Fin K, cpGammaNeg K ρ k := rfl

/-- Identity $\varpi^{(1/2)} = R_K^{(1/2)}(\rho) / \sqrt{\rho}$ for $\rho > 0$. -/
theorem cpVarphiPos_eq_padeSqrtApprox {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    (cpVarphiPos K ρ : ℂ) = padeSqrtApprox K (ρ : ℂ) / ((Real.sqrt ρ : ℝ) : ℂ) := by
  rw [cpVarphiPos_def, padeSqrtApprox_def]
  simp only [padeBarB0_def, cpGammaPos_def, padeBarBk_def, padeGKEntry_def, padeBarEta_def]
  push_cast
  have hsq : (Real.sqrt ρ : ℂ) ^ 2 = (ρ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hρ.le]
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hsr : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hsum : (1 / (ρ : ℂ)) * ∑ k : Fin K,
      ((padeBk K k : ℂ) / (Real.sqrt ρ : ℂ)) *
        (1 / (1 + ((padeEta K k : ℂ) / (Real.sqrt ρ : ℂ)) ^ 2)) =
      (∑ k : Fin K, (padeBk K k : ℂ) / ((ρ : ℂ) + (padeEta K k : ℂ) ^ 2)) /
        (Real.sqrt ρ : ℂ) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk : (ρ : ℂ) + (padeEta K k : ℂ) ^ 2 ≠ 0 :=
      add_padeEta_sq_ne_zero_of_re_nonneg (by simp [hρ.le]) k
    have h1 : 1 + ((padeEta K k : ℂ) / (Real.sqrt ρ : ℂ)) ^ 2 =
        ((ρ : ℂ) + (padeEta K k : ℂ) ^ 2) / (ρ : ℂ) := by
      field_simp [hsr, hρc]
      rw [hsq]; ring
    rw [h1]
    field_simp [hsr, hρc, hzk]
  rw [hsum, sub_div]

/-- Exact equality $\varpi^{(-1/2)} = \varpi^{(1/2)}$ for all $K \in \mathbb{N}$ and $\rho > 0$. -/
theorem cpVarphiNeg_eq_cpVarphiPos {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    cpVarphiNeg K ρ = cpVarphiPos K ρ := by
  apply Complex.ofReal_injective
  rw [cpVarphiPos_eq_padeSqrtApprox hρ, cpVarphiNeg_def]
  simp only [padeBarD0_def, cpGammaNeg_def, padeBarDk_def, padeGKEntry_def, padeBarEta_def]
  have hsr : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hsq : (Real.sqrt ρ : ℂ) ^ 2 = (ρ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hρ.le]
  have hid : padeInvSqrtApprox K (ρ : ℂ) = padeSqrtApprox K (ρ : ℂ) / (ρ : ℂ) :=
    padeInvSqrtApprox_eq_div_of_re_nonneg hρc (by simp [hρ.le])
  push_cast
  have hmul : (padeD0 K : ℂ) * (Real.sqrt ρ : ℂ) / (ρ : ℂ) -
      1 / (ρ : ℂ) * ∑ k : Fin K, (padeDk K k : ℂ) * (Real.sqrt ρ : ℂ) *
        (1 / (1 + ((padeEta K k : ℂ) / (Real.sqrt ρ : ℂ)) ^ 2)) =
      (Real.sqrt ρ : ℂ) * padeInvSqrtApprox K (ρ : ℂ) := by
    rw [padeInvSqrtApprox_def, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hzk : (ρ : ℂ) + (padeEta K k : ℂ) ^ 2 ≠ 0 :=
        add_padeEta_sq_ne_zero_of_re_nonneg (by simp [hρ.le]) k
      have h1 : 1 + ((padeEta K k : ℂ) / (Real.sqrt ρ : ℂ)) ^ 2 =
          ((ρ : ℂ) + (padeEta K k : ℂ) ^ 2) / (ρ : ℂ) := by
        field_simp [hsr, hρc]
        rw [hsq]; ring
      rw [h1]
      field_simp [hsr, hρc, hzk]
  rw [hmul, hid]
  field_simp [hsr, hρc]
  rw [hsq, mul_comm]

/-- Real-argument evaluation of $R_K^{(1/2)}(\rho)$ as a real partial-fraction sum cast to
$\mathbb{C}$. -/
theorem padeSqrtApprox_ofReal_eq (K : ℕ) (ρ : ℝ) :
    padeSqrtApprox K (ρ : ℂ) =
      ((padeB0 K - ∑ k : Fin K, padeBk K k / (ρ + (padeEta K k) ^ 2) : ℝ) : ℂ) := by
  rw [padeSqrtApprox_def]
  push_cast
  rfl

/-- For every real argument $\rho \in \mathbb{R}$, $R_K^{(1/2)}(\rho)$ has zero imaginary part. -/
@[simp, grind =]
theorem padeSqrtApprox_ofReal_im (K : ℕ) (ρ : ℝ) :
    (padeSqrtApprox K (ρ : ℂ)).im = 0 := by
  rw [padeSqrtApprox_ofReal_eq, Complex.ofReal_im]

/-- Explicit real part of $R_K^{(1/2)}(\rho)$ for $\rho \in \mathbb{R}$. -/
@[simp, grind =]
theorem padeSqrtApprox_ofReal_re (K : ℕ) (ρ : ℝ) :
    (padeSqrtApprox K (ρ : ℂ)).re =
      padeB0 K - ∑ k : Fin K, padeBk K k / (ρ + (padeEta K k) ^ 2) := by
  rw [padeSqrtApprox_ofReal_eq, Complex.ofReal_re]

/-- Monotonicity lower bound on $[0, \infty)$: for every $\rho \ge 0$,
$\mathrm{Re}\,R_K^{(1/2)}(\rho) \ge d_0 = \frac{1}{2K + 1}$. -/
theorem padeD0_le_padeSqrtApprox_ofReal_re (K : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    padeD0 K ≤ (padeSqrtApprox K (ρ : ℂ)).re := by
  rw [padeSqrtApprox_ofReal_re, padeD0_def]
  have hsum_le : ∑ k : Fin K, padeBk K k / (ρ + (padeEta K k) ^ 2) ≤
      ∑ k : Fin K, padeBk K k / (padeEta K k) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact div_le_div_of_nonneg_left (padeBk_pos K k).le (padeEta_sq_pos K k)
      (by linarith)
  linarith

/-- Strict positivity $\mathrm{Re}\,R_K^{(1/2)}(\rho) > 0$ for all $K \in \mathbb{N}$ and
$\rho \ge 0$. -/
theorem padeSqrtApprox_ofReal_re_pos (K : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < (padeSqrtApprox K (ρ : ℂ)).re :=
  (padeD0_pos K).trans_le (padeD0_le_padeSqrtApprox_ofReal_re K hρ)

/-- Real identity $\varpi^{(1/2)} = \mathrm{Re}\,R_K^{(1/2)}(\rho) / \sqrt{\rho}$ for
$\rho > 0$. -/
theorem cpVarphiPos_eq_re_div {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    cpVarphiPos K ρ = (padeSqrtApprox K (ρ : ℂ)).re / Real.sqrt ρ := by
  have hc := congrArg Complex.re (@cpVarphiPos_eq_padeSqrtApprox K ρ hρ)
  rw [Complex.ofReal_re, padeSqrtApprox_ofReal_eq, ← Complex.ofReal_div, Complex.ofReal_re] at hc
  rw [hc, padeSqrtApprox_ofReal_re]

/-- Quantitative lower bound $\varpi^{(1/2)} \ge \frac{1}{(2K + 1)\sqrt{\rho}}$ for all
$K \in \mathbb{N}$ and $\rho > 0$. -/
theorem cpVarphiPos_ge_div {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    1 / ((2 * (K : ℝ) + 1) * Real.sqrt ρ) ≤ cpVarphiPos K ρ := by
  rw [cpVarphiPos_eq_re_div hρ, ← div_div, ← padeD0_eq K]
  exact div_le_div_of_nonneg_right (padeD0_le_padeSqrtApprox_ofReal_re K hρ.le)
    (Real.sqrt_nonneg ρ)

/-- **Unconditional strict positivity of $\varpi^{(1/2)}$** for all $K \in \mathbb{N}$ and
$\rho > 0$. -/
theorem cpVarphiPos_pos {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) : 0 < cpVarphiPos K ρ := by
  refine lt_of_lt_of_le ?_ (cpVarphiPos_ge_div hρ)
  have hsr : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  positivity

/-- **Unconditional strict positivity of $\varpi^{(-1/2)}$** for all $K \in \mathbb{N}$ and
$\rho > 0$. -/
theorem cpVarphiNeg_pos {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) : 0 < cpVarphiNeg K ρ := by
  rw [cpVarphiNeg_eq_cpVarphiPos hρ]
  exact cpVarphiPos_pos hρ

end Papers.arxiv_2405_16291
