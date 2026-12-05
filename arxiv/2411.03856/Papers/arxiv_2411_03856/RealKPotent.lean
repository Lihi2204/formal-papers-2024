module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Flaut, Andreea Baias, "Remarks
   regarding some special matrices", arXiv:2411.03856, https://arxiv.org/abs/2411.03856v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2411_03856.OctonionRepresentations

/-!
# $k$-Potent Elements in Real Quaternion and Octonion Algebras (Section 3 Theory)

This module formalizes the theoretical results of Section 3 of Cristina Flaut and Andreea Baias,
*Remarks regarding some special matrices*, `arXiv:2411.03856v1` (`main.tex:482-525`,
`main.tex:596-604`):

* Division-algebra reduction of $x^k = x$ ($x \neq 0$, $k > 1$) in the real division quaternion
  algebra $\mathbb{H}(-1,-1)$ and real division octonion algebra $\mathbb{O}(-1,-1,-1)$ to
  $\mathbf{n}(x) \neq 0$, $x^{k-1} = 1$, $\mathbf{n}(x)^{k-1} = 1$, and $\mathbf{n}(x) = 1$
  (`main.tex:487-499`, Equation (5)).
* Polar decomposition $x = \cos \alpha + \theta \sin \alpha$ with $\alpha = \arccos(x_0)$ and pure
  imaginary unit $\theta^2 = -1$ for both $\mathbb{H}(-1,-1)$ and $\mathbb{O}(-1,-1,-1)$
  (`main.tex:500-513`).
* De Moivre's formula $x^n = \cos(n \alpha) + \theta \sin(n \alpha)$ (`main.tex:514-519`),
  strict $k$-potency of $x = \cos \frac{2\pi}{k-1} + \theta \sin \frac{2\pi}{k-1}$ for both
  $\mathbb{H}$ and $\mathbb{O}$, sharp polar classification of all solutions to $x^{k-1} = 1$ with
  $x_0 \in (-1,1)$ via integer multiples $\frac{2 m \pi}{k-1}$, and counterexample
  `sec3_pow_pred_form_counterexample` to omitting the multiple $m$ (`main.tex:520-524`).
* Remark 8 (`main.tex:596-604`): classification of norm-zero $k$-potent and nilpotent elements in
  real split quaternion and octonion algebras, plus non-vacuity witness on $\mathbb{O}(-1,-1,1)$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_03856

open Matrix PaperLib.CayleyDickson
open scoped Quaternion

/-! ### 1. Division-algebra reduction to $x^{k-1} = 1$ and $\mathbf{n}(x) = 1$
(`main.tex:487-499`) -/

section DivisionReduction

/-- Norm multiplicativity $\mathbf{n}(x y) = \mathbf{n}(x)\mathbf{n}(y)$ on $\mathbb{H}(a,b)$. -/
theorem quatNorm_mul {K : Type*} [CommRing K] (a b : K) (x y : ℍ[K,a,0,b]) :
    quatNorm a b (x * y) = quatNorm a b x * quatNorm a b y := by
  simp only [quatNorm_apply, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

/-- Norm of powers $\mathbf{n}(x^n) = \mathbf{n}(x)^n$ on $\mathbb{H}(a,b)$. -/
theorem quatNorm_pow {K : Type*} [CommRing K] (a b : K) (x : ℍ[K,a,0,b]) (n : ℕ) :
    quatNorm a b (x ^ n) = quatNorm a b x ^ n := by
  induction n with
  | zero =>
    simp [quatNorm_apply]
  | succ m ih =>
    rw [pow_succ, quatNorm_mul, ih, pow_succ]

/-- In the real division quaternion algebra $\mathbb{H}(-1,-1)$, every nonzero element has
strictly positive norm (`main.tex:491-499`). -/
theorem real_quatNorm_neg_one_pos {x : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]} (hx : x ≠ 0) :
    0 < quatNorm (-1 : ℝ) (-1 : ℝ) x := by
  have hnonneg : 0 ≤ quatNorm (-1 : ℝ) (-1 : ℝ) x := by
    rw [quatNorm_apply]
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have hne : quatNorm (-1 : ℝ) (-1 : ℝ) x ≠ 0 := by
    intro h0
    exact hx ((isQuatDivisionAlgebra_iff (-1 : ℝ) (-1 : ℝ)).mp
      isQuatDivisionAlgebra_real_neg_one x h0)
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- In the real division octonion algebra $\mathbb{O}(-1,-1,-1)$, every nonzero element has
strictly positive norm (`main.tex:491-499`). -/
theorem real_octNorm_neg_one_pos {x : GenOctonion ℝ (-1) (-1) (-1)} (hx : x ≠ 0) :
    0 < octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x := by
  have hnonneg : 0 ≤ octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x := by
    rw [octNorm_eq_coords]
    nlinarith [sq_nonneg x.fst.re, sq_nonneg x.fst.imI, sq_nonneg x.fst.imJ, sq_nonneg x.fst.imK,
      sq_nonneg x.snd.re, sq_nonneg x.snd.imI, sq_nonneg x.snd.imJ, sq_nonneg x.snd.imK]
  have hne : octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x ≠ 0 := by
    intro h0
    exact hx ((isOctDivisionAlgebra_iff (-1 : ℝ) (-1 : ℝ) (-1 : ℝ)).mp
      isOctDivisionAlgebra_real_neg_one x h0)
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

private theorem eq_one_of_pos_of_pow_eq_one {r : ℝ} {m : ℕ} (hr : 0 < r) (hm : 1 ≤ m)
    (hpow : r ^ m = 1) : r = 1 := by
  have hm0 : m ≠ 0 := by omega
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · have hlt' : r ^ m < 1 := pow_lt_one₀ hr.le hlt hm0
    linarith
  · rfl
  · have hgt' : 1 < r ^ m := one_lt_pow₀ hgt hm0
    linarith

/-- Equation (5) and norm-one reduction in the real division quaternion algebra
$\mathbb{H}(-1,-1)$ (`main.tex:489-499`): if $x \neq 0$, $k > 1$, and $x^k = x$, then
$\mathbf{n}(x) \neq 0$, $x^{k-1} = 1$, $\mathbf{n}(x)^{k-1} = 1$, and $\mathbf{n}(x) = 1$. -/
theorem real_quat_kPotent_pow_pred_eq_one_and_norm_eq_one
    {x : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]} {k : ℕ} (hk : 1 < k) (hx : x ≠ 0) (hxk : x ^ k = x) :
    quatNorm (-1) (-1) x ≠ 0 ∧
    x ^ (k - 1) = 1 ∧
    quatNorm (-1) (-1) x ^ (k - 1) = 1 ∧
    quatNorm (-1) (-1) x = 1 := by
  have hpos : 0 < quatNorm (-1 : ℝ) (-1 : ℝ) x := real_quatNorm_neg_one_pos hx
  have hne : quatNorm (-1 : ℝ) (-1 : ℝ) x ≠ 0 := ne_of_gt hpos
  have hmul_star : x * star x = quatNorm (-1 : ℝ) (-1 : ℝ) x • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) :=
    (quat_add_and_mul_star (-1 : ℝ) (-1 : ℝ) x).2.1
  have hpow_pred : x ^ (k - 1) = 1 := by
    have hk_split : x ^ (k - 1) * x = x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      exact hxk
    have h1 : (x ^ (k - 1) * x) * star x = x * star x := congrArg (· * star x) hk_split
    rw [mul_assoc, hmul_star, mul_smul_comm, mul_one] at h1
    have h2 :
        (quatNorm (-1 : ℝ) (-1 : ℝ) x)⁻¹ • (quatNorm (-1 : ℝ) (-1 : ℝ) x • x ^ (k - 1)) =
          (quatNorm (-1 : ℝ) (-1 : ℝ) x)⁻¹ •
            (quatNorm (-1 : ℝ) (-1 : ℝ) x • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)])) :=
      congrArg ((quatNorm (-1 : ℝ) (-1 : ℝ) x)⁻¹ • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, one_smul] at h2
    exact h2
  have hnorm_pow : quatNorm (-1 : ℝ) (-1 : ℝ) x ^ (k - 1) = 1 := by
    rw [← quatNorm_pow (-1 : ℝ) (-1 : ℝ) x (k - 1), hpow_pred]
    simp [quatNorm_apply]
  have hnorm_one : quatNorm (-1 : ℝ) (-1 : ℝ) x = 1 :=
    eq_one_of_pos_of_pow_eq_one hpos (by omega) hnorm_pow
  exact ⟨hne, hpow_pred, hnorm_pow, hnorm_one⟩

private theorem unitalMulPow_succ_left {A : Type*} [MulOneClass A]
    (x : A) (m : ℕ) :
    unitalMulPow x (m + 1) = x * unitalMulPow x m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [unitalMulPow_succ, unitalMulPow_succ, rightMulPow_succ]

private theorem oct_star_mul_mul {K : Type*} [CommRing K] {a b c : K}
    (x y : GenOctonion K a b c) :
    star x * (x * y) = octNorm a b c x • y := by
  ext <;> simp [octNorm_eq_coords] <;> ring

/-- Equation (5) and norm-one reduction in the real division octonion algebra
$\mathbb{O}(-1,-1,-1)$ (`main.tex:489-499`): if $x \neq 0$, $k > 1$, and $x^k = x$, then
$\mathbf{n}(x) \neq 0$, $x^{k-1} = 1$, $\mathbf{n}(x)^{k-1} = 1$, and $\mathbf{n}(x) = 1$. -/
theorem real_oct_kPotent_pow_pred_eq_one_and_norm_eq_one
    {x : GenOctonion ℝ (-1) (-1) (-1)} {k : ℕ}
    (hk : 1 < k) (hx : x ≠ 0) (hxk : unitalMulPow x k = x) :
    octNorm (-1) (-1) (-1) x ≠ 0 ∧
    unitalMulPow x (k - 1) = 1 ∧
    octNorm (-1) (-1) (-1) x ^ (k - 1) = 1 ∧
    octNorm (-1) (-1) (-1) x = 1 := by
  have hpos : 0 < octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x := real_octNorm_neg_one_pos hx
  have hne : octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x ≠ 0 := ne_of_gt hpos
  have hstar_mul :
      star x * x = octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x • (1 : GenOctonion ℝ (-1) (-1) (-1)) :=
    (oct_add_and_mul_star (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x).2.2
  have hpow_pred : unitalMulPow x (k - 1) = 1 := by
    have hk_split : x * unitalMulPow x (k - 1) = x := by
      rw [← unitalMulPow_succ_left x (k - 1), Nat.sub_add_cancel (by omega)]
      exact hxk
    have h1 : star x * (x * unitalMulPow x (k - 1)) = star x * x :=
      congrArg (star x * ·) hk_split
    rw [oct_star_mul_mul, hstar_mul] at h1
    have h2 :
        (octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x)⁻¹ •
            (octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x • unitalMulPow x (k - 1)) =
          (octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x)⁻¹ •
            (octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x • (1 : GenOctonion ℝ (-1) (-1) (-1))) :=
      congrArg ((octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x)⁻¹ • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, one_smul] at h2
    exact h2
  have hnorm_pow : octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x ^ (k - 1) = 1 := by
    rw [← octNorm_unitalMulPow (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x (k - 1), hpow_pred]
    simp [octNorm_eq_coords]
  have hnorm_one : octNorm (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x = 1 :=
    eq_one_of_pos_of_pow_eq_one hpos (by omega) hnorm_pow
  exact ⟨hne, hpow_pred, hnorm_pow, hnorm_one⟩

end DivisionReduction

/-! ### 2. Polar form, De Moivre's formula, and $k$-potent solutions (`main.tex:500-525`) -/

section PolarDeMoivre

/-- Pure imaginary part $x_1 f_1 + x_2 f_2 + x_3 f_3 = \langle 0, x_1, x_2, x_3 \rangle$ of a
generalized quaternion $x \in \mathbb{H}(a,b)$ (`main.tex:507`). -/
def quatPurePart {K : Type*} [CommRing K] {a b : K} (x : ℍ[K,a,0,b]) : ℍ[K,a,0,b] :=
  ⟨0, x.imI, x.imJ, x.imK⟩

theorem quatPurePart_def {K : Type*} [CommRing K] {a b : K} (x : ℍ[K,a,0,b]) :
    quatPurePart x = (⟨0, x.imI, x.imJ, x.imK⟩ : ℍ[K,a,0,b]) := by rfl

@[simp] theorem re_quatPurePart {K : Type*} [CommRing K] {a b : K} (x : ℍ[K,a,0,b]) :
    (quatPurePart x).re = 0 := by rfl

@[simp] theorem imI_quatPurePart {K : Type*} [CommRing K] {a b : K} (x : ℍ[K,a,0,b]) :
    (quatPurePart x).imI = x.imI := by rfl

@[simp] theorem imJ_quatPurePart {K : Type*} [CommRing K] {a b : K} (x : ℍ[K,a,0,b]) :
    (quatPurePart x).imJ = x.imJ := by rfl

@[simp] theorem imK_quatPurePart {K : Type*} [CommRing K] {a b : K} (x : ℍ[K,a,0,b]) :
    (quatPurePart x).imK = x.imK := by rfl

/-- Pure imaginary part $x_1 f_1 + \dots + x_7 f_7$ of a generalized octonion
$x \in \mathbb{O}(a,b,c)$. -/
def octPurePart {K : Type*} [CommRing K] {a b c : K} (x : GenOctonion K a b c) :
    GenOctonion K a b c :=
  ⟨quatPurePart x.fst, x.snd⟩

@[simp] theorem octPurePart_fst {K : Type*} [CommRing K] {a b c : K} (x : GenOctonion K a b c) :
    (octPurePart x).fst = quatPurePart x.fst := by rfl

@[simp] theorem octPurePart_snd {K : Type*} [CommRing K] {a b c : K} (x : GenOctonion K a b c) :
    (octPurePart x).snd = x.snd := by rfl

/-- Unit pure imaginary quaternion $\theta = (x_1 f_1 + x_2 f_2 + x_3 f_3) /
\sqrt{x_1^2 + x_2^2 + x_3^2} \in \mathbb{H}(-1,-1)$ satisfying $\theta^2 = -1$ and polar
decomposition $x = x_0 + \sqrt{x_1^2 + x_2^2 + x_3^2}\,\theta$ (`main.tex:503-513`). -/
theorem quat_pureUnit_sq_eq_neg_one (x : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)])
    (hv : 0 < x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2) :
    let v := Real.sqrt (x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2)
    let θ := v⁻¹ • quatPurePart x
    θ ^ 2 = -1 ∧ x = x.re • 1 + v • θ := by
  dsimp only
  set s := x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2
  set v := Real.sqrt s
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hv
  have hv_ne : v ≠ 0 := ne_of_gt hv_pos
  have hv_sq : v * v = s := Real.mul_self_sqrt (le_of_lt hv)
  have hpure_sq :
      quatPurePart x * quatPurePart x = (-s) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) := by
    ext <;> simp [s] <;> ring
  refine ⟨?_, ?_⟩
  · rw [sq, smul_mul_smul_comm, hpure_sq, smul_smul]
    have hcoeff : v⁻¹ * v⁻¹ * -s = -1 := by
      rw [← mul_inv, hv_sq, mul_neg, inv_mul_cancel₀ (ne_of_gt hv)]
    rw [hcoeff, neg_one_smul]
  · rw [smul_smul, mul_inv_cancel₀ hv_ne, one_smul]
    ext <;> simp

/-- Full polar decomposition of a unit real quaternion $x \in \mathbb{H}(-1,-1)$ with
$x_0 \in (-1, 1)$ (`main.tex:500-513`): with $\alpha = \arccos(x_0) \in (0, \pi)$ and
$\theta = (x_1 f_1 + x_2 f_2 + x_3 f_3) / \sqrt{x_1^2 + x_2^2 + x_3^2}$, we have
$\cos \alpha = x_0$, $\sin \alpha = \sqrt{x_1^2 + x_2^2 + x_3^2}$, $\theta_0 = 0$,
$\theta^2 = -1$, and $x = \cos \alpha + \theta \sin \alpha$. -/
theorem quat_polar_decomp (x : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)])
    (hn : quatNorm (-1) (-1) x = 1) (hx0 : -1 < x.re ∧ x.re < 1) :
    let α := Real.arccos x.re
    let v := Real.sqrt (x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2)
    let θ := v⁻¹ • quatPurePart x
    0 < α ∧ α < Real.pi ∧
    Real.cos α = x.re ∧
    Real.sin α = v ∧
    θ.re = 0 ∧
    θ ^ 2 = -1 ∧
    x = Real.cos α • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) + Real.sin α • θ := by
  dsimp only
  have hs_eq : x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 - x.re ^ 2 := by
    have h := quatNorm_apply (-1 : ℝ) (-1 : ℝ) x
    linarith
  have hs_pos : 0 < x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by
    rw [hs_eq]
    nlinarith [hx0.1, hx0.2]
  have hcos : Real.cos (Real.arccos x.re) = x.re :=
    Real.cos_arccos (le_of_lt hx0.1) (le_of_lt hx0.2)
  have hsin : Real.sin (Real.arccos x.re) = Real.sqrt (x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2) := by
    rw [Real.sin_arccos, hs_eq]
  obtain ⟨hθsq, hdecomp⟩ := quat_pureUnit_sq_eq_neg_one x hs_pos
  refine ⟨Real.arccos_pos.mpr hx0.2, Real.arccos_lt_pi.mpr hx0.1, hcos, hsin, ?_, hθsq, ?_⟩
  · simp
  · rw [hcos, hsin]
    exact hdecomp

/-- Full polar decomposition of a unit real octonion $x \in \mathbb{O}(-1,-1,-1)$ with
$x_0 \in (-1, 1)$ (`main.tex:500-513`): with $\alpha = \arccos(x_0) \in (0, \pi)$ and
$\theta = \mathrm{Im}(x) / \|\mathrm{Im}(x)\|$, we have $\cos \alpha = x_0$,
$\sin \alpha = \|\mathrm{Im}(x)\|$, $\theta_0 = 0$, $\theta \cdot \theta = -1$, and
$x = \cos \alpha + \theta \sin \alpha$. -/
theorem oct_polar_decomp (x : GenOctonion ℝ (-1) (-1) (-1))
    (hn : octNorm (-1) (-1) (-1) x = 1) (hx0 : -1 < x.fst.re ∧ x.fst.re < 1) :
    let α := Real.arccos x.fst.re
    let s := x.fst.imI ^ 2 + x.fst.imJ ^ 2 + x.fst.imK ^ 2 +
      x.snd.re ^ 2 + x.snd.imI ^ 2 + x.snd.imJ ^ 2 + x.snd.imK ^ 2
    let v := Real.sqrt s
    let θ := v⁻¹ • octPurePart x
    0 < α ∧ α < Real.pi ∧
    Real.cos α = x.fst.re ∧
    Real.sin α = v ∧
    θ.fst.re = 0 ∧
    θ * θ = -1 ∧
    x = Real.cos α • (1 : GenOctonion ℝ (-1) (-1) (-1)) + Real.sin α • θ := by
  dsimp only
  set s := x.fst.imI ^ 2 + x.fst.imJ ^ 2 + x.fst.imK ^ 2 +
    x.snd.re ^ 2 + x.snd.imI ^ 2 + x.snd.imJ ^ 2 + x.snd.imK ^ 2
  set v := Real.sqrt s
  have hs_eq : s = 1 - x.fst.re ^ 2 := by
    have h := octNorm_eq_coords (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x
    linarith
  have hs_pos : 0 < s := by
    rw [hs_eq]
    nlinarith [hx0.1, hx0.2]
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hs_pos
  have hv_ne : v ≠ 0 := ne_of_gt hv_pos
  have hv_sq : v * v = s := Real.mul_self_sqrt (le_of_lt hs_pos)
  have hcos : Real.cos (Real.arccos x.fst.re) = x.fst.re :=
    Real.cos_arccos (le_of_lt hx0.1) (le_of_lt hx0.2)
  have hsin : Real.sin (Real.arccos x.fst.re) = v := by
    rw [Real.sin_arccos, ← hs_eq]
  have hpure_sq :
      octPurePart x * octPurePart x = (-s) • (1 : GenOctonion ℝ (-1) (-1) (-1)) := by
    ext <;> simp [s] <;> ring
  refine ⟨Real.arccos_pos.mpr hx0.2, Real.arccos_lt_pi.mpr hx0.1, hcos, hsin, ?_, ?_, ?_⟩
  · simp
  · rw [smul_mul_smul_comm, hpure_sq, smul_smul]
    have hcoeff : v⁻¹ * v⁻¹ * -s = -1 := by
      rw [← mul_inv, hv_sq, mul_neg, inv_mul_cancel₀ (ne_of_gt hs_pos)]
    rw [hcoeff, neg_one_smul]
  · rw [hcos, hsin, smul_smul, mul_inv_cancel₀ hv_ne, one_smul]
    ext <;> simp

/-- De Moivre's formula in $\mathbb{H}(a,b)$ over $\mathbb{R}$ (`main.tex:514-519`):
for any $\theta \in \mathbb{H}(a,b)$ with $\theta^2 = -1$,
$(\cos \alpha + \theta \sin \alpha)^n = \cos(n \alpha) + \theta \sin(n \alpha)$. -/
theorem quat_deMoivre {a b : ℝ} (θ : ℍ[ℝ,a,0,b]) (hθ : θ ^ 2 = -1) (α : ℝ) (n : ℕ) :
    (Real.cos α • (1 : ℍ[ℝ,a,0,b]) + Real.sin α • θ) ^ n =
      Real.cos (n * α) • (1 : ℍ[ℝ,a,0,b]) + Real.sin (n * α) • θ := by
  have hθ_mul : θ * θ = -(1 : ℍ[ℝ,a,0,b]) := by
    simpa [sq] using hθ
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ, ih]
    have hangle : ((m + 1 : ℕ) : ℝ) * α = (m : ℝ) * α + α := by
      push_cast
      ring
    rw [hangle, Real.cos_add, Real.sin_add]
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hθ_mul, smul_neg]
    ext <;> simp <;> ring

/-- De Moivre's formula in $\mathbb{O}(a,b,c)$ over $\mathbb{R}$ (`main.tex:514-519`):
for any $\theta \in \mathbb{O}(a,b,c)$ with $\theta \cdot \theta = -1$,
$(\cos \alpha + \theta \sin \alpha)^n = \cos(n \alpha) + \theta \sin(n \alpha)$. -/
theorem oct_deMoivre {a b c : ℝ} (θ : GenOctonion ℝ a b c) (hθ : θ * θ = -1) (α : ℝ) (n : ℕ) :
    unitalMulPow (Real.cos α • (1 : GenOctonion ℝ a b c) + Real.sin α • θ) n =
      Real.cos (n * α) • (1 : GenOctonion ℝ a b c) + Real.sin (n * α) • θ := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [unitalMulPow_succ_left, ih]
    have hangle : ((m + 1 : ℕ) : ℝ) * α = α + (m : ℝ) * α := by
      push_cast
      ring
    rw [hangle, Real.cos_add, Real.sin_add]
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hθ, smul_neg]
    ext <;> simp <;> ring

private theorem cos_lt_one_of_pos_of_lt_two_pi {φ : ℝ} (h0 : 0 < φ) (h2 : φ < 2 * Real.pi) :
    Real.cos φ < 1 := by
  by_cases hpi : φ ≤ Real.pi
  · have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hpi h0
    simpa [Real.cos_zero] using hlt
  · push Not at hpi
    have h0' : 0 < 2 * Real.pi - φ := by linarith
    have hpi' : 2 * Real.pi - φ ≤ Real.pi := by linarith
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hpi' h0'
    rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt
    exact hlt

/-- General trigonometric solutions to Equation (5) in $\mathbb{H}(a,b)$ (`main.tex:520-524`):
for any integer multiple $m \in \mathbb{N}$, any $k > 1$, and any $\theta \in \mathbb{H}(a,b)$ with
$\theta^2 = -1$, $x = \cos \frac{2 m \pi}{k-1} + \theta \sin \frac{2 m \pi}{k-1}$ satisfies
$x^{k-1} = 1$ and $x^k = x$. -/
theorem quat_cos_sin_two_pi_mul_div_pow_pred {a b : ℝ} (θ : ℍ[ℝ,a,0,b]) (hθ : θ ^ 2 = -1)
    {k : ℕ} (hk : 1 < k) (m : ℕ) :
    let α := 2 * (m : ℝ) * Real.pi / (k - 1 : ℕ)
    let x := Real.cos α • (1 : ℍ[ℝ,a,0,b]) + Real.sin α • θ
    x ^ (k - 1) = 1 ∧ x ^ k = x := by
  dsimp only
  set α := 2 * (m : ℝ) * Real.pi / (k - 1 : ℕ)
  set x := Real.cos α • (1 : ℍ[ℝ,a,0,b]) + Real.sin α • θ
  have hk_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hangle : ((k - 1 : ℕ) : ℝ) * α = (m : ℝ) * (2 * Real.pi) := by
    dsimp [α]
    rw [mul_div_cancel₀ _ hk_ne]
    ring
  have hsin_zero : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    have h2m : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [h2m, Real.sin_nat_mul_pi]
  have hpow : x ^ (k - 1) = 1 := by
    rw [quat_deMoivre θ hθ α (k - 1), hangle, Real.cos_nat_mul_two_pi, hsin_zero,
      one_smul, zero_smul, add_zero]
  have hpow_k : x ^ k = x := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [hk_eq, pow_succ, hpow, one_mul]
  exact ⟨hpow, hpow_k⟩

/-- Trigonometric solution to Equation (5) in $\mathbb{H}(a,b)$ (`main.tex:520-524`): for any
$\theta \in \mathbb{H}(a,b)$ over $\mathbb{R}$ with $\theta^2 = -1$ and any $k > 1$,
$x = \cos \frac{2\pi}{k-1} + \theta \sin \frac{2\pi}{k-1}$ satisfies $x^{k-1} = 1$ and
$x^k = x$. -/
theorem quat_cos_sin_two_pi_div_pow_pred {a b : ℝ} (θ : ℍ[ℝ,a,0,b]) (hθ : θ ^ 2 = -1)
    {k : ℕ} (hk : 1 < k) :
    let α := 2 * Real.pi / (k - 1 : ℕ)
    let x := Real.cos α • (1 : ℍ[ℝ,a,0,b]) + Real.sin α • θ
    x ^ (k - 1) = 1 ∧ x ^ k = x := by
  simpa using quat_cos_sin_two_pi_mul_div_pow_pred θ hθ hk 1

/-- Strict $k$-potency of the canonical trigonometric solution
$x = \cos \frac{2\pi}{k-1} + \theta \sin \frac{2\pi}{k-1}$ in $\mathbb{H}(a,b)$
(`main.tex:520-524`): whenever $\theta_0 = 0$, $\theta^2 = -1$, and $k > 1$, $x$ has exact
$k$-potency index $k$ (`IsKPotent x k`). -/
theorem quat_cos_sin_two_pi_div_isKPotent {a b : ℝ} (θ : ℍ[ℝ,a,0,b])
    (hθre : θ.re = 0) (hθ : θ ^ 2 = -1) {k : ℕ} (hk : 1 < k) :
    let α := 2 * Real.pi / (k - 1 : ℕ)
    IsKPotent (Real.cos α • (1 : ℍ[ℝ,a,0,b]) + Real.sin α • θ) k := by
  dsimp only
  set α := 2 * Real.pi / (k - 1 : ℕ)
  set x := Real.cos α • (1 : ℍ[ℝ,a,0,b]) + Real.sin α • θ
  obtain ⟨hpred, hxk⟩ := quat_cos_sin_two_pi_div_pow_pred θ hθ hk
  rw [isKPotent_iff, unitalMulPow_eq_pow]
  refine ⟨hk, hxk, fun m hm1 hmk hxm ↦ ?_⟩
  rw [unitalMulPow_eq_pow] at hxm
  have hxm_pred : x ^ (m - 1) = 1 := by
    have hmul : x * x ^ (k - 2) = 1 := by
      have hk2 : (k - 2) + 1 = k - 1 := by omega
      rw [← pow_succ', hk2, hpred]
    calc
      x ^ (m - 1) = x ^ (m - 1) * (x * x ^ (k - 2)) := by rw [hmul, mul_one]
      _ = (x ^ (m - 1) * x) * x ^ (k - 2) := by rw [mul_assoc]
      _ = x ^ m * x ^ (k - 2) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = x * x ^ (k - 2) := by rw [hxm]
      _ = 1 := hmul
  have hre : Real.cos (((m - 1 : ℕ) : ℝ) * α) = 1 := by
    have h := congrArg QuaternionAlgebra.re hxm_pred
    rw [quat_deMoivre θ hθ α (m - 1)] at h
    simpa [hθre] using h
  have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_lt : ((m - 1 : ℕ) : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have hphi_pos : 0 < ((m - 1 : ℕ) : ℝ) * α := by
    dsimp [α]
    positivity
  have hphi_lt : ((m - 1 : ℕ) : ℝ) * α < 2 * Real.pi := by
    dsimp [α]
    rw [mul_div_assoc', div_lt_iff₀ hk_pos]
    nlinarith [Real.pi_pos]
  exact ne_of_lt (cos_lt_one_of_pos_of_lt_two_pi hphi_pos hphi_lt) hre

/-- Trigonometric solution to Equation (5) in $\mathbb{O}(a,b,c)$ (`main.tex:520-524`): for any
$\theta \in \mathbb{O}(a,b,c)$ over $\mathbb{R}$ with $\theta \cdot \theta = -1$ and any $k > 1$,
$x = \cos \frac{2\pi}{k-1} + \theta \sin \frac{2\pi}{k-1}$ satisfies $x^{k-1} = 1$ and
$x^k = x$. -/
theorem oct_cos_sin_two_pi_div_pow_pred {a b c : ℝ} (θ : GenOctonion ℝ a b c) (hθ : θ * θ = -1)
    {k : ℕ} (hk : 1 < k) :
    let α := 2 * Real.pi / (k - 1 : ℕ)
    let x := Real.cos α • (1 : GenOctonion ℝ a b c) + Real.sin α • θ
    unitalMulPow x (k - 1) = 1 ∧ unitalMulPow x k = x := by
  dsimp only
  set α := 2 * Real.pi / (k - 1 : ℕ)
  set x := Real.cos α • (1 : GenOctonion ℝ a b c) + Real.sin α • θ
  have hk_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hangle : ((k - 1 : ℕ) : ℝ) * α = 2 * Real.pi := by
    dsimp [α]
    exact mul_div_cancel₀ (2 * Real.pi) hk_ne
  have hpow : unitalMulPow x (k - 1) = 1 := by
    rw [oct_deMoivre θ hθ α (k - 1), hangle, Real.cos_two_pi, Real.sin_two_pi, one_smul,
      zero_smul, add_zero]
  have hpow_k : unitalMulPow x k = x := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [hk_eq, unitalMulPow_succ_left, hpow, mul_one]
  exact ⟨hpow, hpow_k⟩

/-- Strict $k$-potency of the canonical trigonometric solution
$x = \cos \frac{2\pi}{k-1} + \theta \sin \frac{2\pi}{k-1}$ in $\mathbb{O}(a,b,c)$
(`main.tex:520-524`): whenever $\theta_0 = 0$, $\theta \cdot \theta = -1$, and $k > 1$, $x$ has
exact $k$-potency index $k$ (`IsKPotent x k`). -/
theorem oct_cos_sin_two_pi_div_isKPotent {a b c : ℝ} (θ : GenOctonion ℝ a b c)
    (hθre : θ.fst.re = 0) (hθ : θ * θ = -1) {k : ℕ} (hk : 1 < k) :
    let α := 2 * Real.pi / (k - 1 : ℕ)
    IsKPotent (Real.cos α • (1 : GenOctonion ℝ a b c) + Real.sin α • θ) k := by
  dsimp only
  set α := 2 * Real.pi / (k - 1 : ℕ)
  set x := Real.cos α • (1 : GenOctonion ℝ a b c) + Real.sin α • θ
  have : IsPowerAssociative (GenOctonion ℝ a b c) :=
    (oct_isAlternative_flexible_powerAssociative a b c).2.2
  obtain ⟨hpred, hxk⟩ := oct_cos_sin_two_pi_div_pow_pred θ hθ hk
  rw [isKPotent_iff]
  refine ⟨hk, hxk, fun m hm1 hmk hxm ↦ ?_⟩
  have hxm_pred : unitalMulPow x (m - 1) = 1 := by
    have hmul : unitalMulPow x (m - 1) * unitalMulPow x (k - 1) = unitalMulPow x (m - 1) := by
      rw [hpred, mul_one]
    have hsum : (m - 1) + (k - 1) = m + (k - 2) := by omega
    have hmul2 : unitalMulPow x (m - 1) = unitalMulPow x (k - 1) := by
      calc
        unitalMulPow x (m - 1) = unitalMulPow x (m - 1) * unitalMulPow x (k - 1) := hmul.symm
        _ = unitalMulPow x ((m - 1) + (k - 1)) := (unitalMulPow_add x (m - 1) (k - 1)).symm
        _ = unitalMulPow x (m + (k - 2)) := by rw [hsum]
        _ = unitalMulPow x m * unitalMulPow x (k - 2) := unitalMulPow_add x m (k - 2)
        _ = x * unitalMulPow x (k - 2) := by rw [hxm]
        _ = unitalMulPow x ((k - 2) + 1) := (unitalMulPow_succ_left x (k - 2)).symm
        _ = unitalMulPow x (k - 1) := by congr 1; omega
    rw [hmul2, hpred]
  have hre : Real.cos (((m - 1 : ℕ) : ℝ) * α) = 1 := by
    have h := congrArg (fun y : GenOctonion ℝ a b c ↦ y.fst.re) hxm_pred
    rw [oct_deMoivre θ hθ α (m - 1)] at h
    simpa [hθre] using h
  have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_lt : ((m - 1 : ℕ) : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have hphi_pos : 0 < ((m - 1 : ℕ) : ℝ) * α := by
    dsimp [α]
    positivity
  have hphi_lt : ((m - 1 : ℕ) : ℝ) * α < 2 * Real.pi := by
    dsimp [α]
    rw [mul_div_assoc', div_lt_iff₀ hk_pos]
    nlinarith [Real.pi_pos]
  exact ne_of_lt (cos_lt_one_of_pos_of_lt_two_pi hphi_pos hphi_lt) hre

/-- Sharp polar classification of solutions to Equation (5) ($x^{k-1} = 1$) in the real division
quaternion algebra $\mathbb{H}(-1,-1)$ with $x_0 \in (-1, 1)$ (`main.tex:500-524`): every such
solution has the form $x = \cos \frac{2 m \pi}{k-1} + \theta \sin \frac{2 m \pi}{k-1}$ for some
integer $1 \le m < k - 1$ and pure imaginary unit $\theta$ ($\theta_0 = 0, \theta^2 = -1$). -/
theorem real_quat_pow_eq_one_polar_classification
    {x : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]} {k : ℕ} (hk : 1 < k)
    (hpow : x ^ (k - 1) = 1) (hx0 : -1 < x.re ∧ x.re < 1) :
    ∃ (m : ℕ) (θ : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]),
      1 ≤ m ∧ m < k - 1 ∧ θ.re = 0 ∧ θ ^ 2 = -1 ∧
      x = Real.cos (2 * (m : ℝ) * Real.pi / (k - 1 : ℕ)) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) +
        Real.sin (2 * (m : ℝ) * Real.pi / (k - 1 : ℕ)) • θ := by
  have hx_ne : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hpow
    have hre := congrArg QuaternionAlgebra.re hpow
    norm_num at hre
  have hxk : x ^ k = x := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [hk_eq, pow_succ, hpow, one_mul]
  have hnorm : quatNorm (-1) (-1) x = 1 :=
    (real_quat_kPotent_pow_pred_eq_one_and_norm_eq_one hk hx_ne hxk).2.2.2
  obtain ⟨hα0, hαpi, hcos, hsin, hθre, hθsq, hx_eq⟩ := quat_polar_decomp x hnorm hx0
  set α := Real.arccos x.re
  set v := Real.sqrt (x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2)
  set θ := v⁻¹ • quatPurePart x
  have hcos_km1 : Real.cos (((k - 1 : ℕ) : ℝ) * α) = 1 := by
    have h1 := congrArg QuaternionAlgebra.re hpow
    rw [hx_eq, quat_deMoivre θ hθsq α (k - 1)] at h1
    simpa [hθre] using h1
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).mp hcos_km1
  have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_pos_real : (0 : ℝ) < (z : ℝ) := by
    have hmul_pos : 0 < ((k - 1 : ℕ) : ℝ) * α := mul_pos hk_pos hα0
    nlinarith [Real.pi_pos, hz]
  have hz_lt_real : (z : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have hmul_lt : ((k - 1 : ℕ) : ℝ) * α < ((k - 1 : ℕ) : ℝ) * Real.pi :=
      mul_lt_mul_of_pos_left hαpi hk_pos
    nlinarith [Real.pi_pos, hz]
  have hz_pos : (0 : ℤ) < z := by exact_mod_cast hz_pos_real
  have hz_lt : z < ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hz_lt_real
  refine ⟨z.toNat, θ, by omega, by omega, hθre, hθsq, ?_⟩
  have hz_cast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hz_pos)
  have hα_eq : α = 2 * ((z.toNat : ℕ) : ℝ) * Real.pi / ((k - 1 : ℕ) : ℝ) := by
    rw [hz_cast]
    have hk_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk_pos
    field_simp [hk_ne]
    linarith [hz]
  rwa [← hα_eq]

/-- Counterexample showing that the literal characterization at `main.tex:520-524` (stating that
every solution $x \in \mathbb{H}$ of $x^{k-1} = 1$ has the form
$\cos \frac{2\pi}{k-1} + \theta \sin \frac{2\pi}{k-1}$ without an integer multiple $m$) is false
even for strictly $k$-potent elements with $x_0 \in (-1, 1)$: for $k = 6$,
$x = \cos \frac{4\pi}{5} + f_1 \sin \frac{4\pi}{5} \in \mathbb{H}(-1,-1)$ has
$x_0 \in (-1, 1)$, $\mathbf{n}(x) = 1$, $x^5 = 1$, and `IsKPotent x 6`, yet cannot be written as
$\cos \frac{2\pi}{5} + \theta \sin \frac{2\pi}{5}$ for any pure imaginary unit $\theta$. -/
theorem sec3_pow_pred_form_counterexample :
    let x : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)] :=
      Real.cos (4 * Real.pi / 5) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) +
        Real.sin (4 * Real.pi / 5) • quatF1 (-1 : ℝ) (-1 : ℝ)
    (-1 < x.re ∧ x.re < 1) ∧
    quatNorm (-1) (-1) x = 1 ∧
    x ^ 5 = 1 ∧
    IsKPotent x 6 ∧
    ∀ θ : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)], θ.re = 0 → θ ^ 2 = -1 →
      x ≠ Real.cos (2 * Real.pi / 5) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) +
        Real.sin (2 * Real.pi / 5) • θ := by
  dsimp only
  set f1 := quatF1 (-1 : ℝ) (-1 : ℝ)
  set x : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)] :=
    Real.cos (4 * Real.pi / 5) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) +
      Real.sin (4 * Real.pi / 5) • f1
  have hf1_sq : f1 ^ 2 = -1 := by
    rw [sq]
    ext <;> simp [f1, quatF1_def]
  have hf1_re : f1.re = 0 := re_quatF1 (-1 : ℝ) (-1 : ℝ)
  have hcos_neg : Real.cos (4 * Real.pi / 5) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> linarith [Real.pi_pos]
  have hcos_gt : -1 < Real.cos (4 * Real.pi / 5) := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (le_refl Real.pi)
      (by linarith [Real.pi_pos] : 4 * Real.pi / 5 < Real.pi)
    simpa [Real.cos_pi] using hlt
  have hcos_pos : 0 < Real.cos (2 * Real.pi / 5) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hangle4 : 4 * Real.pi / 5 = 2 * ((2 : ℕ) : ℝ) * Real.pi / ((6 - 1 : ℕ) : ℝ) := by
    norm_num
  have hpow56 : x ^ 5 = 1 ∧ x ^ 6 = x := by
    have h := quat_cos_sin_two_pi_mul_div_pow_pred f1 hf1_sq (k := 6) (by decide) 2
    simpa only [← hangle4, x] using h
  refine ⟨⟨?_, ?_⟩, ?_, hpow56.1, ?_, ?_⟩
  · simpa [x, hf1_re] using hcos_gt
  · have : Real.cos (4 * Real.pi / 5) < 1 := by linarith
    simpa [x, hf1_re] using this
  · simp only [quatNorm_apply, x, f1, quatF1_def]
    norm_num
  · rw [isKPotent_iff, unitalMulPow_eq_pow]
    refine ⟨by decide, hpow56.2, fun m hm1 hm6 hxm ↦ ?_⟩
    rw [unitalMulPow_eq_pow] at hxm
    have hxm_pred : x ^ (m - 1) = 1 := by
      calc
        x ^ (m - 1) = x ^ (m - 1) * (x * x ^ 4) := by
          have h15 : x * x ^ 4 = 1 := by rw [← pow_succ', hpow56.1]
          rw [h15, mul_one]
        _ = (x ^ (m - 1) * x) * x ^ 4 := by rw [mul_assoc]
        _ = x ^ m * x ^ 4 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = x * x ^ 4 := by rw [hxm]
        _ = 1 := by rw [← pow_succ', hpow56.1]
    have hre : Real.cos (((m - 1 : ℕ) : ℝ) * (4 * Real.pi / 5)) = 1 := by
      have h := congrArg QuaternionAlgebra.re hxm_pred
      rw [quat_deMoivre f1 hf1_sq (4 * Real.pi / 5) (m - 1)] at h
      simpa [hf1_re] using h
    interval_cases m
    · have hlt := cos_lt_one_of_pos_of_lt_two_pi (φ := 4 * Real.pi / 5)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      norm_num at hre
      linarith
    · have hlt := cos_lt_one_of_pos_of_lt_two_pi (φ := 8 * Real.pi / 5)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have h8 : ((2 : ℕ) : ℝ) * (4 * Real.pi / 5) = 8 * Real.pi / 5 := by ring
      rw [h8] at hre
      linarith
    · have h12 : ((3 : ℕ) : ℝ) * (4 * Real.pi / 5) = 2 * Real.pi / 5 + 2 * Real.pi := by ring
      rw [h12, Real.cos_add_two_pi] at hre
      have hlt := cos_lt_one_of_pos_of_lt_two_pi (φ := 2 * Real.pi / 5)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      linarith
    · have h16 : ((4 : ℕ) : ℝ) * (4 * Real.pi / 5) = 6 * Real.pi / 5 + 2 * Real.pi := by ring
      rw [h16, Real.cos_add_two_pi] at hre
      have hlt := cos_lt_one_of_pos_of_lt_two_pi (φ := 6 * Real.pi / 5)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      linarith
  · intro θ hθre _ hEq
    have hre := congrArg QuaternionAlgebra.re hEq
    simp only [x, QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one,
      smul_eq_mul, mul_one, hf1_re, hθre, mul_zero, add_zero] at hre
    linarith

end PolarDeMoivre

/-! ### 3. Remark 8: split quaternion and octonion $k$-potent elements (`main.tex:596-604`) -/

section Remark8

/-- In $\mathbb{H}(a,b)$, if $\mathbf{n}(x) = 0$ then $x^k = \mathbf{t}(x)^{k-1} x$ for all
$k \ge 1$ (`main.tex:599-600`). -/
theorem quat_pow_of_norm_eq_zero {K : Type*} [CommRing K] {a b : K} {x : ℍ[K,a,0,b]}
    (hn : quatNorm a b x = 0) {k : ℕ} (hk : 1 ≤ k) :
    x ^ k = (quatTrace a b x ^ (k - 1)) • x := by
  have hsq : x * x = quatTrace a b x • x := by
    have hq := (quat_sq_sub_trace_smul_add_norm a b x).2
    rw [hn, zero_smul, add_zero, sub_eq_zero, sq] at hq
    exact hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp
  | succ n ih =>
    rw [Nat.add_right_comm, pow_succ, ih, smul_mul_assoc, hsq, smul_smul, ← pow_succ]

/-- In $\mathbb{O}(a,b,c)$, if $\mathbf{n}(x) = 0$ then $x^k = \mathbf{t}(x)^{k-1} x$ for all
$k \ge 1$ (`main.tex:599-600`). -/
theorem oct_pow_of_norm_eq_zero {K : Type*} [CommRing K] {a b c : K} {x : GenOctonion K a b c}
    (hn : octNorm a b c x = 0) {k : ℕ} (hk : 1 ≤ k) :
    unitalMulPow x k = (octTrace a b c x ^ (k - 1)) • x := by
  have hsq : x * x = octTrace a b c x • x := by
    have hq := (oct_sq_sub_trace_smul_add_norm a b c x).2
    rw [hn, zero_smul, add_zero, sub_eq_zero] at hq
    exact hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp
  | succ n ih =>
    rw [Nat.add_right_comm, unitalMulPow_succ_left, ih, mul_smul_comm, hsq, smul_smul, ← pow_succ]

private theorem eq_one_or_neg_one_of_pow_eq_one {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hpow : r ^ m = 1) :
    r = 1 ∨ r = -1 := by
  have hr_ne : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hpow
    norm_num at hpow
  have habs_pos : 0 < |r| := abs_pos.mpr hr_ne
  have habs_pow : |r| ^ m = 1 := by
    rw [← abs_pow, hpow, abs_one]
  have habs_eq : |r| = 1 := eq_one_of_pos_of_pow_eq_one habs_pos hm habs_pow
  exact abs_eq (by norm_num) |>.mp habs_eq

/-- In $\mathbb{H}(a,b)$ over $\mathbb{R}$, any element $x$ with $\mathbf{n}(x) = 0$ and
$\mathbf{t}(x) = 1$ is idempotent ($2$-potent) (`main.tex:600-604`). -/
theorem quat_isKPotent_two_of_norm_zero_trace_one {a b : ℝ} {x : ℍ[ℝ,a,0,b]}
    (hn : quatNorm a b x = 0) (ht : quatTrace a b x = 1) :
    IsKPotent x 2 := by
  rw [isKPotent_two_iff, ← sq, quat_pow_of_norm_eq_zero hn (by decide), ht]
  simp

/-- In $\mathbb{H}(a,b)$ over $\mathbb{R}$, any element $x$ with $\mathbf{n}(x) = 0$ and
$\mathbf{t}(x) = -1$ is strictly tripotent ($3$-potent) (`main.tex:600-604`). -/
theorem quat_isKPotent_three_of_norm_zero_trace_neg_one {a b : ℝ} {x : ℍ[ℝ,a,0,b]}
    (hn : quatNorm a b x = 0) (ht : quatTrace a b x = -1) :
    IsKPotent x 3 := by
  rw [isKPotent_three_iff]
  have hre : x.re = -1 / 2 := by
    have ht' := quatTrace_apply a b x
    linarith
  have hx2 : x * x = -x := by
    rw [← sq, quat_pow_of_norm_eq_zero hn (by decide), ht]
    simp
  refine ⟨?_, ?_⟩
  · have hx3 := quat_pow_of_norm_eq_zero hn (k := 3) (by decide)
    rw [ht] at hx3
    have hpow3 : x * (x * x) = x ^ 3 := by
      rw [pow_succ', sq]
    rw [hpow3, hx3]
    simp
  · rw [hx2]
    intro h
    have hre' := congrArg QuaternionAlgebra.re h
    simp only [QuaternionAlgebra.re_neg] at hre'
    linarith

/-- Remark 8 for real generalized quaternion algebras $\mathbb{H}(a,b)$ (`main.tex:596-604`):
if $x \in \mathbb{H}(a,b)$ over $\mathbb{R}$ is $k$-potent with $\mathbf{n}(x) = 0$ and
$\mathbf{t}(x) \neq 0$, then $\mathbf{t}(x)^k = \mathbf{t}(x)$,
$\mathbf{t}(x) \in \{1, -1\}$, $x_0 = \mathbf{t}(x)/2$, and either
$(\mathbf{t}(x) = 1 \wedge k = 2 \wedge x_0 = 1/2)$ or
$(\mathbf{t}(x) = -1 \wedge k = 3 \wedge x_0 = -1/2)$. -/
theorem remark8_real_quat_kPotent_of_norm_zero {a b : ℝ} {x : ℍ[ℝ,a,0,b]} {k : ℕ}
    (hx : IsKPotent x k) (hn : quatNorm a b x = 0) (ht : quatTrace a b x ≠ 0) :
    quatTrace a b x ^ k = quatTrace a b x ∧
    (quatTrace a b x = 1 ∨ quatTrace a b x = -1) ∧
    x.re = quatTrace a b x / 2 ∧
    (quatTrace a b x = 1 ∧ k = 2 ∧ x.re = 1 / 2 ∨
      quatTrace a b x = -1 ∧ k = 3 ∧ x.re = -1 / 2) := by
  obtain ⟨hk, hxk_unital, _⟩ := (isKPotent_iff x k).mp hx
  have hxk : x ^ k = x := by
    rwa [unitalMulPow_eq_pow] at hxk_unital
  have hre_eq : x.re = quatTrace a b x / 2 := by
    rw [quatTrace_apply]
    ring
  have hre_ne : x.re ≠ 0 := by
    rw [hre_eq]
    exact div_ne_zero ht (by norm_num)
  have hpow_trace : quatTrace a b x ^ (k - 1) = 1 := by
    have h1 : (quatTrace a b x ^ (k - 1)) • x = x := by
      rw [← quat_pow_of_norm_eq_zero hn (by omega), hxk]
    have hre1 := congrArg QuaternionAlgebra.re h1
    simp only [QuaternionAlgebra.re_smul, smul_eq_mul] at hre1
    exact mul_right_cancel₀ hre_ne (by linarith)
  have htk : quatTrace a b x ^ k = quatTrace a b x := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [hk_eq, pow_succ, hpow_trace, one_mul]
  have hcases : quatTrace a b x = 1 ∨ quatTrace a b x = -1 :=
    eq_one_or_neg_one_of_pow_eq_one (by omega) hpow_trace
  refine ⟨htk, hcases, hre_eq, ?_⟩
  rcases hcases with ht1 | ht_neg1
  · left
    have hk2 : IsKPotent x 2 := quat_isKPotent_two_of_norm_zero_trace_one hn ht1
    exact ⟨ht1, hx.unique hk2, by linarith⟩
  · right
    have hk3 : IsKPotent x 3 := quat_isKPotent_three_of_norm_zero_trace_neg_one hn ht_neg1
    exact ⟨ht_neg1, hx.unique hk3, by linarith⟩

/-- Remark 8 for real generalized octonion algebras $\mathbb{O}(a,b,c)$ (`main.tex:596-604`):
if $x \in \mathbb{O}(a,b,c)$ over $\mathbb{R}$ is $k$-potent with $\mathbf{n}(x) = 0$ and
$\mathbf{t}(x) \neq 0$, then $\mathbf{t}(x)^k = \mathbf{t}(x)$,
$\mathbf{t}(x) \in \{1, -1\}$, $x_0 = \mathbf{t}(x)/2$, and either
$(\mathbf{t}(x) = 1 \wedge k = 2 \wedge x_0 = 1/2)$ or
$(\mathbf{t}(x) = -1 \wedge k = 3 \wedge x_0 = -1/2)$. -/
theorem remark8_real_oct_kPotent_of_norm_zero {a b c : ℝ} {x : GenOctonion ℝ a b c} {k : ℕ}
    (hx : IsKPotent x k) (hn : octNorm a b c x = 0) (ht : octTrace a b c x ≠ 0) :
    octTrace a b c x ^ k = octTrace a b c x ∧
    (octTrace a b c x = 1 ∨ octTrace a b c x = -1) ∧
    x.fst.re = octTrace a b c x / 2 ∧
    (octTrace a b c x = 1 ∧ k = 2 ∧ x.fst.re = 1 / 2 ∨
      octTrace a b c x = -1 ∧ k = 3 ∧ x.fst.re = -1 / 2) := by
  obtain ⟨hk, hxk, _⟩ := (isKPotent_iff x k).mp hx
  have hre_eq : x.fst.re = octTrace a b c x / 2 := by
    rw [octTrace_apply]
    ring
  have hre_ne : x.fst.re ≠ 0 := by
    rw [hre_eq]
    exact div_ne_zero ht (by norm_num)
  have hpow_trace : octTrace a b c x ^ (k - 1) = 1 := by
    have h1 : (octTrace a b c x ^ (k - 1)) • x = x := by
      rw [← oct_pow_of_norm_eq_zero hn (by omega), hxk]
    have hre1 := congrArg (fun y : GenOctonion ℝ a b c ↦ y.fst.re) h1
    simp only [Double.smul_fst, QuaternionAlgebra.re_smul, smul_eq_mul] at hre1
    exact mul_right_cancel₀ hre_ne (by linarith)
  have htk : octTrace a b c x ^ k = octTrace a b c x := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [hk_eq, pow_succ, hpow_trace, one_mul]
  have hcases : octTrace a b c x = 1 ∨ octTrace a b c x = -1 :=
    eq_one_or_neg_one_of_pow_eq_one (by omega) hpow_trace
  refine ⟨htk, hcases, hre_eq, ?_⟩
  rcases hcases with ht1 | ht_neg1
  · left
    have hk2 : IsKPotent x 2 := by
      rw [isKPotent_two_iff]
      have h2 := oct_pow_of_norm_eq_zero hn (k := 2) (by decide)
      rw [ht1] at h2
      simpa using h2
    exact ⟨ht1, hx.unique hk2, by linarith⟩
  · right
    have hk3 : IsKPotent x 3 := by
      rw [isKPotent_three_iff]
      have h3 := oct_pow_of_norm_eq_zero hn (k := 3) (by decide)
      have h2 := oct_pow_of_norm_eq_zero hn (k := 2) (by decide)
      rw [ht_neg1] at h3 h2
      refine ⟨?_, ?_⟩
      · simpa using h3
      · have hx2 : x * x = -x := by simpa using h2
        rw [hx2]
        intro h
        have hre' := congrArg (fun y : GenOctonion ℝ a b c ↦ y.fst.re) h
        simp only [Double.neg_fst, QuaternionAlgebra.re_neg] at hre'
        linarith
    exact ⟨ht_neg1, hx.unique hk3, by linarith⟩

/-- Non-vacuity witness for Remark 8 in the real split octonion algebra $\mathbb{O}(-1,-1,1)$:
$x = \frac{1}{2}(1 + f_4)$ is idempotent ($k = 2$, $\mathbf{n}(x) = 0$, $\mathbf{t}(x) = 1$) and
$y = \frac{1}{2}(-1 + f_4)$ is tripotent ($k = 3$, $\mathbf{n}(y) = 0$, $\mathbf{t}(y) = -1$). -/
theorem remark8_real_oct_split_witness :
    let x : GenOctonion ℝ (-1 : ℝ) (-1 : ℝ) (1 : ℝ) := ⟨⟨1 / 2, 0, 0, 0⟩, ⟨1 / 2, 0, 0, 0⟩⟩
    let y : GenOctonion ℝ (-1 : ℝ) (-1 : ℝ) (1 : ℝ) := ⟨⟨-1 / 2, 0, 0, 0⟩, ⟨1 / 2, 0, 0, 0⟩⟩
    (octNorm (-1) (-1) 1 x = 0 ∧ octTrace (-1) (-1) 1 x = 1 ∧ IsKPotent x 2) ∧
    (octNorm (-1) (-1) 1 y = 0 ∧ octTrace (-1) (-1) 1 y = -1 ∧ IsKPotent y 3) := by
  dsimp only
  set x : GenOctonion ℝ (-1 : ℝ) (-1 : ℝ) (1 : ℝ) := ⟨⟨1 / 2, 0, 0, 0⟩, ⟨1 / 2, 0, 0, 0⟩⟩
  set y : GenOctonion ℝ (-1 : ℝ) (-1 : ℝ) (1 : ℝ) := ⟨⟨-1 / 2, 0, 0, 0⟩, ⟨1 / 2, 0, 0, 0⟩⟩
  have hnx : octNorm (-1) (-1) 1 x = 0 := by simp [octNorm_eq_coords, x]
  have htx : octTrace (-1) (-1) 1 x = 1 := by simp [octTrace_apply, x]
  have hny : octNorm (-1) (-1) 1 y = 0 := by simp [octNorm_eq_coords, y]; norm_num
  have hty : octTrace (-1) (-1) 1 y = -1 := by simp [octTrace_apply, y]; norm_num
  refine ⟨⟨hnx, htx, ?_⟩, ⟨hny, hty, ?_⟩⟩
  · rw [isKPotent_two_iff]
    have h2 := oct_pow_of_norm_eq_zero hnx (k := 2) (by decide)
    rw [htx] at h2
    simpa using h2
  · rw [isKPotent_three_iff]
    have h3 := oct_pow_of_norm_eq_zero hny (k := 3) (by decide)
    have h2 := oct_pow_of_norm_eq_zero hny (k := 2) (by decide)
    rw [hty] at h3 h2
    refine ⟨by simpa using h3, ?_⟩
    have hy2 : y * y = -y := by simpa using h2
    rw [hy2]
    intro h
    have hre := congrArg (fun z : GenOctonion ℝ (-1) (-1) 1 ↦ z.fst.re) h
    norm_num [y] at hre

/-- In $\mathbb{H}(a,b)$, any nonzero element $x$ with $\mathbf{n}(x) = 0$ and $\mathbf{t}(x) = 0$
is nilpotent with nilpotency index $2$ (`main.tex:603`, `main.tex:650-668`). -/
theorem quat_nilpotent_two_of_norm_zero_trace_zero {K : Type*} [CommRing K] {a b : K}
    {x : ℍ[K,a,0,b]} (hn : quatNorm a b x = 0) (ht : quatTrace a b x = 0) (hx : x ≠ 0) :
    IsNilpotentWithIndex x 2 := by
  rw [isNilpotentWithIndex_iff, unitalMulPow_eq_pow]
  refine ⟨by decide, ?_, ?_⟩
  · rw [quat_pow_of_norm_eq_zero hn (by decide), ht]
    simp
  · intro m hm1 hm2
    have hm : m = 1 := by omega
    subst hm
    simpa using hx

/-- In $\mathbb{O}(a,b,c)$, any nonzero element $x$ with $\mathbf{n}(x) = 0$ and
$\mathbf{t}(x) = 0$ is nilpotent with nilpotency index $2$ (`main.tex:603`). -/
theorem oct_nilpotent_two_of_norm_zero_trace_zero {K : Type*} [CommRing K] {a b c : K}
    {x : GenOctonion K a b c} (hn : octNorm a b c x = 0) (ht : octTrace a b c x = 0)
    (hx : x ≠ 0) :
    IsNilpotentWithIndex x 2 := by
  rw [isNilpotentWithIndex_iff]
  refine ⟨by decide, ?_, ?_⟩
  · rw [oct_pow_of_norm_eq_zero hn (by decide), ht]
    simp
  · intro m hm1 hm2
    have hm : m = 1 := by omega
    subst hm
    simpa using hx

end Remark8

end Papers.arxiv_2411_03856
