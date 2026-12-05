module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyang Tang, Shuqiang Zhu, "On the
   Nonexistence of Centered Co-Circular Central Configurations With Three Unequal masses",
   arXiv:2407.04702 (v1), https://arxiv.org/abs/2407.04702v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04702.Dihedral

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cyclic Quadrilateral Inverse-Power Inequality (`lemma:keyquadri`)

Proves Lemma `\label{lemma:keyquadri}` of `arXiv:2407.04702v1` (illustrated in
`\label{fig:2quadri}`): for any four points $A, B, C, D$ ordered counterclockwise on a circle and
any $\alpha > 0$,
$$\frac{1}{AC^\alpha} + \frac{1}{BD^\alpha} -
\left(\frac{1}{AD^\alpha} + \frac{1}{BC^\alpha}\right) < 0,$$
together with its specialization to `potentialMatrix` and alternating-sign vectors in
`potentialQuadForm`.

## Main declarations

- `Papers.arxiv_2407_04702.keyquadri_angles`,
  `Papers.arxiv_2407_04702.keyquadri_circle`: cyclic quadrilateral inverse-power inequality on
  the unit circle and on an arbitrary planar circle of center `c₀` and radius `R > 0`.
- `Papers.arxiv_2407_04702.keyquadri_potentialMatrix`: matrix-entry inequality
  `H_θ(i, k) + H_θ(j, l) - (H_θ(i, l) + H_θ(j, k)) < 0` for `i < j < k < l` and
  `θ ∈ 𝒦₀`.
- `Papers.arxiv_2407_04702.potentialQuadForm_neg_eq`,
  `Papers.arxiv_2407_04702.potentialQuadForm_alternating_neg`: negative definiteness of
  `potentialQuadForm` on alternating $\pm c$ vectors along the circle.

## Source correspondence

From `n+3_20241009.tex` (`arXiv:2407.04702v1`):
- Section `\label{sec:basic}` (L231–247): `\label{lemma:keyquadri}` and `\label{fig:2quadri}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04702

open Dynamics PaperLib.Dynamics.NBodyGeometry
open scoped Real

/-! ### Strict convexity of $(2 \sin t)^{-\alpha}$ on $(0, \pi)$ -/

section HalfSinConvex

private noncomputable def halfSinKernel (α t : ℝ) : ℝ :=
  (2 * Real.sin t) ^ (-α)

private noncomputable def halfSinKernelDeriv (α t : ℝ) : ℝ :=
  -2 * α * Real.cos t * (2 * Real.sin t) ^ (-α - 1)

private noncomputable def halfSinKernelDeriv2 (α t : ℝ) : ℝ :=
  4 * α * (1 + α * Real.cos t ^ 2) * (2 * Real.sin t) ^ (-α - 2)

private lemma two_sin_pos_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    0 < 2 * Real.sin t :=
  mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)

private lemma hasDerivAt_halfSinKernel (α : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    HasDerivAt (halfSinKernel α) (halfSinKernelDeriv α t) t := by
  have hpos := two_sin_pos_Ioo ht
  have hsin : HasDerivAt (fun u : ℝ ↦ 2 * Real.sin u) (2 * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul 2
  have hd := hsin.rpow_const (p := -α) (Or.inl hpos.ne')
  refine hd.congr_deriv ?_
  dsimp only [halfSinKernelDeriv]
  ring

private lemma hasDerivAt_halfSinKernelDeriv (α : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    HasDerivAt (halfSinKernelDeriv α) (halfSinKernelDeriv2 α t) t := by
  have hpos := two_sin_pos_Ioo ht
  have hcos : HasDerivAt (fun u : ℝ ↦ -2 * α * Real.cos u) (2 * α * Real.sin t) t := by
    have hd := (Real.hasDerivAt_cos t).const_mul (-2 * α)
    convert hd using 1
    ring
  have hsin : HasDerivAt (fun u : ℝ ↦ 2 * Real.sin u) (2 * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul 2
  have hrpow := hsin.rpow_const (p := -α - 1) (Or.inl hpos.ne')
  have hprod := hcos.mul hrpow
  refine hprod.congr_deriv ?_
  have hpow : (2 * Real.sin t) ^ (-α - 1) =
      (2 * Real.sin t) * (2 * Real.sin t) ^ (-α - 2) := by
    rw [show -α - 1 = 1 + (-α - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
  have hsq := Real.sin_sq_add_cos_sq t
  dsimp only [halfSinKernelDeriv2]
  rw [show -α - 1 - 1 = -α - 2 by ring, hpow]
  linear_combination 4 * α * (2 * Real.sin t) ^ (-α - 2) * hsq

private lemma deriv2_halfSinKernel_pos {α : ℝ} (hα : 0 < α) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    0 < (deriv^[2] (halfSinKernel α)) t := by
  have heq : deriv (halfSinKernel α) =ᶠ[nhds t] halfSinKernelDeriv α := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (hasDerivAt_halfSinKernel α hu).deriv
  have hd2 : HasDerivAt (deriv (halfSinKernel α)) (halfSinKernelDeriv2 α t) t :=
    (hasDerivAt_halfSinKernelDeriv α ht).congr_of_eventuallyEq heq
  rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
  have hpos := two_sin_pos_Ioo ht
  have hfac : 0 < 1 + α * Real.cos t ^ 2 := by positivity
  dsimp only [halfSinKernelDeriv2]
  exact mul_pos (mul_pos (mul_pos (by norm_num) hα) hfac) (Real.rpow_pos_of_pos hpos _)

private lemma strictConvexOn_halfSinKernel {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) π) (halfSinKernel α) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) ?_
    (fun _ ht ↦ deriv2_halfSinKernel_pos hα ht)
  exact fun _ ht ↦ (hasDerivAt_halfSinKernel α ht).continuousAt.continuousWithinAt

private lemma halfSinKernel_add_lt_add {α : ℝ} (hα : 0 < α) {x₀ x₁ y₁ y₂ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₁ < π) (hxy₁ : x₀ < y₁) (hyx₁ : y₁ < x₁)
    (hsum : y₁ + y₂ = x₀ + x₁) :
    halfSinKernel α y₁ + halfSinKernel α y₂ < halfSinKernel α x₀ + halfSinKernel α x₁ := by
  have hx01 : x₀ < x₁ := hxy₁.trans hyx₁
  have hx0_mem : x₀ ∈ Set.Ioo (0 : ℝ) π := ⟨hx₀, hx01.trans hx₁⟩
  have hx1_mem : x₁ ∈ Set.Ioo (0 : ℝ) π := ⟨hx₀.trans hx01, hx₁⟩
  let t : ℝ := (y₁ - x₀) / (x₁ - x₀)
  have hden : 0 < x₁ - x₀ := sub_pos.mpr hx01
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hxy₁) hden
  have h1t_pos : 0 < 1 - t := by
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    linarith
  have hy1_eq : y₁ = (1 - t) • x₀ + t • x₁ := by
    simp only [smul_eq_mul, t]
    field_simp [hden.ne']
    ring
  have hy2_eq : y₂ = t • x₀ + (1 - t) • x₁ := by
    have hy2' : y₂ = x₀ + x₁ - y₁ := by linarith
    rw [hy2', hy1_eq]
    simp only [smul_eq_mul]
    ring
  have hsc := strictConvexOn_halfSinKernel hα
  have h1 := hsc.2 hx0_mem hx1_mem hx01.ne h1t_pos ht_pos (by ring)
  have h2 := hsc.2 hx0_mem hx1_mem hx01.ne ht_pos h1t_pos (by ring)
  rw [← hy1_eq] at h1
  rw [← hy2_eq] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

private lemma unitCircle_dist_rpow_eq_halfSinKernel (α u v : ℝ) (huv : 0 < v - u)
    (huv2 : v - u < 2 * π) :
    ‖WithLp.toLp 2 ![Real.cos u, Real.sin u] -
        WithLp.toLp 2 ![Real.cos v, Real.sin v]‖ ^ (-α) =
      halfSinKernel α ((v - u) / 2) := by
  have hsin_pos : 0 < Real.sin ((v - u) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsq : ‖WithLp.toLp 2 ![Real.cos u, Real.sin u] -
      WithLp.toLp 2 ![Real.cos v, Real.sin v]‖ ^ 2 = (2 * Real.sin ((v - u) / 2)) ^ 2 := by
    rw [circlePos_dist_sq_eq, show u - v = -(v - u) by ring, Real.cos_neg]
    have hcos : Real.cos (v - u) = 1 - 2 * Real.sin ((v - u) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((v - u) / 2)
      have hsc := Real.cos_sq_add_sin_sq ((v - u) / 2)
      rw [show 2 * ((v - u) / 2) = v - u by ring] at h
      linarith
    rw [hcos]
    ring
  have hd : ‖WithLp.toLp 2 ![Real.cos u, Real.sin u] -
      WithLp.toLp 2 ![Real.cos v, Real.sin v]‖ = 2 * Real.sin ((v - u) / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_pos two_pos hsin_pos).le).mp hsq
  rw [hd]
  rfl

end HalfSinConvex

/-! ### Cyclic quadrilateral inequality (`lemma:keyquadri`) -/

section CyclicQuadrilateral

/-- **Cyclic quadrilateral inverse-power inequality (`lemma:keyquadri`, unit circle)**:
for four angles $a < b < c < d < a + 2\pi$ on the unit circle and any $\alpha > 0$,
$$\|A - C\|^{-\alpha} + \|B - D\|^{-\alpha} -
\left(\|A - D\|^{-\alpha} + \|B - C\|^{-\alpha}\right) < 0.$$ -/
theorem keyquadri_angles {α : ℝ} (hα : 0 < α) {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 2 * π) :
    let pt : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    ‖pt a - pt c‖ ^ (-α) + ‖pt b - pt d‖ ^ (-α) -
      (‖pt a - pt d‖ ^ (-α) + ‖pt b - pt c‖ ^ (-α)) < 0 := by
  intro pt
  have hac : ‖pt a - pt c‖ ^ (-α) = halfSinKernel α ((c - a) / 2) :=
    unitCircle_dist_rpow_eq_halfSinKernel α a c (by linarith) (by linarith)
  have hbd : ‖pt b - pt d‖ ^ (-α) = halfSinKernel α ((d - b) / 2) :=
    unitCircle_dist_rpow_eq_halfSinKernel α b d (by linarith) (by linarith)
  have had : ‖pt a - pt d‖ ^ (-α) = halfSinKernel α ((d - a) / 2) :=
    unitCircle_dist_rpow_eq_halfSinKernel α a d (by linarith) (by linarith)
  have hbc' : ‖pt b - pt c‖ ^ (-α) = halfSinKernel α ((c - b) / 2) :=
    unitCircle_dist_rpow_eq_halfSinKernel α b c (by linarith) (by linarith)
  rw [hac, hbd, had, hbc']
  have hlt := halfSinKernel_add_lt_add hα (x₀ := (c - b) / 2) (x₁ := (d - a) / 2)
    (y₁ := (c - a) / 2) (y₂ := (d - b) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
  linarith

/-- **Cyclic quadrilateral inverse-power inequality (`lemma:keyquadri`, general circle)**:
for four points $A, B, C, D$ ordered counterclockwise on a circle of center $c_0$ and radius $R > 0$
and any $\alpha > 0$,
$$\frac{1}{AC^\alpha} + \frac{1}{BD^\alpha} -
\left(\frac{1}{AD^\alpha} + \frac{1}{BC^\alpha}\right) < 0.$$ -/
theorem keyquadri_circle {α : ℝ} (hα : 0 < α) (c₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 2 * π) :
    let pt : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ c₀ + R • WithLp.toLp 2 ![Real.cos t, Real.sin t]
    1 / dist (pt a) (pt c) ^ α + 1 / dist (pt b) (pt d) ^ α -
      (1 / dist (pt a) (pt d) ^ α + 1 / dist (pt b) (pt c) ^ α) < 0 := by
  intro pt
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
  have hdist : ∀ s t : ℝ, 1 / dist (pt s) (pt t) ^ α = R ^ (-α) * ‖u s - u t‖ ^ (-α) := by
    intro s t
    have hd : dist (pt s) (pt t) = R * ‖u s - u t‖ := by
      rw [dist_eq_norm]
      change ‖(c₀ + R • u s) - (c₀ + R • u t)‖ = R * ‖u s - u t‖
      rw [show (c₀ + R • u s) - (c₀ + R • u t) = R • (u s - u t) by module,
        norm_smul, Real.norm_of_nonneg hR.le]
    rw [hd, Real.mul_rpow hR.le (norm_nonneg _), one_div, mul_inv,
      ← Real.rpow_neg hR.le, ← Real.rpow_neg (norm_nonneg _)]
  rw [hdist a c, hdist b d, hdist a d, hdist b c]
  have hbase := keyquadri_angles hα hab hbc hcd hda
  have hRpow : 0 < R ^ (-α) := Real.rpow_pos_of_pos hR (-α)
  have hfac : R ^ (-α) * ‖u a - u c‖ ^ (-α) + R ^ (-α) * ‖u b - u d‖ ^ (-α) -
      (R ^ (-α) * ‖u a - u d‖ ^ (-α) + R ^ (-α) * ‖u b - u c‖ ^ (-α)) =
      R ^ (-α) * (‖u a - u c‖ ^ (-α) + ‖u b - u d‖ ^ (-α) -
        (‖u a - u d‖ ^ (-α) + ‖u b - u c‖ ^ (-α))) := by ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg hRpow hbase

/-- **Matrix-entry form of `lemma:keyquadri`**: for $\theta \in \mathcal{K}_0$, $\alpha > 0$,
and ordered indices $i < j < k < l$,
$$(H_\theta)_{ik} + (H_\theta)_{jl} - \bigl((H_\theta)_{il} + (H_\theta)_{jk}\bigr) < 0.$$ -/
theorem keyquadri_potentialMatrix {n : ℕ} {α : ℝ} (hα : 0 < α) {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) {i j k l : Fin n} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    potentialMatrix α θ i k + potentialMatrix α θ j l -
      (potentialMatrix α θ i l + potentialMatrix α θ j k) < 0 := by
  rw [potentialMatrix_of_ne α θ (hij.trans hjk).ne,
    potentialMatrix_of_ne α θ (hjk.trans hkl).ne,
    potentialMatrix_of_ne α θ ((hij.trans hjk).trans hkl).ne,
    potentialMatrix_of_ne α θ hjk.ne]
  have hab : θ i < θ j := hθ.strictMono hij
  have hbc : θ j < θ k := hθ.strictMono hjk
  have hcd : θ k < θ l := hθ.strictMono hkl
  have hda : θ l < θ i + 2 * π := by linarith [hθ.pos i, hθ.le_two_pi l]
  simpa [circlePos_def] using keyquadri_angles hα hab hbc hcd hda

end CyclicQuadrilateral

/-! ### Alternating-sign quadratic form criterion -/

section AlternatingQuadForm

/-- Explicit formula for `potentialQuadForm α θ (-x)`: sign-negation invariance. -/
theorem potentialQuadForm_neg_eq {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) (x : Fin n → ℝ) :
    potentialQuadForm α θ (-x) = potentialQuadForm α θ x := by
  simp only [potentialQuadForm_def, Pi.neg_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma potentialQuadForm_indicator_pair {n : ℕ} {α : ℝ} {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) (c : ℝ) (a b : Fin n) (hab : a ≠ b)
    (x : Fin n → ℝ) (hx : ∀ i, x i = (if i = a then c else 0) - if i = b then c else 0) :
    potentialQuadForm α θ x = -2 * c ^ 2 * potentialMatrix α θ a b := by
  rw [potentialQuadForm_def]
  have hsum : ∀ i, ∑ j, potentialMatrix α θ i j * x i * x j =
      c * (if i = a then 1 else if i = b then -1 else 0) *
        (c * (potentialMatrix α θ i a - potentialMatrix α θ i b)) := by
    intro i
    have hxj : ∀ j, potentialMatrix α θ i j * x i * x j =
        (if j = a then potentialMatrix α θ i a * x i * c else 0) -
          if j = b then potentialMatrix α θ i b * x i * c else 0 := fun j ↦ by
      rw [hx j]
      by_cases hja : j = a <;> by_cases hjb : j = b
      · exact absurd (hja.symm.trans hjb) hab
      · subst hja; simp [hjb]
      · subst hjb; simp [hja]
      · simp [hja, hjb]
    simp only [hxj, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hx i]
    by_cases hia : i = a <;> by_cases hib : i = b
    · exact absurd (hia.symm.trans hib) hab
    · subst hia; simp [hib]; ring
    · subst hib; simp [hia]; ring
    · simp [hia, hib]
  simp_rw [hsum]
  have hsplit : ∀ i, c * (if i = a then 1 else if i = b then -1 else 0) *
        (c * (potentialMatrix α θ i a - potentialMatrix α θ i b)) =
      (if i = a then c ^ 2 * (potentialMatrix α θ a a - potentialMatrix α θ a b) else 0) -
        if i = b then c ^ 2 * (potentialMatrix α θ b a - potentialMatrix α θ b b) else 0 := by
    intro i
    by_cases hia : i = a <;> by_cases hib : i = b
    · exact absurd (hia.symm.trans hib) hab
    · subst hia; simp [hib]; ring
    · subst hib; simp [hia]; ring
    · simp [hia, hib]
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    potentialMatrix_self, potentialMatrix_symm α θ b a]
  have _ := hθ
  ring

/-- Two-entry negative criterion: if $x$ takes value $+c$ at $a$, $-c$ at $b$ ($a \ne b$), and
$0$ elsewhere with $c \ne 0$, then $H_\theta(x) < 0$. -/
theorem potentialQuadForm_pair_neg {n : ℕ} {α : ℝ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    {c : ℝ} (hc : c ≠ 0) {a b : Fin n} (hab : a ≠ b) (x : Fin n → ℝ)
    (hx : ∀ i, x i = (if i = a then c else 0) - if i = b then c else 0) :
    potentialQuadForm α θ x < 0 := by
  rw [potentialQuadForm_indicator_pair hθ c a b hab x hx, potentialMatrix_of_ne α θ hab]
  have hdist_pos : 0 < ‖circlePos θ a - circlePos θ b‖ := hθ.isCollisionFree.norm_sub_pos hab
  have hrpow_pos : 0 < ‖circlePos θ a - circlePos θ b‖ ^ (-α) := Real.rpow_pos_of_pos hdist_pos _
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  nlinarith

/-- **Alternating-sign quadratic form inequality**: if $b \ge 1$ pairs of indices $u_p < v_p$
interlace along the circle ($u_0 < v_0 < u_1 < v_1 < \dots < u_{b-1} < v_{b-1}$) and $x$ is
equal to $+c$ on $\{u_p\}$, $-c$ on $\{v_p\}$, and $0$ elsewhere ($c \ne 0$), then
$H_\theta(x) < 0$ for all $\alpha > 0$ and $\theta \in \mathcal{K}_0$. -/
theorem potentialQuadForm_alternating_neg {n b : ℕ} (hb : 0 < b) {α : ℝ} (hα : 0 < α)
    {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) {c : ℝ} (hc : c ≠ 0)
    (u v : Fin b → Fin n) (huv : ∀ p, u p < v p) (hvu : ∀ {p q : Fin b}, p < q → v p < u q)
    (x : Fin n → ℝ)
    (hx : ∀ i, x i = (∑ p : Fin b, if i = u p then c else 0) -
      ∑ p : Fin b, if i = v p then c else 0) :
    potentialQuadForm α θ x < 0 := by
  have hsum_x : ∀ F : Fin n → ℝ, ∑ i : Fin n, F i * x i =
      c * (∑ p : Fin b, F (u p) - ∑ p : Fin b, F (v p)) := by
    intro F
    have h1 : (∑ i : Fin n, ∑ p : Fin b, F i * (if i = u p then c else 0)) =
        c * ∑ p : Fin b, F (u p) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [mul_comm]
    have h2 : (∑ i : Fin n, ∑ p : Fin b, F i * (if i = v p then c else 0)) =
        c * ∑ p : Fin b, F (v p) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [mul_comm]
    simp_rw [hx, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum]
  have hquad : potentialQuadForm α θ x =
      c ^ 2 * ((∑ p : Fin b, ∑ q : Fin b, potentialMatrix α θ (u p) (u q)) +
        (∑ p : Fin b, ∑ q : Fin b, potentialMatrix α θ (v p) (v q)) -
        2 * ∑ p : Fin b, ∑ q : Fin b, potentialMatrix α θ (u p) (v q)) := by
    rw [potentialQuadForm_def]
    have hinner : ∀ i, (∑ j : Fin n, potentialMatrix α θ i j * x i * x j) =
        x i * ∑ j : Fin n, potentialMatrix α θ i j * x j := fun i ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hinner]
    have houter := hsum_x (fun i ↦ ∑ j : Fin n, potentialMatrix α θ i j * x j)
    have houter' : (∑ i : Fin n, x i * ∑ j : Fin n, potentialMatrix α θ i j * x j) =
        ∑ i : Fin n, (∑ j : Fin n, potentialMatrix α θ i j * x j) * x i := by
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [houter', houter]
    have hu_in : ∀ p : Fin b, (∑ j : Fin n, potentialMatrix α θ (u p) j * x j) =
        c * (∑ q : Fin b, potentialMatrix α θ (u p) (u q) -
          ∑ q : Fin b, potentialMatrix α θ (u p) (v q)) := fun p ↦
      hsum_x (fun j ↦ potentialMatrix α θ (u p) j)
    have hv_in : ∀ p : Fin b, (∑ j : Fin n, potentialMatrix α θ (v p) j * x j) =
        c * (∑ q : Fin b, potentialMatrix α θ (v p) (u q) -
          ∑ q : Fin b, potentialMatrix α θ (v p) (v q)) := fun p ↦
      hsum_x (fun j ↦ potentialMatrix α θ (v p) j)
    simp_rw [hu_in, hv_in, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hsym_uv : (∑ p : Fin b, ∑ q : Fin b, potentialMatrix α θ (v p) (u q)) =
        ∑ p : Fin b, ∑ q : Fin b, potentialMatrix α θ (u p) (v q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      exact potentialMatrix_symm α θ (v q) (u p)
    rw [hsym_uv]
    ring
  let pairs := Finset.univ.filter (fun p : Fin b × Fin b ↦ p.1 < p.2)
  have hsplit_sym : ∀ (G : Fin b → Fin b → ℝ), (∀ p, G p p = 0) → (∀ p q, G q p = G p q) →
      (∑ p : Fin b, ∑ q : Fin b, G p q) = 2 * ∑ pq ∈ pairs, G pq.1 pq.2 := by
    intro G hdiag hsym
    have hadd : (∑ pq ∈ pairs, (G pq.1 pq.2 + G pq.2 pq.1)) =
        2 * ∑ pq ∈ pairs, G pq.1 pq.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rw [hsym, two_mul]
    rw [← hadd, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    have hswap : (∑ pq : Fin b × Fin b, if pq.1 < pq.2 then G pq.2 pq.1 else 0) =
        ∑ pq : Fin b × Fin b, if pq.2 < pq.1 then G pq.1 pq.2 else 0 :=
      Fintype.sum_equiv (Equiv.prodComm (Fin b) (Fin b)) _ _ (fun _ ↦ rfl)
    rw [hswap, ← Finset.sum_add_distrib]
    have htrich : (∑ pq : Fin b × Fin b,
        ((if pq.1 < pq.2 then G pq.1 pq.2 else 0) +
          if pq.2 < pq.1 then G pq.1 pq.2 else 0)) =
        ∑ pq : Fin b × Fin b, G pq.1 pq.2 := by
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rcases lt_trichotomy pq.1 pq.2 with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt]
      · simp [heq, hdiag]
      · simp [hgt, lt_asymm hgt]
    rw [htrich, Fintype.sum_prod_type]
  have huu := hsplit_sym (fun p q ↦ potentialMatrix α θ (u p) (u q))
    (fun p ↦ potentialMatrix_self α θ (u p)) (fun p q ↦ potentialMatrix_symm α θ (u q) (u p))
  have hvv := hsplit_sym (fun p q ↦ potentialMatrix α θ (v p) (v q))
    (fun p ↦ potentialMatrix_self α θ (v p)) (fun p q ↦ potentialMatrix_symm α θ (v q) (v p))
  have huv_split : (∑ p : Fin b, ∑ q : Fin b, potentialMatrix α θ (u p) (v q)) =
      (∑ pq ∈ pairs, (potentialMatrix α θ (u pq.1) (v pq.2) +
        potentialMatrix α θ (v pq.1) (u pq.2))) +
        ∑ p : Fin b, potentialMatrix α θ (u p) (v p) := by
    rw [← Fintype.sum_prod_type']
    have hpart : (∑ pq : Fin b × Fin b, potentialMatrix α θ (u pq.1) (v pq.2)) =
        (∑ pq : Fin b × Fin b, if pq.1 < pq.2 then potentialMatrix α θ (u pq.1) (v pq.2) else 0) +
        (∑ pq : Fin b × Fin b, if pq.2 < pq.1 then potentialMatrix α θ (u pq.1) (v pq.2) else 0) +
        (∑ pq : Fin b × Fin b,
          if pq.1 = pq.2 then potentialMatrix α θ (u pq.1) (v pq.2) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rcases lt_trichotomy pq.1 pq.2 with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt, hlt.ne]
      · simp [heq]
      · simp [hgt, lt_asymm hgt, hgt.ne']
    have hswap1 : (∑ pq : Fin b × Fin b,
        if pq.2 < pq.1 then potentialMatrix α θ (u pq.1) (v pq.2) else 0) =
        ∑ pq : Fin b × Fin b,
          if pq.1 < pq.2 then potentialMatrix α θ (u pq.2) (v pq.1) else 0 :=
      Fintype.sum_equiv (Equiv.prodComm (Fin b) (Fin b)) _ _ fun _ ↦ rfl
    have hswap : (∑ pq : Fin b × Fin b,
        if pq.2 < pq.1 then potentialMatrix α θ (u pq.1) (v pq.2) else 0) =
        ∑ pq : Fin b × Fin b,
          if pq.1 < pq.2 then potentialMatrix α θ (v pq.1) (u pq.2) else 0 := by
      refine hswap1.trans (Finset.sum_congr rfl fun pq _ ↦ ?_)
      split_ifs
      · exact potentialMatrix_symm α θ (u pq.2) (v pq.1)
      · rfl
    have hdiag : (∑ pq : Fin b × Fin b,
        if pq.1 = pq.2 then potentialMatrix α θ (u pq.1) (v pq.2) else 0) =
        ∑ p : Fin b, potentialMatrix α θ (u p) (v p) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp
    have hcomb : ((∑ pq : Fin b × Fin b,
          if pq.1 < pq.2 then potentialMatrix α θ (u pq.1) (v pq.2) else 0) +
        ∑ pq : Fin b × Fin b,
          if pq.1 < pq.2 then potentialMatrix α θ (v pq.1) (u pq.2) else 0) =
        ∑ pq ∈ pairs, (potentialMatrix α θ (u pq.1) (v pq.2) +
          potentialMatrix α θ (v pq.1) (u pq.2)) := by
      rw [← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      split_ifs <;> ring
    rw [hpart, hswap, hdiag, hcomb]
  rw [huu, hvv, huv_split] at hquad
  have hsum_quads :
      (∑ pq ∈ pairs, potentialMatrix α θ (u pq.1) (u pq.2)) +
        (∑ pq ∈ pairs, potentialMatrix α θ (v pq.1) (v pq.2)) -
        ∑ pq ∈ pairs,
          (potentialMatrix α θ (u pq.1) (v pq.2) + potentialMatrix α θ (v pq.1) (u pq.2)) =
      ∑ pq ∈ pairs,
        (potentialMatrix α θ (u pq.1) (u pq.2) + potentialMatrix α θ (v pq.1) (v pq.2) -
          (potentialMatrix α θ (u pq.1) (v pq.2) + potentialMatrix α θ (v pq.1) (u pq.2))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hrewrite : potentialQuadForm α θ x =
      2 * c ^ 2 * ((∑ pq ∈ pairs,
          (potentialMatrix α θ (u pq.1) (u pq.2) + potentialMatrix α θ (v pq.1) (v pq.2) -
            (potentialMatrix α θ (u pq.1) (v pq.2) + potentialMatrix α θ (v pq.1) (u pq.2)))) -
        ∑ p : Fin b, potentialMatrix α θ (u p) (v p)) := by
    rw [hquad, ← hsum_quads]
    ring
  rw [hrewrite]
  have hquad_nonpos : (∑ pq ∈ pairs,
      (potentialMatrix α θ (u pq.1) (u pq.2) + potentialMatrix α θ (v pq.1) (v pq.2) -
        (potentialMatrix α θ (u pq.1) (v pq.2) + potentialMatrix α θ (v pq.1) (u pq.2)))) ≤ 0 := by
    refine Finset.sum_nonpos fun pq hpq ↦ ?_
    have hlt : pq.1 < pq.2 := (Finset.mem_filter.mp hpq).2
    have h1 := keyquadri_potentialMatrix hα hθ (huv pq.1) (hvu hlt) (huv pq.2)
    have hsym : potentialMatrix α θ (v pq.1) (u pq.2) = potentialMatrix α θ (u pq.2) (v pq.1) :=
      potentialMatrix_symm α θ (v pq.1) (u pq.2)
    linarith
  have hdiag_pos : 0 < ∑ p : Fin b, potentialMatrix α θ (u p) (v p) := by
    refine Finset.sum_pos (fun p _ ↦ ?_) ⟨⟨0, hb⟩, Finset.mem_univ _⟩
    rw [potentialMatrix_of_ne α θ (huv p).ne]
    exact Real.rpow_pos_of_pos (hθ.isCollisionFree.norm_sub_pos (huv p).ne) _
  have hc2 : 0 < 2 * c ^ 2 := by positivity
  exact mul_neg_of_pos_of_neg hc2 (sub_neg.mpr (lt_of_le_of_lt hquad_nonpos hdiag_pos))

end AlternatingQuadForm

end Papers.arxiv_2407_04702
