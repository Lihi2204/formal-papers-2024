module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.TriangleExampleDiam
public import PaperLib.Geometry.Euclidean.Ellipse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete Examples of Projective Width and Diameter Lipschitz Constants

Formalizes Subsection 4.3 (`main.tex`, lines 749–797) of
Mushkarov, Nikolov, and Thomas (*Lipschitzness of the width and diameter functions of convex
bodies in $\mathbb{R}^n$*, `arXiv:2406.12537`):

* **Example 17 (`triangle`, lines 751–770)**: re-exported from
  `Papers.arxiv_2406_12537.TriangleExampleDiam` (`triangleBody`, `triangleArea2`,
  `triangleHeight`, `triangle_example`).
* **Example 18 (`box`, lines 772–782)**: for the rectangular box
  $K = [0, a_0] \times \dots \times [0, a_{n-1}]$ in $\mathbb{R}^n$ ($n \ge 2$,
  $0 < a_0 \le \dots \le a_{n-1}$), exact formulas for $\omega_K = a_0$,
  $\delta_K = \sqrt{\sum_i a_i^2}$, and the geodesic limits $\Delta w_K \to M_K$ at $e_0$ and
  $\Delta d_K \to N_K$ at $(a_0, \dots, a_{n-1})/\delta_K$.
* **Example 19 (`ellipse`, lines 784–797)**: for the planar ellipse
  $K = \{(x, y) \in \mathbb{R}^2 \mid x^2/a^2 + y^2/b^2 \le 1\}$ ($a, b > 0$, realized on
  `EuclideanGeometry.axisEllipse 0 a b`) and $u = (\cos \alpha, \sin \alpha) \in S^1$, exact
  formulas for $w_K(u)$, $s_K(u)$, $d_K(u)$, $r_K(u)$, $p_K(u)$, the corrected formula for
  $q_K(u)$, two-variable off-diagonal limits $\Delta w_K(u', u'') \to p_K(u)$ and
  $\Delta d_K(u', u'') \to q_K(u)$, and a disproof of the paper's printed formula for $q_K(u)$ at
  $(a, b, \alpha) = (2, 1, \pi/6)$.

## Main declarations

* `Papers.arxiv_2406_12537.triangleBody`, `Papers.arxiv_2406_12537.triangleArea2`,
  `Papers.arxiv_2406_12537.triangleHeight`, `Papers.arxiv_2406_12537.triangle_example`:
  Example 17 (via `TriangleExample`).
* `Papers.arxiv_2406_12537.boxBody`, `Papers.arxiv_2406_12537.box_example`: Example 18.
* `Papers.arxiv_2406_12537.ellipseBody`, `Papers.arxiv_2406_12537.ellipseDir`,
  `Papers.arxiv_2406_12537.ellipse_example`,
  `Papers.arxiv_2406_12537.ellipse_printed_qK_counterexample`: Example 19 and erratum
  counterexample.

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 4.3, lines 749–797):
  - Example 17 (`\label{triangle}`, lines 751–770): `triangleBody`, `triangleArea2`,
    `triangleHeight`, `triangle_example`.
  - Example 18 (`\label{box}`, lines 772–782): `boxBody`, `box_example`.
  - Example 19 (`\label{ellipse}`, lines 784–797): `ellipseBody`, `ellipseDir`,
    `ellipse_example`, `ellipse_printed_qK_counterexample`.

## Formalization Notes

* **`main.tex` (`arXiv:2406.12537`), Section 4.3, Example 19,
  line 794**: for the planar ellipse $x^2/a^2 + y^2/b^2 \le 1$ at $u = (\cos\alpha, \sin\alpha)$,
  the printed formula for $q_K(u)$ has denominator $\sqrt{(a^2\cos^2\alpha + b^2\sin^2\alpha)^3}$
  in place of $\sqrt{(a^2\sin^2\alpha + b^2\cos^2\alpha)^3}$ (resulting from differentiating
  $d_K(u) = 2ab/\sqrt{a^2\sin^2\alpha + b^2\cos^2\alpha}$). At $(a, b, \alpha) = (2, 1, \pi/6)$,
  the true value is $q_K(u) = \lim_{u', u'' \to u} \Delta d_K(u', u'') = 24\sqrt{21}/49$,
  whereas the printed expression evaluates to $24\sqrt{39}/169$
  (`ellipse_printed_qK_counterexample`).
-/

public section
open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace
namespace Papers.arxiv_2406_12537

/-! ### Private Trigonometric and Difference-Quotient Helpers -/

private lemma fin_two_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma fin_two_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma tendsto_abs_slope_of_hasDerivAt {g : ℝ → ℝ} {t₀ g' r : ℝ} (hr : 0 < r)
    (hg_diff : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt g (deriv g t) t)
    (hg_cont : ContinuousAt (deriv g) t₀) (hg'_eq : deriv g t₀ = g') :
    Tendsto (fun p : ℝ × ℝ ↦ |g p.1 - g p.2| / |p.1 - p.2|)
      (nhdsWithin (t₀, t₀) {p : ℝ × ℝ | p.1 ≠ p.2}) (nhds |g'|) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousAt_iff.mp hg_cont ε hε
  refine ⟨min (min δ₁ r) r, lt_min (lt_min hδ₁ hr) hr, fun p hp hdist ↦ ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
  have hp1_lt : |p.1 - t₀| < min δ₁ r := (max_lt_iff.mp hdist).1.trans_le (min_le_left _ _)
  have hp2_lt : |p.2 - t₀| < min δ₁ r := (max_lt_iff.mp hdist).2.trans_le (min_le_left _ _)
  have h1_mem : p.1 ∈ Ioo (t₀ - r) (t₀ + r) := by
    have := abs_lt.mp (hp1_lt.trans_le (min_le_right _ _)); exact ⟨by linarith, by linarith⟩
  have h2_mem : p.2 ∈ Ioo (t₀ - r) (t₀ + r) := by
    have := abs_lt.mp (hp2_lt.trans_le (min_le_right _ _)); exact ⟨by linarith, by linarith⟩
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · have hsub : Icc p.1 p.2 ⊆ Ioo (t₀ - r) (t₀ + r) := fun z hz ↦
      ⟨h1_mem.1.trans_le hz.1, hz.2.trans_lt h2_mem.2⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      (fun z hz ↦ (hg_diff z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hg_diff z (hsub (Ioo_subset_Icc_self hz)))
    have hξ_dist : dist ξ t₀ < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have h1 := abs_lt.mp (hp1_lt.trans_le (min_le_left _ _))
      have h2 := abs_lt.mp (hp2_lt.trans_le (min_le_left _ _))
      exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
    rw [Real.dist_eq, abs_sub_comm, abs_sub_comm (g p.1) (g p.2), abs_sub_comm p.1 p.2,
      ← abs_div, ← hξ_eq, ← hg'_eq]
    exact (abs_abs_sub_abs_le_abs_sub (deriv g t₀) (deriv g ξ)).trans_lt
      (by simpa [Real.dist_eq, abs_sub_comm] using hcont₁ hξ_dist)
  · exact absurd heq hp
  · have hsub : Icc p.2 p.1 ⊆ Ioo (t₀ - r) (t₀ + r) := fun z hz ↦
      ⟨h2_mem.1.trans_le hz.1, hz.2.trans_lt h1_mem.2⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hgt
      (fun z hz ↦ (hg_diff z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hg_diff z (hsub (Ioo_subset_Icc_self hz)))
    have hξ_dist : dist ξ t₀ < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have h1 := abs_lt.mp (hp1_lt.trans_le (min_le_left _ _))
      have h2 := abs_lt.mp (hp2_lt.trans_le (min_le_left _ _))
      exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
    rw [Real.dist_eq, ← abs_div, ← hξ_eq, ← hg'_eq]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_lt
      (by simpa [Real.dist_eq] using hcont₁ hξ_dist)

private lemma tendsto_slerp_diffQuot_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : sphere (0 : E) 1} (huv_nn : 0 ≤ inner ℝ (u : E) (v : E))
    {f : E → ℝ} {g : ℝ → ℝ} {L r : ℝ} (hr : 0 < r)
    (hfg : ∀ t ∈ Ioo (0 : ℝ) 1, f (Metric.slerp u v t : E) = g t)
    (hg_diff : ∀ t ∈ Ioo (-r) r, HasDerivAt g (deriv g t) t)
    (hg_cont : ContinuousAt (deriv g) 0)
    (hL : |deriv g 0| / Real.arccos (inner ℝ (u : E) (v : E)) = L) :
    Tendsto (fun p : ℝ × ℝ ↦
        |f (Metric.slerp u v p.1 : E) - f (Metric.slerp u v p.2 : E)| /
          Metric.projSphereDist (Metric.slerp u v p.1 : E) (Metric.slerp u v p.2 : E))
      (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
      (nhds L) := by
  set θ : ℝ := Real.arccos (inner ℝ (u : E) (v : E))
  have h1 : Tendsto (fun p : ℝ × ℝ ↦ |g p.1 - g p.2| / |p.1 - p.2|)
      (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
      (nhds |deriv g 0|) :=
    (tendsto_abs_slope_of_hasDerivAt hr (t₀ := 0) (by simpa using hg_diff) hg_cont rfl).mono_left
      (nhdsWithin_mono _ fun _ hp ↦ hp.2.2)
  rw [← hL]
  refine (h1.div_const θ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp1 : p.1 ∈ Icc (0 : ℝ) 1 := ⟨hp.1.1.le, hp.1.2.le⟩
  have hp2 : p.2 ∈ Icc (0 : ℝ) 1 := ⟨hp.2.1.1.le, hp.2.1.2.le⟩
  rw [hfg p.1 hp.1, hfg p.2 hp.2.1, Metric.projSphereDist_slerp huv_nn hp1 hp2,
    Metric.projSphereDist_of_inner_nonneg huv_nn]
  dsimp [θ]; rw [div_div]

/-! ### Example 18 (`box`): Rectangular Box $[0, a_0] \times \dots \times [0, a_{n-1}]$ -/

section BoxExample

/-- The rectangular box $K = [0, a_0] \times \dots \times [0, a_{n-1}]$ in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def boxBody (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i, x i ∈ Icc 0 (a i)}
  convex' := fun x hx y hy c d hc hd hcd i ↦ by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg hc (hx i).1) (mul_nonneg hd (hy i).1), ?_⟩
    calc c * x i + d * y i ≤ c * a i + d * a i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).2 hc)
            (mul_le_mul_of_nonneg_left (hy i).2 hd)
      _ = (c + d) * a i := by ring
      _ = a i := by rw [hcd, one_mul]
  isCompact' := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc 0 (a i)} =
          ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | x i ∈ Icc 0 (a i)} := by ext x; simp
      rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨Real.sqrt (∑ i, a i ^ 2), fun x hx ↦ ?_⟩
      rw [← Real.sqrt_sq (norm_nonneg x)]
      refine Real.sqrt_le_sqrt ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (hx i).1, abs_of_nonneg (ha i)]; exact (hx i).2)
  nonempty' := ⟨0, fun i ↦ ⟨le_rfl, ha i⟩⟩

private lemma boxBody_innerSupportFun {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (w : EuclideanSpace ℝ (Fin n)) :
    (boxBody n a ha).innerSupportFun w = ∑ i, a i * max (w i) 0 := by
  let x₀ : EuclideanSpace ℝ (Fin n) := ∑ i, (if 0 ≤ w i then a i else 0) • EuclideanSpace.single i 1
  have hx₀_apply : ∀ i, x₀ i = if 0 ≤ w i then a i else 0 := fun i ↦ by
    have hsum : ∀ s : Finset (Fin n),
        (∑ c ∈ s, (if 0 ≤ w c then a c else 0) • EuclideanSpace.single c (1 : ℝ)) i =
          ∑ c ∈ s, ((if 0 ≤ w c then a c else 0) • EuclideanSpace.single c (1 : ℝ)) i := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert c s hc ih => simp [Finset.sum_insert hc]
    dsimp [x₀]; rw [hsum]
    refine (Finset.sum_eq_single i (fun c _ hc ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ i) h)).trans ?_
    · rw [PiLp.smul_apply, PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hc.symm,
        smul_zero]
    · rw [PiLp.smul_apply, PiLp.single_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        smul_eq_mul, mul_one]
  have hx₀_mem : x₀ ∈ boxBody n a ha := fun i ↦ by
    rw [hx₀_apply]; split_ifs <;> exact ⟨by linarith [ha i], by linarith [ha i]⟩
  have hx₀_inner : inner ℝ x₀ w = ∑ i, a i * max (w i) 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hx₀_apply, RCLike.inner_apply, conj_trivial]
    split_ifs with h
    · rw [max_eq_left h, mul_comm]
    · rw [max_eq_right (le_of_not_ge h), mul_zero, mul_zero]
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_def]
    refine csSup_le ⟨inner ℝ x₀ w, x₀, hx₀_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [PiLp.inner_apply]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hx i).1).trans
      (mul_le_mul_of_nonneg_right (hx i).2 (le_max_right _ _))
  · rw [← hx₀_inner]; exact (boxBody n a ha).inner_le_innerSupportFun w hx₀_mem

private lemma boxBody_dirWidth {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (w : EuclideanSpace ℝ (Fin n)) :
    dirWidth (boxBody n a ha) w = ∑ i, a i * |w i| := by
  rw [dirWidth_def, (boxBody n a ha).innerWidth_def, boxBody_innerSupportFun,
    boxBody_innerSupportFun, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.neg_apply]; rw [← mul_add]; congr 1
  rcases le_total 0 (w i) with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

private lemma box_slerp_params {n : ℕ} {a0 δ : ℝ} (ha0 : 0 < a0) (ha0_lt_δ : a0 < δ)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (huv_eq : inner ℝ u v = a0 / δ) :
    let us : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨u, hu⟩
    let vs : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨v, hv⟩
    let θ := Real.arccos (inner ℝ u v)
    0 < inner ℝ u v ∧ us ≠ vs ∧ us ≠ -vs ∧
    0 < θ ∧ θ < Real.pi ∧ 0 < Real.sin θ ∧
    Real.cos θ = a0 / δ ∧ Real.sin θ = Real.sqrt (δ ^ 2 - a0 ^ 2) / δ := by
  intro us vs θ
  have hδ_pos : 0 < δ := lt_trans ha0 ha0_lt_δ
  have huv_pos : 0 < inner ℝ u v := by rw [huv_eq]; exact div_pos ha0 hδ_pos
  have huv_lt1 : inner ℝ u v < 1 := by rw [huv_eq, div_lt_one hδ_pos]; exact ha0_lt_δ
  have hus_ne_vs : us ≠ vs := fun h ↦ by
    have h1 : inner ℝ (us : EuclideanSpace ℝ (Fin n)) (vs : EuclideanSpace ℝ (Fin n)) = 1 := by
      rw [h]; exact (real_inner_self_eq_norm_sq _).trans
        (by rw [mem_sphere_zero_iff_norm.mp hv, one_pow])
    linarith
  have hus_ne_neg_vs : us ≠ -vs := fun h ↦ by
    have h1 := (Metric.inner_unitSphere_eq_neg_one_iff us vs).2 h; linarith
  have hθ_pos : 0 < θ := lt_of_le_of_ne (Real.arccos_nonneg _)
    (Ne.symm (mt (Metric.arccos_inner_eq_zero_iff us vs).1 hus_ne_vs))
  have hθ_lt_pi : θ < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hcosθ : Real.cos θ = a0 / δ := by
    rw [← huv_eq]; exact Real.cos_arccos (by linarith) (by linarith)
  have hsinθ_eq : Real.sin θ = Real.sqrt (δ ^ 2 - a0 ^ 2) / δ := by
    have h1 := Real.sin_sq_add_cos_sq θ; rw [hcosθ] at h1
    have hsq : Real.sin θ ^ 2 = (Real.sqrt (δ ^ 2 - a0 ^ 2) / δ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by nlinarith)]; field_simp [hδ_pos.ne'] at h1 ⊢; linarith
    nlinarith [hsinθ_pos, div_nonneg (Real.sqrt_nonneg (δ ^ 2 - a0 ^ 2)) hδ_pos.le]
  exact ⟨huv_pos, hus_ne_vs, hus_ne_neg_vs, hθ_pos, hθ_lt_pi, hsinθ_pos, hcosθ, hsinθ_eq⟩

private lemma box_tendsto_deltaWidth {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha_pos : ∀ i, 0 < a i) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let K := boxBody n a (fun i ↦ (ha_pos i).le)
    let δ := Real.sqrt (∑ i, a i ^ 2)
    let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    let v : EuclideanSpace ℝ (Fin n) := δ⁻¹ • ∑ i, a i • EuclideanSpace.single i 1
    ∀ (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      inner ℝ u v = a i₀ / δ → a i₀ < δ → thickness K = a i₀ → maxDiam K = δ →
      Tendsto (fun p : ℝ × ℝ ↦
          deltaWidth K (Metric.slerp ⟨u, hu⟩ ⟨v, hv⟩ p.1 : EuclideanSpace ℝ (Fin n))
            (Metric.slerp ⟨u, hu⟩ ⟨v, hv⟩ p.2 : EuclideanSpace ℝ (Fin n)))
        (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
        (nhds (widthLipConst K)) := by
  intro i₀ K δ u v hu hv huv_eq ha0_lt_δ hω_eq hδ_eq
  let p_top : EuclideanSpace ℝ (Fin n) := ∑ i, a i • EuclideanSpace.single i 1
  have hp_apply : ∀ i, p_top i = a i := fun i ↦ by simp [p_top, Pi.single_apply]
  have hδ_pos : 0 < δ := lt_trans (ha_pos i₀) ha0_lt_δ
  let us : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨u, hu⟩
  let vs : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨v, hv⟩
  set θ : ℝ := Real.arccos (inner ℝ u v)
  obtain ⟨huv_pos, hus_ne_vs, hus_ne_neg_vs, hθ_pos, hθ_lt_pi, hsinθ_pos, _, hsinθ_eq⟩ :=
    box_slerp_params (ha_pos i₀) ha0_lt_δ hu hv huv_eq
  have hθ_ne : θ ≠ 0 := hθ_pos.ne'
  have hθ_pi : θ < Real.pi := hθ_lt_pi
  have hfg : ∀ t ∈ Ioo (0 : ℝ) 1,
      dirWidth K (Metric.slerp us vs t : EuclideanSpace ℝ (Fin n)) =
        δ * Real.cos ((1 - t) * θ) := by
    intro t ht
    set w_t : EuclideanSpace ℝ (Fin n) := (Metric.slerp us vs t : EuclideanSpace ℝ (Fin n))
    have hw_t_nonneg : ∀ i, 0 ≤ w_t i := by
      intro i; dsimp [w_t]
      rw [Metric.coe_slerp_of_ne_of_ne_neg hus_ne_vs hus_ne_neg_vs t, PiLp.add_apply,
        PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have hc1 : 0 ≤ Real.sin ((1 - t) * θ) / Real.sin θ :=
        div_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [ht.2, hθ_pos],
          by nlinarith [ht.1, ht.2, hθ_pos, hθ_pi, Real.pi_pos]⟩) hsinθ_pos.le
      have hc2 : 0 ≤ Real.sin (t * θ) / Real.sin θ :=
        div_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [ht.1, hθ_pos],
          by nlinarith [ht.1, ht.2, hθ_pos, hθ_pi, Real.pi_pos]⟩) hsinθ_pos.le
      have hu_i : 0 ≤ (us : EuclideanSpace ℝ (Fin n)) i := by
        change 0 ≤ u i; by_cases h0 : i = i₀ <;> simp [u, h0]
      have hv_i : 0 ≤ (vs : EuclideanSpace ℝ (Fin n)) i := by
        change 0 ≤ (δ⁻¹ • p_top) i; rw [PiLp.smul_apply, smul_eq_mul, hp_apply]
        exact mul_nonneg (inv_nonneg.mpr hδ_pos.le) (ha_pos i).le
      exact add_nonneg (mul_nonneg hc1 hu_i) (mul_nonneg hc2 hv_i)
    rw [boxBody_dirWidth]
    have hsum : ∑ i, a i * |w_t i| = inner ℝ p_top w_t := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_of_nonneg (hw_t_nonneg i), hp_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have hp_eq : p_top = δ • v := by
      change p_top = δ • (δ⁻¹ • p_top); rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
    rw [hsum, hp_eq, real_inner_smul_left, real_inner_comm]
    exact congrArg (δ * ·) (Metric.inner_slerp_right hus_ne_neg_vs t)
  let g : ℝ → ℝ := fun t ↦ δ * Real.cos ((1 - t) * θ)
  have hg_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt g (δ * θ * Real.sin ((1 - t) * θ)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * θ) ((0 - 1) * θ) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const θ
    convert ((Real.hasDerivAt_cos ((1 - t) * θ)).comp t h1).const_mul δ using 1
    · ext s; simp [g]
    · ring
  have hderiv_eq : ∀ t ∈ Ioo (-1 : ℝ) 1, deriv g t = δ * θ * Real.sin ((1 - t) * θ) :=
    fun t ht ↦ (hg_deriv t ht).deriv
  have hderiv_cont : ContinuousAt (deriv g) 0 := by
    have h_eq : (fun t ↦ δ * θ * Real.sin ((1 - t) * θ)) =ᶠ[nhds 0] deriv g :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
        fun t ht ↦ (hderiv_eq t ht).symm
    exact (by fun_prop : ContinuousAt (fun t ↦ δ * θ * Real.sin ((1 - t) * θ)) 0).congr h_eq
  have hL : |deriv g 0| / Real.arccos (inner ℝ (us : EuclideanSpace ℝ (Fin n))
      (vs : EuclideanSpace ℝ (Fin n))) = widthLipConst K := by
    rw [hderiv_eq 0 ⟨by norm_num, by norm_num⟩, widthLipConst_def, hδ_eq, hω_eq]
    simp only [sub_zero, one_mul]
    rw [abs_of_pos (mul_pos (mul_pos hδ_pos hθ_pos) hsinθ_pos), hsinθ_eq]
    change (δ * θ * (Real.sqrt (δ ^ 2 - a i₀ ^ 2) / δ)) / θ = Real.sqrt (δ ^ 2 - a i₀ ^ 2)
    field_simp [hδ_pos.ne', hθ_ne]
  simpa [deltaWidth_def] using tendsto_slerp_diffQuot_zero huv_pos.le zero_lt_one
    (u := us) (v := vs) hfg (fun t ht ↦ by rw [hderiv_eq t ht]; exact hg_deriv t ht)
    hderiv_cont hL

private lemma box_tendsto_deltaDiam {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha_pos : ∀ i, 0 < a i) :
    let i₀ : Fin n := ⟨0, by omega⟩; let K := boxBody n a (fun i ↦ (ha_pos i).le)
    let δ := Real.sqrt (∑ i, a i ^ 2)
    let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    let v : EuclideanSpace ℝ (Fin n) := δ⁻¹ • ∑ i, a i • EuclideanSpace.single i 1
    ∀ (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      inner ℝ u v = a i₀ / δ → a i₀ < δ → thickness K = a i₀ → maxDiam K = δ →
      Tendsto (fun p : ℝ × ℝ ↦
          deltaDiam K (Metric.slerp ⟨v, hv⟩ ⟨u, hu⟩ p.1 : EuclideanSpace ℝ (Fin n))
            (Metric.slerp ⟨v, hv⟩ ⟨u, hu⟩ p.2 : EuclideanSpace ℝ (Fin n)))
        (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
        (nhds (diamLipConst K)) := by
  intro i₀ K δ u v hu hv huv_eq ha0_lt_δ hω_eq hδ_eq
  let p_top : EuclideanSpace ℝ (Fin n) := ∑ i, a i • EuclideanSpace.single i 1
  have hp_apply : ∀ i, p_top i = a i := fun i ↦ by simp [p_top, Pi.single_apply]
  have hδ_pos : 0 < δ := lt_trans (ha_pos i₀) ha0_lt_δ
  let us : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨u, hu⟩
  let vs : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨v, hv⟩
  set θ : ℝ := Real.arccos (inner ℝ u v)
  obtain ⟨huv_pos, hus_ne_vs, hus_ne_neg_vs, hθ_pos, hθ_lt_pi, hsinθ_pos, hcosθ, hsinθ_eq⟩ :=
    box_slerp_params (ha_pos i₀) ha0_lt_δ hu hv huv_eq
  have hθ_ne : θ ≠ 0 := hθ_pos.ne'
  have hvu_nn : 0 ≤ inner ℝ (vs : EuclideanSpace ℝ (Fin n)) (us : EuclideanSpace ℝ (Fin n)) := by
    rw [real_inner_comm]; exact huv_pos.le
  have hvs_ne_neg_us : vs ≠ -us := fun h ↦ hus_ne_neg_vs (by
    calc us = -(-us) := (neg_neg us).symm
      _ = -vs := by rw [h])
  have hpi2 : θ < Real.pi / 2 := by
    by_contra hle; push Not at hle
    have hcos_le : Real.cos θ ≤ Real.cos (Real.pi / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hθ_lt_pi.le hle
    rw [Real.cos_pi_div_two, hcosθ] at hcos_le
    linarith [div_pos (ha_pos i₀) hδ_pos]
  set r : ℝ := min (1 / 2 : ℝ) ((Real.pi / (2 * θ) - 1) / 2)
  have hr : 0 < r := by
    refine lt_min (by norm_num) ?_
    have hgt1 : 1 < Real.pi / (2 * θ) := by rw [one_lt_div (by positivity)]; linarith
    linarith
  have hcos_t_pos : ∀ t ∈ Ioo (-r) r, 0 < Real.cos ((1 - t) * θ) := by
    intro t ht
    have htr1 : -r < t := ht.1; have htr2 : t < r := ht.2
    have hr1 : r ≤ 1 / 2 := min_le_left _ _
    have hr2 : r ≤ (Real.pi / (2 * θ) - 1) / 2 := min_le_right _ _
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos, hθ_pos]
    · have h1t_lt : 1 - t < Real.pi / (2 * θ) := by linarith
      calc (1 - t) * θ < (Real.pi / (2 * θ)) * θ := mul_lt_mul_of_pos_right h1t_lt hθ_pos
        _ = Real.pi / 2 := by field_simp [hθ_ne]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := fun i ↦ ⟨le_rfl, (ha_pos i).le⟩
  have hfg : ∀ t ∈ Ioo (0 : ℝ) 1,
      dirDiam K (Metric.slerp vs us t : EuclideanSpace ℝ (Fin n)) =
        a i₀ / Real.cos ((1 - t) * θ) := by
    intro t ht
    set w_t : EuclideanSpace ℝ (Fin n) := (Metric.slerp vs us t : EuclideanSpace ℝ (Fin n))
    have hw_t0 : w_t i₀ = Real.cos ((1 - t) * θ) := by
      have h1 : inner ℝ w_t u = w_t i₀ := by rw [PiLp.inner_apply]; simp [u, PiLp.single_apply]
      have h2 : inner ℝ w_t u = Real.cos ((1 - t) * θ) := by
        have h := Metric.inner_slerp_right hvs_ne_neg_us t
        rw [← real_inner_comm (vs : EuclideanSpace ℝ (Fin n)) (us : EuclideanSpace ℝ (Fin n))] at h
        exact h
      rw [← h1, h2]
    have hc_pos : 0 < Real.cos ((1 - t) * θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, ht.2, hθ_pos],
        by nlinarith [ht.1, hθ_pos, hpi2]⟩
    refine le_antisymm ?_ ?_
    · rw [dirDiam_def]
      refine csSup_le ⟨0, le_rfl, 0, h0_mem, by simpa using h0_mem⟩ ?_
      rintro s ⟨hs0, x, hx, hxs⟩
      have hxs0 := (hxs i₀).2
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw_t0] at hxs0
      rw [le_div_iff₀ hc_pos]; linarith [(hx i₀).1]
    · set s₀ : ℝ := a i₀ / Real.cos ((1 - t) * θ)
      have hs₀_nn : 0 ≤ s₀ := div_nonneg (ha_pos i₀).le hc_pos.le
      have hsym : w_t = (Metric.slerp us vs (1 - t) : EuclideanSpace ℝ (Fin n)) :=
        congrArg Subtype.val (Metric.slerp_symm hus_ne_neg_vs t).symm
      have hw_decomp : w_t =
          (Real.sin (t * θ) / Real.sin θ) • u +
          (Real.sin ((1 - t) * θ) / Real.sin θ) • v := by
        rw [hsym, Metric.coe_slerp_of_ne_of_ne_neg hus_ne_vs hus_ne_neg_vs (1 - t)]
        simp only [sub_sub_cancel]; rfl
      set α : ℝ := Real.sin (t * θ) / Real.sin θ
      set β : ℝ := Real.sin ((1 - t) * θ) / Real.sin θ
      have hα_pos : 0 < α := div_pos (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos ht.1 hθ_pos)
        (by nlinarith [ht.1, ht.2, hθ_pos, hθ_lt_pi, Real.pi_pos])) hsinθ_pos
      have hβ_pos : 0 < β := div_pos (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos (sub_pos.mpr ht.2) hθ_pos)
        (by nlinarith [ht.1, ht.2, hθ_pos, hθ_lt_pi, Real.pi_pos])) hsinθ_pos
      have hw_coord : ∀ j : Fin n, w_t j = α * u j + β * v j := fun j ↦ by
        rw [hw_decomp, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have hv_coord : ∀ j : Fin n, v j = a j / δ := fun j ↦ by
        change (δ⁻¹ • p_top) j = a j / δ
        rw [PiLp.smul_apply, smul_eq_mul, hp_apply, div_eq_inv_mul]
      have hs₀_mem : (0 : EuclideanSpace ℝ (Fin n)) + s₀ • w_t ∈ K := by
        intro i
        rw [zero_add, PiLp.smul_apply, smul_eq_mul]
        have hw_i_nn : 0 ≤ w_t i := by
          rw [hw_coord i, hv_coord i]
          have hu_i : 0 ≤ u i := by by_cases h0 : i = i₀ <;> simp [u, h0]
          exact add_nonneg (mul_nonneg hα_pos.le hu_i)
            (mul_nonneg hβ_pos.le (div_nonneg (ha_pos i).le hδ_pos.le))
        refine ⟨mul_nonneg hs₀_nn hw_i_nn, ?_⟩
        by_cases hi : i = i₀
        · subst hi; dsimp [s₀]
          rw [← hw_t0, div_mul_cancel₀ _ (by rw [hw_t0]; exact hc_pos.ne')]
        · have hu_i : u i = 0 := by simp [u, hi]
          have hw_i_eq : w_t i = β * (a i / δ) := by
            rw [hw_coord i, hu_i, hv_coord i, mul_zero, zero_add]
          have hw0_eq : Real.cos ((1 - t) * θ) = α + β * (a i₀ / δ) := by
            rw [← hw_t0, hw_coord i₀, hv_coord i₀]; simp [u]
          dsimp [s₀]; rw [hw_i_eq, div_mul_eq_mul_div, div_le_iff₀ hc_pos, hw0_eq]
          have hid : a i * (α + β * (a i₀ / δ)) - a i₀ * (β * (a i / δ)) = a i * α := by
            simp only [div_eq_mul_inv]; ring
          linarith [mul_nonneg (ha_pos i).le hα_pos.le]
      have hw_t_ne : w_t ≠ 0 := by
        intro h0
        have h1 := mem_sphere_zero_iff_norm.mp (Metric.slerp vs us t).2
        change ‖w_t‖ = 1 at h1; rw [h0, norm_zero] at h1; norm_num at h1
      exact le_dirDiam_of_mem hw_t_ne hs₀_nn h0_mem hs₀_mem
  let g : ℝ → ℝ := fun s ↦ a i₀ / Real.cos ((1 - s) * θ)
  have hg_deriv : ∀ t ∈ Ioo (-r) r, HasDerivAt g
      (-(a i₀ * θ * Real.sin ((1 - t) * θ) / (Real.cos ((1 - t) * θ)) ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * θ) ((0 - 1) * θ) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const θ
    have h2 : HasDerivAt (Real.cos ∘ fun s : ℝ ↦ (1 - s) * θ)
        (-Real.sin ((1 - t) * θ) * ((0 - 1) * θ)) t :=
      (Real.hasDerivAt_cos ((1 - t) * θ)).comp t h1
    convert (h2.inv (hcos_t_pos t ht).ne').const_mul (a i₀) using 1
    · ext s; simp [g, div_eq_mul_inv]
    · dsimp only [Function.comp_apply]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hderiv_eq : ∀ t ∈ Ioo (-r) r,
      deriv g t = -(a i₀ * θ * Real.sin ((1 - t) * θ) / (Real.cos ((1 - t) * θ)) ^ 2) :=
    fun t ht ↦ (hg_deriv t ht).deriv
  have hderiv_cont : ContinuousAt (deriv g) 0 := by
    have h_eq : (fun t ↦ -(a i₀ * θ * Real.sin ((1 - t) * θ) / (Real.cos ((1 - t) * θ)) ^ 2))
        =ᶠ[nhds 0] deriv g :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)
        fun t ht ↦ (hderiv_eq t ht).symm
    refine (ContinuousAt.neg (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)).congr h_eq
    simpa using pow_ne_zero 2 (hcos_t_pos 0 ⟨neg_lt_zero.mpr hr, hr⟩).ne'
  have hL : |deriv g 0| / Real.arccos (inner ℝ (vs : EuclideanSpace ℝ (Fin n))
      (us : EuclideanSpace ℝ (Fin n))) = diamLipConst K := by
    rw [hderiv_eq 0 ⟨neg_lt_zero.mpr hr, hr⟩, diamLipConst_def, hδ_eq, hω_eq]
    simp only [sub_zero, one_mul]
    have hnum_pos : 0 < a i₀ * θ * Real.sin θ / (Real.cos θ) ^ 2 :=
      div_pos (mul_pos (mul_pos (ha_pos i₀) hθ_pos) hsinθ_pos)
        (sq_pos_of_ne_zero (by simpa using (hcos_t_pos 0 ⟨neg_lt_zero.mpr hr, hr⟩).ne'))
    rw [abs_neg, abs_of_pos hnum_pos, hsinθ_eq, hcosθ, real_inner_comm]
    change (a i₀ * θ * (Real.sqrt (δ ^ 2 - a i₀ ^ 2) / δ) / (a i₀ / δ) ^ 2) / θ =
      (δ / a i₀) * Real.sqrt (δ ^ 2 - a i₀ ^ 2)
    field_simp [(ha_pos i₀).ne', hδ_pos.ne', hθ_ne]
  simpa [deltaDiam_def] using tendsto_slerp_diffQuot_zero hvu_nn hr
    (u := vs) (v := us) hfg (fun t ht ↦ by rw [hderiv_eq t ht]; exact hg_deriv t ht)
    hderiv_cont hL

/-- **Example 18** (`arXiv:2406.12537`, Section 4.3, Example `\label{box}`, lines 772–782):
for the rectangular box $K = [0, a_0] \times \dots \times [0, a_{n-1}]$ in $\mathbb{R}^n$
($n \ge 2$, $0 < a_0 \le \dots \le a_{n-1}$),
* $\omega_K = a_0$ and $\delta_K = \sqrt{a_0^2 + \dots + a_{n-1}^2}$;
* along the geodesic arc $\gamma$ joining $u = e_0$ and
  $v = (a_0 e_0 + \dots + a_{n-1} e_{n-1})/\delta_K$,
  $$\lim_{\gamma \ni u', u'' \to u} \Delta w_K(u', u'') = M_K, \qquad
    \lim_{\gamma \ni v', v'' \to v} \Delta d_K(v', v'') = N_K.$$ -/
theorem box_example {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha_mono : Monotone a) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let K := boxBody n a (fun i ↦ (ha_pos i).le)
    let δ := Real.sqrt (∑ i, a i ^ 2)
    let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    let v : EuclideanSpace ℝ (Fin n) := δ⁻¹ • ∑ i, a i • EuclideanSpace.single i 1
    ∃ (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      0 ≤ inner ℝ u v ∧
      thickness K = a i₀ ∧
      maxDiam K = δ ∧
      Tendsto (fun p : ℝ × ℝ ↦
          deltaWidth K (Metric.slerp ⟨u, hu⟩ ⟨v, hv⟩ p.1 : EuclideanSpace ℝ (Fin n))
            (Metric.slerp ⟨u, hu⟩ ⟨v, hv⟩ p.2 : EuclideanSpace ℝ (Fin n)))
        (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
        (nhds (widthLipConst K)) ∧
      Tendsto (fun p : ℝ × ℝ ↦
          deltaDiam K (Metric.slerp ⟨v, hv⟩ ⟨u, hu⟩ p.1 : EuclideanSpace ℝ (Fin n))
            (Metric.slerp ⟨v, hv⟩ ⟨u, hu⟩ p.2 : EuclideanSpace ℝ (Fin n)))
        (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
        (nhds (diamLipConst K)) := by
  intro i₀ K δ u v
  let p_top : EuclideanSpace ℝ (Fin n) := ∑ i, a i • EuclideanSpace.single i 1
  have hp_apply : ∀ i, p_top i = a i := fun i ↦ by simp [p_top, Pi.single_apply]
  have hp_norm_sq : ‖p_top‖ ^ 2 = ∑ i, a i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hp_apply, Real.norm_eq_abs, sq_abs]
  have hp_norm : ‖p_top‖ = δ := by dsimp [δ]; rw [← hp_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hδ_pos : 0 < δ := by
    rw [← hp_norm, norm_pos_iff]; intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) h0
    rw [hp_apply, PiLp.zero_apply] at this; linarith [ha_pos i₀]
  have hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖u‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [u, PiLp.single_apply]
    nlinarith [norm_nonneg u]
  have hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm]; change ‖δ⁻¹ • p_top‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le), hp_norm,
      inv_mul_cancel₀ hδ_pos.ne']
  have huv_eq : inner ℝ u v = a i₀ / δ := by
    have h1 : inner ℝ u p_top = a i₀ := by
      rw [PiLp.inner_apply]; simp [u, PiLp.single_apply, hp_apply]
    change inner ℝ u (δ⁻¹ • p_top) = a i₀ / δ
    rw [real_inner_smul_right, h1, div_eq_inv_mul]
  have huv_pos : 0 < inner ℝ u v := by rw [huv_eq]; exact div_pos (ha_pos i₀) hδ_pos
  have ha0_lt_δ : a i₀ < δ := by
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₁_ne : i₁ ≠ i₀ := by intro h; have h0 := congrArg Fin.val h; simp [i₁, i₀] at h0
    have hlt : a i₀ ^ 2 < ∑ i, a i ^ 2 := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i₀, i₁} : Finset _))
        (fun i _ _ ↦ sq_nonneg (a i))
      rw [Finset.sum_pair hi₁_ne.symm] at hsum; nlinarith [sq_pos_of_pos (ha_pos i₁)]
    have hsq : a i₀ ^ 2 < δ ^ 2 := by
      dsimp [δ]; rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))]; exact hlt
    nlinarith [ha_pos i₀]
  have hω_eq : thickness K = a i₀ := by
    have hu_w : dirWidth K u = a i₀ := by
      rw [boxBody_dirWidth]
      refine (Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [u, hi])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)).trans ?_
      simp [u]
    refine le_antisymm ((thickness_le_dirWidth K hu).trans_eq hu_w) ?_
    rw [thickness_def]
    refine le_csInf ⟨dirWidth K u, u, hu, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [boxBody_dirWidth]
    have h1 : (1 : ℝ) ≤ ∑ i, |w i| := by
      have hsq1 : (1 : ℝ) = ∑ i, |w i| ^ 2 := by
        have hnw : ‖w‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hw, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hnw; simpa [Real.norm_eq_abs] using hnw.symm
      have hsq_le : ∑ i, |w i| ^ 2 ≤ (∑ i, |w i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i ↦ |w i|) (fun i _ ↦ abs_nonneg _)]
    calc a i₀ = a i₀ * 1 := (mul_one _).symm
      _ ≤ a i₀ * ∑ i, |w i| := mul_le_mul_of_nonneg_left h1 (ha_pos i₀).le
      _ = ∑ i, a i₀ * |w i| := Finset.mul_sum _ _ _
      _ ≤ ∑ i, a i * |w i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (ha_mono (Fin.le_def.mpr (Nat.zero_le i.1))) (abs_nonneg _)
  have hδ_eq : maxDiam K = δ := by
    refine le_antisymm ?_ ?_
    · rw [maxDiam_def]
      refine Metric.diam_le_of_forall_dist_le hδ_pos.le fun x hx y hy ↦ ?_
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_; rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h1 := (hx i).1; have h2 := (hx i).2; have h3 := (hy i).1; have h4 := (hy i).2
      nlinarith
    · have hp_mem : p_top ∈ K := fun i ↦ by rw [hp_apply]; exact ⟨(ha_pos i).le, le_rfl⟩
      have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := fun i ↦ ⟨le_rfl, (ha_pos i).le⟩
      calc δ = dist p_top 0 := by rw [dist_zero_right, hp_norm]
        _ ≤ Metric.diam (K : Set (EuclideanSpace ℝ (Fin n))) :=
            Metric.dist_le_diam_of_mem K.isBounded hp_mem h0_mem
        _ = maxDiam K := (maxDiam_def K).symm
  exact ⟨hu, hv, huv_pos.le, hω_eq, hδ_eq,
    box_tendsto_deltaWidth hn ha_pos hu hv huv_eq ha0_lt_δ hω_eq hδ_eq,
    box_tendsto_deltaDiam hn ha_pos hu hv huv_eq ha0_lt_δ hω_eq hδ_eq⟩
end BoxExample

/-! ### Example 19 (`ellipse`): Planar Ellipse $x^2/a^2 + y^2/b^2 \le 1$ & Erratum Counterexample -/
section EllipseExample

/-- The closed planar ellipse $K = \{(x, y) \in \mathbb{R}^2 \mid x^2/a^2 + y^2/b^2 \le 1\}$
($a, b > 0$) realized on `EuclideanGeometry.axisEllipse 0 a b`. -/
noncomputable def ellipseBody (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := EuclideanGeometry.axisEllipse 0 a b
  convex' := EuclideanGeometry.convex_axisEllipse 0 ha hb
  isCompact' := EuclideanGeometry.isCompact_axisEllipse 0 ha hb
  nonempty' := ⟨0, EuclideanGeometry.center_mem_axisEllipse 0 a b⟩

/-- Unit direction $u(\alpha) = (\cos \alpha, \sin \alpha) \in S^1$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ellipseDir (α : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos α, Real.sin α]

/-- `ellipseDir α` lies on the unit sphere `sphere 0 1`. -/
theorem ellipseDir_mem_sphere (α : ℝ) :
    ellipseDir α ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hsq : ‖ellipseDir α‖ ^ 2 = 1 := by
    rw [fin_two_norm_sq]; simp [ellipseDir, Real.cos_sq_add_sin_sq]
  rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg (ellipseDir α)]

private lemma ellipseBody_mem_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ellipseBody a b ha hb ↔ (x 0 / a) ^ 2 + (x 1 / b) ^ 2 ≤ 1 := by
  change x ∈ EuclideanGeometry.axisEllipse 0 a b ↔ _
  rw [EuclideanGeometry.mem_axisEllipse_iff]; simp only [PiLp.zero_apply, sub_zero, div_pow]

private def ellipseScale (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[a * z 0, b * z 1]

private lemma ellipseScale_mem_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ellipseScale a b z ∈ ellipseBody a b ha hb ↔
      z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [ellipseBody_mem_iff, Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖z‖ ≤ 1 ↔ ‖z‖ ^ 2 ≤ 1 :=
    ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩
  rw [hsq, fin_two_norm_sq]
  simp [ellipseScale, mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne']

private lemma ellipseScale_surj {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 2)) : ∃ z, ellipseScale a b z = x :=
  ⟨!₂[x 0 / a, x 1 / b], by ext i; fin_cases i <;>
    simp [ellipseScale, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne']⟩

private lemma ellipseBody_innerSupportFun {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (ellipseBody a b ha hb).innerSupportFun w =
      Real.sqrt (a ^ 2 * w 0 ^ 2 + b ^ 2 * w 1 ^ 2) := by
  set R : ℝ := Real.sqrt (a ^ 2 * w 0 ^ 2 + b ^ 2 * w 1 ^ 2)
  set w' : EuclideanSpace ℝ (Fin 2) := !₂[a * w 0, b * w 1]
  have hw'_norm : ‖w'‖ = R := by
    rw [← Real.sqrt_sq (norm_nonneg _), fin_two_norm_sq]; dsimp [R]; congr 1; simp [w']; ring
  have hle : ∀ x ∈ ellipseBody a b ha hb, inner ℝ x w ≤ R := by
    intro x hx
    obtain ⟨z, rfl⟩ := ellipseScale_surj ha hb x
    have hz := (ellipseScale_mem_iff ha hb z).mp hx
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hinner : inner ℝ (ellipseScale a b z) w = inner ℝ z w' := by
      rw [fin_two_inner, fin_two_inner]; simp [ellipseScale, w']; ring
    rw [hinner]
    calc inner ℝ z w' ≤ ‖z‖ * ‖w'‖ := real_inner_le_norm z w'
      _ ≤ 1 * R := by rw [hw'_norm]; exact mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)
      _ = R := one_mul R
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ellipseBody a b ha hb :=
    EuclideanGeometry.center_mem_axisEllipse 0 a b
  have hne : Set.Nonempty ((fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x w) ''
      (ellipseBody a b ha hb : Set (EuclideanSpace ℝ (Fin 2)))) := ⟨0, 0, h0_mem, by simp⟩
  have hupper : (ellipseBody a b ha hb).innerSupportFun w ≤ R := by
    rw [ConvexBody.innerSupportFun_def]
    exact csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)
  by_cases hR : R = 0
  · refine le_antisymm hupper (hR ▸ ?_)
    exact (by simp : (0 : ℝ) = inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) w) ▸
      (ellipseBody a b ha hb).inner_le_innerSupportFun w h0_mem
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    set z₀ : EuclideanSpace ℝ (Fin 2) := R⁻¹ • w'
    have hz₀_mem : z₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hw'_norm, inv_mul_cancel₀ hR_pos.ne']
    have hx₀_inner : inner ℝ (ellipseScale a b z₀) w = R := by
      have h1 : inner ℝ (ellipseScale a b z₀) w = inner ℝ z₀ w' := by
        rw [fin_two_inner, fin_two_inner]; simp [ellipseScale, w']; ring
      rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, hw'_norm,
        inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hR_pos.ne']
    exact le_antisymm hupper (hx₀_inner ▸ (ellipseBody a b ha hb).inner_le_innerSupportFun w
      ((ellipseScale_mem_iff ha hb z₀).mpr hz₀_mem))

private lemma ellipseBody_dirWidth {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (w : EuclideanSpace ℝ (Fin 2)) :
    dirWidth (ellipseBody a b ha hb) w = 2 * Real.sqrt (a ^ 2 * w 0 ^ 2 + b ^ 2 * w 1 ^ 2) := by
  rw [dirWidth_def, (ellipseBody a b ha hb).innerWidth_def,
    ellipseBody_innerSupportFun, ellipseBody_innerSupportFun]
  simp only [PiLp.neg_apply, neg_sq]; ring

private lemma ellipseBody_dirDiam {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    dirDiam (ellipseBody a b ha hb) w =
      2 * a * b / Real.sqrt (a ^ 2 * w 1 ^ 2 + b ^ 2 * w 0 ^ 2) := by
  set D : ℝ := Real.sqrt (a ^ 2 * w 1 ^ 2 + b ^ 2 * w 0 ^ 2)
  have hD_pos : 0 < D := by
    refine Real.sqrt_pos.mpr ?_
    have hnw : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hw, one_pow]
      rwa [fin_two_norm_sq] at h1
    rcases le_total (a ^ 2) (b ^ 2) with h | h <;>
      nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb, sq_nonneg (w 0), sq_nonneg (w 1)]
  set v' : EuclideanSpace ℝ (Fin 2) := !₂[w 0 / a, w 1 / b]
  have hv'_norm : ‖v'‖ = D / (a * b) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ D / (a * b)),
      ← Real.sqrt_sq (norm_nonneg _), fin_two_norm_sq]
    congr 1; dsimp [D]; simp [v']; field_simp [ha.ne', hb.ne']
    rw [Real.sq_sqrt (by positivity)]; ring
  refine le_antisymm ?_ ?_
  · rw [dirDiam_def]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ellipseBody a b ha hb :=
      EuclideanGeometry.center_mem_axisEllipse 0 a b
    refine csSup_le ⟨0, le_rfl, 0, h0_mem, by simpa using h0_mem⟩ ?_
    rintro s ⟨hs0, x, hx, hxs⟩
    obtain ⟨z₁, rfl⟩ := ellipseScale_surj ha hb x
    obtain ⟨z₂, hz₂⟩ := ellipseScale_surj ha hb (ellipseScale a b z₁ + s • w)
    have hz₁ := (ellipseScale_mem_iff ha hb z₁).mp hx
    have hz₂_mem := (ellipseScale_mem_iff ha hb z₂).mp (hz₂ ▸ hxs)
    rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂_mem
    have hdiff : z₂ - z₁ = s • v' := by
      ext i; fin_cases i
      · have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hz₂
        simp [ellipseScale, v'] at h0 ⊢; field_simp [ha.ne'] at h0 ⊢; linarith
      · have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hz₂
        simp [ellipseScale, v'] at h1 ⊢; field_simp [hb.ne'] at h1 ⊢; linarith
    have hnorm_le : s * (D / (a * b)) ≤ 2 := by
      calc s * (D / (a * b)) = ‖s • v'‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs0, hv'_norm]
        _ = ‖z₂ - z₁‖ := by rw [hdiff]
        _ ≤ ‖z₂‖ + ‖z₁‖ := norm_sub_le z₂ z₁
        _ ≤ 1 + 1 := add_le_add hz₂_mem hz₁
        _ = 2 := by norm_num
    rw [le_div_iff₀ hD_pos]; rw [mul_div_assoc', div_le_iff₀ (mul_pos ha hb)] at hnorm_le; linarith
  · set s₀ : ℝ := 2 * a * b / D
    have hs₀_pos : 0 < s₀ := div_pos (by positivity) hD_pos
    set z₀ : EuclideanSpace ℝ (Fin 2) := (a * b / D) • v'
    have hz₀_norm : ‖z₀‖ = 1 := by
      dsimp [z₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hv'_norm]
      field_simp [ha.ne', hb.ne', hD_pos.ne']
    have hx₁ : ellipseScale a b (-z₀) ∈ ellipseBody a b ha hb := by
      rw [ellipseScale_mem_iff, Metric.mem_closedBall, dist_zero_right, norm_neg, hz₀_norm]
    have hx₂ : ellipseScale a b z₀ ∈ ellipseBody a b ha hb := by
      rw [ellipseScale_mem_iff, Metric.mem_closedBall, dist_zero_right, hz₀_norm]
    have heq : ellipseScale a b (-z₀) + s₀ • w = ellipseScale a b z₀ := by
      ext i; fin_cases i
      · simp [ellipseScale, z₀, v', s₀]; field_simp [ha.ne', hD_pos.ne']; ring
      · simp [ellipseScale, z₀, v', s₀]; field_simp [hb.ne', hD_pos.ne']; ring
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
    exact le_dirDiam_of_mem hw_ne hs₀_pos.le hx₁ (heq ▸ hx₂)

private lemma ellipseBody_diamSlabDist_uniq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hex : ∃ A ∈ ellipseBody a b ha hb, ∃ B ∈ ellipseBody a b ha hb,
      A ≠ B ∧ ‖B - A‖ = dirDiam (ellipseBody a b ha hb) (ellipseDir α) ∧
      B - A = dirDiam (ellipseBody a b ha hb) (ellipseDir α) • ellipseDir α ∧
      inner ℝ B v = (ellipseBody a b ha hb).innerSupportFun v ∧
      inner ℝ A (-v) = (ellipseBody a b ha hb).innerSupportFun (-v)) :
    v = (Real.sqrt (a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2))⁻¹ •
      !₂[b ^ 2 * Real.cos α, a ^ 2 * Real.sin α] := by
  set D : ℝ := Real.sqrt (a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2)
  set Q : ℝ := Real.sqrt (a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2)
  have hsc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hD_pos : 0 < D := Real.sqrt_pos.mpr
    (by rcases le_total (a ^ 2) (b ^ 2) with h | h <;>
        nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb,
          sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)])
  have hQ_pos : 0 < Q := Real.sqrt_pos.mpr
    (by rcases le_total (a ^ 4) (b ^ 4) with h | h <;>
        nlinarith [pow_pos ha 4, pow_pos hb 4,
          sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)])
  have hd_eq : dirDiam (ellipseBody a b ha hb) (ellipseDir α) = 2 * a * b / D := by
    rw [ellipseBody_dirDiam ha hb (ellipseDir_mem_sphere α)]; dsimp [ellipseDir]
  obtain ⟨A, hA, B, hB, _, _, hBA, hBv, _⟩ := hex
  obtain ⟨z₁, rfl⟩ := ellipseScale_surj ha hb A
  obtain ⟨z₂, rfl⟩ := ellipseScale_surj ha hb B
  have hz₁ := (ellipseScale_mem_iff ha hb z₁).mp hA
  have hz₂ := (ellipseScale_mem_iff ha hb z₂).mp hB
  rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂
  set m : EuclideanSpace ℝ (Fin 2) := !₂[b * Real.cos α / D, a * Real.sin α / D]
  have hz_diff : z₂ - z₁ = (2 : ℝ) • m := by
    ext i; fin_cases i
    · have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hBA
      rw [hd_eq] at h0; simp [ellipseScale, ellipseDir, m] at h0 ⊢
      field_simp [ha.ne', hD_pos.ne'] at h0 ⊢; linarith
    · have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hBA
      rw [hd_eq] at h1; simp [ellipseScale, ellipseDir, m] at h1 ⊢
      field_simp [hb.ne', hD_pos.ne'] at h1 ⊢; linarith
  have hm_norm : ‖m‖ = 1 := by
    have hm_sq : ‖m‖ ^ 2 = 1 := by
      rw [fin_two_norm_sq]
      have hD_sq : D ^ 2 = a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2 :=
        Real.sq_sqrt (by positivity)
      simp [m]; field_simp [hD_pos.ne']; rw [hD_sq]; ring
    rcases sq_eq_one_iff.mp hm_sq with h1 | h1
    · exact h1
    · linarith [norm_nonneg m]
  have hz₂_eq : z₂ = m := by
    have hsum_sq : ‖z₂ + z₁‖ ^ 2 + ‖z₂ - z₁‖ ^ 2 = 2 * (‖z₂‖ ^ 2 + ‖z₁‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hdiff_sq : ‖z₂ - z₁‖ ^ 2 = 4 := by
      rw [hz_diff, norm_smul, Real.norm_of_nonneg (by norm_num), hm_norm]; norm_num
    have hz₁2 : ‖z₁‖ ^ 2 ≤ 1 := by
      rw [sq]; exact (mul_self_le_mul_self (norm_nonneg z₁) hz₁).trans_eq (one_mul 1)
    have hz₂2 : ‖z₂‖ ^ 2 ≤ 1 := by
      rw [sq]; exact (mul_self_le_mul_self (norm_nonneg z₂) hz₂).trans_eq (one_mul 1)
    have hsum0 : z₂ + z₁ = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]; linarith [sq_nonneg ‖z₂ + z₁‖]
    have h2m : (2 : ℝ) • z₂ = (2 : ℝ) • m := by
      calc (2 : ℝ) • z₂ = (z₂ + z₁) + (z₂ - z₁) := by module
        _ = (2 : ℝ) • m := by rw [hsum0, zero_add, hz_diff]
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2m
  have hBv' : inner ℝ (ellipseScale a b m) v = (ellipseBody a b ha hb).innerSupportFun v :=
    hz₂_eq ▸ hBv
  rw [ellipseBody_innerSupportFun] at hBv'
  set w_v : EuclideanSpace ℝ (Fin 2) := !₂[a * v 0, b * v 1]
  have hwv_norm : ‖w_v‖ = Real.sqrt (a ^ 2 * v 0 ^ 2 + b ^ 2 * v 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), fin_two_norm_sq]; congr 1; simp [w_v]; ring
  have hmw : inner ℝ m w_v = ‖w_v‖ := by
    rw [hwv_norm, ← hBv', fin_two_inner, fin_two_inner]; simp [m, ellipseScale, w_v]; ring
  have hcolin : w_v = ‖w_v‖ • m := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    have hsq : ‖w_v - ‖w_v‖ • m‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hm_norm, mul_one,
        real_inner_smul_right, real_inner_comm, hmw]
      ring_nf; exact le_rfl
    exact le_antisymm hsq (sq_nonneg _)
  have hv_prop : v = (‖w_v‖ / (a * b * D)) • !₂[b ^ 2 * Real.cos α, a ^ 2 * Real.sin α] := by
    ext i; fin_cases i
    · have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hcolin
      simp [w_v, m] at h0 ⊢; field_simp [ha.ne', hb.ne', hD_pos.ne'] at h0 ⊢; linarith
    · have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hcolin
      simp [w_v, m] at h1 ⊢; field_simp [ha.ne', hb.ne', hD_pos.ne'] at h1 ⊢; linarith
  have hscale_eq : ‖w_v‖ / (a * b * D) = Q⁻¹ := by
    have hnv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    rw [hv_prop, norm_smul, Real.norm_of_nonneg (by positivity)] at hnv
    have hnorm2 : ‖(!₂[b ^ 2 * Real.cos α, a ^ 2 * Real.sin α] :
        EuclideanSpace ℝ (Fin 2))‖ = Q := by
      rw [← Real.sqrt_sq (norm_nonneg _), fin_two_norm_sq]; congr 1; simp; ring
    rw [hnorm2] at hnv
    exact mul_eq_one_iff_eq_inv₀ hQ_pos.ne' |>.mp hnv
  rw [hv_prop, hscale_eq]

private lemma ellipse_tendsto_limits {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    let K := ellipseBody a b ha hb
    let u := ellipseDir α
    Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        deltaWidth K p.1 p.2)
      (nhdsWithin (u, u) {p | p.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        p.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2})
      (nhds (|(a ^ 2 - b ^ 2) * Real.sin (2 * α)| /
        Real.sqrt (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2))) ∧
    Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        deltaDiam K p.1 p.2)
      (nhdsWithin (u, u) {p | p.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        p.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2})
      (nhds (a * b * |(a ^ 2 - b ^ 2) * Real.sin (2 * α)| /
        Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) ^ 3))) := by
  intro K u
  have hcos2 : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq α]
  set u_perp : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin α, Real.cos α]
  set φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ α + Real.arcsin (inner ℝ w u_perp)
  have hφ_cont : Continuous φ :=
    continuous_const.add (Real.continuous_arcsin.comp (continuous_id.inner continuous_const))
  have hφ_u : φ u = α := by
    have h0 : inner ℝ u u_perp = 0 := by
      rw [fin_two_inner]; dsimp [u, ellipseDir, u_perp]; ring
    simp [φ, h0]
  have hφ_param : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, dist w u < 1 / 2 →
      w = ellipseDir (φ w) ∧ |Real.arcsin (inner ℝ w u_perp)| ≤ Real.pi / 4 := by
    intro w hw hdist
    have hwu_gt : (7 : ℝ) / 8 < inner ℝ w u := by
      rw [dist_eq_norm] at hdist
      have hsq : ‖w - u‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (w - u)]
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp hw,
        mem_sphere_zero_iff_norm.mp (ellipseDir_mem_sphere α)] at hsq
      linarith
    have hpyth : (inner ℝ w u) ^ 2 + (inner ℝ w u_perp) ^ 2 = 1 := by
      have hnw : w 0 ^ 2 + w 1 ^ 2 = 1 := by
        have h1 : ‖w‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hw, one_pow]
        rwa [fin_two_norm_sq] at h1
      have hw02 : w 0 ^ 2 = 1 - w 1 ^ 2 := by linarith
      rw [fin_two_inner, fin_two_inner]; dsimp [u, ellipseDir, u_perp]
      ring_nf; rw [hcos2, hw02]; ring
    have hcos_eq : Real.cos (Real.arcsin (inner ℝ w u_perp)) = inner ℝ w u := by
      rw [Real.cos_arcsin, show 1 - (inner ℝ w u_perp) ^ 2 = (inner ℝ w u) ^ 2 by linarith,
        Real.sqrt_sq (by linarith)]
    have hsin_eq : Real.sin (Real.arcsin (inner ℝ w u_perp)) = inner ℝ w u_perp :=
      Real.sin_arcsin (by nlinarith [sq_nonneg (inner ℝ w u)])
        (by nlinarith [sq_nonneg (inner ℝ w u)])
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · dsimp [ellipseDir, φ]
        rw [Real.cos_add, hcos_eq, hsin_eq, fin_two_inner, fin_two_inner]
        dsimp [u, ellipseDir, u_perp]; ring_nf; rw [hcos2]; ring
      · dsimp [ellipseDir, φ]
        rw [Real.sin_add, hcos_eq, hsin_eq, fin_two_inner, fin_two_inner]
        dsimp [u, ellipseDir, u_perp]; ring_nf; rw [hcos2]; ring
    · have hsin_pi4_pos : 0 < Real.sin (Real.pi / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have hperp_sq : (inner ℝ w u_perp) ^ 2 ≤ (Real.sin (Real.pi / 4)) ^ 2 := by
        rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [sq_nonneg (inner ℝ w u_perp)]
      have hperp_abs : |inner ℝ w u_perp| ≤ Real.sin (Real.pi / 4) := by
        rw [sq_le_sq, abs_of_pos hsin_pi4_pos] at hperp_sq; exact hperp_sq
      have h_le_one : |inner ℝ w u_perp| ≤ 1 := hperp_abs.trans (Real.sin_le_one _)
      have hmem : inner ℝ w u_perp ∈ Set.Icc (-1) 1 := abs_le.mp h_le_one
      have hneg_pi4 : -(Real.pi / 4) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hpos_pi4 : Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [abs_le]
      exact ⟨(Real.le_arcsin_iff_sin_le hneg_pi4 hmem).mpr
          (by rw [Real.sin_neg]; exact (abs_le.mp hperp_abs).1),
        (Real.arcsin_le_iff_le_sin hmem hpos_pi4).mpr (abs_le.mp hperp_abs).2⟩
  have hφ_dist : ∀ w₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ w₂ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, dist w₁ u < 1 / 2 → dist w₂ u < 1 / 2 →
      Metric.projSphereDist w₁ w₂ = |φ w₁ - φ w₂| := by
    intro w₁ hw₁ w₂ hw₂ hd₁ hd₂
    obtain ⟨hw₁_eq, hb₁⟩ := hφ_param w₁ hw₁ hd₁
    obtain ⟨hw₂_eq, hb₂⟩ := hφ_param w₂ hw₂ hd₂
    have hinner : inner ℝ w₁ w₂ = Real.cos (φ w₁ - φ w₂) := by
      conv_lhs => rw [hw₁_eq, hw₂_eq]
      rw [fin_two_inner, Real.cos_sub]; dsimp [ellipseDir]
    have hbound : |φ w₁ - φ w₂| ≤ Real.pi / 2 := by
      rw [show φ w₁ - φ w₂ = Real.arcsin (inner ℝ w₁ u_perp) - Real.arcsin (inner ℝ w₂ u_perp) by
        dsimp [φ]; ring]
      calc |Real.arcsin (inner ℝ w₁ u_perp) - Real.arcsin (inner ℝ w₂ u_perp)|
          ≤ |Real.arcsin (inner ℝ w₁ u_perp)| + |Real.arcsin (inner ℝ w₂ u_perp)| := abs_sub _ _
        _ ≤ Real.pi / 4 + Real.pi / 4 := add_le_add hb₁ hb₂
        _ = Real.pi / 2 := by ring
    have hcos_nn : 0 ≤ Real.cos (φ w₁ - φ w₂) :=
      Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hbound).1, (abs_le.mp hbound).2⟩
    rw [Metric.projSphereDist_def, hinner, abs_of_nonneg hcos_nn, ← Real.cos_abs,
      Real.arccos_cos (abs_nonneg _) (hbound.trans (by linarith [Real.pi_pos]))]
  have hball : Metric.ball (u, u) (1 / 2) ∈
      nhdsWithin (u, u) {p | p.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        p.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2} :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num))
  have hpair_tendsto : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (φ p.1, φ p.2))
      (nhdsWithin (u, u) {p | p.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        p.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2})
      (nhdsWithin (α, α) {q : ℝ × ℝ | q.1 ≠ q.2}) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont_pair : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (φ p.1, φ p.2)) := (hφ_cont.comp continuous_fst).prodMk (hφ_cont.comp continuous_snd)
      simpa [hφ_u] using
        (hcont_pair.continuousAt (x := (u, u))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, hball] with p hp hdist hφeq
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hdist
      apply hp.2.2.1
      rw [(hφ_param p.1 hp.1 hdist.1).1, (hφ_param p.2 hp.2.1 hdist.2).1, hφeq]
  refine ⟨?_, ?_⟩
  · let gw : ℝ → ℝ := fun t ↦ 2 * Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2)
    have hgw_pos : ∀ t : ℝ, 0 < a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 := fun t ↦ by
      have h1 := Real.cos_sq_add_sin_sq t
      rcases le_total (a ^ 2) (b ^ 2) with h | h <;>
        nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb,
          sq_nonneg (Real.cos t), sq_nonneg (Real.sin t)]
    have hgw_deriv : ∀ t : ℝ, HasDerivAt gw
        ((b ^ 2 - a ^ 2) * Real.sin (2 * t) /
          Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2)) t := by
      intro t
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos s ^ 2) (2 * Real.cos t * (-Real.sin t)) t := by
        convert (Real.hasDerivAt_cos t).pow 2 using 1; ring
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t := by
        convert (Real.hasDerivAt_sin t).pow 2 using 1; ring
      have hrad : HasDerivAt (fun s : ℝ ↦ a ^ 2 * Real.cos s ^ 2 + b ^ 2 * Real.sin s ^ 2)
          ((b ^ 2 - a ^ 2) * Real.sin (2 * t)) t := by
        convert (hcos.const_mul (a ^ 2)).add (hsin.const_mul (b ^ 2)) using 1
        rw [Real.sin_two_mul]; ring
      convert (hrad.sqrt (hgw_pos t).ne').const_mul 2 using 1
      field_simp [(Real.sqrt_pos.mpr (hgw_pos t)).ne']
    have hderiv_gw : deriv gw = fun t ↦ (b ^ 2 - a ^ 2) * Real.sin (2 * t) /
        Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2) :=
      funext fun t ↦ (hgw_deriv t).deriv
    have hgw_slope := tendsto_abs_slope_of_hasDerivAt zero_lt_one (t₀ := α)
      (fun t _ ↦ by rw [hderiv_gw]; exact hgw_deriv t)
      (by rw [hderiv_gw]
          exact ((by fun_prop : ContinuousAt (fun t ↦ (b ^ 2 - a ^ 2) * Real.sin (2 * t)) α).div
            (by fun_prop) (Real.sqrt_pos.mpr (hgw_pos α)).ne')) rfl
    have hgw_abs : |deriv gw α| = |(a ^ 2 - b ^ 2) * Real.sin (2 * α)| /
        Real.sqrt (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) := by
      rw [hderiv_gw, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hgw_pos α))]; congr 1
      rw [show (b ^ 2 - a ^ 2) * Real.sin (2 * α) = -((a ^ 2 - b ^ 2) * Real.sin (2 * α)) by ring,
        abs_neg]
    rw [← hgw_abs]
    refine (hgw_slope.comp hpair_tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hball] with p hp hdist
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hdist
    have hp1 := (hφ_param p.1 hp.1 hdist.1).1
    have hp2 := (hφ_param p.2 hp.2.1 hdist.2).1
    dsimp [Function.comp]; rw [deltaWidth_def, hφ_dist p.1 hp.1 p.2 hp.2.1 hdist.1 hdist.2]; congr 1
    · conv_rhs => rw [hp1, hp2]
      rw [ellipseBody_dirWidth, ellipseBody_dirWidth]; dsimp [gw, ellipseDir]
  · let gd : ℝ → ℝ := fun t ↦
      2 * a * b / Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2)
    have hgd_pos : ∀ t : ℝ, 0 < a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 := fun t ↦ by
      have h1 := Real.cos_sq_add_sin_sq t
      rcases le_total (a ^ 2) (b ^ 2) with h | h <;>
        nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb,
          sq_nonneg (Real.cos t), sq_nonneg (Real.sin t)]
    have hgd_deriv : ∀ t : ℝ, HasDerivAt gd
        (-(a * b * (a ^ 2 - b ^ 2) * Real.sin (2 * t) /
          Real.sqrt ((a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) ^ 3))) t := by
      intro t
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos s ^ 2) (2 * Real.cos t * (-Real.sin t)) t := by
        convert (Real.hasDerivAt_cos t).pow 2 using 1; ring
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t := by
        convert (Real.hasDerivAt_sin t).pow 2 using 1; ring
      have hrad : HasDerivAt (fun s : ℝ ↦ a ^ 2 * Real.sin s ^ 2 + b ^ 2 * Real.cos s ^ 2)
          ((a ^ 2 - b ^ 2) * Real.sin (2 * t)) t := by
        convert (hsin.const_mul (a ^ 2)).add (hcos.const_mul (b ^ 2)) using 1
        rw [Real.sin_two_mul]; ring
      convert (hasDerivAt_const t (2 * a * b)).div
        (hrad.sqrt (hgd_pos t).ne') (Real.sqrt_pos.mpr (hgd_pos t)).ne' using 1
      set S : ℝ := Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2)
      have hS_sq : S ^ 2 = a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 :=
        Real.sq_sqrt (hgd_pos t).le
      have hS3 : Real.sqrt ((a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) ^ 3) = S ^ 3 := by
        rw [← hS_sq, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul,
          Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) 3)]
      rw [hS3]; field_simp [(Real.sqrt_pos.mpr (hgd_pos t)).ne']; ring
    have hderiv_gd : deriv gd = fun t ↦
        -(a * b * (a ^ 2 - b ^ 2) * Real.sin (2 * t) /
          Real.sqrt ((a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) ^ 3)) :=
      funext fun t ↦ (hgd_deriv t).deriv
    have hgd_slope := tendsto_abs_slope_of_hasDerivAt zero_lt_one (t₀ := α)
      (fun t _ ↦ by rw [hderiv_gd]; exact hgd_deriv t)
      (by rw [hderiv_gd]
          refine ContinuousAt.neg (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
          exact (Real.sqrt_pos.mpr (pow_pos (hgd_pos α) 3)).ne') rfl
    have hgd_abs : |deriv gd α| = a * b * |(a ^ 2 - b ^ 2) * Real.sin (2 * α)| /
        Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) ^ 3) := by
      rw [hderiv_gd, abs_neg, abs_div, mul_assoc (a * b), abs_mul,
        abs_of_pos (mul_pos ha hb),
        abs_of_pos (Real.sqrt_pos.mpr (pow_pos (hgd_pos α) 3))]
    rw [← hgd_abs]
    refine (hgd_slope.comp hpair_tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hball] with p hp hdist
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hdist
    have hp1 := (hφ_param p.1 hp.1 hdist.1).1
    have hp2 := (hφ_param p.2 hp.2.1 hdist.2).1
    dsimp [Function.comp]; rw [deltaDiam_def, hφ_dist p.1 hp.1 p.2 hp.2.1 hdist.1 hdist.2]; congr 1
    · conv_rhs => rw [hp1, hp2]
      rw [ellipseBody_dirDiam ha hb (ellipseDir_mem_sphere _),
        ellipseBody_dirDiam ha hb (ellipseDir_mem_sphere _)]; dsimp [gd, ellipseDir]

/-- **Example 19** (`arXiv:2406.12537`, Section 4.3, Example `\label{ellipse}`, lines 784–797):
for the planar ellipse $K = \{(x, y) \in \mathbb{R}^2 \mid x^2/a^2 + y^2/b^2 \le 1\}$ ($a, b > 0$)
and $u = (\cos\alpha, \sin\alpha) \in S^1$,
* $w_K(u) = 2\sqrt{a^2\cos^2\alpha + b^2\sin^2\alpha}$,
  $s_K(u) = 2\sqrt{\frac{a^4\cos^2\alpha + b^4\sin^2\alpha}{a^2\cos^2\alpha + b^2\sin^2\alpha}}$;
* $d_K(u) = \frac{2ab}{\sqrt{a^2\sin^2\alpha + b^2\cos^2\alpha}}$,
  $r_K(u) = 2ab\sqrt{\frac{a^2\sin^2\alpha + b^2\cos^2\alpha}{a^4\sin^2\alpha + b^4\cos^2\alpha}}$;
* $p_K(u) = \frac{|(a^2 - b^2)\sin(2\alpha)|}{\sqrt{a^2\cos^2\alpha + b^2\sin^2\alpha}}$,
  $q_K(u) = \frac{ab|(a^2 - b^2)\sin(2\alpha)|}{\sqrt{(a^2\sin^2\alpha + b^2\cos^2\alpha)^3}}$;
* $\lim_{u', u'' \to u} \Delta w_K(u', u'') = p_K(u)$ and
  $\lim_{u', u'' \to u} \Delta d_K(u', u'') = q_K(u)$. -/
theorem ellipse_example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    let K := ellipseBody a b ha hb
    let u := ellipseDir α
    dirWidth K u = 2 * Real.sqrt (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) ∧
    supportSlabDiam K u =
      2 * Real.sqrt ((a ^ 4 * Real.cos α ^ 2 + b ^ 4 * Real.sin α ^ 2) /
        (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2)) ∧
    dirDiam K u = 2 * a * b / Real.sqrt (a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) ∧
    diamSlabDist K u =
      2 * a * b * Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) /
        (a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2)) ∧
    localWidthLip K u =
      |(a ^ 2 - b ^ 2) * Real.sin (2 * α)| /
        Real.sqrt (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) ∧
    localDiamLip K u =
      a * b * |(a ^ 2 - b ^ 2) * Real.sin (2 * α)| /
        Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) ^ 3) ∧
    Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        deltaWidth K p.1 p.2)
      (nhdsWithin (u, u) {p | p.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        p.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2})
      (nhds (localWidthLip K u)) ∧
    Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        deltaDiam K p.1 p.2)
      (nhdsWithin (u, u) {p | p.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        p.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2})
      (nhds (localDiamLip K u)) := by
  intro K u
  set W : ℝ := Real.sqrt (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2)
  set D : ℝ := Real.sqrt (a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2)
  have hsc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hW_pos : 0 < W := Real.sqrt_pos.mpr
    (by rcases le_total (a ^ 2) (b ^ 2) with h | h <;>
        nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb,
          sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)])
  have hD_pos : 0 < D := Real.sqrt_pos.mpr
    (by rcases le_total (a ^ 2) (b ^ 2) with h | h <;>
        nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb,
          sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)])
  have hw_eq : dirWidth K u = 2 * W := by rw [ellipseBody_dirWidth]; dsimp [u, ellipseDir]
  have hd_eq : dirDiam K u = 2 * a * b / D := by
    rw [ellipseBody_dirDiam ha hb (ellipseDir_mem_sphere α)]; dsimp [u, ellipseDir]
  have hs_eq : supportSlabDiam K u =
      2 * Real.sqrt ((a ^ 4 * Real.cos α ^ 2 + b ^ 4 * Real.sin α ^ 2) /
        (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2)) := by
    set w' : EuclideanSpace ℝ (Fin 2) := !₂[a * Real.cos α, b * Real.sin α]
    have hw'_norm : ‖w'‖ = W := by
      rw [← Real.sqrt_sq (norm_nonneg _), fin_two_norm_sq]; dsimp [W]; congr 1; simp [w']; ring
    set z₀ : EuclideanSpace ℝ (Fin 2) := W⁻¹ • w'
    have hz₀_norm : ‖z₀‖ = 1 := by
      dsimp [z₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le), hw'_norm,
        inv_mul_cancel₀ hW_pos.ne']
    set x₀ : EuclideanSpace ℝ (Fin 2) := ellipseScale a b z₀
    have hx₀_sf : x₀ ∈ Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) u := by
      rw [Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun]
      refine ⟨(ellipseScale_mem_iff ha hb z₀).mpr (by rw [Metric.mem_closedBall, dist_zero_right,
        hz₀_norm]), ?_⟩
      rw [ellipseBody_innerSupportFun]
      have h1 : inner ℝ x₀ u = inner ℝ z₀ w' := by
        rw [fin_two_inner, fin_two_inner]; simp [x₀, ellipseScale, w', u, ellipseDir]; ring
      rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, hw'_norm]
      change W⁻¹ * W ^ 2 = W; field_simp [hW_pos.ne']
    have hneg_sf : ∀ {y : EuclideanSpace ℝ (Fin 2)},
        y ∈ Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) (-u) ↔
          (-y) ∈ Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) u := fun {_} ↦ by
      simp only [Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun, K,
        ellipseBody_mem_iff, ellipseBody_innerSupportFun, PiLp.neg_apply, neg_div, neg_sq,
        inner_neg_left, inner_neg_right]
    have hneg_x₀_sf : (-x₀) ∈ Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) (-u) :=
      hneg_sf.mpr (by rwa [neg_neg])
    have hsf_uniq : ∀ {A' : EuclideanSpace ℝ (Fin 2)},
        A' ∈ Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) u → A' = x₀ := by
      intro A' hA'
      rw [Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun] at hA'
      obtain ⟨z, rfl⟩ := ellipseScale_surj ha hb A'
      have hz := (ellipseScale_mem_iff ha hb z).mp hA'.1
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hinner : inner ℝ z w' = W := by
        have h1 : inner ℝ (ellipseScale a b z) u = inner ℝ z w' := by
          rw [fin_two_inner, fin_two_inner]; simp [ellipseScale, w', u, ellipseDir]; ring
        rw [← h1, hA'.2, ellipseBody_innerSupportFun]; dsimp [u, ellipseDir]
      have hz_eq : z = z₀ := by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
        have hsq : ‖z - z₀‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_real, hz₀_norm, one_pow]
          have hzw : inner ℝ z z₀ = 1 := by
            dsimp [z₀]; rw [real_inner_smul_right, hinner, inv_mul_cancel₀ hW_pos.ne']
          have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
          linarith
        exact le_antisymm hsq (sq_nonneg _)
      rw [hz_eq]
    have hsf_neg_uniq : ∀ {B' : EuclideanSpace ℝ (Fin 2)},
        B' ∈ Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) (-u) → B' = -x₀ :=
      fun hB' ↦ neg_eq_iff_eq_neg.mp (hsf_uniq (hneg_sf.mp hB'))
    have hs_val : supportSlabDiam K u = ‖x₀ - (-x₀)‖ := by
      rw [supportSlabDiam_def]
      refine le_antisymm (csSup_le ⟨‖x₀ - (-x₀)‖, x₀, hx₀_sf, -x₀, hneg_x₀_sf, rfl⟩
        (by rintro _ ⟨A', hA', B', hB', rfl⟩; rw [hsf_uniq hA', hsf_neg_uniq hB']))
        (le_csSup (⟨‖x₀ - (-x₀)‖, by rintro _ ⟨A', hA', B', hB', rfl⟩
                                     rw [hsf_uniq hA', hsf_neg_uniq hB']⟩ : BddAbove _)
          ⟨x₀, hx₀_sf, -x₀, hneg_x₀_sf, rfl⟩)
    rw [hs_val, sub_neg_eq_add, ← two_smul ℝ x₀, norm_smul, Real.norm_of_nonneg (by norm_num)]
    congr 1; rw [← Real.sqrt_sq (norm_nonneg _), fin_two_norm_sq]; congr 1
    have hW_sq : W ^ 2 = a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 :=
      Real.sq_sqrt (by positivity)
    simp only [x₀, ellipseScale, z₀, w', PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hW_sq]; field_simp [hW_pos.ne']
  have hp_eq : localWidthLip K u = |(a ^ 2 - b ^ 2) * Real.sin (2 * α)| / W := by
    rw [localWidthLip_def, hs_eq, hw_eq]
    have hnum_nn : 0 ≤ (a ^ 4 * Real.cos α ^ 2 + b ^ 4 * Real.sin α ^ 2) /
        (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) := by positivity
    have hW_sq : W ^ 2 = a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hden_pos : 0 < a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 :=
      hW_sq ▸ sq_pos_of_pos hW_pos
    have hdiff : (2 * Real.sqrt ((a ^ 4 * Real.cos α ^ 2 + b ^ 4 * Real.sin α ^ 2) /
        (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2))) ^ 2 - (2 * W) ^ 2 =
        (((a ^ 2 - b ^ 2) * Real.sin (2 * α)) / W) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnum_nn, mul_pow, div_pow, hW_sq, Real.sin_two_mul]
      field_simp [hden_pos.ne']
      linear_combination -(a ^ 4 * Real.cos α ^ 2 + b ^ 4 * Real.sin α ^ 2) * hsc
    rw [hdiff, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hW_pos]
  have hr_eq : diamSlabDist K u =
      2 * a * b * Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) /
        (a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2)) := by
    set Q : ℝ := Real.sqrt (a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2)
    have hQ_pos : 0 < Q := Real.sqrt_pos.mpr
      (by rcases le_total (a ^ 4) (b ^ 4) with h | h <;>
          nlinarith [pow_pos ha 4, pow_pos hb 4,
            sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)])
    set v₀ : EuclideanSpace ℝ (Fin 2) := Q⁻¹ • !₂[b ^ 2 * Real.cos α, a ^ 2 * Real.sin α]
    have hv₀_sphere : v₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hv₀_sq : ‖v₀‖ ^ 2 = 1 := by
        rw [fin_two_norm_sq]
        have hQ_sq : Q ^ 2 = a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2 :=
          Real.sq_sqrt (by positivity)
        simp [v₀]; field_simp [hQ_pos.ne']; rw [hQ_sq]; ring
      nlinarith [norm_nonneg v₀]
    set B₀ : EuclideanSpace ℝ (Fin 2) := (a * b / D) • u
    have hB₀_mem : B₀ ∈ K := by
      rw [ellipseBody_mem_iff]
      have hD_sq : D ^ 2 = a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hval : (B₀ 0 / a) ^ 2 + (B₀ 1 / b) ^ 2 = 1 := by
        simp [B₀, u, ellipseDir]; field_simp [ha.ne', hb.ne', hD_pos.ne']; rw [hD_sq]; ring
      exact hval.le
    have hnegB₀_mem : (-B₀) ∈ K := by
      rw [ellipseBody_mem_iff]; simp only [PiLp.neg_apply, neg_div, neg_sq]
      exact (ellipseBody_mem_iff ha hb B₀).mp hB₀_mem
    have hB₀_v₀ : inner ℝ B₀ v₀ = K.innerSupportFun v₀ := by
      rw [ellipseBody_innerSupportFun]
      have hQ_sq : Q ^ 2 = a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hD_sq : D ^ 2 = a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2 :=
        Real.sq_sqrt (by positivity)
      have h1 : inner ℝ B₀ v₀ = a * b * D / Q := by
        rw [fin_two_inner]
        simp only [B₀, u, ellipseDir, v₀, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hnum : a * b / D * Real.cos α * (Q⁻¹ * (b ^ 2 * Real.cos α)) +
            a * b / D * Real.sin α * (Q⁻¹ * (a ^ 2 * Real.sin α)) =
            a * b * D ^ 2 / (D * Q) := by
          rw [hD_sq]; field_simp [hD_pos.ne', hQ_pos.ne']; ring
        rw [hnum]; field_simp [hD_pos.ne', hQ_pos.ne']
      have h2 : Real.sqrt (a ^ 2 * v₀ 0 ^ 2 + b ^ 2 * v₀ 1 ^ 2) = a * b * D / Q := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ a * b * D / Q)]; congr 1
        have hQ2_ne : b ^ 4 * Real.cos α ^ 2 + a ^ 4 * Real.sin α ^ 2 ≠ 0 := by
          linarith [hQ_sq ▸ sq_pos_of_pos hQ_pos]
        simp only [v₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          inv_mul_eq_div, div_pow, hQ_sq]
        field_simp [hQ2_ne]; rw [hD_sq]; ring
      rw [h1, h2]
    have hnegB₀_v₀ : inner ℝ (-B₀) (-v₀) = K.innerSupportFun (-v₀) := by
      rw [inner_neg_left, inner_neg_right, neg_neg, hB₀_v₀, ellipseBody_innerSupportFun,
        ellipseBody_innerSupportFun]
      simp only [PiLp.neg_apply, neg_sq]
    have hv₀_width : dirWidth K v₀ =
        2 * a * b * Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) /
          (a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2)) := by
      rw [ellipseBody_dirWidth]
      have hQ_sq : Q ^ 2 = a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [show 2 * a * b * Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) /
          (a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2)) =
        2 * (a * b * Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) /
          (a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2))) by ring]
      congr 1; rw [← Real.sqrt_sq (by positivity : 0 ≤ a * b), ← Real.sqrt_mul (by positivity)]
      congr 1
      have hQ2_ne : b ^ 4 * Real.cos α ^ 2 + a ^ 4 * Real.sin α ^ 2 ≠ 0 := by
        linarith [hQ_sq ▸ sq_pos_of_pos hQ_pos]
      simp only [v₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        inv_mul_eq_div, div_pow, hQ_sq]
      field_simp [hQ2_ne]; ring
    have hB0_norm : ‖B₀‖ = a * b / D := by
      dsimp [B₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
        mem_sphere_zero_iff_norm.mp (ellipseDir_mem_sphere α), mul_one]
    have hB0_ne : -B₀ ≠ B₀ := by
      intro h0
      have h2B : (2 : ℝ) • B₀ = 0 := by calc (2 : ℝ) • B₀ = -B₀ + B₀ := by rw [h0, two_smul]
        _ = 0 := neg_add_cancel B₀
      have hnorm0 : (2 : ℝ) * (a * b / D) = 0 := by
        have h1 := congrArg norm h2B
        rwa [norm_smul, Real.norm_of_nonneg (by norm_num), hB0_norm, norm_zero] at h1
      linarith [show 0 < (2 : ℝ) * (a * b / D) by positivity]
    have hB0_dist : ‖B₀ - (-B₀)‖ = dirDiam K u := by
      rw [sub_neg_eq_add, ← two_smul ℝ B₀, norm_smul, Real.norm_of_nonneg (by norm_num),
        hd_eq, hB0_norm]; ring
    have hB0_vec : B₀ - (-B₀) = dirDiam K u • u := by
      rw [sub_neg_eq_add, ← two_smul ℝ B₀, hd_eq]; dsimp [B₀]; module
    rw [diamSlabDist_def]
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨v, _, _, _, _, _, _, _, _, _, _, rfl⟩; exact dirWidth_nonneg K v⟩
        ⟨v₀, hv₀_sphere, -B₀, B₀, hnegB₀_mem, hB₀_mem, hB0_ne, hB0_dist, hB0_vec,
          hB₀_v₀, hnegB₀_v₀, hv₀_width.symm⟩)
      (le_csInf ⟨dirWidth K v₀, v₀, hv₀_sphere, -B₀, B₀, hnegB₀_mem, hB₀_mem,
          hB0_ne, hB0_dist, hB0_vec, hB₀_v₀, hnegB₀_v₀, rfl⟩
        (by
          rintro _ ⟨v, hv, A, B, hA, hB, hne, hnorm, hvec, hBv, hAv, rfl⟩
          rw [ellipseBody_diamSlabDist_uniq ha hb α hv
            ⟨A, hA, B, hB, hne, hnorm, hvec, hBv, hAv⟩, hv₀_width]))
  have hq_eq : localDiamLip K u =
      a * b * |(a ^ 2 - b ^ 2) * Real.sin (2 * α)| /
        Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) ^ 3) := by
    rw [localDiamLip_def, hd_eq, hr_eq]
    have hD_sq : D ^ 2 = a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hnum_nn : 0 ≤ (a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) /
        (a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2) := by positivity
    have hD3 : Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) ^ 3) = D ^ 3 := by
      rw [← hD_sq, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul,
        Real.sqrt_sq (pow_nonneg hD_pos.le 3)]
    rw [hD3]
    have hinner_eq : (2 * a * b / D) ^ 2 /
        (2 * a * b * Real.sqrt ((a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) /
          (a ^ 4 * Real.sin α ^ 2 + b ^ 4 * Real.cos α ^ 2))) ^ 2 - 1 =
        ((a ^ 2 - b ^ 2) * Real.sin (2 * α)) ^ 2 / (4 * D ^ 4) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hnum_nn, ← hD_sq]
      field_simp [ha.ne', hb.ne', hD_pos.ne']
      rw [show D ^ 4 = (D ^ 2) ^ 2 by ring, hD_sq, Real.sin_two_mul]
      linear_combination -(4 * a ^ 4 * Real.sin α ^ 2 + 4 * b ^ 4 * Real.cos α ^ 2) * hsc
    rw [hinner_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, div_mul_div_comm,
      show 4 * D ^ 4 = (2 * D ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp [hD_pos.ne']
  exact ⟨hw_eq, hs_eq, hd_eq, hr_eq, hp_eq, hq_eq,
    hp_eq ▸ (ellipse_tendsto_limits ha hb α).1,
    hq_eq ▸ (ellipse_tendsto_limits ha hb α).2⟩

/-- **Source Erratum Counterexample** (`arXiv:2406.12537`, Section 4.3, Example `\label{ellipse}`,
`main.tex` line 794):
for the ellipse $x^2/a^2 + y^2/b^2 \le 1$ with $a = 2$, $b = 1$, and $\alpha = \pi/6$
($u = (\cos(\pi/6), \sin(\pi/6))$), the printed formula
$$\frac{ab|(a^2 - b^2)\sin(2\alpha)|}{\sqrt{(a^2\cos^2\alpha + b^2\sin^2\alpha)^3}}$$
evaluates to $24\sqrt{39}/169$, whereas the true local diameter Lipschitz constant is
$q_K(u) = \lim_{u', u'' \to u} \Delta d_K(u', u'') = 24\sqrt{21}/49$. -/
theorem ellipse_printed_qK_counterexample :
    let a : ℝ := 2; let b : ℝ := 1; let α : ℝ := Real.pi / 6
    let K := ellipseBody a b (by norm_num) (by norm_num)
    let u := ellipseDir α
    let printed_qK : ℝ :=
      a * b * |(a ^ 2 - b ^ 2) * Real.sin (2 * α)| /
        Real.sqrt ((a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) ^ 3)
    printed_qK = 24 * Real.sqrt 39 / 169 ∧
    localDiamLip K u = 24 * Real.sqrt 21 / 49 ∧
    printed_qK ≠ localDiamLip K u := by
  intro a b α K u printed_qK
  have hcos := Real.cos_pi_div_six; have hsin := Real.sin_pi_div_six
  have hsin2 : Real.sin (2 * (Real.pi / 6)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have habs : |((2 : ℝ) ^ 2 - 1 ^ 2) * (Real.sqrt 3 / 2)| = 3 * Real.sqrt 3 / 2 := by
    rw [abs_of_pos (by positivity)]; ring
  have hsqrt64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hprinted : printed_qK = 24 * Real.sqrt 39 / 169 := by
    dsimp [printed_qK, a, b, α]; rw [hcos, hsin, hsin2, habs]
    have hrad : ((2 : ℝ) ^ 2 * (Real.sqrt 3 / 2) ^ 2 + 1 ^ 2 * (1 / 2) ^ 2) ^ 3 = 2197 / 64 := by
      rw [show ((2 : ℝ) ^ 2 * (Real.sqrt 3 / 2) ^ 2 + 1 ^ 2 * (1 / 2) ^ 2) ^ 3 =
          (Real.sqrt 3 ^ 2 + 1 / 4) ^ 3 by ring, Real.sq_sqrt (by norm_num)]; norm_num
    have hsqrt_num : Real.sqrt 2197 = 13 * Real.sqrt 13 := by
      rw [show (2197 : ℝ) = 13 ^ 2 * 13 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hrad, Real.sqrt_div (by norm_num), hsqrt_num, hsqrt64,
      show 2 * 1 * (3 * Real.sqrt 3 / 2) / (13 * Real.sqrt 13 / 8) =
        (24 * (Real.sqrt 3 * Real.sqrt 13)) / (13 * Real.sqrt 13 ^ 2) by field_simp; ring,
      ← Real.sqrt_mul (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have htrue : localDiamLip K u = 24 * Real.sqrt 21 / 49 := by
    have hform := (ellipse_example (a := 2) (b := 1) (by norm_num) (by norm_num)
      (Real.pi / 6)).2.2.2.2.2.1
    dsimp [K, u, a, b, α] at hform ⊢; rw [hform, hcos, hsin, hsin2, habs]
    have hrad : ((2 : ℝ) ^ 2 * (1 / 2) ^ 2 + 1 ^ 2 * (Real.sqrt 3 / 2) ^ 2) ^ 3 = 343 / 64 := by
      rw [show ((2 : ℝ) ^ 2 * (1 / 2) ^ 2 + 1 ^ 2 * (Real.sqrt 3 / 2) ^ 2) ^ 3 =
          (1 + Real.sqrt 3 ^ 2 / 4) ^ 3 by ring, Real.sq_sqrt (by norm_num)]; norm_num
    have hsqrt_num : Real.sqrt 343 = 7 * Real.sqrt 7 := by
      rw [show (343 : ℝ) = 7 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hrad, Real.sqrt_div (by norm_num), hsqrt_num, hsqrt64,
      show 2 * 1 * (3 * Real.sqrt 3 / 2) / (7 * Real.sqrt 7 / 8) =
        (24 * (Real.sqrt 3 * Real.sqrt 7)) / (7 * Real.sqrt 7 ^ 2) by field_simp; ring,
      ← Real.sqrt_mul (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hprinted, htrue, fun heq ↦ ?_⟩
  rw [hprinted, htrue] at heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num),
    div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

end EllipseExample
end Papers.arxiv_2406_12537
