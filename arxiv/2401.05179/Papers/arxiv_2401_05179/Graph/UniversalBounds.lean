module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2401_05179.Graph.Bounds

/-!
# Idle Hodge Laplacian and Universal Intertwining Curvature Lower Bounds

Universal intertwining curvature lower bounds for finite weighted graphs `(X, b, m)` via the
idle Hodge Laplacian `idleHodgeLaplacian`:
1. Intertwining (`idleHodgeLaplacian ∘ ∂ = ∂ ∘ L`) and `J`-commutation
   (`idleHodgeLaplacian ∘ J = J ∘ idleHodgeLaplacian`).
2. Universal intertwining curvature lower bound `-3 / 2 - 1 / P_min` under normalized transition
   rates `∑_z P(x, z) ≤ 1` and minimal positive transition rate `P_min`.
3. Improved connected-graph lower bound `-2 / P_min`, together with an explicit non-vacuity
   witness `graphCurvature_nonvacuous`.

## Main declarations

* `WeightedGraphCurvature.FiniteWeightedGraph.transitionRate`,
  `WeightedGraphCurvature.FiniteWeightedGraph.idleHodgeLaplacian`,
  `WeightedGraphCurvature.FiniteWeightedGraph.idleHodgeLaplacian_comp_grad`,
  `WeightedGraphCurvature.FiniteWeightedGraph.idleHodgeLaplacian_edgeInvolution`,
  `WeightedGraphCurvature.FiniteWeightedGraph.universal_bound_intertwining`,
  `WeightedGraphCurvature.FiniteWeightedGraph.HasIntertwiningCurvature.mono`,
  `WeightedGraphCurvature.FiniteWeightedGraph.connected_universal_bound_intertwining`,
  `WeightedGraphCurvature.FiniteWeightedGraph.universal_bound_bakryEmery`,
  `WeightedGraphCurvature.FiniteWeightedGraph.universal_bound_bakryEmery_gradEst`,
  `WeightedGraphCurvature.graphCurvature_nonvacuous`

## Source correspondence

* `Draft_2024_01_09_f.tex` (arXiv:2401.05179v1, Subsection
  `\label{subsec:idle_Hodge}`):
  - `\label{thm:universal_bound_intertwining}` and connected-graph bound: `idleHodgeLaplacian`,
    `idleHodgeLaplacian_comp_grad`, `idleHodgeLaplacian_edgeInvolution`,
    `universal_bound_intertwining`, `connected_universal_bound_intertwining`.
  - Remark at line 627 (universal Bakry–Émery curvature lower bound `-1`):
    `universal_bound_bakryEmery`, `universal_bound_bakryEmery_gradEst`.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2401_05179
namespace WeightedGraphCurvature
section UniversalBounds

variable {X : Type*} [Fintype X]

/-! ### Idle Hodge Laplacian and universal lower curvature bound -/

namespace FiniteWeightedGraph

/-- Transition rate `P(x, y) = b(x, y) / m(x)` of a finite weighted graph `G`. -/
noncomputable def transitionRate (G : FiniteWeightedGraph X) (x y : X) : ℝ := G.b x y / G.m x
theorem transitionRate_def (G : FiniteWeightedGraph X) (x y : X) :
    G.transitionRate x y = G.b x y / G.m x := rfl
@[simp, grind =] theorem transitionRate_apply (G : FiniteWeightedGraph X) (x y : X) :
    G.transitionRate x y = G.b x y / G.m x := rfl
theorem transitionRate_nonneg (G : FiniteWeightedGraph X) (x y : X) :
    0 ≤ G.transitionRate x y := div_nonneg (G.b_nonneg x y) (G.m_nonneg x)
theorem transitionRate_diag (G : FiniteWeightedGraph X) (x : X) : G.transitionRate x x = 0 := by
  rw [transitionRate_def, G.b_diag, zero_div]
theorem transitionRate_pos_iff (G : FiniteWeightedGraph X) (x y : X) :
    0 < G.transitionRate x y ↔ G.IsAdj x y := by
  rw [transitionRate_def, div_pos_iff_of_pos_right (G.m_pos x), isAdj_iff]

/-- The idle Hodge Laplacian on `EdgeL2 G`:
`(Lvec ξ)(x, y) = - ∑ z, ((b(y, z) / m(y)) ξ(y, z) + (b(x, z) / m(x)) ξ(z, x))`. -/
noncomputable def idleHodgeLaplacian (G : FiniteWeightedGraph X) :
    EdgeL2 G →ₗ[ℂ] EdgeL2 G where
  toFun ξ := ⟨fun e ↦ -∑ z : X,
    ((G.transitionRate e.1.2 z : ℂ) * ξ.eval e.1.2 z +
      (G.transitionRate e.1.1 z : ℂ) * ξ.eval z e.1.1)⟩
  map_add' ξ η := EdgeL2.ext fun e ↦ by
    simp only [EdgeL2.coe_mk, EdgeL2.add_apply, EdgeL2.eval_add]
    rw [← neg_add, ← Finset.sum_add_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun z _ ↦ by ring)
  map_smul' c ξ := EdgeL2.ext fun e ↦ by
    simp only [EdgeL2.coe_mk, EdgeL2.smul_apply, EdgeL2.eval_smul, RingHom.id_apply]
    rw [mul_neg, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun z _ ↦ by ring)

theorem idleHodgeLaplacian_def (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) (e : EdgeSupport G) :
    G.idleHodgeLaplacian ξ e = -∑ z : X,
      ((G.transitionRate e.1.2 z : ℂ) * ξ.eval e.1.2 z +
        (G.transitionRate e.1.1 z : ℂ) * ξ.eval z e.1.1) := rfl
@[simp, grind =] theorem idleHodgeLaplacian_apply (G : FiniteWeightedGraph X) (ξ : EdgeL2 G)
    (e : EdgeSupport G) :
    G.idleHodgeLaplacian ξ e = -∑ z : X,
      ((G.transitionRate e.1.2 z : ℂ) * ξ.eval e.1.2 z +
        (G.transitionRate e.1.1 z : ℂ) * ξ.eval z e.1.1) := rfl
theorem idleHodgeLaplacian_eval_of_pos (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) {x y : X}
    (h : 0 < G.b x y) :
    (G.idleHodgeLaplacian ξ).eval x y = -∑ z : X,
      ((G.transitionRate y z : ℂ) * ξ.eval y z +
        (G.transitionRate x z : ℂ) * ξ.eval z x) := by
  rw [EdgeL2.eval_of_pos _ h, idleHodgeLaplacian_apply]

/-- The idle Hodge Laplacian intertwines `∂` with `L`: `idleHodgeLaplacian ∘ ∂ = ∂ ∘ L`. -/
theorem idleHodgeLaplacian_comp_grad (G : FiniteWeightedGraph X) :
    G.idleHodgeLaplacian.comp G.grad = G.grad.comp G.laplacian := by
  refine LinearMap.ext fun f ↦ EdgeL2.ext fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, idleHodgeLaplacian_apply, grad_apply]
  have hterm_y : ∀ z : X, (G.transitionRate y z : ℂ) * (G.grad f).eval y z =
      (G.m y : ℂ)⁻¹ * ((G.b y z : ℂ) * (f y - f z)) := fun z ↦ by
    rw [transitionRate_def, Complex.ofReal_div, div_eq_inv_mul, mul_assoc, G.b_mul_grad_eval]
  have hterm_x : ∀ z : X, (G.transitionRate x z : ℂ) * (G.grad f).eval z x =
      -((G.m x : ℂ)⁻¹ * ((G.b x z : ℂ) * (f x - f z))) := fun z ↦ by
    rw [transitionRate_def, Complex.ofReal_div, div_eq_inv_mul, mul_assoc, G.b_symm x z,
      G.b_mul_grad_eval f z x, G.b_symm z x]
    ring
  simp_rw [hterm_y, hterm_x, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← laplacian_apply]
  ring

/-- The idle Hodge Laplacian commutes with the edge involution `J`. -/
theorem idleHodgeLaplacian_edgeInvolution (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) :
    G.idleHodgeLaplacian (G.edgeInvolution ξ) = G.edgeInvolution (G.idleHodgeLaplacian ξ) := by
  refine EdgeL2.ext fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_
  rw [idleHodgeLaplacian_apply, edgeInvolution_apply, idleHodgeLaplacian_apply,
    star_neg, neg_neg, Complex.star_def, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [edgeInvolution_eval, Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
  ring

private lemma real_idle_vecGamma2_ge (G : FiniteWeightedGraph X) {Pmin : ℝ} (hPmin : 0 < Pmin)
    (hdeg : ∀ x : X, ∑ z : X, G.transitionRate x z ≤ 1)
    (hmin : ∀ x y : X, G.IsAdj x y → Pmin ≤ G.transitionRate x y) (u : X → X → ℝ) (x : X) :
    let γ : X → ℝ := fun w ↦ (1 / 2 : ℝ) * ∑ y : X, G.transitionRate w y * u w y ^ 2
    (-∑ y : X, ∑ z : X, G.transitionRate x y * u x y *
        (G.transitionRate y z * u y z + G.transitionRate x z * u z x)) -
      G.laplacianReal γ x ≥ -(3 + 2 / Pmin) * γ x := by
  intro γ
  have hP_nn : ∀ v w : X, 0 ≤ G.transitionRate v w := G.transitionRate_nonneg
  have hγ_eq : ∀ w : X, 2 * γ w = ∑ y : X, G.transitionRate w y * u w y ^ 2 := fun w ↦ by
    dsimp only [γ]; ring
  have hquad : ∀ a b c : ℝ, 0 < c → a * b ≤ a ^ 2 / c + (1 / 4 : ℝ) * c * b ^ 2 := fun a b c hc ↦ by
    have hdiv := (div_le_div_iff_of_pos_right hc).mpr (show 2 * a * ((1 / 2 : ℝ) * c * b) ≤
      a ^ 2 + ((1 / 2 : ℝ) * c * b) ^ 2 by linarith [sq_nonneg (a - (1 / 2 : ℝ) * c * b)])
    rw [show 2 * a * ((1 / 2 : ℝ) * c * b) / c = a * b by field_simp [hc.ne'],
      show (a ^ 2 + ((1 / 2 : ℝ) * c * b) ^ 2) / c = a ^ 2 / c + (1 / 4 : ℝ) * c * b ^ 2 by
        field_simp [hc.ne']; ring] at hdiv
    exact hdiv
  have hstep1 : ∀ y z : X, -(G.transitionRate x y * u x y * (G.transitionRate y z * u y z)) ≥
      -(G.transitionRate x y * G.transitionRate y z * (u x y ^ 2 + (1 / 4 : ℝ) * u y z ^ 2)) :=
    fun y z ↦ by
      have hq := hquad (u x y) (u y z) 1 zero_lt_one; rw [div_one, mul_one] at hq
      nlinarith [mul_nonneg (hP_nn x y) (hP_nn y z)]
  have hstep2 : ∀ y z : X, -(G.transitionRate x y * u x y * (G.transitionRate x z * u z x)) ≥
      -(G.transitionRate x y * G.transitionRate x z *
        (u x y ^ 2 / G.transitionRate z x + (1 / 4 : ℝ) * G.transitionRate z x * u z x ^ 2)) :=
    fun y z ↦ by
      by_cases hxz : 0 < G.b x z
      · have hq := hquad (u x y) (u z x) (G.transitionRate z x)
          (div_pos (G.b_symm z x ▸ hxz) (G.m_pos z))
        nlinarith [mul_nonneg (hP_nn x y) (hP_nn x z)]
      · simp [G.b_eq_zero_of_not_pos hxz]
  have hlhs_ge : (-∑ y : X, ∑ z : X, G.transitionRate x y * u x y *
        (G.transitionRate y z * u y z + G.transitionRate x z * u z x)) ≥
      -(∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate y z * u x y ^ 2) -
        (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate x z *
          (u x y ^ 2 / G.transitionRate z x)) -
        (1 / 4 : ℝ) * (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate y z * u y z ^ 2) -
        (1 / 4 : ℝ) * (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate x z *
          G.transitionRate z x * u z x ^ 2) := by
    have hsum_ge : (∑ y : X, ∑ z : X, (-(G.transitionRate x y * G.transitionRate y z *
          u x y ^ 2) - G.transitionRate x y * G.transitionRate x z *
          (u x y ^ 2 / G.transitionRate z x) - (1 / 4 : ℝ) * (G.transitionRate x y *
          G.transitionRate y z * u y z ^ 2) - (1 / 4 : ℝ) * (G.transitionRate x y *
          G.transitionRate x z * G.transitionRate z x * u z x ^ 2))) ≤
        ∑ y : X, ∑ z : X, -(G.transitionRate x y * u x y *
          (G.transitionRate y z * u y z + G.transitionRate x z * u z x)) :=
      Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ by linarith [hstep1 y z, hstep2 y z]
    conv_lhs at hsum_ge => simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    rw [show (∑ y : X, ∑ z : X, -(G.transitionRate x y * u x y *
        (G.transitionRate y z * u y z + G.transitionRate x z * u z x))) =
        -∑ y : X, ∑ z : X, G.transitionRate x y * u x y *
          (G.transitionRate y z * u y z + G.transitionRate x z * u z x) by
      simp_rw [Finset.sum_neg_distrib]] at hsum_ge
    exact hsum_ge.ge
  have hlap_eq : -G.laplacianReal γ x =
      (1 / 2 : ℝ) * (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate y z * u y z ^ 2) -
        (1 / 2 : ℝ) * ∑ y : X, ∑ z : X,
          G.transitionRate x y * G.transitionRate x z * u x z ^ 2 := by
    rw [laplacianReal_def, show (G.m x)⁻¹ * ∑ y : X, G.b x y * (γ x - γ y) =
      ∑ y : X, G.transitionRate x y * (γ x - γ y) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
          rw [transitionRate_def, div_eq_inv_mul]; ring]
    simp_rw [γ, mul_sub, Finset.sum_sub_distrib]
    have hpull : ∀ f : X → X → ℝ,
        (∑ y : X, G.transitionRate x y * ((1 / 2 : ℝ) * ∑ z : X, f y z)) =
          (1 / 2 : ℝ) * ∑ y : X, ∑ z : X, G.transitionRate x y * f y z := fun f ↦ by
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull (fun _ z ↦ G.transitionRate x z * u x z ^ 2),
      hpull (fun y z ↦ G.transitionRate y z * u y z ^ 2)]
    simp_rw [← mul_assoc]; ring
  have hdeg_mul : ∀ (w : X) (a : ℝ), 0 ≤ a → ∑ z : X, a * G.transitionRate w z ≤ a :=
    fun w a ha ↦ by simpa only [← Finset.mul_sum,
      mul_one] using mul_le_mul_of_nonneg_left (hdeg w) ha
  have hsum_x : ∀ c : X → ℝ, (∀ z, 0 ≤ c z) →
      ∑ y : X, ∑ z : X, G.transitionRate x y * c z ≤ ∑ z : X, c z := fun c hc ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun z _ ↦ by
      simpa only [mul_comm (c z)] using hdeg_mul x (c z) (hc z)
  have hest1 : (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate y z * u x y ^ 2) ≤
      2 * γ x := by
    rw [hγ_eq x]; refine Finset.sum_le_sum fun y _ ↦ ?_
    simpa only [mul_right_comm _ _ (u x y ^ 2)] using
      hdeg_mul y (G.transitionRate x y * u x y ^ 2) (mul_nonneg (hP_nn x y) (sq_nonneg _))
  have hest2 : (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate x z *
        G.transitionRate z x * u z x ^ 2) ≤
      ∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate y z * u y z ^ 2 := by
    have h1 := hsum_x (fun z ↦ G.transitionRate x z * G.transitionRate z x * u z x ^ 2)
      fun z ↦ mul_nonneg (mul_nonneg (hP_nn x z) (hP_nn z x)) (sq_nonneg _)
    simp_rw [← mul_assoc] at h1
    exact h1.trans (Finset.sum_le_sum fun z _ ↦ Finset.single_le_sum
      (fun y _ ↦ mul_nonneg (mul_nonneg (hP_nn x z) (hP_nn z y)) (sq_nonneg _)) (Finset.mem_univ x))
  have hest3 : (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate x z * u x z ^ 2) ≤
      2 * γ x := by
    have h1 := hsum_x (fun z ↦ G.transitionRate x z * u x z ^ 2)
      fun z ↦ mul_nonneg (hP_nn x z) (sq_nonneg _)
    simp_rw [← mul_assoc] at h1; rw [hγ_eq x]; exact h1
  have hest4 : (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate x z *
        (u x y ^ 2 / G.transitionRate z x)) ≤ (2 / Pmin) * γ x := by
    have hpmin_term : ∀ y z : X,
        G.transitionRate x y * G.transitionRate x z * (u x y ^ 2 / G.transitionRate z x) ≤
          (1 / Pmin) * ((G.transitionRate x y * u x y ^ 2) * G.transitionRate x z) := fun y z ↦ by
      by_cases hxz : 0 < G.b x z
      · have hdiv : u x y ^ 2 / G.transitionRate z x ≤ u x y ^ 2 / Pmin :=
          div_le_div_of_nonneg_left (sq_nonneg _) hPmin
            (hmin z x (by rwa [isAdj_iff, G.b_symm]))
        have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (hP_nn x y) (hP_nn x z))
        linarith [show G.transitionRate x y * G.transitionRate x z * (u x y ^ 2 / Pmin) =
            (1 / Pmin) * ((G.transitionRate x y * u x y ^ 2) * G.transitionRate x z) by ring]
      · simp [G.b_eq_zero_of_not_pos hxz]
    calc (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate x z *
          (u x y ^ 2 / G.transitionRate z x))
        ≤ ∑ y : X, ∑ z : X, (1 / Pmin) *
            ((G.transitionRate x y * u x y ^ 2) * G.transitionRate x z) :=
          Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ hpmin_term y z
      _ = (1 / Pmin) * ∑ y : X, ∑ z : X,
            (G.transitionRate x y * u x y ^ 2) * G.transitionRate x z := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (1 / Pmin) * ∑ y : X, G.transitionRate x y * u x y ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦
            hdeg_mul x _ (mul_nonneg (hP_nn x y) (sq_nonneg _))) (one_div_nonneg.mpr hPmin.le)
      _ = (2 / Pmin) * γ x := by rw [← hγ_eq x]; ring
  have hnonneg_sum : 0 ≤ ∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate y z *
      u y z ^ 2 := Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg (hP_nn x y) (hP_nn y z)) (sq_nonneg _)
  linarith

/-- Universal intertwining curvature lower bound `-3 / 2 - 1 / P_min` for any finite weighted
graph with normalized transition rates `∑ z, P(x, z) ≤ 1` and minimal positive transition rate
`P(x, y) ≥ P_min > 0` across all edges. -/
theorem universal_bound_intertwining (G : FiniteWeightedGraph X) {Pmin : ℝ} (hPmin : 0 < Pmin)
    (hdeg : ∀ x : X, ∑ z : X, G.transitionRate x z ≤ 1)
    (hmin : ∀ x y : X, G.IsAdj x y → Pmin ≤ G.transitionRate x y) :
    G.HasIntertwiningCurvature (-3 / 2 - 1 / Pmin) := by
  rw [G.hasIntertwiningCurvature_iff_exists_vecLaplacian]
  refine ⟨G.idleHodgeLaplacian, G.idleHodgeLaplacian_comp_grad,
    G.idleHodgeLaplacian_edgeInvolution, fun ξ x ↦ ?_⟩
  let uRe : X → X → ℝ := fun v w ↦ (ξ.eval v w).re
  let uIm : X → X → ℝ := fun v w ↦ (ξ.eval v w).im
  let γRe : X → ℝ := fun w ↦ (1 / 2 : ℝ) * ∑ y : X, G.transitionRate w y * uRe w y ^ 2
  let γIm : X → ℝ := fun w ↦ (1 / 2 : ℝ) * ∑ y : X, G.transitionRate w y * uIm w y ^ 2
  have hdiag_split : ∀ w : X, G.vecCarreDuChampDiag ξ w = γRe w + γIm w := fun w ↦ by
    rw [vecCarreDuChampDiag_def]; dsimp only [γRe, γIm, uRe, uIm]
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hterm : ∀ y : X, G.b w y * ‖ξ.eval w y‖ ^ 2 =
        G.m w * (G.transitionRate w y * (ξ.eval w y).re ^ 2 +
          G.transitionRate w y * (ξ.eval w y).im ^ 2) := fun y ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two, transitionRate_def]
      field_simp [G.m_ne_zero w]
    simp_rw [hterm, ← Finset.mul_sum]; field_simp [G.m_ne_zero w]
  have hlap_split : G.laplacianReal (G.vecCarreDuChampDiag ξ) x =
      G.laplacianReal γRe x + G.laplacianReal γIm x := by
    rw [laplacianReal_def, laplacianReal_def, laplacianReal_def, ← mul_add,
      ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [hdiag_split x, hdiag_split y]; ring
  have hvec_re : 2 * (G.vecCarreDuChamp ξ (G.idleHodgeLaplacian ξ) x).re =
      (-∑ y : X, ∑ z : X, G.transitionRate x y * uRe x y *
          (G.transitionRate y z * uRe y z + G.transitionRate x z * uRe z x)) +
        (-∑ y : X, ∑ z : X, G.transitionRate x y * uIm x y *
          (G.transitionRate y z * uIm y z + G.transitionRate x z * uIm z x)) := by
    rw [vecCarreDuChamp_def, show (2 * G.m x : ℂ)⁻¹ = (((2 * G.m x : ℝ)⁻¹ : ℝ) : ℂ) by
      push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
    have hmx : G.m x ≠ 0 := G.m_ne_zero x
    have hterm : ∀ y : X, ((G.b x y : ℂ) * star (ξ.eval x y) *
          (G.idleHodgeLaplacian ξ).eval x y).re =
        G.m x * ((-∑ z : X, G.transitionRate x y * uRe x y *
            (G.transitionRate y z * uRe y z + G.transitionRate x z * uRe z x)) +
          (-∑ z : X, G.transitionRate x y * uIm x y *
            (G.transitionRate y z * uIm y z + G.transitionRate x z * uIm z x))) := fun y ↦ by
      by_cases hxy : 0 < G.b x y
      · rw [G.idleHodgeLaplacian_eval_of_pos ξ hxy, mul_assoc, mul_neg, mul_neg,
          Complex.neg_re, Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_sum,
          show G.b x y = G.m x * G.transitionRate x y by rw [transitionRate_def]; field_simp [hmx],
          mul_assoc (G.m x), neg_mul_eq_mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
          ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
        dsimp only [uRe, uIm]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      · simp [G.b_eq_zero_of_not_pos hxy]
    rw [show (∑ y : X, ((G.b x y : ℂ) * star (ξ.eval x y) *
          (G.idleHodgeLaplacian ξ).eval x y).re) = G.m x * ∑ y : X,
          ((-∑ z : X, G.transitionRate x y * uRe x y *
              (G.transitionRate y z * uRe y z + G.transitionRate x z * uRe z x)) +
            (-∑ z : X, G.transitionRate x y * uIm x y *
              (G.transitionRate y z * uIm y z + G.transitionRate x z * uIm z x))) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ hterm y]
    have hcancel : ∀ s : ℝ, 2 * ((2 * G.m x)⁻¹ * (G.m x * s)) = s := fun s ↦ by field_simp [hmx]
    rw [hcancel, Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  have hRe := G.real_idle_vecGamma2_ge hPmin hdeg hmin uRe x
  have hIm := G.real_idle_vecGamma2_ge hPmin hdeg hmin uIm x
  dsimp only [γRe, γIm] at hRe hIm
  have h2eq : 2 * G.vecCarreDuChamp₂ G.idleHodgeLaplacian ξ x =
      2 * (G.vecCarreDuChamp ξ (G.idleHodgeLaplacian ξ) x).re -
        G.laplacianReal (G.vecCarreDuChampDiag ξ) x := by rw [G.vecCarreDuChamp₂_eq]; ring
  have hhalf : -(3 + 2 / Pmin) * (γRe x + γIm x) =
      2 * ((-3 / 2 - 1 / Pmin) * (γRe x + γIm x)) := by ring
  rw [hdiag_split x]; dsimp only [γRe, γIm] at hlap_split hhalf ⊢; linarith

/-- Monotonicity of intertwining curvature lower bounds: if `K₁ ≤ K₂` and `G` has intertwining
curvature lower bound `K₂`, then `G` has intertwining curvature lower bound `K₁`. -/
theorem HasIntertwiningCurvature.mono {G : FiniteWeightedGraph X} {K₁ K₂ : ℝ} (hle : K₁ ≤ K₂)
    (hK₂ : G.HasIntertwiningCurvature K₂) : G.HasIntertwiningCurvature K₁ := by
  rw [G.hasIntertwiningCurvature_iff_exists_vecLaplacian] at hK₂ ⊢
  obtain ⟨Lvec, hinter, hJ, hG2⟩ := hK₂
  exact ⟨Lvec, hinter, hJ, fun ξ x ↦
    (mul_le_mul_of_nonneg_right hle (G.vecCarreDuChampDiag_nonneg ξ x)).trans (hG2 ξ x)⟩

private lemma hasIntertwiningCurvature_of_transitionRate_eq_mul {G G₀ : FiniteWeightedGraph X}
    {c K₀ : ℝ} (hc : 0 < c) (hP : ∀ x y : X, G.transitionRate x y = c * G₀.transitionRate x y)
    (hK₀ : G₀.HasIntertwiningCurvature K₀) :
    G.HasIntertwiningCurvature (c * K₀) := by
  have hadj_iff : ∀ x y : X, 0 < G.b x y ↔ 0 < G₀.b x y := fun x y ↦ by
    rw [← G.isAdj_iff, ← G₀.isAdj_iff, ← G.transitionRate_pos_iff, ← G₀.transitionRate_pos_iff,
      hP x y, mul_pos_iff_of_pos_left hc]
  let φ : EdgeL2 G →ₗ[ℂ] EdgeL2 G₀ :=
    ⟨⟨fun ξ ↦ ⟨fun e ↦ ξ ⟨e.1, (hadj_iff e.1.1 e.1.2).mpr e.2⟩⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let ψ : EdgeL2 G₀ →ₗ[ℂ] EdgeL2 G :=
    ⟨⟨fun ξ ↦ ⟨fun e ↦ ξ ⟨e.1, (hadj_iff e.1.1 e.1.2).mp e.2⟩⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hφ_eval : ∀ (ξ : EdgeL2 G) (x y : X), (φ ξ).eval x y = ξ.eval x y := fun ξ x y ↦ by
    by_cases h : 0 < G.b x y
    · rw [EdgeL2.eval_of_pos _ ((hadj_iff x y).mp h), EdgeL2.eval_of_pos _ h]; rfl
    · rw [EdgeL2.eval_of_not_pos _ (mt (hadj_iff x y).mpr h), EdgeL2.eval_of_not_pos _ h]
  have hψ_eval : ∀ (ξ : EdgeL2 G₀) (x y : X), (ψ ξ).eval x y = ξ.eval x y := fun ξ x y ↦ by
    by_cases h : 0 < G₀.b x y
    · rw [EdgeL2.eval_of_pos _ ((hadj_iff x y).mpr h), EdgeL2.eval_of_pos _ h]; rfl
    · rw [EdgeL2.eval_of_not_pos _ (mt (hadj_iff x y).mp h), EdgeL2.eval_of_not_pos _ h]
  let vTo : VertexL2 G →ₗ[ℂ] VertexL2 G₀ := ⟨⟨fun f ↦ ⟨f.toFun⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hb_rel : ∀ (H : FiniteWeightedGraph X) (x y : X), H.b x y = H.m x * H.transitionRate x y :=
    fun H x y ↦ by rw [H.transitionRate_def]; field_simp [H.m_ne_zero x]
  have hlap_rel : ∀ (f : VertexL2 G) (x : X),
      G.laplacian f x = (c : ℂ) * G₀.laplacian (vTo f) x := fun f x ↦ by
    rw [G.laplacian_apply, G₀.laplacian_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hb_rel G x y, hb_rel G₀ x y, hP x y]; push_cast
    change (G.m x : ℂ)⁻¹ * (((G.m x : ℂ) * ((c : ℂ) * (G₀.transitionRate x y : ℂ))) *
        (f x - f y)) =
      (c : ℂ) * ((G₀.m x : ℂ)⁻¹ * (((G₀.m x : ℂ) * (G₀.transitionRate x y : ℂ)) * (f x - f y)))
    field_simp [Complex.ofReal_ne_zero.mpr (G.m_ne_zero x),
      Complex.ofReal_ne_zero.mpr (G₀.m_ne_zero x)]
  have hlapR_rel : ∀ (g : X → ℝ) (x : X), G.laplacianReal g x = c * G₀.laplacianReal g x :=
    fun g x ↦ by
      have h := congrArg Complex.re (hlap_rel (VertexL2.ofReal G g) x)
      rwa [← G.ofReal_laplacianReal, VertexL2.ofReal_apply, Complex.ofReal_re,
        show vTo (VertexL2.ofReal G g) = VertexL2.ofReal G₀ g from rfl,
        ← G₀.ofReal_laplacianReal, Complex.re_ofReal_mul, VertexL2.ofReal_apply,
        Complex.ofReal_re] at h
  have hvec_rel : ∀ (ξ η : EdgeL2 G) (x : X),
      G.vecCarreDuChamp ξ η x = (c : ℂ) * G₀.vecCarreDuChamp (φ ξ) (φ η) x := fun ξ η x ↦ by
    rw [G.vecCarreDuChamp_def, G₀.vecCarreDuChamp_def, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hφ_eval, hφ_eval, hb_rel G x y, hb_rel G₀ x y, hP x y]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (G.m_ne_zero x),
      Complex.ofReal_ne_zero.mpr (G₀.m_ne_zero x)]
  have hdiag_rel : ∀ ξ : EdgeL2 G,
      G.vecCarreDuChampDiag ξ = fun x ↦ c * G₀.vecCarreDuChampDiag (φ ξ) x := fun ξ ↦ by
    ext x; have h := congrArg Complex.re (hvec_rel ξ ξ x)
    rwa [← G.ofReal_vecCarreDuChampDiag, ← G₀.ofReal_vecCarreDuChampDiag, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.ofReal_re] at h
  obtain ⟨Lvec₀, hinter₀, hJ₀, hG2₀⟩ :=
    (G₀.hasIntertwiningCurvature_iff_exists_vecLaplacian K₀).mp hK₀
  rw [G.hasIntertwiningCurvature_iff_exists_vecLaplacian]
  let Lvec : EdgeL2 G →ₗ[ℂ] EdgeL2 G := (c : ℂ) • (ψ.comp (Lvec₀.comp φ))
  refine ⟨Lvec, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun f ↦ EdgeL2.ext_eval fun x y ↦ ?_
    have hL₀ : Lvec₀ (G₀.grad (vTo f)) = G₀.grad (G₀.laplacian (vTo f)) :=
      LinearMap.congr_fun hinter₀ (vTo f)
    simp only [Lvec, LinearMap.comp_apply, LinearMap.smul_apply, EdgeL2.eval_smul]
    rw [show φ (G.grad f) = G₀.grad (vTo f) from rfl, hL₀, hψ_eval]
    by_cases hxy : 0 < G.b x y
    · rw [G₀.grad_eval_of_pos _ ((hadj_iff x y).mp hxy), G.grad_eval_of_pos _ hxy,
        hlap_rel f x, hlap_rel f y]; ring
    · rw [EdgeL2.eval_of_not_pos _ (mt (hadj_iff x y).mpr hxy), EdgeL2.eval_of_not_pos _ hxy,
        mul_zero]
  · intro ξ; refine EdgeL2.ext_eval fun x y ↦ ?_
    have hφ_J : φ (G.edgeInvolution ξ) = G₀.edgeInvolution (φ ξ) :=
      EdgeL2.ext_eval fun _ _ ↦ by simp [hφ_eval]
    simp only [Lvec, LinearMap.smul_apply, LinearMap.comp_apply, EdgeL2.eval_smul,
      edgeInvolution_eval, hφ_J, hJ₀, hψ_eval]
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
  · intro ξ x
    have hvecL : (G.vecCarreDuChamp ξ (Lvec ξ) x).re =
        c ^ 2 * (G₀.vecCarreDuChamp (φ ξ) (Lvec₀ (φ ξ)) x).re := by
      dsimp only [Lvec]; rw [LinearMap.smul_apply, vecCarreDuChamp_smul_right, hvec_rel,
        LinearMap.comp_apply, LinearMap.comp_apply, show φ (ψ (Lvec₀ (φ ξ))) = Lvec₀ (φ ξ) from rfl,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
    have hlapD : G.laplacianReal (G.vecCarreDuChampDiag ξ) x =
        c ^ 2 * G₀.laplacianReal (G₀.vecCarreDuChampDiag (φ ξ)) x := by
      rw [hdiag_rel ξ, hlapR_rel, laplacianReal_def, laplacianReal_def]
      have hsum : (∑ y : X, G₀.b x y *
            (c * G₀.vecCarreDuChampDiag (φ ξ) x - c * G₀.vecCarreDuChampDiag (φ ξ) y)) =
          c * ∑ y : X, G₀.b x y *
            (G₀.vecCarreDuChampDiag (φ ξ) x - G₀.vecCarreDuChampDiag (φ ξ) y) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hsum]; ring
    have h2 : G.vecCarreDuChamp₂ Lvec ξ x = c ^ 2 * G₀.vecCarreDuChamp₂ Lvec₀ (φ ξ) x := by
      rw [G.vecCarreDuChamp₂_eq, G₀.vecCarreDuChamp₂_eq, hvecL, hlapD]; ring
    rw [h2, hdiag_rel ξ]
    have h0 := mul_le_mul_of_nonneg_left (hG2₀ (φ ξ) x) (sq_nonneg c)
    linarith [show c ^ 2 * (K₀ * G₀.vecCarreDuChampDiag (φ ξ) x) =
        c * K₀ * (c * G₀.vecCarreDuChampDiag (φ ξ) x) by ring]

/-- Connected-graph universal intertwining curvature lower bound `-2 / P_min`: on any connected
finite weighted graph `G` with `∑ z, P(x, z) ≤ 1` and `P(x, y) ≥ P_min > 0` for `x ~ y`, `G` has
intertwining curvature lower bound `-2 / P_min`. -/
theorem connected_universal_bound_intertwining (G : FiniteWeightedGraph X)
    (hconn : G.toSimpleGraph.Connected) {Pmin : ℝ} (hPmin : 0 < Pmin)
    (hdeg : ∀ x : X, ∑ z : X, G.transitionRate x z ≤ 1)
    (hmin : ∀ x y : X, G.IsAdj x y → Pmin ≤ G.transitionRate x y) :
    G.HasIntertwiningCurvature (-2 / Pmin) := by
  classical
  have hcard_pos : 1 ≤ Fintype.card X := by
    let _ : Nonempty X := hconn.nonempty
    exact Fintype.card_pos
  rcases lt_trichotomy (Fintype.card X) 2 with hcard1 | hcard2 | hcard3
  · have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [G.hasIntertwiningCurvature_iff_exists_vecLaplacian]
    refine ⟨0, LinearMap.ext fun _ ↦ EdgeL2.ext fun ⟨⟨u, v⟩, huv⟩ ↦
      absurd (hsub.elim u v ▸ huv) (by simp [G.b_diag]), fun _ ↦ by simp, fun ξ x ↦ ?_⟩
    have hzero : ∀ w : X, G.vecCarreDuChampDiag ξ w = 0 := fun w ↦ by
      rw [G.vecCarreDuChampDiag_def, Finset.sum_eq_zero fun y _ ↦ by
        rw [hsub.elim y w, G.b_diag, zero_mul], mul_zero]
    rw [G.vecCarreDuChamp₂_eq, hzero x, show G.laplacianReal (G.vecCarreDuChampDiag ξ) x = 0 by
      simp [laplacianReal_def, hzero]]
    simp [vecCarreDuChamp_def]
  · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard2
    let x₀ : X := e.symm 0; let x₁ : X := e.symm 1
    have hx_ne : x₀ ≠ x₁ := fun h ↦ absurd (e.symm.injective h) (by decide)
    have huniv : ∀ z : X, z = x₀ ∨ z = x₁ := fun z ↦ by
      rcases (by omega : (e z).val = 0 ∨ (e z).val = 1) with h0 | h1
      · left; exact e.injective (by ext; simp [x₀, h0])
      · right; exact e.injective (by ext; simp [x₁, h1])
    have hadj01 : G.IsAdj x₀ x₁ := by
      let _ : Nontrivial X := ⟨⟨x₀, x₁, hx_ne⟩⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (hconn.preconnected.degree_pos_of_nontrivial x₀)
      have hv_adj := (G.toSimpleGraph_adj x₀ v).mp (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hv)
      rcases huniv v with rfl | rfl
      · exact absurd hv_adj (G.isAdj_irrefl x₀)
      · exact hv_adj
    let p : ℝ := G.transitionRate x₀ x₁; let q : ℝ := G.transitionRate x₁ x₀
    have hp : 0 < p := (G.transitionRate_pos_iff x₀ x₁).mpr hadj01
    have hq : 0 < q := (G.transitionRate_pos_iff x₁ x₀).mpr (G.isAdj_symm hadj01)
    let c : ℝ := p + q; have hc : 0 < c := add_pos hp hq
    let m' : X → ℝ := fun z ↦ if z = x₀ then q / c else p / c
    have hm'_pos : ∀ z : X, 0 < m' z := fun z ↦ by
      dsimp only [m']; split_ifs; exacts [div_pos hq hc, div_pos hp hc]
    have hm'_sum : ∑ z : X, m' z = 1 := by
      rw [show (Finset.univ : Finset X) = {x₀, x₁} by ext z; simp [huniv z], Finset.sum_pair hx_ne]
      simp only [m', ↓reduceIte, hx_ne.symm]; dsimp only [c]; field_simp [hc.ne']; ring
    let G₀ := completeWeightedGraph m' hm'_pos
    have hP_rel : ∀ u v : X, G.transitionRate u v = c * G₀.transitionRate u v := fun u v ↦ by
      by_cases huv : u = v
      · subst huv; rw [G.transitionRate_diag, G₀.transitionRate_diag, mul_zero]
      · rcases huniv u with rfl | rfl <;> rcases huniv v with rfl | rfl
        · exact absurd rfl huv
        · rw [G₀.transitionRate_def, completeWeightedGraph_b_of_ne m' hm'_pos hx_ne,
            completeWeightedGraph_m, mul_div_cancel_left₀ _ (hm'_pos x₀).ne',
            show m' x₁ = p / c by simp [m', hx_ne.symm]]
          dsimp only [p]; field_simp [hc.ne']
        · rw [G₀.transitionRate_def, completeWeightedGraph_b_of_ne m' hm'_pos hx_ne.symm,
            completeWeightedGraph_m, mul_div_cancel_left₀ _ (hm'_pos x₁).ne',
            show m' x₀ = q / c by simp [m']]
          dsimp only [q]; field_simp [hc.ne']
        · exact absurd rfl huv
    let _ : Nonempty X := ⟨x₀⟩
    have hG_pos := hasIntertwiningCurvature_of_transitionRate_eq_mul hc hP_rel
      (completeWeightedGraph_hasIntertwiningCurvature hm'_pos hm'_sum)
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty m' :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun z _ ↦ hm'_pos z
    have hpos_K := mul_pos hc (by linarith : 0 < 1 / 2 + Finset.univ.inf' Finset.univ_nonempty m')
    exact hG_pos.mono (by linarith [div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hPmin])
  · have hexists_deg2 : ∃ x y z : X, y ≠ z ∧ G.IsAdj x y ∧ G.IsAdj x z := by
      obtain ⟨u, v, w, huv, huw, hvw⟩ := Fintype.two_lt_card_iff.mp hcard3
      by_cases hadj_uv : G.IsAdj u v
      · have hwalk : ∀ {a c : X} (p : G.toSimpleGraph.Walk a c),
            c = u → a ≠ u → a ≠ v → ∃ x y z : X, y ≠ z ∧ G.IsAdj x y ∧ G.IsAdj x z := by
          intro a c p; induction p with
          | nil => intro hcu hau _; exact absurd hcu hau
          | @cons a b _ hab rest ih =>
            intro hcu hau hav
            have hab' := (G.toSimpleGraph_adj a b).mp hab
            by_cases hbu : b = u
            · exact ⟨u, v, a, hav.symm, hadj_uv, hbu ▸ G.isAdj_symm hab'⟩
            · by_cases hbv : b = v
              · exact ⟨v, u, a, hau.symm, G.isAdj_symm hadj_uv, hbv ▸ G.isAdj_symm hab'⟩
              · exact ih hcu hbu hbv
        obtain ⟨p, _⟩ := hconn.exists_isPath w u
        exact hwalk p rfl huw.symm hvw.symm
      · obtain ⟨p, hp⟩ := hconn.exists_isPath u v
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ b _ hab rest =>
          have hub := (G.toSimpleGraph_adj u b).mp hab
          cases rest with
          | nil => exact absurd hub hadj_uv
          | @cons _ c _ hbc _ =>
            exact ⟨b, u, c, fun h ↦ by subst h; have hnd := hp.support_nodup; simp at hnd,
              G.isAdj_symm hub, (G.toSimpleGraph_adj b c).mp hbc⟩
    obtain ⟨x, y, z, hyz, hxy, hxz⟩ := hexists_deg2
    have hsum_yz : G.transitionRate x y + G.transitionRate x z ≤ ∑ w : X, G.transitionRate x w := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({y, z} : Finset X))
        fun w _ _ ↦ G.transitionRate_nonneg x w
      rwa [Finset.sum_pair hyz] at hle
    have h1_div : 2 ≤ 1 / Pmin := (le_div_iff₀ hPmin).mpr (by
      linarith [hmin x y hxy, hmin x z hxz, hdeg x, hsum_yz])
    exact (G.universal_bound_intertwining hPmin hdeg hmin).mono
      (by linarith [show -2 / Pmin = -(1 / Pmin) - 1 / Pmin by ring])

private lemma carreDuChampDiag_eq_transitionRate (G : FiniteWeightedGraph X) (f : X → ℂ)
    (x : X) :
    G.carreDuChampDiag f x = (1 / 2 : ℝ) * ∑ y : X, G.transitionRate x y * ‖f x - f y‖ ^ 2 := by
  rw [carreDuChampDiag_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [transitionRate_def]; field_simp [G.m_ne_zero x]

private lemma laplacian_eq_transitionRate (G : FiniteWeightedGraph X) (f : VertexL2 G) (x : X) :
    G.laplacian f x = ∑ y : X, (G.transitionRate x y : ℂ) * (f x - f y) := by
  rw [laplacian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [transitionRate_def, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr (G.m_ne_zero x)]

private lemma laplacianReal_eq_transitionRate (G : FiniteWeightedGraph X) (g : X → ℝ) (x : X) :
    G.laplacianReal g x = ∑ y : X, G.transitionRate x y * (g x - g y) := by
  rw [laplacianReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [transitionRate_def]; field_simp [G.m_ne_zero x]

private lemma re_star_mul_le_half_sq (a b : ℂ) :
    (star a * b).re ≤ (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hsq : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  have hexp : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (star a * b).re + ‖b‖ ^ 2 := by
    rw [← Complex.ofReal_inj]; push_cast
    rw [← Complex.conj_mul' (a - b), map_sub, sub_mul, mul_sub, mul_sub,
      Complex.conj_mul' a, Complex.conj_mul' b]
    have hadd : (starRingEnd ℂ) a * b + (starRingEnd ℂ) b * a = ((2 * (star a * b).re : ℝ) : ℂ) :=
      by
        rw [show (starRingEnd ℂ) b * a = (starRingEnd ℂ) ((starRingEnd ℂ) a * b) by
          simp [mul_comm], Complex.add_conj, Complex.star_def]
    push_cast at hadd ⊢; linear_combination -hadd
  linarith

/-- Universal Bakry–Émery curvature lower bound `-1` for any finite weighted graph with
normalized transition rates `∑ z, P(x, z) ≤ 1`. -/
theorem universal_bound_bakryEmery (G : FiniteWeightedGraph X)
    (hdeg : ∀ x : X, ∑ z : X, G.transitionRate x z ≤ 1) (f : VertexL2 G) (x : X) :
    (-1 : ℝ) * G.carreDuChampDiag f x ≤ G.carreDuChamp₂ f x := by
  have hP_nn : ∀ v w : X, 0 ≤ G.transitionRate v w := G.transitionRate_nonneg
  have hcarre_re : 2 * (G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) x).re =
      ∑ y : X, G.transitionRate x y *
        (star (f x - f y) * (G.laplacian f x - G.laplacian f y)).re := by
    rw [carreDuChamp_re_eq, VertexL2.ofFun_coe, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [transitionRate_def]; field_simp [G.m_ne_zero x]
  have hsplit : (∑ y : X, G.transitionRate x y *
        (star (f x - f y) * (G.laplacian f x - G.laplacian f y)).re) =
      ‖G.laplacian f x‖ ^ 2 -
        ∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate y z *
          (star (f x - f y) * (f y - f z)).re := by
    have hterm1 : (∑ y : X, G.transitionRate x y * (star (f x - f y) * G.laplacian f x).re) =
        ‖G.laplacian f x‖ ^ 2 := by
      have hsumC : (∑ y : X, (G.transitionRate x y : ℂ) * star (f x - f y)) =
          star (G.laplacian f x) := by
        rw [laplacian_eq_transitionRate, Complex.star_def, map_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [map_mul, Complex.conj_ofReal]
      calc (∑ y : X, G.transitionRate x y * (star (f x - f y) * G.laplacian f x).re)
          = ∑ y : X, ((G.transitionRate x y : ℂ) * star (f x - f y) * G.laplacian f x).re :=
            Finset.sum_congr rfl fun y _ ↦ by rw [mul_assoc, Complex.re_ofReal_mul]
        _ = ((∑ y : X, (G.transitionRate x y : ℂ) * star (f x - f y)) * G.laplacian f x).re := by
            rw [← Complex.re_sum, Finset.sum_mul]
        _ = (star (G.laplacian f x) * G.laplacian f x).re := by rw [hsumC]
        _ = ‖G.laplacian f x‖ ^ 2 := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hterm2 : (∑ y : X, G.transitionRate x y * (star (f x - f y) * G.laplacian f y).re) =
        ∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate y z *
          (star (f x - f y) * (f y - f z)).re := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [laplacian_eq_transitionRate, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [mul_comm (star (f x - f y)) _, mul_assoc, Complex.re_ofReal_mul, mul_assoc,
        mul_comm (f y - f z)]
    have hsub : ∀ y : X, G.transitionRate x y *
          (star (f x - f y) * (G.laplacian f x - G.laplacian f y)).re =
        G.transitionRate x y * (star (f x - f y) * G.laplacian f x).re -
          G.transitionRate x y * (star (f x - f y) * G.laplacian f y).re := fun y ↦ by
      rw [mul_sub, Complex.sub_re, mul_sub]
    simp_rw [hsub, Finset.sum_sub_distrib, hterm1, hterm2]
  have hcross_le : (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate y z *
        (star (f x - f y) * (f y - f z)).re) ≤
      G.carreDuChampDiag f x + ∑ y : X, G.transitionRate x y * G.carreDuChampDiag f y := by
    have hpair : ∀ y z : X, G.transitionRate x y * G.transitionRate y z *
          (star (f x - f y) * (f y - f z)).re ≤
        (1 / 2 : ℝ) * (G.transitionRate x y * G.transitionRate y z * ‖f x - f y‖ ^ 2) +
          G.transitionRate x y * ((1 / 2 : ℝ) * (G.transitionRate y z * ‖f y - f z‖ ^ 2)) :=
      fun y z ↦ by
        have hmul := mul_le_mul_of_nonneg_left (re_star_mul_le_half_sq (f x - f y) (f y - f z))
          (mul_nonneg (hP_nn x y) (hP_nn y z))
        linarith
    calc (∑ y : X, ∑ z : X, G.transitionRate x y * G.transitionRate y z *
          (star (f x - f y) * (f y - f z)).re)
        ≤ ∑ y : X, ∑ z : X,
            ((1 / 2 : ℝ) * (G.transitionRate x y * G.transitionRate y z * ‖f x - f y‖ ^ 2) +
              G.transitionRate x y * ((1 / 2 : ℝ) * (G.transitionRate y z * ‖f y - f z‖ ^ 2))) :=
          Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ hpair y z
      _ = (1 / 2 : ℝ) * ∑ y : X, G.transitionRate x y *
              (∑ z : X, G.transitionRate y z) * ‖f x - f y‖ ^ 2 +
            ∑ y : X, G.transitionRate x y * G.carreDuChampDiag f y := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
          · refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [carreDuChampDiag_eq_transitionRate, Finset.mul_sum]
      _ ≤ G.carreDuChampDiag f x + ∑ y : X, G.transitionRate x y * G.carreDuChampDiag f y := by
          refine add_le_add ?_ le_rfl
          rw [carreDuChampDiag_eq_transitionRate]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)
          have hmul := mul_le_mul_of_nonneg_left (hdeg y) (hP_nn x y)
          rw [mul_one] at hmul
          exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  have hlap_le : G.laplacianReal (G.carreDuChampDiag f) x ≤
      G.carreDuChampDiag f x - ∑ y : X, G.transitionRate x y * G.carreDuChampDiag f y := by
    rw [laplacianReal_eq_transitionRate]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    exact sub_le_sub_right
      (mul_le_of_le_one_left (G.carreDuChampDiag_nonneg f x) (hdeg x)) _
  have h2eq : 2 * G.carreDuChamp₂ f x =
      2 * (G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) x).re -
        G.laplacianReal (G.carreDuChampDiag f) x := by
    rw [carreDuChamp₂_eq]; ring
  linarith [sq_nonneg ‖G.laplacian f x‖]

/-- Universal gradient estimate `GE_Λ(-1, ∞)` for every affine mean
`Λ(s, t) = α s + (1 - α) t` when `∑ z, P(x, z) ≤ 1`. -/
theorem universal_bound_bakryEmery_gradEst (G : FiniteWeightedGraph X)
    (hdeg : ∀ x : X, ∑ z : X, G.transitionRate x z ≤ 1) (α : ℝ) :
    G.SatisfiesGradEst (fun s t ↦ α * s + (1 - α) * t) (-1) :=
  (G.satisfiesGradEst_affine_iff_bakryEmery α (-1)).mpr
    ((G.bakryEmery_semigroup_iff_gamma2 (-1)).mpr (G.universal_bound_bakryEmery hdeg))

end FiniteWeightedGraph

/-- Unconditional non-vacuity witness: `uniformCompleteWeightedGraph 2` on `Fin 2`
(`2 ≤ Fintype.card (Fin 2)`) is connected, has intertwining curvature `K = 1 > 0`, satisfies
`GE_Λ(1, ∞)` for every operator mean `Λ` (and `Real.logMeanExt`), and has `Γ(f)(0) > 0`. -/
theorem graphCurvature_nonvacuous :
    ∃ (G : FiniteWeightedGraph (Fin 2)) (f : VertexL2 G) (K : ℝ),
      2 ≤ Fintype.card (Fin 2) ∧ G.toSimpleGraph.Connected ∧ 0 < K ∧
      G.HasIntertwiningCurvature K ∧
      (∀ Λ : ℝ → ℝ → ℝ, Matrix.IsOperatorMean Λ → G.SatisfiesGradEst Λ K) ∧
      G.SatisfiesGradEst Real.logMeanExt K ∧ f ≠ 0 ∧ 0 < G.carreDuChampDiag f 0 := by
  let G : FiniteWeightedGraph (Fin 2) := uniformCompleteWeightedGraph 2
  let f : VertexL2 G := VertexL2.basis G 0
  have hb01 : G.b 0 1 = 1 / 4 := by
    dsimp only [G]
    rw [uniformCompleteWeightedGraph_def,
      completeWeightedGraph_b_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  have hK : G.HasIntertwiningCurvature 1 :=
    (by norm_num : (1 / 2 + 1 / ((2 : ℕ) : ℝ) : ℝ) = 1) ▸
      uniformCompleteWeightedGraph_hasIntertwiningCurvature 2
  have hadj01 : G.toSimpleGraph.Adj 0 1 := by
    rw [G.toSimpleGraph_adj, G.isAdj_iff, hb01]; norm_num
  have hconn : G.toSimpleGraph.Connected := SimpleGraph.Connected.mk fun x y ↦ by
    fin_cases x <;> fin_cases y
    exacts [SimpleGraph.Reachable.refl 0, hadj01.reachable,
      hadj01.symm.reachable, SimpleGraph.Reachable.refl 1]
  have hf_ne : f ≠ 0 := fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp [f] at h0
  have hgamma_pos : 0 < G.carreDuChampDiag f 0 := by
    rw [G.carreDuChampDiag_def, Fin.sum_univ_two, G.b_diag, hb01,
      VertexL2.basis_apply_self, VertexL2.basis_apply_ne G (by decide : (1 : Fin 2) ≠ 0)]
    dsimp only [G]; rw [uniformCompleteWeightedGraph_def, completeWeightedGraph_m]; norm_num
  exact ⟨G, f, 1, by simp, hconn, zero_lt_one, hK, fun _ hΛ ↦ hK.satisfiesGradEst hΛ,
    hK.satisfiesGradEst_logMeanExt, hf_ne, hgamma_pos⟩

end UniversalBounds
end WeightedGraphCurvature
end Papers.arxiv_2401_05179
