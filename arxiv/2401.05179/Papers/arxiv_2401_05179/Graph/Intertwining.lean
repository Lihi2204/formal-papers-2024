module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
public import Papers.arxiv_2401_05179.Graph.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gradient Estimates, Intertwining Curvature, and Two-Point / Three-Point Examples

Graph gradient estimates `GE_Λ(K, ∞)` (`SatisfiesGradEst`), equivalence with Bakry–Émery
curvature for affine means and with the pointwise `Γ₂`-criterion, two-point and three-point
comparison examples (`twoPointGraph`, `threePointGraph`), conjugate-linear edge involution `J`,
vector carré du champ `vecΓ`, and intertwining curvature `HasIntertwiningCurvature`.

## Main declarations

* `FiniteWeightedGraph.SatisfiesGradEst`, `FiniteWeightedGraph.inner_grad_affineMean_eq`,
  `FiniteWeightedGraph.satisfiesGradEst_affine_iff_bakryEmery`,
  `FiniteWeightedGraph.bakryEmery_semigroup_iff_gamma2`
* `twoPointGraph`, `twoPointGraph_bakryEmery`, `twoPointGraph_bakryEmery_optimal`,
  `twoPointGraph_maas_bound`, `twoPointGraph_min_lt_sqrt`, `twoPointGraph_bakryEmery_lt_maas`,
  `threePointGraph`, `threePointGraph_bakryEmery`
* `FiniteWeightedGraph.edgeInvolution`, `FiniteWeightedGraph.edgeInvolution_grad`,
  `FiniteWeightedGraph.edgeInvolution_antiunitary`, `FiniteWeightedGraph.vecCarreDuChamp`,
  `FiniteWeightedGraph.vecCarreDuChampDiag`, `FiniteWeightedGraph.vecCarreDuChamp_grad`,
  `FiniteWeightedGraph.inner_vecCarreDuChamp`, `FiniteWeightedGraph.HasIntertwiningCurvature`,
  `FiniteWeightedGraph.HasIntertwiningCurvature.bakryEmery`,
  `FiniteWeightedGraph.HasIntertwiningCurvature.bakryEmery_gamma2`

## Source correspondence

* `Draft_2024_01_09_f.tex` (arXiv:2401.05179v1, Section
  `\label{sec:graphs}`, lines 293–367).

## Formalization notes

* In the two-point example (`Draft_2024_01_09_f.tex`, lines 318–319), the ratio
  `((λ(1+β)-(1-λ)(1-β)) / (log(λ(1+β))-log((1-λ)(1-β))))` has a removable zero-over-zero
  singularity at `β = 1 - 2λ`; we formalize it using `Real.logMean`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2401_05179

namespace WeightedGraphCurvature

section GraphCurvature

variable {X : Type*} [Fintype X]

private lemma star_mul_self_complex (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := Complex.conj_mul' z

private lemma re_star_mul_linear (u v : ℂ) (a b : ℝ) :
    (star u * ((a : ℂ) * u + (b : ℂ) * v)).re = a * ‖u‖ ^ 2 + b * (star u * v).re := by
  rw [mul_add, mul_left_comm (star u) (a : ℂ), mul_left_comm (star u) (b : ℂ),
    star_mul_self_complex, Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, Complex.ofReal_re]

/-! ### Gradient estimate `GE_Λ(K, ∞)` and Bakry–Émery equivalence -/

namespace FiniteWeightedGraph

/-- The gradient estimate `GE_Λ(K, ∞)` with respect to a mean function `Λ : ℝ → ℝ → ℝ`. -/
def SatisfiesGradEst (G : FiniteWeightedGraph X) (Λ : ℝ → ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ (f : VertexL2 G) (ρ : X → ℝ), (∀ x, 0 ≤ ρ x) → ∀ t : ℝ, 0 ≤ t →
    (⟪G.grad (G.heatSemigroup t f), G.edgeMul (fun e ↦ (Λ (ρ e.1) (ρ e.2) : ℂ))
        (G.grad (G.heatSemigroup t f))⟫_ℂ).re ≤ Real.exp (-2 * K * t) *
      (⟪G.grad f, G.edgeMul (fun e ↦ (Λ (G.heatSemigroupReal t ρ e.1)
        (G.heatSemigroupReal t ρ e.2) : ℂ)) (G.grad f)⟫_ℂ).re

theorem satisfiesGradEst_def (G : FiniteWeightedGraph X) (Λ : ℝ → ℝ → ℝ) (K : ℝ) :
    G.SatisfiesGradEst Λ K = ∀ (f : VertexL2 G) (ρ : X → ℝ), (∀ x, 0 ≤ ρ x) → ∀ t : ℝ, 0 ≤ t →
      (⟪G.grad (G.heatSemigroup t f), G.edgeMul (fun e ↦ (Λ (ρ e.1) (ρ e.2) : ℂ))
          (G.grad (G.heatSemigroup t f))⟫_ℂ).re ≤ Real.exp (-2 * K * t) *
        (⟪G.grad f, G.edgeMul (fun e ↦ (Λ (G.heatSemigroupReal t ρ e.1)
          (G.heatSemigroupReal t ρ e.2) : ℂ)) (G.grad f)⟫_ℂ).re := rfl

@[simp, grind =] theorem satisfiesGradEst_iff (G : FiniteWeightedGraph X) (Λ : ℝ → ℝ → ℝ)
    (K : ℝ) : G.SatisfiesGradEst Λ K ↔ ∀ (f : VertexL2 G) (ρ : X → ℝ), (∀ x, 0 ≤ ρ x) →
      ∀ t : ℝ, 0 ≤ t → (⟪G.grad (G.heatSemigroup t f), G.edgeMul (fun e ↦ (Λ (ρ e.1) (ρ e.2) : ℂ))
          (G.grad (G.heatSemigroup t f))⟫_ℂ).re ≤ Real.exp (-2 * K * t) *
        (⟪G.grad f, G.edgeMul (fun e ↦ (Λ (G.heatSemigroupReal t ρ e.1)
          (G.heatSemigroupReal t ρ e.2) : ℂ)) (G.grad f)⟫_ℂ).re := Iff.rfl

/-- For affine `Λ(s, t) = α s + (1 - α) t`, `⟨∂ f, Λ(ρ ⊗ ρ) ∂ f⟩_{b/2} = ⟨ρ, Γ(f)⟩_m`. -/
theorem inner_grad_affineMean_eq (G : FiniteWeightedGraph X) (α : ℝ) (f : VertexL2 G)
    (ρ : X → ℝ) :
    ⟪G.grad f, G.edgeMul (fun e ↦ ((α * ρ e.1 + (1 - α) * ρ e.2 : ℝ) : ℂ)) (G.grad f)⟫_ℂ =
      ⟪VertexL2.ofReal G ρ, VertexL2.ofReal G (G.carreDuChampDiag f)⟫_ℂ := by
  have hre : (⟪G.grad f, G.edgeMul (fun e ↦ ((α * ρ e.1 + (1 - α) * ρ e.2 : ℝ) : ℂ))
        (G.grad f)⟫_ℂ).re = ∑ x : X, ρ x * G.carreDuChampDiag f x * G.m x := by
    rw [G.inner_edgeMul_real_re]
    have hnorm : ∀ x y : X, G.b x y * ‖(G.grad f).eval x y‖ ^ 2 =
        G.b x y * ‖f x - f y‖ ^ 2 := fun x y ↦ by
      by_cases h : 0 < G.b x y
      · rw [G.grad_eval_of_pos f h]
      · simp [G.b_eq_zero_of_not_pos h]
    have hsplit : (1 / 2 : ℝ) * ∑ x : X, ∑ y : X,
          G.b x y * (α * ρ x + (1 - α) * ρ y) * ‖(G.grad f).eval x y‖ ^ 2 =
        α * ((1 / 2 : ℝ) * ∑ x : X, ∑ y : X, G.b x y * ρ x * ‖f x - f y‖ ^ 2) +
        (1 - α) * ((1 / 2 : ℝ) * ∑ x : X, ∑ y : X, G.b x y * ρ y * ‖f x - f y‖ ^ 2) := by
      have hterm : ∀ x y : X, G.b x y * (α * ρ x + (1 - α) * ρ y) * ‖(G.grad f).eval x y‖ ^ 2 =
          α * (G.b x y * ρ x * ‖f x - f y‖ ^ 2) +
            (1 - α) * (G.b x y * ρ y * ‖f x - f y‖ ^ 2) := fun x y ↦ by
        calc G.b x y * (α * ρ x + (1 - α) * ρ y) * ‖(G.grad f).eval x y‖ ^ 2
            = (α * ρ x + (1 - α) * ρ y) * (G.b x y * ‖(G.grad f).eval x y‖ ^ 2) := by ring
          _ = (α * ρ x + (1 - α) * ρ y) * (G.b x y * ‖f x - f y‖ ^ 2) := by rw [hnorm]
          _ = _ := by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hswap : (∑ x : X, ∑ y : X, G.b x y * ρ y * ‖f x - f y‖ ^ 2) =
        ∑ x : X, ∑ y : X, G.b x y * ρ x * ‖f x - f y‖ ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        by rw [G.b_symm y x, norm_sub_rev (f y) (f x)]
    rw [hsplit, hswap, show α * ((1 / 2 : ℝ) * ∑ x : X, ∑ y : X, G.b x y * ρ x * ‖f x - f y‖ ^ 2) +
        (1 - α) * ((1 / 2 : ℝ) * ∑ x : X, ∑ y : X, G.b x y * ρ x * ‖f x - f y‖ ^ 2) =
        (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, G.b x y * ρ x * ‖f x - f y‖ ^ 2 by ring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [carreDuChampDiag_def, show (∑ y : X, G.b x y * ρ x * ‖f x - f y‖ ^ 2) =
        ρ x * ∑ y : X, G.b x y * ‖f x - f y‖ ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring]
    field_simp [G.m_ne_zero x]
  rw [VertexL2.inner_ofReal, ← hre]
  exact (G.ofReal_inner_edgeMul_real (fun e ↦ α * ρ e.1 + (1 - α) * ρ e.2) (G.grad f)).symm

/-- For every affine mean `Λ(s, t) = α s + (1 - α) t`, `GE_Λ(K, ∞)` is equivalent to the
Bakry–Émery semigroup gradient estimate `Γ(P_t f) ≤ exp(-2 K t) P_t Γ(f)`. -/
theorem satisfiesGradEst_affine_iff_bakryEmery (G : FiniteWeightedGraph X) (α K : ℝ) :
    G.SatisfiesGradEst (fun s t ↦ α * s + (1 - α) * t) K ↔
      ∀ (f : VertexL2 G) (t : ℝ), 0 ≤ t → ∀ x : X,
        G.carreDuChampDiag (G.heatSemigroup t f) x ≤
          Real.exp (-2 * K * t) * G.heatSemigroupReal t (G.carreDuChampDiag f) x := by
  constructor
  · intro hGE f t ht x; classical
    let ρ : X → ℝ := fun y ↦ if y = x then 1 else 0
    have hineq := hGE f ρ (fun y ↦ by dsimp [ρ]; split_ifs <;> norm_num) t ht
    rw [G.inner_grad_affineMean_eq α (G.heatSemigroup t f) ρ,
      G.inner_grad_affineMean_eq α f (G.heatSemigroupReal t ρ), VertexL2.inner_ofReal,
      VertexL2.inner_ofReal, Complex.ofReal_re, Complex.ofReal_re,
      ← G.vertexInner_ofReal_heatSemigroupReal t ρ (G.carreDuChampDiag f)] at hineq
    simp only [ρ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      at hineq
    rw [← mul_assoc] at hineq; exact le_of_mul_le_mul_right hineq (G.m_pos x)
  · intro hBE f ρ hρ t ht
    rw [G.inner_grad_affineMean_eq α (G.heatSemigroup t f) ρ,
      G.inner_grad_affineMean_eq α f (G.heatSemigroupReal t ρ), VertexL2.inner_ofReal,
      VertexL2.inner_ofReal, Complex.ofReal_re, Complex.ofReal_re,
      ← G.vertexInner_ofReal_heatSemigroupReal t ρ (G.carreDuChampDiag f), Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hBE f t ht x) (mul_nonneg (hρ x) (G.m_nonneg x))
    linarith [show ρ x * G.carreDuChampDiag (G.heatSemigroup t f) x * G.m x =
        ρ x * G.m x * G.carreDuChampDiag (G.heatSemigroup t f) x by ring,
      show Real.exp (-2 * K * t) * (ρ x * G.heatSemigroupReal t (G.carreDuChampDiag f) x * G.m x) =
        ρ x * G.m x * (Real.exp (-2 * K * t) * G.heatSemigroupReal t (G.carreDuChampDiag f) x) by
        ring]

private lemma hasDerivAt_norm_sq_complex {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * (star (u t) * u').re) t := by
  convert (HasDerivAt.fun_pow (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu) 2).fun_add
    (HasDerivAt.fun_pow (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu) 2) using 1
  · ext s; simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two]
  · simp [Complex.mul_re]; ring

theorem hasDerivAt_carreDuChampDiag_heatSemigroup (G : FiniteWeightedGraph X) (f : VertexL2 G)
    (x : X) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ G.carreDuChampDiag (G.heatSemigroup u f) x)
      (-2 * (G.carreDuChamp (G.heatSemigroup s f) (G.laplacian (G.heatSemigroup s f)) x).re) s := by
  have hterm : ∀ y : X, HasDerivAt
      (fun u : ℝ ↦ G.b x y * ‖G.heatSemigroup u f x - G.heatSemigroup u f y‖ ^ 2)
      (-2 * (G.b x y * (star (G.heatSemigroup s f x - G.heatSemigroup s f y) *
        (G.laplacian (G.heatSemigroup s f) x - G.laplacian (G.heatSemigroup s f) y)).re)) s := by
    intro y
    have hd : HasDerivAt (fun u : ℝ ↦ G.heatSemigroup u f x - G.heatSemigroup u f y)
        (-(G.laplacian (G.heatSemigroup s f) x - G.laplacian (G.heatSemigroup s f) y)) s := by
      convert (G.hasDerivAt_heatSemigroup_eval f x s).sub
        (G.hasDerivAt_heatSemigroup_eval f y s) using 1
      ring
    refine ((hasDerivAt_norm_sq_complex hd).const_mul (G.b x y)).congr_deriv ?_
    simp only [mul_neg, Complex.neg_re]; ring
  convert (HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ hterm y).const_mul (2 * G.m x)⁻¹ using 1
  · simp only [carreDuChampDiag_def]
  · rw [carreDuChamp_re_eq, ← Finset.mul_sum]; ring

/-- Equivalence between the Bakry–Émery semigroup gradient estimate and the pointwise
`Γ₂`-criterion `Γ₂(f)(x) ≥ K Γ(f)(x)`. -/
theorem bakryEmery_semigroup_iff_gamma2 (G : FiniteWeightedGraph X) (K : ℝ) :
    (∀ (f : VertexL2 G) (t : ℝ), 0 ≤ t → ∀ x : X,
      G.carreDuChampDiag (G.heatSemigroup t f) x ≤
        Real.exp (-2 * K * t) * G.heatSemigroupReal t (G.carreDuChampDiag f) x) ↔
      ∀ (f : VertexL2 G) (x : X), K * G.carreDuChampDiag f x ≤ G.carreDuChamp₂ f x := by
  constructor
  · intro hBE f x
    let ψ : ℝ → ℝ := fun t ↦ Real.exp (-2 * K * t) *
      G.heatSemigroupReal t (G.carreDuChampDiag f) x - G.carreDuChampDiag (G.heatSemigroup t f) x
    have hψ' : HasDerivAt ψ (2 * (G.carreDuChamp₂ f x - K * G.carreDuChampDiag f x)) 0 := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * K * t)) (-2 * K) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (-2 * K)).exp
      convert (hexp.mul (G.hasDerivAt_heatSemigroupReal (G.carreDuChampDiag f) x 0)).sub
        (G.hasDerivAt_carreDuChampDiag_heatSemigroup f x 0) using 1
      simp [carreDuChamp₂_eq]; ring
    have htend : Filter.Tendsto (fun t : ℝ ↦ (ψ t - ψ 0) / t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2 * (G.carreDuChamp₂ f x - K * G.carreDuChampDiag f x))) :=
      ((hasDerivAt_iff_tendsto_slope.mp hψ').mono_left (nhdsWithin_mono 0 fun _ hy ↦
        Set.mem_compl_singleton_iff.mpr (ne_of_gt hy))).congr'
        (Filter.Eventually.of_forall fun _ ↦ by rw [slope_def_field, sub_zero])
    have hslope : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ (ψ t - ψ 0) / t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [show ψ 0 = 0 by simp [ψ], sub_zero]
      exact div_nonneg (sub_nonneg.mpr (hBE f t ht.le x)) ht.le
    linarith [ge_of_tendsto htend hslope]
  · intro hG2 f t ht x
    rcases eq_or_lt_of_le ht with rfl | _
    · simp
    · let γ : ℝ → VertexL2 G := fun u ↦ G.heatSemigroup (t - u) f
      let φ : ℝ → ℝ := fun s ↦ Real.exp (-2 * K * s) *
        G.heatSemigroupReal s (G.carreDuChampDiag (γ s)) x
      let φ' : ℝ → ℝ := fun s ↦ 2 * Real.exp (-2 * K * s) * G.heatSemigroupReal s
        (fun y ↦ G.carreDuChamp₂ (γ s) y - K * G.carreDuChampDiag (γ s) y) x
      have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
        have hP_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * K * u))
            (-2 * K * Real.exp (-2 * K * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-2 * K)).exp
        have hsum_eq : (fun u : ℝ ↦ G.heatSemigroupReal u (G.carreDuChampDiag (γ u)) x) =
            fun u : ℝ ↦ ∑ y : X, (G.heatSemigroup u (VertexL2.basis G y) x).re *
              G.carreDuChampDiag (γ u) y := by
          ext u; rw [heatSemigroupReal_def, VertexL2.ofReal_eq_sum_basis, map_sum,
            ← VertexL2.evalCLM_apply G x, map_sum, Complex.re_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by
            rw [VertexL2.evalCLM_apply, ContinuousLinearMap.map_smul, VertexL2.smul_apply,
              Complex.re_ofReal_mul, mul_comm]
        have hterm : ∀ y : X, HasDerivAt
            (fun u : ℝ ↦ (G.heatSemigroup u (VertexL2.basis G y) x).re * G.carreDuChampDiag (γ u) y)
            ((-(G.laplacian (G.heatSemigroup s (VertexL2.basis G y)) x).re) *
                G.carreDuChampDiag (γ s) y + (G.heatSemigroup s (VertexL2.basis G y) x).re *
                (2 * (G.carreDuChamp (γ s) (G.laplacian (γ s)) y).re)) s := fun y ↦ by
          have h1 : HasDerivAt (fun u : ℝ ↦ (G.heatSemigroup u (VertexL2.basis G y) x).re)
              (-(G.laplacian (G.heatSemigroup s (VertexL2.basis G y)) x).re) s := by
            simpa only [Function.comp_def, Complex.reCLM_apply, map_neg] using
              Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
                (G.hasDerivAt_heatSemigroup_eval (VertexL2.basis G y) x s)
          have h2 : HasDerivAt (fun u : ℝ ↦ G.carreDuChampDiag (γ u) y)
              (2 * (G.carreDuChamp (γ s) (G.laplacian (γ s)) y).re) s :=
            ((G.hasDerivAt_carreDuChampDiag_heatSemigroup f y (t - s)).comp s
              ((hasDerivAt_const s t).sub (hasDerivAt_id' s))).congr_deriv (by ring)
          exact h1.mul h2
        have hsum_deriv : HasDerivAt
            (fun u : ℝ ↦ G.heatSemigroupReal u (G.carreDuChampDiag (γ u)) x)
            (-(G.heatSemigroupReal s (G.laplacianReal (G.carreDuChampDiag (γ s))) x) +
              G.heatSemigroupReal s (fun y ↦ 2 * (G.carreDuChamp (γ s)
                (G.laplacian (γ s)) y).re) x) s := by
          rw [hsum_eq]; convert HasDerivAt.fun_sum fun y _ ↦ hterm y using 1
          rw [Finset.sum_add_distrib]; congr 1
          · rw [heatSemigroupReal_def, G.ofReal_laplacianReal, ← G.laplacian_heatSemigroup_apply,
              VertexL2.ofReal_eq_sum_basis, map_sum, map_sum, ← VertexL2.evalCLM_apply G x,
              map_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun y _ ↦ by
              rw [VertexL2.evalCLM_apply, ContinuousLinearMap.map_smul, LinearMap.map_smul,
                VertexL2.smul_apply, Complex.re_ofReal_mul]; ring
          · rw [heatSemigroupReal_def, VertexL2.ofReal_eq_sum_basis, map_sum,
              ← VertexL2.evalCLM_apply G x, map_sum, Complex.re_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by
              rw [VertexL2.evalCLM_apply, ContinuousLinearMap.map_smul, VertexL2.smul_apply,
                Complex.re_ofReal_mul, mul_comm]
        refine (hP_exp.mul hsum_deriv).congr_deriv ?_
        dsimp [φ']; rw [show (fun y : X ↦ G.carreDuChamp₂ (γ s) y -
              K * G.carreDuChampDiag (γ s) y) =
            fun y : X ↦ (1 / 2 : ℝ) * (2 * (G.carreDuChamp (γ s) (G.laplacian (γ s)) y).re) -
              ((1 / 2 : ℝ) * G.laplacianReal (G.carreDuChampDiag (γ s)) y -
                (-K) * G.carreDuChampDiag (γ s) y) from
          funext fun y ↦ by rw [G.carreDuChamp₂_eq, VertexL2.ofFun_coe]; ring]
        simp only [heatSemigroupReal_sub, heatSemigroupReal_smul]; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs; rw [(hφ_deriv s).deriv]
          exact mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
            (G.heatSemigroupReal_nonneg hs.1.le (fun y ↦ sub_nonneg.mpr (hG2 (γ s) y)) x))
      simpa [φ, γ] using hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

end FiniteWeightedGraph

/-! ### Two-point and three-point examples -/

/-- Two-point asymmetric weighted graph `X = {0, 1}` with `b(0, 1) = λ (1 - λ)` and
`m(0) = λ`, `m(1) = 1 - λ` for `0 < λ < 1`. -/
noncomputable def twoPointGraph (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    FiniteWeightedGraph (Fin 2) where
  b i j := if i = j then 0 else lam * (1 - lam)
  m i := if i = 0 then lam else 1 - lam
  b_nonneg _ _ := by split_ifs; exacts [le_rfl, mul_nonneg h0.le (sub_nonneg.mpr h1.le)]
  b_symm i j := by by_cases h : i = j <;> simp [h, Ne.symm]
  b_diag _ := by simp
  m_pos i := by fin_cases i; exacts [h0, sub_pos.mpr h1]

private lemma twoPointGraph_gamma_eval (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (f : VertexL2 (twoPointGraph lam h0 h1)) :
    (twoPointGraph lam h0 h1).carreDuChampDiag f 0 = ((1 - lam) / 2) * ‖f 0 - f 1‖ ^ 2 ∧
      (twoPointGraph lam h0 h1).carreDuChampDiag f 1 = (lam / 2) * ‖f 0 - f 1‖ ^ 2 := by
  have hlam : lam ≠ 0 := h0.ne'; have h1lam : 1 - lam ≠ 0 := (sub_pos.mpr h1).ne'
  let G := twoPointGraph lam h0 h1
  have hb01 : G.b 0 1 = lam * (1 - lam) := by simp [G, twoPointGraph]
  have hb10 : G.b 1 0 = lam * (1 - lam) := G.b_symm 1 0 ▸ hb01
  have hm0 : G.m 0 = lam := by simp [G, twoPointGraph]
  have hm1 : G.m 1 = 1 - lam := by simp [G, twoPointGraph]
  refine ⟨?_, ?_⟩
  · rw [FiniteWeightedGraph.carreDuChampDiag_def, Fin.sum_univ_two, G.b_diag, hb01, hm0]
    simp only [Fin.isValue, zero_mul, zero_add]; field_simp [hlam]
  · rw [FiniteWeightedGraph.carreDuChampDiag_def, Fin.sum_univ_two, G.b_diag, hb10, hm1]
    simp only [Fin.isValue, zero_mul, add_zero]; rw [norm_sub_rev (f 1) (f 0)]; field_simp [h1lam]

private lemma twoPointGraph_gamma2_eval (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (f : VertexL2 (twoPointGraph lam h0 h1)) :
    (twoPointGraph lam h0 h1).carreDuChamp₂ f 0 =
        (1 / 2 + lam) * (twoPointGraph lam h0 h1).carreDuChampDiag f 0 ∧
      (twoPointGraph lam h0 h1).carreDuChamp₂ f 1 =
        (1 / 2 + (1 - lam)) * (twoPointGraph lam h0 h1).carreDuChampDiag f 1 := by
  have hlam : lam ≠ 0 := h0.ne'; have h1lam : 1 - lam ≠ 0 := (sub_pos.mpr h1).ne'
  have h1lamC : (1 - (lam : ℂ)) ≠ 0 := by exact_mod_cast h1lam
  let G := twoPointGraph lam h0 h1
  have hw : G.b 0 1 = lam * (1 - lam) ∧ G.b 1 0 = lam * (1 - lam) ∧ G.m 0 = lam ∧
      G.m 1 = 1 - lam := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [G, twoPointGraph]
  obtain ⟨hb01, hb10, hm0, hm1⟩ := hw
  obtain ⟨hg0, hg1⟩ := twoPointGraph_gamma_eval lam h0 h1 f
  let d : ℂ := f 0 - f 1
  have hLdiff : G.laplacian f 0 - G.laplacian f 1 = d := by
    have hL0 : G.laplacian f 0 = ((1 - lam : ℝ) : ℂ) * d := by
      rw [FiniteWeightedGraph.laplacian_def, Fin.sum_univ_two, G.b_diag, hb01, hm0]
      simp [d]; field_simp [hlam]
    have hL1 : G.laplacian f 1 = ((-lam : ℝ) : ℂ) * d := by
      rw [FiniteWeightedGraph.laplacian_def, Fin.sum_univ_two, G.b_diag, hb10, hm1]
      simp only [Fin.isValue, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_neg, d]; field_simp [h1lamC]; ring
    rw [hL0, hL1]; push_cast; ring
  have hd_re : (star d * d).re = ‖d‖ ^ 2 := by
    rw [star_mul_self_complex, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hG : (G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) 0).re = ((1 - lam) / 2) * ‖d‖ ^ 2 ∧
      (G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) 1).re = (lam / 2) * ‖d‖ ^ 2 := by
    refine ⟨?_, ?_⟩
    · rw [VertexL2.ofFun_coe, G.carreDuChamp_re_eq, Fin.sum_univ_two, G.b_diag, hb01, hm0]
      simp only [Fin.isValue, zero_mul, zero_add, hLdiff]
      rw [show f 0 - f 1 = d from rfl, hd_re]; field_simp [hlam]
    · rw [VertexL2.ofFun_coe, G.carreDuChamp_re_eq, Fin.sum_univ_two, G.b_diag, hb10, hm1]
      simp only [Fin.isValue, zero_mul, add_zero, show f 1 - f 0 = -d by simp [d],
        show G.laplacian f 1 - G.laplacian f 0 = -d by rw [← neg_sub, hLdiff],
        star_neg, neg_mul_neg, hd_re]; field_simp [h1lam]
  have hLG : G.laplacianReal (G.carreDuChampDiag f) 0 =
        (1 - lam) * (G.carreDuChampDiag f 0 - G.carreDuChampDiag f 1) ∧
      G.laplacianReal (G.carreDuChampDiag f) 1 =
        lam * (G.carreDuChampDiag f 1 - G.carreDuChampDiag f 0) := by
    refine ⟨?_, ?_⟩
    · rw [FiniteWeightedGraph.laplacianReal_def, Fin.sum_univ_two, G.b_diag, hb01, hm0]
      simp; field_simp [hlam]
    · rw [FiniteWeightedGraph.laplacianReal_def, Fin.sum_univ_two, G.b_diag, hb10, hm1]
      simp; field_simp [h1lam]
  exact ⟨by rw [FiniteWeightedGraph.carreDuChamp₂_eq, hG.1, hLG.1, hg0, hg1]; ring,
    by rw [FiniteWeightedGraph.carreDuChamp₂_eq, hG.2, hLG.2, hg0, hg1]; ring⟩

/-- The two-point graph satisfies Bakry–Émery curvature lower bound `1/2 + min λ (1 - λ)`. -/
theorem twoPointGraph_bakryEmery (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ (f : VertexL2 (twoPointGraph lam h0 h1)) (x : Fin 2),
      (1 / 2 + min lam (1 - lam)) * (twoPointGraph lam h0 h1).carreDuChampDiag f x ≤
        (twoPointGraph lam h0 h1).carreDuChamp₂ f x := by
  intro f x; obtain ⟨h0eq, h1eq⟩ := twoPointGraph_gamma2_eval lam h0 h1 f
  have hg_nn := (twoPointGraph lam h0 h1).carreDuChampDiag_nonneg f x
  fin_cases x <;> dsimp
  · rw [h0eq]; exact mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left _ _) _) hg_nn
  · rw [h1eq]; exact mul_le_mul_of_nonneg_right (add_le_add_right (min_le_right _ _) _) hg_nn

/-- Optimality of `1/2 + min λ (1 - λ)` as the Bakry–Émery curvature bound on `twoPointGraph`. -/
theorem twoPointGraph_bakryEmery_optimal (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (K : ℝ)
    (hK : ∀ (f : VertexL2 (twoPointGraph lam h0 h1)) (x : Fin 2),
      K * (twoPointGraph lam h0 h1).carreDuChampDiag f x ≤
        (twoPointGraph lam h0 h1).carreDuChamp₂ f x) :
    K ≤ 1 / 2 + min lam (1 - lam) := by
  let f := VertexL2.basis (twoPointGraph lam h0 h1) 0
  obtain ⟨hg0, hg1⟩ := twoPointGraph_gamma_eval lam h0 h1 f
  obtain ⟨h20, h21⟩ := twoPointGraph_gamma2_eval lam h0 h1 f
  have hdiff : ‖f 0 - f 1‖ ^ 2 = 1 := by simp [f]
  exact le_min (le_of_mul_le_mul_right (h20 ▸ hK f 0) (by
      rw [hg0, hdiff, mul_one]; exact half_pos (sub_pos.mpr h1)))
    (le_of_mul_le_mul_right (h21 ▸ hK f 1) (by rw [hg1, hdiff, mul_one]; exact half_pos h0))
    |>.trans_eq (by simp [add_min])

private lemma twoPointGraph_sqrt_term_ge (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    {β : ℝ} (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.sqrt (lam * (1 - lam)) ≤
      (1 - β ^ 2)⁻¹ * Real.sqrt (lam * (1 - lam) * (1 - β ^ 2)) := by
  have hpos : 0 < 1 - β ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.mpr hpos
  rw [Real.sqrt_mul (mul_nonneg h0.le (sub_nonneg.mpr h1.le)) (1 - β ^ 2), show
      (1 - β ^ 2)⁻¹ * (Real.sqrt (lam * (1 - lam)) * Real.sqrt (1 - β ^ 2)) =
        Real.sqrt (lam * (1 - lam)) / Real.sqrt (1 - β ^ 2) by
    conv_lhs => arg 1; arg 1; rw [← Real.mul_self_sqrt hpos.le]
    field_simp [hsqrt_pos.ne']]
  exact (le_div_iff₀ hsqrt_pos).mpr (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (by simpa using Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg β))))

theorem twoPointGraph_maas_sqrt_inf (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    sInf ((fun β : ℝ ↦ (1 - β ^ 2)⁻¹ * Real.sqrt (lam * (1 - lam) * (1 - β ^ 2))) ''
        Set.Ioo (-1 : ℝ) 1) = Real.sqrt (lam * (1 - lam)) := by
  have hne : ((fun β : ℝ ↦ (1 - β ^ 2)⁻¹ * Real.sqrt (lam * (1 - lam) * (1 - β ^ 2))) ''
      Set.Ioo (-1 : ℝ) 1).Nonempty := ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  exact le_antisymm (csInf_le ⟨Real.sqrt (lam * (1 - lam)), fun _ ⟨β, hβ, hEq⟩ ↦
      hEq ▸ twoPointGraph_sqrt_term_ge lam h0 h1 hβ⟩ ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩)
    (le_csInf hne fun _ ⟨β, hβ, hEq⟩ ↦ hEq ▸ twoPointGraph_sqrt_term_ge lam h0 h1 hβ)

/-- Maas's entropic curvature lower bound on `twoPointGraph`. -/
theorem twoPointGraph_maas_bound (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    1 / 2 + Real.sqrt (lam * (1 - lam)) ≤
      1 / 2 + sInf ((fun β : ℝ ↦
        (1 - β ^ 2)⁻¹ * Real.logMean (lam * (1 + β)) ((1 - lam) * (1 - β))) ''
          Set.Ioo (-1 : ℝ) 1) := by
  have hne : ((fun β : ℝ ↦ (1 - β ^ 2)⁻¹ * Real.logMean (lam * (1 + β))
      ((1 - lam) * (1 - β))) '' Set.Ioo (-1 : ℝ) 1).Nonempty :=
    ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  refine add_le_add_right (le_csInf hne ?_) _; rintro _ ⟨β, hβ, rfl⟩
  have hpos : 0 < 1 - β ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hgm := Real.sqrt_mul_le_logMean (mul_pos h0 (by linarith [hβ.1] : 0 < 1 + β))
    (mul_pos (sub_pos.mpr h1) (by linarith [hβ.2] : 0 < 1 - β))
  rw [show lam * (1 + β) * ((1 - lam) * (1 - β)) = lam * (1 - lam) * (1 - β ^ 2) by ring] at hgm
  exact (twoPointGraph_sqrt_term_ge lam h0 h1 hβ).trans
    (mul_le_mul_of_nonneg_left hgm (inv_nonneg.mpr hpos.le))

theorem twoPointGraph_min_lt_sqrt (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (hne : lam ≠ 1 / 2) :
    1 / 2 + min lam (1 - lam) < 1 / 2 + Real.sqrt (lam * (1 - lam)) := by
  suffices h : min lam (1 - lam) < Real.sqrt (lam * (1 - lam)) by linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left (by linarith)]; nth_rw 1 [← Real.sqrt_sq h0.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg lam)
      (by rw [sq]; exact mul_lt_mul_of_pos_left (by linarith : lam < 1 - lam) h0)
  · rw [min_eq_right (by linarith)]; nth_rw 1 [← Real.sqrt_sq (sub_pos.mpr h1).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (by rw [sq]; exact mul_lt_mul_of_pos_right (by linarith : 1 - lam < lam) (sub_pos.mpr h1))

theorem twoPointGraph_bakryEmery_lt_maas (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hne : lam ≠ 1 / 2) :
    1 / 2 + min lam (1 - lam) <
      1 / 2 + sInf ((fun β : ℝ ↦
        (1 - β ^ 2)⁻¹ * Real.logMean (lam * (1 + β)) ((1 - lam) * (1 - β))) ''
          Set.Ioo (-1 : ℝ) 1) :=
  (twoPointGraph_min_lt_sqrt lam h0 h1 hne).trans_le (twoPointGraph_maas_bound lam h0 h1)

/-- Three-point graph on `{0, 1, 2}` with `b(0, 1) = 10`, `b(1, 2) = 1`, `b(0, 2) = 0`, and
`m_ε = (1/ε, 1, 1/20)` for `ε > 0`. -/
noncomputable def threePointGraph (eps : ℝ) (heps : 0 < eps) :
    FiniteWeightedGraph (Fin 3) where
  b i j := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 10
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
  m i := if i = 0 then eps⁻¹ else if i = 1 then 1 else (20 : ℝ)⁻¹
  b_nonneg _ _ := by split_ifs <;> norm_num
  b_symm i j := by fin_cases i <;> fin_cases j <;> norm_num
  b_diag i := by fin_cases i <;> norm_num
  m_pos i := by fin_cases i; exacts [inv_pos.mpr heps, by norm_num, by norm_num]

private lemma threePointGraph_re_inner_norm (a b : ℂ) (c₁ c₂ d : ℝ) (hd : 0 ≤ d) :
    0 ≤ (c₁ ^ 2 + d) * ‖a‖ ^ 2 - 2 * c₁ * c₂ * (star a * b).re + c₂ ^ 2 * ‖b‖ ^ 2 := by
  have hexp : ‖(c₁ : ℂ) * a - (c₂ : ℂ) * b‖ ^ 2 =
      c₁ ^ 2 * ‖a‖ ^ 2 - 2 * c₁ * c₂ * (star a * b).re + c₂ ^ 2 * ‖b‖ ^ 2 := by
    rw [← Complex.ofReal_inj]; push_cast; rw [← star_mul_self_complex, star_sub, star_mul, star_mul]
    rw [show star (c₁ : ℂ) = (c₁ : ℂ) by simp, show star (c₂ : ℂ) = (c₂ : ℂ) by simp,
      show (star a * (c₁ : ℂ) - star b * (c₂ : ℂ)) * ((c₁ : ℂ) * a - (c₂ : ℂ) * b) =
        (c₁ : ℂ) ^ 2 * (star a * a) - (c₁ : ℂ) * (c₂ : ℂ) * (star a * b + star b * a) +
          (c₂ : ℂ) ^ 2 * (star b * b) by ring,
      star_mul_self_complex, star_mul_self_complex, show star a * b + star b * a =
        ((2 * (star a * b).re : ℝ) : ℂ) by
      rw [show star b * a = star (star a * b) by simp [mul_comm], Complex.star_def,
        Complex.add_conj]]
    push_cast; ring
  linarith [sq_nonneg ‖(c₁ : ℂ) * a - (c₂ : ℂ) * b‖, hexp, mul_nonneg hd (sq_nonneg ‖a‖)]

/-- The three-point graph has Bakry–Émery curvature bounded below by `1` independently of `ε > 0`.
-/
theorem threePointGraph_bakryEmery (eps : ℝ) (heps : 0 < eps) :
    ∀ (f : VertexL2 (threePointGraph eps heps)) (x : Fin 3),
      1 * (threePointGraph eps heps).carreDuChampDiag f x ≤
        (threePointGraph eps heps).carreDuChamp₂ f x := by
  intro f x; let G := threePointGraph eps heps
  have hw : G.b 0 1 = 10 ∧ G.b 1 0 = 10 ∧ G.b 1 2 = 1 ∧ G.b 2 1 = 1 ∧ G.b 0 2 = 0 ∧
      G.b 2 0 = 0 ∧ G.m 0 = eps⁻¹ ∧ G.m 1 = 1 ∧ G.m 2 = (20 : ℝ)⁻¹ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [G, threePointGraph]
  obtain ⟨hb01, hb10, hb12, hb21, hb02, hb20, hm0, hm1, hm2⟩ := hw
  let u : ℂ := f 0 - f 1; let v : ℂ := f 1 - f 2
  have hL : G.laplacian f 0 = ((10 * eps : ℝ) : ℂ) * u ∧
      G.laplacian f 1 = ((-10 : ℝ) : ℂ) * u + v ∧ G.laplacian f 2 = ((-20 : ℝ) : ℂ) * v := by
    refine ⟨?_, ?_, ?_⟩
    · rw [FiniteWeightedGraph.laplacian_def, Fin.sum_univ_three, G.b_diag, hb01, hb02, hm0]
      simp [u]; ring
    · rw [FiniteWeightedGraph.laplacian_def, Fin.sum_univ_three, G.b_diag, hb10, hb12, hm1]
      simp [u, v]; ring
    · rw [FiniteWeightedGraph.laplacian_def, Fin.sum_univ_three, G.b_diag, hb20, hb21, hm2]
      simp [v]; ring
  have hL01 : G.laplacian f 0 - G.laplacian f 1 =
      ((10 + 10 * eps : ℝ) : ℂ) * u + ((-1 : ℝ) : ℂ) * v := by rw [hL.1, hL.2.1]; push_cast; ring
  have hL12 : G.laplacian f 1 - G.laplacian f 2 =
      ((21 : ℝ) : ℂ) * v + ((-10 : ℝ) : ℂ) * u := by rw [hL.2.1, hL.2.2]; push_cast; ring
  have hg : G.carreDuChampDiag f 0 = 5 * eps * ‖u‖ ^ 2 ∧
      G.carreDuChampDiag f 1 = 5 * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ∧
      G.carreDuChampDiag f 2 = 10 * ‖v‖ ^ 2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [FiniteWeightedGraph.carreDuChampDiag_def, Fin.sum_univ_three, G.b_diag, hb01, hb02, hm0]
      simp [u]; ring
    · rw [FiniteWeightedGraph.carreDuChampDiag_def, Fin.sum_univ_three, G.b_diag, hb10, hb12, hm1]
      simp [u, v, norm_sub_rev (f 1) (f 0)]; ring
    · rw [FiniteWeightedGraph.carreDuChampDiag_def, Fin.sum_univ_three, G.b_diag, hb20, hb21, hm2]
      simp only [zero_mul, add_zero, one_mul, zero_add, norm_sub_rev (f 2) (f 1)]
      norm_num; rfl
  have hLG : G.laplacianReal (G.carreDuChampDiag f) 0 =
        10 * eps * (G.carreDuChampDiag f 0 - G.carreDuChampDiag f 1) ∧
      G.laplacianReal (G.carreDuChampDiag f) 1 =
        10 * (G.carreDuChampDiag f 1 - G.carreDuChampDiag f 0) +
          (G.carreDuChampDiag f 1 - G.carreDuChampDiag f 2) ∧
      G.laplacianReal (G.carreDuChampDiag f) 2 =
        20 * (G.carreDuChampDiag f 2 - G.carreDuChampDiag f 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [FiniteWeightedGraph.laplacianReal_def, Fin.sum_univ_three, G.b_diag, hb01, hb02, hm0]
      simp only [zero_mul, sub_self, add_zero, inv_inv, mul_zero]; ring
    · rw [FiniteWeightedGraph.laplacianReal_def, Fin.sum_univ_three, G.b_diag, hb10, hb12, hm1]
      simp only [inv_one, one_mul, zero_mul, sub_self, add_zero]
    · rw [FiniteWeightedGraph.laplacianReal_def, Fin.sum_univ_three, G.b_diag, hb20, hb21, hm2]
      simp only [zero_mul, sub_self, zero_add, add_zero, inv_inv, one_mul]
  obtain ⟨hg0, hg1, hg2⟩ := hg; obtain ⟨hLG0, hLG1, hLG2⟩ := hLG
  have h01_re : (star u * (G.laplacian f 0 - G.laplacian f 1)).re =
      (10 + 10 * eps) * ‖u‖ ^ 2 + (-1 : ℝ) * (star u * v).re := by rw [hL01, re_star_mul_linear]
  have h12_re : (star v * (G.laplacian f 1 - G.laplacian f 2)).re =
      21 * ‖v‖ ^ 2 + (-10 : ℝ) * (star u * v).re := by
    rw [hL12, re_star_mul_linear, show (star v * u).re = (star u * v).re by
      rw [show star v * u = star (star u * v) by simp [mul_comm], Complex.star_def]
      exact Complex.conj_re _]
  have hG : (G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) 0).re =
        (50 * eps + 50 * eps ^ 2) * ‖u‖ ^ 2 - 5 * eps * (star u * v).re ∧
      (G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) 1).re =
        (50 + 50 * eps) * ‖u‖ ^ 2 - 10 * (star u * v).re + (21 / 2 : ℝ) * ‖v‖ ^ 2 ∧
      (G.carreDuChamp f (G.laplacian (VertexL2.ofFun G f)) 2).re =
        -100 * (star u * v).re + 210 * ‖v‖ ^ 2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [VertexL2.ofFun_coe, G.carreDuChamp_re_eq, Fin.sum_univ_three, G.b_diag, hb01, hb02, hm0]
      simp only [Fin.isValue, zero_mul, zero_add, add_zero, show f 0 - f 1 = u from rfl, h01_re]
      rw [mul_comm (2 : ℝ) eps⁻¹, mul_inv, inv_inv]; ring
    · rw [VertexL2.ofFun_coe, G.carreDuChamp_re_eq, Fin.sum_univ_three, G.b_diag, hb10, hb12, hm1]
      simp only [Fin.isValue, zero_mul, one_mul, mul_one, show f 1 - f 0 = -u by simp [u],
        show G.laplacian f 1 - G.laplacian f 0 = -(G.laplacian f 0 - G.laplacian f 1) by
          rw [neg_sub], star_neg, neg_mul_neg, h01_re, show f 1 - f 2 = v from rfl, h12_re]
      ring
    · rw [VertexL2.ofFun_coe, G.carreDuChamp_re_eq, Fin.sum_univ_three, G.b_diag, hb20, hb21, hm2]
      simp only [Fin.isValue, zero_mul, zero_add, one_mul, show f 2 - f 1 = -v by simp [v],
        show G.laplacian f 2 - G.laplacian f 1 = -(G.laplacian f 1 - G.laplacian f 2) by
          rw [neg_sub], star_neg, neg_mul_neg, h12_re]
      norm_num; ring
  fin_cases x <;> dsimp
  · rw [one_mul, FiniteWeightedGraph.carreDuChamp₂_eq, hG.1, hLG0, hg0, hg1]
    have hq := threePointGraph_re_inner_norm u v (Real.sqrt (5 / 2)) (Real.sqrt (5 / 2)) (135 / 2)
      (by norm_num)
    rw [Real.sq_sqrt (by norm_num), show 2 * Real.sqrt (5 / 2) * Real.sqrt (5 / 2) = 5 by
      rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num] at hq
    linarith [mul_nonneg heps.le hq, show 0 ≤ 25 * eps ^ 2 * ‖u‖ ^ 2 by positivity]
  · rw [one_mul, FiniteWeightedGraph.carreDuChamp₂_eq, hG.2.1, hLG1, hg0, hg1, hg2]
    have hq := threePointGraph_re_inner_norm u v 2 (5 / 2) (27 / 2) (by norm_num)
    linarith [show 0 ≤ 75 * eps * ‖u‖ ^ 2 by positivity, show 0 ≤ 6 * ‖v‖ ^ 2 by positivity]
  · rw [one_mul, FiniteWeightedGraph.carreDuChamp₂_eq, hG.2.2, hLG2, hg1, hg2]
    have hq := threePointGraph_re_inner_norm u v (Real.sqrt 50) (Real.sqrt 50) 0 le_rfl
    rw [Real.sq_sqrt (by norm_num), show 2 * Real.sqrt 50 * Real.sqrt 50 = 100 by
      rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num] at hq
    linarith [show 0 ≤ 55 * ‖v‖ ^ 2 by positivity]

/-! ### Edge involution `J`, vector carré du champ `vecΓ`, and intertwining curvature -/

namespace FiniteWeightedGraph

/-- Conjugate-linear edge involution `(J ξ)(x, y) = -conj(ξ(y, x))` on `EdgeL2 G`. -/
def edgeInvolution (G : FiniteWeightedGraph X) : EdgeL2 G →ₗ⋆[ℂ] EdgeL2 G where
  toFun ξ := ⟨fun e ↦ -star (ξ ⟨(e.1.2, e.1.1), G.b_symm e.1.2 e.1.1 ▸ e.2⟩)⟩
  map_add' ξ η := EdgeL2.ext fun e ↦ by
    simp only [EdgeL2.coe_mk, EdgeL2.add_apply, star_add, neg_add]
  map_smul' c ξ := EdgeL2.ext fun e ↦ by
    change -star (c * ξ ⟨(e.1.2, e.1.1), G.b_symm e.1.2 e.1.1 ▸ e.2⟩) =
      starRingEnd ℂ c * -star (ξ ⟨(e.1.2, e.1.1), G.b_symm e.1.2 e.1.1 ▸ e.2⟩)
    rw [star_mul, Complex.star_def, mul_neg]; exact congrArg Neg.neg (mul_comm _ _)

theorem edgeInvolution_def (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) (e : EdgeSupport G) :
    G.edgeInvolution ξ e = -star (ξ ⟨(e.1.2, e.1.1), G.b_symm e.1.2 e.1.1 ▸ e.2⟩) := rfl
@[simp, grind =] theorem edgeInvolution_apply (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) {x y : X}
    (h : 0 < G.b x y) :
    G.edgeInvolution ξ ⟨(x, y), h⟩ = -star (ξ ⟨(y, x), G.b_symm y x ▸ h⟩) := rfl

@[simp, grind =] theorem edgeInvolution_eval (G : FiniteWeightedGraph X) (ξ : EdgeL2 G)
    (x y : X) : (G.edgeInvolution ξ).eval x y = -star (ξ.eval y x) := by
  by_cases h : 0 < G.b x y
  · rw [EdgeL2.eval_of_pos _ h, EdgeL2.eval_of_pos _ (G.b_symm y x ▸ h), edgeInvolution_apply]
  · rw [EdgeL2.eval_of_not_pos _ h, EdgeL2.eval_of_not_pos _ (by rwa [G.b_symm]), star_zero,
      neg_zero]

@[simp, grind =] theorem edgeInvolution_grad (G : FiniteWeightedGraph X) (f : VertexL2 G) :
    G.edgeInvolution (G.grad f) = G.grad (star f) := by
  refine EdgeL2.ext_eval fun x y ↦ ?_; rw [edgeInvolution_eval]
  by_cases h : 0 < G.b x y
  · rw [G.grad_eval_of_pos _ (G.b_symm y x ▸ h), G.grad_eval_of_pos _ h, star_sub]; simp
  · rw [EdgeL2.eval_of_not_pos _ (by rwa [G.b_symm]), EdgeL2.eval_of_not_pos _ h, star_zero,
      neg_zero]

@[simp, grind =] theorem edgeInvolution_involutive (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) :
    G.edgeInvolution (G.edgeInvolution ξ) = ξ := EdgeL2.ext_eval fun x y ↦ by simp

theorem edgeInvolution_antiunitary (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G) :
    ⟪G.edgeInvolution ξ, G.edgeInvolution η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  rw [EdgeL2.inner_eq, EdgeL2.inner_eq]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [edgeInvolution_eval, edgeInvolution_eval, star_neg, star_star, neg_mul_neg, G.b_symm y x]
  ring

theorem edgeInvolution_edgeMul_tensorFun_one (G : FiniteWeightedGraph X) (f : X → ℂ)
    (ξ : EdgeL2 G) :
    G.edgeInvolution (G.edgeMul (tensorFun f 1) ξ) =
      G.edgeMul (tensorFun 1 (fun x ↦ star (f x))) (G.edgeInvolution ξ) :=
  EdgeL2.ext_eval fun x y ↦ by simp [star_mul, mul_comm]

/-- Bilinear `vecΓ(ξ, η)(x) = (1 / (2 m(x))) ∑ y, b(x, y) conj(ξ(x, y)) η(x, y)`. -/
noncomputable def vecCarreDuChamp (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G) (x : X) : ℂ :=
  (2 * G.m x : ℂ)⁻¹ * ∑ y : X, (G.b x y : ℂ) * star (ξ.eval x y) * η.eval x y
theorem vecCarreDuChamp_def (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G) (x : X) :
    G.vecCarreDuChamp ξ η x =
      (2 * G.m x : ℂ)⁻¹ * ∑ y : X, (G.b x y : ℂ) * star (ξ.eval x y) * η.eval x y := rfl

/-- Diagonal real-valued `vecΓ(ξ)(x) = (1 / (2 m(x))) ∑ y, b(x, y) ‖ξ(x, y)‖²`. -/
noncomputable def vecCarreDuChampDiag (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) (x : X) : ℝ :=
  (2 * G.m x)⁻¹ * ∑ y : X, G.b x y * ‖ξ.eval x y‖ ^ 2
theorem vecCarreDuChampDiag_def (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) (x : X) :
    G.vecCarreDuChampDiag ξ x = (2 * G.m x)⁻¹ * ∑ y : X, G.b x y * ‖ξ.eval x y‖ ^ 2 := rfl
theorem vecCarreDuChampDiag_nonneg (G : FiniteWeightedGraph X) (ξ : EdgeL2 G) (x : X) :
    0 ≤ G.vecCarreDuChampDiag ξ x :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (G.m_nonneg x)))
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg (G.b_nonneg x y) (sq_nonneg _))

@[simp, grind =] theorem ofReal_vecCarreDuChampDiag (G : FiniteWeightedGraph X) (ξ : EdgeL2 G)
    (x : X) : (G.vecCarreDuChampDiag ξ x : ℂ) = G.vecCarreDuChamp ξ ξ x := by
  rw [vecCarreDuChampDiag_def, vecCarreDuChamp_def]; push_cast; congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_assoc, star_mul_self_complex]

@[simp, grind =] theorem vecCarreDuChamp_grad (G : FiniteWeightedGraph X) (f g : VertexL2 G) :
    G.vecCarreDuChamp (G.grad f) (G.grad g) = G.carreDuChamp f g := by
  ext x; rw [vecCarreDuChamp_def, carreDuChamp_eq]; congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : 0 < G.b x y
  · rw [G.grad_eval_of_pos f h, G.grad_eval_of_pos g h]
  · simp [G.b_eq_zero_of_not_pos h]

@[simp, grind =] theorem vecCarreDuChampDiag_grad (G : FiniteWeightedGraph X) (f : VertexL2 G) :
    G.vecCarreDuChampDiag (G.grad f) = G.carreDuChampDiag f := by
  ext x; rw [← Complex.ofReal_inj, ofReal_vecCarreDuChampDiag, ofReal_carreDuChampDiag,
    vecCarreDuChamp_grad]

/-- Adjoint duality for `vecΓ`: `⟨f, vecΓ(ξ, η)⟩_m = ⟨(f ⊗ 1) ξ, η⟩_{b/2}`. -/
theorem inner_vecCarreDuChamp (G : FiniteWeightedGraph X) (f : VertexL2 G) (ξ η : EdgeL2 G) :
    ⟪f, VertexL2.ofFun G (G.vecCarreDuChamp ξ η)⟫_ℂ =
      ⟪G.edgeMul (tensorFun (⇑f) 1) ξ, η⟫_ℂ := by
  rw [VertexL2.inner_eq, EdgeL2.inner_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [VertexL2.ofFun_apply, vecCarreDuChamp_def]
  have hm : (G.m x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.m_ne_zero x)
  rw [show star (f x) * ((2 * G.m x : ℂ)⁻¹ *
        ∑ y : X, (G.b x y : ℂ) * star (ξ.eval x y) * η.eval x y) * (G.m x : ℂ) =
      (2 : ℂ)⁻¹ * ((∑ y : X, (G.b x y : ℂ) * star (ξ.eval x y) * η.eval x y) * star (f x)) by
        field_simp [hm],
    show (∑ y : X, (G.b x y : ℂ) * star (ξ.eval x y) * η.eval x y) * star (f x) =
      ∑ y : X, 2 * ((1 / 2 : ℂ) *
        (star ((G.edgeMul (tensorFun (⇑f) 1) ξ).eval x y) * η.eval x y * (G.b x y : ℂ))) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [edgeMul_eval, tensorFun_apply, Pi.one_apply, mul_one, star_mul]; ring,
    Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring

theorem inner_ofReal_vecCarreDuChampDiag (G : FiniteWeightedGraph X) (ρ : X → ℝ) (ξ : EdgeL2 G) :
    ⟪VertexL2.ofReal G ρ, VertexL2.ofReal G (G.vecCarreDuChampDiag ξ)⟫_ℂ =
      ⟪ξ, G.edgeMul (tensorFun (fun x ↦ (ρ x : ℂ)) 1) ξ⟫_ℂ := by
  rw [show VertexL2.ofReal G (G.vecCarreDuChampDiag ξ) = VertexL2.ofFun G (G.vecCarreDuChamp ξ ξ)
    from VertexL2.ext fun x ↦ G.ofReal_vecCarreDuChampDiag ξ x, inner_vecCarreDuChamp,
    EdgeL2.inner_eq, EdgeL2.inner_eq]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [edgeMul_eval, tensorFun_apply, VertexL2.ofReal_apply, Pi.one_apply, mul_one,
    star_mul, Complex.star_def, Complex.conj_ofReal]; ring

theorem inner_edgeMul_one_tensorFun_eq_edgeInvolution (G : FiniteWeightedGraph X)
    (ρ : X → ℝ) (ξ : EdgeL2 G) :
    ⟪ξ, G.edgeMul (tensorFun 1 (fun x ↦ (ρ x : ℂ))) ξ⟫_ℂ =
      ⟪G.edgeInvolution ξ, G.edgeMul (tensorFun (fun x ↦ (ρ x : ℂ)) 1) (G.edgeInvolution ξ)⟫_ℂ := by
  rw [EdgeL2.inner_eq, EdgeL2.inner_eq]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [edgeMul_eval, tensorFun_apply, Pi.one_apply, one_mul, mul_one, edgeInvolution_eval,
    star_neg, star_star, G.b_symm y x]; ring

/-- A finite weighted graph `(X, b, m)` has intertwining curvature lower bound `K` if there exists
a strongly continuous semigroup `(vecP_t)_{t ≥ 0}` on `EdgeL2 G` intertwining `∂`, commuting with
`J`, and satisfying `vecΓ(vecP_t ξ) ≤ exp(-2 K t) P_t vecΓ(ξ)` for all `ξ ∈ EdgeL2 G` and
`t ≥ 0`. -/
def HasIntertwiningCurvature (G : FiniteWeightedGraph X) (K : ℝ) : Prop :=
  ∃ Pvec : ℝ → (EdgeL2 G →L[ℂ] EdgeL2 G), Pvec 0 = ContinuousLinearMap.id ℂ (EdgeL2 G) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Pvec (s + t) = (Pvec s).comp (Pvec t)) ∧
    (∀ ξ : EdgeL2 G, ContinuousOn (fun t ↦ Pvec t ξ) (Set.Ici 0)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ f : VertexL2 G, G.grad (G.heatSemigroup t f) = Pvec t (G.grad f)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ ξ : EdgeL2 G, Pvec t (G.edgeInvolution ξ) = G.edgeInvolution (Pvec t ξ)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ (ξ : EdgeL2 G) (x : X), G.vecCarreDuChampDiag (Pvec t ξ) x ≤
      Real.exp (-2 * K * t) * G.heatSemigroupReal t (G.vecCarreDuChampDiag ξ) x)

theorem hasIntertwiningCurvature_def (G : FiniteWeightedGraph X) (K : ℝ) :
    G.HasIntertwiningCurvature K = ∃ Pvec : ℝ → (EdgeL2 G →L[ℂ] EdgeL2 G),
      Pvec 0 = ContinuousLinearMap.id ℂ (EdgeL2 G) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Pvec (s + t) = (Pvec s).comp (Pvec t)) ∧
      (∀ ξ : EdgeL2 G, ContinuousOn (fun t ↦ Pvec t ξ) (Set.Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ f : VertexL2 G, G.grad (G.heatSemigroup t f) = Pvec t (G.grad f)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ ξ : EdgeL2 G,
        Pvec t (G.edgeInvolution ξ) = G.edgeInvolution (Pvec t ξ)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ (ξ : EdgeL2 G) (x : X), G.vecCarreDuChampDiag (Pvec t ξ) x ≤
        Real.exp (-2 * K * t) * G.heatSemigroupReal t (G.vecCarreDuChampDiag ξ) x) := rfl

theorem HasIntertwiningCurvature.bakryEmery {G : FiniteWeightedGraph X} {K : ℝ}
    (hK : G.HasIntertwiningCurvature K) :
    ∀ (f : VertexL2 G) (t : ℝ), 0 ≤ t → ∀ x : X, G.carreDuChampDiag (G.heatSemigroup t f) x ≤
      Real.exp (-2 * K * t) * G.heatSemigroupReal t (G.carreDuChampDiag f) x := by
  obtain ⟨Pvec, -, -, -, hinter, -, hvec⟩ := hK; intro f t ht x
  simpa [← hinter t ht f, G.vecCarreDuChampDiag_grad] using hvec t ht (G.grad f) x

theorem HasIntertwiningCurvature.bakryEmery_gamma2 {G : FiniteWeightedGraph X} {K : ℝ}
    (hK : G.HasIntertwiningCurvature K) :
    ∀ (f : VertexL2 G) (x : X), K * G.carreDuChampDiag f x ≤ G.carreDuChamp₂ f x :=
  (G.bakryEmery_semigroup_iff_gamma2 K).mp hK.bakryEmery

end FiniteWeightedGraph

end GraphCurvature

end WeightedGraphCurvature

end Papers.arxiv_2401_05179
