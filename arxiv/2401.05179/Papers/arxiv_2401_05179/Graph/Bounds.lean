module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.OperatorMean.Basic
public import Papers.arxiv_2401_05179.Graph.Intertwining

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Operator-Mean Gradient Estimates, Vector `Γ₂` Criterion, and Complete Graphs

Main results on intertwining curvature bounds for finite weighted graphs `(X, b, m)`:
1. Intertwining curvature lower bound `K` implies the gradient estimate `GE_Λ(K, ∞)` for every
   operator mean function `Λ` (and in particular for the extended logarithmic mean
   `Real.logMeanExt`), proved via Donoghue's quadratic interpolation theorem on `EdgeL2 G`.
2. Equivalence between `HasIntertwiningCurvature K` and the existence of an intertwining `J`-real
   vector Laplacian `Lvec` satisfying the pointwise `vecΓ₂` inequality `vecΓ₂(ξ) ≥ K vecΓ(ξ)`.
3. Complete weighted graphs `completeWeightedGraph`: Laplacian formula `L f(x) = f(x) - ⟨1, f⟩_m`,
   reduction of intertwining curvature to Bakry–Émery curvature for `K ≥ 1 / 2`, explicit sharp
   intertwining curvature bound `1 / 2 + inf_x m(x)` (giving `1 / 2 + 1 / n` for uniform weights on
   `Fin n`), and optimality when `2 ≤ Fintype.card X`.

## Main declarations

* `WeightedGraphCurvature.FiniteWeightedGraph.HasIntertwiningCurvature.satisfiesGradEst`,
  `WeightedGraphCurvature.FiniteWeightedGraph.HasIntertwiningCurvature.satisfiesGradEst_logMeanExt`,
  `WeightedGraphCurvature.FiniteWeightedGraph.basis_edgeMul_grad_basis_apply_self_other`,
  `WeightedGraphCurvature.FiniteWeightedGraph.basis_edgeMul_grad_basis_apply_other_self`,
  `WeightedGraphCurvature.FiniteWeightedGraph.basis_edgeMul_grad_basis_notMem_range`
* `WeightedGraphCurvature.FiniteWeightedGraph.vecCarreDuChamp₂`,
  `WeightedGraphCurvature.FiniteWeightedGraph.vecCarreDuChamp₂_eq`,
  `WeightedGraphCurvature.FiniteWeightedGraph.hasIntertwiningCurvature_iff_exists_vecLaplacian`
* `WeightedGraphCurvature.completeWeightedGraph`,
  `WeightedGraphCurvature.laplacian_completeWeightedGraph`,
  `WeightedGraphCurvature.completeWeightedGraph_gamma2_ge_half_gamma`,
  `WeightedGraphCurvature.completeWeightedGraph_hasIntertwiningCurvature_of_bakryEmery`,
  `WeightedGraphCurvature.completeWeightedGraph_bakryEmery_iff`,
  `WeightedGraphCurvature.completeWeightedGraph_hasIntertwiningCurvature`,
  `WeightedGraphCurvature.uniformCompleteWeightedGraph`,
  `WeightedGraphCurvature.uniformCompleteWeightedGraph_hasIntertwiningCurvature`,
  `WeightedGraphCurvature.completeWeightedGraph_bakryEmery_le`,
  `WeightedGraphCurvature.completeWeightedGraph_intertwiningCurvature_le`

## Source correspondence

* `Draft_2024_01_09_f.tex` (arXiv:2401.05179v1, Section
  `\label{sec:graphs}`, lines 368–482):
  - `\label{thm:intertwining_GE_graphs}`: `HasIntertwiningCurvature.satisfiesGradEst`,
    `HasIntertwiningCurvature.satisfiesGradEst_logMeanExt`.
  - Remark (lines 401–403): `basis_edgeMul_grad_basis_apply_self_other`,
    `basis_edgeMul_grad_basis_apply_other_self`, `basis_edgeMul_grad_basis_notMem_range`.
  - `\label{prop:Gamma_2_intertwining}`: `vecCarreDuChamp₂`,
    `hasIntertwiningCurvature_iff_exists_vecLaplacian`.
  - `\label{ex:complete_graph}`: `completeWeightedGraph`, `laplacian_completeWeightedGraph`,
    `completeWeightedGraph_gamma2_ge_half_gamma`,
    `completeWeightedGraph_hasIntertwiningCurvature_of_bakryEmery`,
    `completeWeightedGraph_bakryEmery_iff`, `completeWeightedGraph_hasIntertwiningCurvature`,
    `uniformCompleteWeightedGraph_hasIntertwiningCurvature`,
    `completeWeightedGraph_bakryEmery_le`, `completeWeightedGraph_intertwiningCurvature_le`.

## Formalization notes

* In `Draft_2024_01_09_f.tex` line 408, the commutation
  condition is printed with a scalar `L` on the right (`\vec L \mathcal{J} = \mathcal{J} L`);
  the intended operator on edge fields (used in Remark line 419 and line 516) is
  `\vec L \mathcal{J} = \mathcal{J} \vec L`.
* In `Draft_2024_01_09_f.tex` line 428, `b(x, y) = m(x) m(y)` is
  written for all `x, y`, whereas the standing graph convention (line 228) sets `b(x, x) = 0`;
  `completeWeightedGraph` sets `b(x, x) = 0`, under which `L f(x) = f(x) - ⟨1, f⟩_m` and all
  subsequent identities hold identically.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2401_05179
namespace WeightedGraphCurvature
section IntertwiningAndGradEst

variable {X : Type*} [Fintype X]

namespace FiniteWeightedGraph

private lemma sum_edgeSupport_b_mul (G : FiniteWeightedGraph X) (w : X → X → ℝ) (ξ : EdgeL2 G) :
    (∑ e : EdgeSupport G, (1 / 2 : ℝ) * G.b e.1.1 e.1.2 * w e.1.1 e.1.2 * ‖ξ e‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, G.b x y * w x y * ‖ξ.eval x y‖ ^ 2 := by
  classical
  let g : X × X → ℝ := fun p ↦ (1 / 2 : ℝ) * G.b p.1 p.2 * w p.1 p.2 * ‖ξ.eval p.1 p.2‖ ^ 2
  have h1 : (∑ e : EdgeSupport G, (1 / 2 : ℝ) * G.b e.1.1 e.1.2 * w e.1.1 e.1.2 * ‖ξ e‖ ^ 2) =
      ∑ e : {p : X × X // 0 < G.b p.1 p.2}, g e.1 :=
    Finset.sum_congr rfl fun ⟨⟨x, y⟩, hxy⟩ _ ↦ by dsimp only [g]; rw [EdgeL2.eval_of_pos ξ hxy]
  have h2 : (∑ e : {p : X × X // ¬ 0 < G.b p.1 p.2}, g e.1) = 0 :=
    Finset.sum_eq_zero fun ⟨⟨_, _⟩, hnot⟩ _ ↦ by simp [g, G.b_eq_zero_of_not_pos hnot]
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun p : X × X ↦ 0 < G.b p.1 p.2) g
  rw [h2, add_zero] at hsplit
  rw [h1, hsplit, ← Fintype.sum_prod_type (fun p : X × X ↦
    G.b p.1 p.2 * w p.1 p.2 * ‖ξ.eval p.1 p.2‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [g]; ring

/-- An intertwining curvature lower bound `K` on a finite weighted graph `G` implies the gradient
estimate `GE_Λ(K, ∞)` for every Kubo–Ando operator mean function `Λ`. -/
theorem HasIntertwiningCurvature.satisfiesGradEst {G : FiniteWeightedGraph X} {K : ℝ}
    (hK : G.HasIntertwiningCurvature K) {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ) :
    G.SatisfiesGradEst Λ K := by
  classical
  obtain ⟨Pvec, -, -, -, hinter, hJ, hvec⟩ := hK
  intro f ρ hρ t ht
  let Pρ : X → ℝ := G.heatSemigroupReal t ρ
  have hPρ : ∀ x, 0 ≤ Pρ x := fun x ↦ G.heatSemigroupReal_nonneg ht hρ x
  let a₁ : EdgeSupport G → ℝ := fun e ↦ (1 / 2 : ℝ) * G.b e.1.1 e.1.2 * Pρ e.1.1
  let b₁ : EdgeSupport G → ℝ := fun e ↦ (1 / 2 : ℝ) * G.b e.1.1 e.1.2 * Pρ e.1.2
  let a₂ : EdgeSupport G → ℝ := fun e ↦ (1 / 2 : ℝ) * G.b e.1.1 e.1.2 * ρ e.1.1
  let b₂ : EdgeSupport G → ℝ := fun e ↦ (1 / 2 : ℝ) * G.b e.1.1 e.1.2 * ρ e.1.2
  have hw_nn : ∀ (σ : X → ℝ), (∀ x, 0 ≤ σ x) → ∀ e : EdgeSupport G,
      0 ≤ (1 / 2 : ℝ) * G.b e.1.1 e.1.2 * σ e.1.1 ∧
        0 ≤ (1 / 2 : ℝ) * G.b e.1.1 e.1.2 * σ e.1.2 := fun σ hσ e ↦
    ⟨mul_nonneg (mul_nonneg (by positivity) e.2.le) (hσ e.1.1),
      mul_nonneg (mul_nonneg (by positivity) e.2.le) (hσ e.1.2)⟩
  let T : (EdgeSupport G → ℂ) →ₗ[ℂ] (EdgeSupport G → ℂ) :=
    { toFun := fun u e ↦ Pvec t ⟨u⟩ e
      map_add' := fun u v ↦ funext fun e ↦ by
        change Pvec t (⟨u⟩ + ⟨v⟩) e = Pvec t ⟨u⟩ e + Pvec t ⟨v⟩ e; rw [map_add, EdgeL2.add_apply]
      map_smul' := fun c u ↦ funext fun e ↦ by
        change Pvec t (c • ⟨u⟩) e = c * Pvec t ⟨u⟩ e; rw [map_smul, EdgeL2.smul_apply] }
  have hleft : ∀ ξ : EdgeL2 G,
      (⟪Pvec t ξ, G.edgeMul (tensorFun (fun x ↦ (ρ x : ℂ)) 1) (Pvec t ξ)⟫_ℂ).re ≤
        Real.exp (-2 * K * t) *
          (⟪ξ, G.edgeMul (tensorFun (fun x ↦ (Pρ x : ℂ)) 1) ξ⟫_ℂ).re := fun ξ ↦ by
    rw [← G.inner_ofReal_vecCarreDuChampDiag ρ (Pvec t ξ),
      ← G.inner_ofReal_vecCarreDuChampDiag Pρ ξ, VertexL2.inner_ofReal, VertexL2.inner_ofReal,
      Complex.ofReal_re, Complex.ofReal_re,
      ← G.vertexInner_ofReal_heatSemigroupReal t ρ (G.vecCarreDuChampDiag ξ), Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hvec t ht ξ x) (mul_nonneg (hρ x) (G.m_nonneg x))
    linarith [show ρ x * G.vecCarreDuChampDiag (Pvec t ξ) x * G.m x =
        ρ x * G.m x * G.vecCarreDuChampDiag (Pvec t ξ) x by ring,
      show Real.exp (-2 * K * t) * (ρ x * G.heatSemigroupReal t (G.vecCarreDuChampDiag ξ) x *
          G.m x) = ρ x * G.m x * (Real.exp (-2 * K * t) *
          G.heatSemigroupReal t (G.vecCarreDuChampDiag ξ) x) by ring]
  have htf_l : ∀ σ : X → ℝ, tensorFun (fun x ↦ (σ x : ℂ)) 1 = fun e ↦ ((σ e.1 : ℝ) : ℂ) :=
    fun _ ↦ funext fun ⟨_, _⟩ ↦ by simp
  have htf_r : ∀ σ : X → ℝ, tensorFun 1 (fun x ↦ (σ x : ℂ)) = fun e ↦ ((σ e.2 : ℝ) : ℂ) :=
    fun _ ↦ funext fun ⟨_, _⟩ ↦ by simp
  have hAT : ∀ u : EdgeSupport G → ℂ,
      ∑ e, a₂ e * ‖T u e‖ ^ 2 ≤ Real.exp (-2 * K * t) * ∑ e, a₁ e * ‖u e‖ ^ 2 := fun u ↦ by
    have hl := hleft ⟨u⟩
    rwa [htf_l ρ, htf_l Pρ, G.inner_edgeMul_real_re, G.inner_edgeMul_real_re,
      ← G.sum_edgeSupport_b_mul (fun x _ ↦ ρ x) (Pvec t ⟨u⟩),
      ← G.sum_edgeSupport_b_mul (fun x _ ↦ Pρ x) ⟨u⟩] at hl
  have hBT : ∀ u : EdgeSupport G → ℂ,
      ∑ e, b₂ e * ‖T u e‖ ^ 2 ≤ Real.exp (-2 * K * t) * ∑ e, b₁ e * ‖u e‖ ^ 2 := fun u ↦ by
    have hr : (⟪Pvec t ⟨u⟩, G.edgeMul (tensorFun 1 (fun x ↦ (ρ x : ℂ))) (Pvec t ⟨u⟩)⟫_ℂ).re ≤
        Real.exp (-2 * K * t) *
          (⟪(⟨u⟩ : EdgeL2 G), G.edgeMul (tensorFun 1 (fun x ↦ (Pρ x : ℂ))) ⟨u⟩⟫_ℂ).re := by
      rw [G.inner_edgeMul_one_tensorFun_eq_edgeInvolution ρ (Pvec t ⟨u⟩),
        G.inner_edgeMul_one_tensorFun_eq_edgeInvolution Pρ ⟨u⟩, ← hJ t ht ⟨u⟩]
      exact hleft (G.edgeInvolution ⟨u⟩)
    rwa [htf_r ρ, htf_r Pρ, G.inner_edgeMul_real_re, G.inner_edgeMul_real_re,
      ← G.sum_edgeSupport_b_mul (fun _ y ↦ ρ y) (Pvec t ⟨u⟩),
      ← G.sum_edgeSupport_b_mul (fun _ y ↦ Pρ y) ⟨u⟩] at hr
  have hinterp := hΛ.donoghue_interpolation_linearMap (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    (fun e ↦ (hw_nn Pρ hPρ e).1) (fun e ↦ (hw_nn Pρ hPρ e).2)
    (fun e ↦ (hw_nn ρ hρ e).1) (fun e ↦ (hw_nn ρ hρ e).2) T (Real.exp_pos _).le hAT hBT
    (⇑(G.grad f))
  have hhom₂ : ∀ e : EdgeSupport G,
      Λ (a₂ e) (b₂ e) = (1 / 2 : ℝ) * G.b e.1.1 e.1.2 * Λ (ρ e.1.1) (ρ e.1.2) := fun e ↦
    hΛ.homog (mul_nonneg (by positivity) e.2.le) (hρ e.1.1) (hρ e.1.2)
  have hhom₁ : ∀ e : EdgeSupport G,
      Λ (a₁ e) (b₁ e) = (1 / 2 : ℝ) * G.b e.1.1 e.1.2 * Λ (Pρ e.1.1) (Pρ e.1.2) := fun e ↦
    hΛ.homog (mul_nonneg (by positivity) e.2.le) (hPρ e.1.1) (hPρ e.1.2)
  have hgrad_eq : ∀ e : EdgeSupport G, T (⇑(G.grad f)) e = G.grad (G.heatSemigroup t f) e :=
    fun e ↦ DFunLike.congr_fun (hinter t ht f).symm e
  simp_rw [hhom₂, hhom₁, hgrad_eq] at hinterp
  rwa [G.sum_edgeSupport_b_mul (fun x y ↦ Λ (ρ x) (ρ y)) (G.grad (G.heatSemigroup t f)),
    G.sum_edgeSupport_b_mul (fun x y ↦ Λ (Pρ x) (Pρ y)) (G.grad f),
    ← G.inner_edgeMul_real_re (fun e ↦ Λ (ρ e.1) (ρ e.2)),
    ← G.inner_edgeMul_real_re (fun e ↦ Λ (Pρ e.1) (Pρ e.2))] at hinterp

/-- An intertwining curvature lower bound `K` implies the entropic gradient estimate
`GE_Λ(K, ∞)` with respect to the extended logarithmic mean `Real.logMeanExt`. -/
theorem HasIntertwiningCurvature.satisfiesGradEst_logMeanExt {G : FiniteWeightedGraph X} {K : ℝ}
    (hK : G.HasIntertwiningCurvature K) : G.SatisfiesGradEst Real.logMeanExt K :=
  hK.satisfiesGradEst Matrix.isOperatorMean_logMeanExt

/-- For `b(x, y) > 0`, `(1_x ⊗ 1) ∂(1_x)` evaluates to `1` at `(x, y)`. -/
theorem basis_edgeMul_grad_basis_apply_self_other (G : FiniteWeightedGraph X) {x y : X}
    (hb : 0 < G.b x y) :
    G.edgeMul (tensorFun (VertexL2.basis G x) 1) (G.grad (VertexL2.basis G x))
      ⟨(x, y), hb⟩ = 1 := by
  have hne : y ≠ x := by
    rintro rfl
    exact hb.ne' (G.b_diag y)
  rw [G.edgeMul_apply, tensorFun_apply, Pi.one_apply, VertexL2.basis_apply_self, mul_one,
    G.grad_apply, VertexL2.basis_apply_self, VertexL2.basis_apply_ne G hne, sub_zero, one_mul]

/-- For `b(y, x) > 0`, `(1_x ⊗ 1) ∂(1_x)` evaluates to `0` at `(y, x)`. -/
theorem basis_edgeMul_grad_basis_apply_other_self (G : FiniteWeightedGraph X) {x y : X}
    (hb' : 0 < G.b y x) :
    G.edgeMul (tensorFun (VertexL2.basis G x) 1) (G.grad (VertexL2.basis G x))
      ⟨(y, x), hb'⟩ = 0 := by
  have hne : y ≠ x := by
    rintro rfl
    exact hb'.ne' (G.b_diag y)
  rw [G.edgeMul_apply, tensorFun_apply, Pi.one_apply, VertexL2.basis_apply_ne G hne, zero_mul,
    zero_mul]

/-- For `b(x, y) > 0`, `(1_x ⊗ 1) ∂(1_x)` does not lie in the range of `∂`. -/
theorem basis_edgeMul_grad_basis_notMem_range (G : FiniteWeightedGraph X) {x y : X}
    (hb : 0 < G.b x y) :
    G.edgeMul (tensorFun (VertexL2.basis G x) 1) (G.grad (VertexL2.basis G x)) ∉
      LinearMap.range G.grad := by
  rintro ⟨f, hf⟩
  have hb' : 0 < G.b y x := G.b_symm y x ▸ hb
  have h1 := DFunLike.congr_fun hf ⟨(x, y), hb⟩
  have h2 := DFunLike.congr_fun hf ⟨(y, x), hb'⟩
  rw [G.grad_apply, G.basis_edgeMul_grad_basis_apply_self_other hb] at h1
  rw [G.grad_apply, G.basis_edgeMul_grad_basis_apply_other_self hb'] at h2
  have hsum : (1 : ℂ) = 0 := by
    calc (1 : ℂ) = 1 + 0 := (add_zero 1).symm
      _ = (f x - f y) + (f y - f x) := by rw [h1, h2]
      _ = 0 := by ring
  exact one_ne_zero hsum

/-! ### Vector `Γ₂` criterion for intertwining curvature -/

/-- The vector iterated carré du champ
`vecΓ₂(Lvec, ξ)(x) = Re ((1 / 2) (vecΓ(Lvec ξ, ξ) + vecΓ(ξ, Lvec ξ) - L (vecΓ(ξ))))(x)`. -/
noncomputable def vecCarreDuChamp₂ (G : FiniteWeightedGraph X) (Lvec : EdgeL2 G →ₗ[ℂ] EdgeL2 G)
    (ξ : EdgeL2 G) (x : X) : ℝ :=
  ((1 / 2 : ℂ) * (G.vecCarreDuChamp (Lvec ξ) ξ x + G.vecCarreDuChamp ξ (Lvec ξ) x -
    G.laplacian (VertexL2.ofFun G (G.vecCarreDuChamp ξ ξ)) x)).re
theorem vecCarreDuChamp₂_def (G : FiniteWeightedGraph X) (Lvec : EdgeL2 G →ₗ[ℂ] EdgeL2 G)
    (ξ : EdgeL2 G) (x : X) :
    G.vecCarreDuChamp₂ Lvec ξ x =
      ((1 / 2 : ℂ) * (G.vecCarreDuChamp (Lvec ξ) ξ x + G.vecCarreDuChamp ξ (Lvec ξ) x -
        G.laplacian (VertexL2.ofFun G (G.vecCarreDuChamp ξ ξ)) x)).re := rfl
private lemma vecCarreDuChamp_conj_symm (G : FiniteWeightedGraph X) (ξ η : EdgeL2 G) (x : X) :
    G.vecCarreDuChamp η ξ x = star (G.vecCarreDuChamp ξ η x) := by
  rw [vecCarreDuChamp_def, vecCarreDuChamp_def, Complex.star_def, map_mul, map_inv₀, map_mul,
    map_ofNat, Complex.conj_ofReal, map_sum]; congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
/-- Real-part identity `vecΓ₂(Lvec, ξ)(x) = Re(vecΓ(ξ, Lvec ξ)(x)) - (1 / 2) L_ℝ(vecΓ(ξ))(x)`. -/
theorem vecCarreDuChamp₂_eq (G : FiniteWeightedGraph X) (Lvec : EdgeL2 G →ₗ[ℂ] EdgeL2 G)
    (ξ : EdgeL2 G) (x : X) :
    G.vecCarreDuChamp₂ Lvec ξ x =
      (G.vecCarreDuChamp ξ (Lvec ξ) x).re -
        (1 / 2 : ℝ) * G.laplacianReal (G.vecCarreDuChampDiag ξ) x := by
  have hdiag : VertexL2.ofFun G (G.vecCarreDuChamp ξ ξ) =
      VertexL2.ofReal G (G.vecCarreDuChampDiag ξ) :=
    VertexL2.ext fun y ↦ (G.ofReal_vecCarreDuChampDiag ξ y).symm
  rw [vecCarreDuChamp₂_def, G.vecCarreDuChamp_conj_symm ξ (Lvec ξ) x, hdiag,
    ← G.ofReal_laplacianReal, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re,
    VertexL2.ofReal_apply, Complex.ofReal_re]
  ring
@[simp, grind =] theorem vecCarreDuChamp₂_grad (G : FiniteWeightedGraph X)
    {Lvec : EdgeL2 G →ₗ[ℂ] EdgeL2 G} (hinter : Lvec.comp G.grad = G.grad.comp G.laplacian)
    (f : VertexL2 G) (x : X) :
    G.vecCarreDuChamp₂ Lvec (G.grad f) x = G.carreDuChamp₂ f x := by
  have hLf : Lvec (G.grad f) = G.grad (G.laplacian f) := LinearMap.congr_fun hinter f
  rw [vecCarreDuChamp₂_eq, carreDuChamp₂_eq, hLf, G.vecCarreDuChamp_grad,
    G.vecCarreDuChampDiag_grad, VertexL2.ofFun_coe]

private lemma exists_neg_generator_of_semigroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] {P : ℝ → (E →L[ℂ] E)}
    (hP0 : P 0 = ContinuousLinearMap.id ℂ E)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = (P s).comp (P t))
    (hcont : ∀ ξ : E, ContinuousOn (fun t ↦ P t ξ) (Set.Ici 0)) :
    ∃ L : E →ₗ[ℂ] E, ∀ ξ : E, HasDerivWithinAt (fun t ↦ P t ξ) (-(L ξ)) (Set.Ici 0) 0 := by
  let b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E := Module.finBasis ℂ E
  have hP_cont : ContinuousOn P (Set.Ici 0) := by
    let Φ : (Fin (Module.finrank ℂ E) → E) →ₗ[ℂ] (E →L[ℂ] E) :=
      { toFun := fun v ↦ (b.constr ℂ v).toContinuousLinearMap
        map_add' := fun u v ↦ ContinuousLinearMap.ext fun ξ ↦ by
          change b.constr ℂ (u + v) ξ = b.constr ℂ u ξ + b.constr ℂ v ξ
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun c u ↦ ContinuousLinearMap.ext fun ξ ↦ by
          change b.constr ℂ (c • u) ξ = c • b.constr ℂ u ξ
          rw [map_smul, LinearMap.smul_apply] }
    refine (Φ.continuous_of_finiteDimensional.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ hcont (b i))).congr fun t _ ↦
      ContinuousLinearMap.coe_injective
        (b.ext fun i ↦ (b.constr_basis ℂ (fun j ↦ P t (b j)) i).symm)
  let Q : ℝ → (E →L[ℂ] E) := fun t ↦ P (max t 0)
  have hQ_eq : ∀ {t : ℝ}, 0 ≤ t → Q t = P t := fun ht ↦ congrArg P (max_eq_left ht)
  have hQ0 : Q 0 = 1 := by rw [hQ_eq le_rfl, hP0]; rfl
  have hQ_cont : Continuous Q :=
    hP_cont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp (hQ_cont.continuousAt (x := 0)) (1 / 2 : ℝ)
    (by norm_num)
  let δ₀ : ℝ := δ / 2; have hδ₀ : 0 < δ₀ := half_pos hδ
  let J : E →L[ℂ] E := ∫ s in (0 : ℝ)..δ₀, Q s
  have hnorm_sub : ‖(1 : E →L[ℂ] E) - δ₀⁻¹ • J‖ < 1 := by
    have h1 : (1 : E →L[ℂ] E) - δ₀⁻¹ • J = δ₀⁻¹ • ∫ s in (0 : ℝ)..δ₀, (1 - Q s) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hQ_cont.intervalIntegrable 0 δ₀), intervalIntegral.integral_const, sub_zero, smul_sub,
        smul_smul, inv_mul_cancel₀ hδ₀.ne', one_smul]
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ₀.le)]
    have hbound : ‖∫ s in (0 : ℝ)..δ₀, ((1 : E →L[ℂ] E) - Q s)‖ ≤ (1 / 2 : ℝ) * |δ₀ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le hδ₀.le] at hs
      have hqs := hdist (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        linarith [hs.2, show δ₀ = δ / 2 from rfl] : dist s 0 < δ)
      rw [dist_eq_norm, hQ0, norm_sub_rev] at hqs; exact hqs.le
    rw [sub_zero, abs_of_pos hδ₀] at hbound
    exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hδ₀.le)).trans_lt
      (by field_simp [hδ₀.ne']; norm_num)
  have hJ_unit : IsUnit J := by
    have hu : IsUnit (δ₀⁻¹ • J) := by
      simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hnorm_sub
    have hδ_unit : IsUnit (δ₀ • (1 : E →L[ℂ] E)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Ne.isUnit hδ₀.ne').map (algebraMap ℝ (E →L[ℂ] E))
    have hmul : (δ₀ • (1 : E →L[ℂ] E)) * (δ₀⁻¹ • J) = J := by
      rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hδ₀.ne', one_smul]
    exact hmul ▸ hδ_unit.mul hu
  obtain ⟨uJ, huJ⟩ := hJ_unit
  let Jinv : E →L[ℂ] E := ↑(uJ⁻¹)
  have hJ_mul_inv : J * Jinv = 1 := huJ ▸ Units.mul_inv uJ
  have hP_eq : ∀ {t : ℝ}, 0 ≤ t → P t = (∫ s in t..(t + δ₀), Q s) * Jinv := fun {t} ht ↦ by
    have hL_int : (P t).comp J = ∫ s in (0 : ℝ)..δ₀, (P t).comp (Q s) := by
      let multL := (ContinuousLinearMap.compL ℂ E E E (P t)).restrictScalars ℝ
      simpa [multL, J, intervalIntegral.integral_of_le hδ₀.le] using
        (multL.integral_comp_comm ((hQ_cont.intervalIntegrable 0 δ₀).1)).symm
    have hcongr : (∫ s in (0 : ℝ)..δ₀, (P t).comp (Q s)) = ∫ s in (0 : ℝ)..δ₀, Q (s + t) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hδ₀.le] at hs
      rw [hQ_eq hs.1, hQ_eq (add_nonneg hs.1 ht), ← hadd t s ht hs.1, add_comm]
    have hcomp : P t * J = ∫ s in t..(t + δ₀), Q s := by
      rw [ContinuousLinearMap.mul_def, hL_int, hcongr, intervalIntegral.integral_comp_add_right,
        zero_add, add_comm δ₀ t]
    rw [← mul_one (P t), ← hJ_mul_inv, ← mul_assoc, hcomp]
  let Gfun : ℝ → (E →L[ℂ] E) := fun t ↦ (∫ s in t..(t + δ₀), Q s) * Jinv
  have hG_deriv : HasDerivAt Gfun ((Q δ₀ - Q 0) * Jinv) 0 := by
    have hftc : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Q s) (Q (0 + δ₀)) (0 + δ₀) :=
      intervalIntegral.integral_hasDerivAt_right (hQ_cont.intervalIntegrable 0 (0 + δ₀))
        hQ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hQ_cont.continuousAt
    have hsc := hftc.scomp 0 ((hasDerivAt_id' (0 : ℝ)).add_const δ₀)
    have hd1 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..(t + δ₀), Q s) (Q δ₀) 0 :=
      (hsc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Q s) (Q 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hQ_cont.intervalIntegrable 0 0)
        hQ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hQ_cont.continuousAt
    let multR := ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip Jinv).restrictScalars ℝ
    refine ((multR.hasFDerivAt.comp_hasDerivAt 0 (hd1.sub hd2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv rfl
    change Gfun t = ((∫ s in (0 : ℝ)..(t + δ₀), Q s) - ∫ s in (0 : ℝ)..t, Q s) * Jinv
    rw [intervalIntegral.integral_interval_sub_left (hQ_cont.intervalIntegrable 0 (t + δ₀))
      (hQ_cont.intervalIntegrable 0 t)]
  let Lclm : E →L[ℂ] E := -((Q δ₀ - Q 0) * Jinv)
  refine ⟨Lclm.toLinearMap, fun ξ ↦ ?_⟩
  let ev : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E ξ).restrictScalars ℝ
  have hev : HasDerivWithinAt (fun t : ℝ ↦ Gfun t ξ) (-(Lclm ξ)) (Set.Ici 0) 0 :=
    ((ev.hasFDerivAt.comp_hasDerivAt 0 hG_deriv).hasDerivWithinAt).congr_deriv (by simp [ev, Lclm])
  exact hev.congr (fun t ht ↦ DFunLike.congr_fun (hP_eq ht) ξ)
    (DFunLike.congr_fun (hP_eq le_rfl) ξ)

private lemma hasDerivAt_vecExp_apply (G : FiniteWeightedGraph X)
    (Lvec : EdgeL2 G →ₗ[ℂ] EdgeL2 G) (ξ : EdgeL2 G) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • Lvec.toContinuousLinearMap) ξ)
      (-(Lvec (NormedSpace.exp ((-t) • Lvec.toContinuousLinearMap) ξ))) t := by
  let A := Lvec.toContinuousLinearMap
  have hcomp := (hasDerivAt_exp_smul_const' A (-t)).scomp t (hasDerivAt_neg t)
  rw [show ((fun u : ℝ ↦ NormedSpace.exp (u • A)) ∘ Neg.neg) =
      fun u : ℝ ↦ NormedSpace.exp ((-u) • A) from funext fun _ ↦ rfl] at hcomp
  have hderiv : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • A))
      (-(A.comp (NormedSpace.exp ((-t) • A)))) t := by
    convert hcomp using 1; rw [← ContinuousLinearMap.mul_def, neg_one_smul]
  let ev := (ContinuousLinearMap.apply ℂ (EdgeL2 G) ξ).restrictScalars ℝ
  simpa only [Function.comp_def, ev, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, map_neg, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', A] using ev.hasFDerivAt.comp_hasDerivAt t hderiv

private lemma hasDerivWithinAt_norm_sq_complex {u : ℝ → ℂ} {u' : ℂ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ ‖u r‖ ^ 2) (2 * (star (u t) * u').re) s t := by
  convert (HasDerivWithinAt.fun_pow (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hu)
    2).fun_add (HasDerivWithinAt.fun_pow (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hu)
    2) using 1
  · ext r; simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two]
  · simp [Complex.mul_re]; ring

private lemma hasDerivAt_vecCarreDuChampDiag_vecExp (G : FiniteWeightedGraph X)
    (Lvec : EdgeL2 G →ₗ[ℂ] EdgeL2 G) (ξ : EdgeL2 G) (x : X) (s : ℝ) :
    let Pvec := fun u : ℝ ↦ NormedSpace.exp ((-u) • Lvec.toContinuousLinearMap)
    HasDerivAt (fun u : ℝ ↦ G.vecCarreDuChampDiag (Pvec u ξ) x)
      (-2 * (G.vecCarreDuChamp (Pvec s ξ) (Lvec (Pvec s ξ)) x).re) s := by
  intro Pvec
  have hterm : ∀ y : X, HasDerivAt (fun u : ℝ ↦ G.b x y * ‖(Pvec u ξ).eval x y‖ ^ 2)
      (-2 * (G.b x y * (star ((Pvec s ξ).eval x y) * (Lvec (Pvec s ξ)).eval x y).re)) s := by
    intro y
    by_cases hxy : 0 < G.b x y
    · let ev_xy : EdgeL2 G →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap (𝕜 := ℂ)
        ⟨⟨fun η : EdgeL2 G ↦ η ⟨(x, y), hxy⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩).restrictScalars ℝ
      have hd : HasDerivAt (fun u : ℝ ↦ (Pvec u ξ).eval x y) (-((Lvec (Pvec s ξ)).eval x y)) s :=
        ((ev_xy.hasFDerivAt.comp_hasDerivAt s (G.hasDerivAt_vecExp_apply Lvec ξ s))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
            EdgeL2.eval_of_pos (Pvec u ξ) hxy)).congr_deriv (by
          change -(Lvec (Pvec s ξ) ⟨(x, y), hxy⟩) = _; rw [EdgeL2.eval_of_pos _ hxy])
      have hsq : HasDerivAt (fun r ↦ ‖(Pvec r ξ).eval x y‖ ^ 2)
          (2 * (star ((Pvec s ξ).eval x y) * (-((Lvec (Pvec s ξ)).eval x y))).re) s := by
        simpa only [hasDerivWithinAt_univ] using hasDerivWithinAt_norm_sq_complex
          (hasDerivWithinAt_univ.mpr hd)
      exact (hsq.const_mul (G.b x y)).congr_deriv (by simp only [mul_neg, Complex.neg_re]; ring)
    · simp only [G.b_eq_zero_of_not_pos hxy, zero_mul, mul_zero]; exact hasDerivAt_const s 0
  convert (HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ hterm y).const_mul (2 * G.m x)⁻¹
    using 1
  · simp only [vecCarreDuChampDiag_def]
  · rw [vecCarreDuChamp_def, show (2 * G.m x : ℂ)⁻¹ = (((2 * G.m x : ℝ)⁻¹ : ℝ) : ℂ) by
      push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
    have hsum : (∑ y : X, ((G.b x y : ℂ) * star ((Pvec s ξ).eval x y) *
          (Lvec (Pvec s ξ)).eval x y).re) =
        ∑ y : X, G.b x y * (star ((Pvec s ξ).eval x y) * (Lvec (Pvec s ξ)).eval x y).re :=
      Finset.sum_congr rfl fun y _ ↦ by rw [mul_assoc, Complex.re_ofReal_mul]
    rw [hsum, ← Finset.mul_sum]; ring

/-- Infinitesimal `vecΓ₂` characterization of intertwining curvature: `G` has intertwining
curvature lower bound `K` if and only if there exists a linear operator `Lvec` on `EdgeL2 G`
intertwining `∂` (`Lvec ∘ ∂ = ∂ ∘ L`), commuting with `J`, and satisfying
`vecΓ₂(Lvec, ξ)(x) ≥ K vecΓ(ξ)(x)` for all `ξ` and `x`. -/
theorem hasIntertwiningCurvature_iff_exists_vecLaplacian (G : FiniteWeightedGraph X) (K : ℝ) :
    G.HasIntertwiningCurvature K ↔
      ∃ Lvec : EdgeL2 G →ₗ[ℂ] EdgeL2 G,
        Lvec.comp G.grad = G.grad.comp G.laplacian ∧
        (∀ ξ : EdgeL2 G, Lvec (G.edgeInvolution ξ) = G.edgeInvolution (Lvec ξ)) ∧
        ∀ (ξ : EdgeL2 G) (x : X), K * G.vecCarreDuChampDiag ξ x ≤ G.vecCarreDuChamp₂ Lvec ξ x := by
  let Jlin : EdgeL2 G →ₗ[ℝ] EdgeL2 G :=
    { toFun := G.edgeInvolution
      map_add' := G.edgeInvolution.map_add'
      map_smul' := fun r η ↦ by
        change G.edgeInvolution ((r : ℂ) • η) = (r : ℂ) • G.edgeInvolution η
        rw [G.edgeInvolution.map_smulₛₗ, Complex.conj_ofReal] }
  let Jclm : EdgeL2 G →L[ℝ] EdgeL2 G := ⟨Jlin, AddMonoidHomClass.continuous_of_bound Jlin 1
    fun ξ ↦ by
      rw [one_mul]; refine le_of_eq ?_
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
        norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (⟪G.edgeInvolution ξ, G.edgeInvolution ξ⟫_ℂ).re = (⟪ξ, ξ⟫_ℂ).re
      rw [G.edgeInvolution_antiunitary]⟩
  constructor
  · rintro ⟨Pvec, hP0, hadd, hcont, hinter, hJ, hvec⟩
    obtain ⟨Lvec, hderiv⟩ := exists_neg_generator_of_semigroup hP0 hadd hcont
    refine ⟨Lvec, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun f ↦ ?_
      have hd1 : HasDerivWithinAt (fun t : ℝ ↦ Pvec t (G.grad f)) (-(Lvec (G.grad f)))
          (Set.Ici 0) 0 := hderiv (G.grad f)
      let gradR : VertexL2 G →L[ℝ] EdgeL2 G := G.grad.toContinuousLinearMap.restrictScalars ℝ
      have hd2 : HasDerivWithinAt (fun t : ℝ ↦ Pvec t (G.grad f))
          (-(G.grad (G.laplacian f))) (Set.Ici 0) 0 := by
        have hg := (gradR.hasFDerivAt.comp_hasDerivAt 0
          (G.hasDerivAt_heatSemigroup_apply f 0)).hasDerivWithinAt (s := Set.Ici 0)
        simp only [Function.comp_def, gradR, ContinuousLinearMap.coe_restrictScalars',
          LinearMap.coe_toContinuousLinearMap', map_neg, heatSemigroup_zero,
          one_apply_eq_self] at hg
        exact hg.congr (fun t ht ↦ (hinter t ht f).symm) (hinter 0 le_rfl f).symm
      exact neg_injective ((hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hd2.derivWithin (uniqueDiffWithinAt_Ici 0)))
    · intro ξ
      have hd1 : HasDerivWithinAt (fun t : ℝ ↦ Pvec t (G.edgeInvolution ξ))
          (-(Lvec (G.edgeInvolution ξ))) (Set.Ici 0) 0 := hderiv (G.edgeInvolution ξ)
      have hd2 : HasDerivWithinAt (fun t : ℝ ↦ Pvec t (G.edgeInvolution ξ))
          (-(G.edgeInvolution (Lvec ξ))) (Set.Ici 0) 0 := by
        have hg := Jclm.hasFDerivAt.comp_hasDerivWithinAt 0 (hderiv ξ)
        have hg' : HasDerivWithinAt (fun t : ℝ ↦ G.edgeInvolution (Pvec t ξ))
            (-(G.edgeInvolution (Lvec ξ))) (Set.Ici 0) 0 :=
          hg.congr (fun _ _ ↦ rfl) rfl |>.congr_deriv (by
            change Jclm (-(Lvec ξ)) = -(G.edgeInvolution (Lvec ξ))
            rw [map_neg]; rfl)
        exact hg'.congr (fun t ht ↦ hJ t ht ξ) (hJ 0 le_rfl ξ)
      exact neg_injective ((hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hd2.derivWithin (uniqueDiffWithinAt_Ici 0)))
    · intro ξ x
      have hvec_deriv : HasDerivWithinAt (fun t : ℝ ↦ G.vecCarreDuChampDiag (Pvec t ξ) x)
          (-2 * (G.vecCarreDuChamp ξ (Lvec ξ) x).re) (Set.Ici 0) 0 := by
        have hterm : ∀ y : X, HasDerivWithinAt
            (fun u : ℝ ↦ G.b x y * ‖(Pvec u ξ).eval x y‖ ^ 2)
            (-2 * (G.b x y * (star (ξ.eval x y) * (Lvec ξ).eval x y).re)) (Set.Ici 0) 0 := by
          intro y
          by_cases hxy : 0 < G.b x y
          · let ev_xy : EdgeL2 G →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap (𝕜 := ℂ)
              ⟨⟨fun η : EdgeL2 G ↦ η ⟨(x, y), hxy⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)
              |>.restrictScalars ℝ
            have hd : HasDerivWithinAt (fun u : ℝ ↦ (Pvec u ξ).eval x y)
                (-((Lvec ξ).eval x y)) (Set.Ici 0) 0 :=
              ((ev_xy.hasFDerivAt.comp_hasDerivWithinAt 0 (hderiv ξ)).congr
                (fun u _ ↦ EdgeL2.eval_of_pos (Pvec u ξ) hxy)
                (EdgeL2.eval_of_pos (Pvec 0 ξ) hxy)).congr_deriv (by
                change -(Lvec ξ ⟨(x, y), hxy⟩) = _; rw [EdgeL2.eval_of_pos _ hxy])
            exact ((hasDerivWithinAt_norm_sq_complex hd).const_mul (G.b x y)).congr_deriv (by
              rw [hP0, ContinuousLinearMap.id_apply, mul_neg, Complex.neg_re]; ring)
          · simp only [G.b_eq_zero_of_not_pos hxy, zero_mul, mul_zero]
            exact hasDerivWithinAt_const 0 (Set.Ici 0) 0
        convert (HasDerivWithinAt.fun_sum (u := Finset.univ) fun y _ ↦ hterm y).const_mul
            (2 * G.m x)⁻¹ using 1
        · simp only [vecCarreDuChampDiag_def]
        · rw [vecCarreDuChamp_def, show (2 * G.m x : ℂ)⁻¹ = (((2 * G.m x : ℝ)⁻¹ : ℝ) : ℂ) by
            push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
          have hsum : (∑ y : X, ((G.b x y : ℂ) * star (ξ.eval x y) * (Lvec ξ).eval x y).re) =
              ∑ y : X, G.b x y * (star (ξ.eval x y) * (Lvec ξ).eval x y).re :=
            Finset.sum_congr rfl fun y _ ↦ by rw [mul_assoc, Complex.re_ofReal_mul]
          rw [hsum, ← Finset.mul_sum]; ring
      let ψ : ℝ → ℝ := fun t ↦ Real.exp (-2 * K * t) *
        G.heatSemigroupReal t (G.vecCarreDuChampDiag ξ) x - G.vecCarreDuChampDiag (Pvec t ξ) x
      have hψ' : HasDerivWithinAt ψ (2 * (G.vecCarreDuChamp₂ Lvec ξ x -
          K * G.vecCarreDuChampDiag ξ x)) (Set.Ici 0) 0 := by
        have hexp : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-2 * K * t)) (-2 * K)
            (Set.Ici 0) 0 := by
          simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (-2 * K)).exp).hasDerivWithinAt
        convert (hexp.mul ((G.hasDerivAt_heatSemigroupReal (G.vecCarreDuChampDiag ξ) x
          0).hasDerivWithinAt)).sub hvec_deriv using 1
        simp only [heatSemigroupReal_zero, mul_zero, Real.exp_zero, G.vecCarreDuChamp₂_eq]; ring
      have htend := ((hasDerivWithinAt_iff_tendsto_slope.mp hψ').mono_left
        (nhdsWithin_mono 0 fun y (hy : y ∈ Set.Ioi (0 : ℝ)) ↦ ⟨le_of_lt hy, ne_of_gt hy⟩)).congr'
        (Filter.Eventually.of_forall fun _ ↦ by rw [slope_def_field, sub_zero])
      have hslope : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ (ψ t - ψ 0) / t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [show ψ 0 = 0 by simp [ψ, hP0], sub_zero]
        exact div_nonneg (sub_nonneg.mpr (hvec t ht.le ξ x)) ht.le
      linarith [ge_of_tendsto htend hslope]
  · rintro ⟨Lvec, hinter, hJ, hG2⟩
    let A : EdgeL2 G →L[ℂ] EdgeL2 G := Lvec.toContinuousLinearMap
    let Pvec : ℝ → (EdgeL2 G →L[ℂ] EdgeL2 G) := fun t ↦ NormedSpace.exp ((-t) • A)
    have hP0 : Pvec 0 = ContinuousLinearMap.id ℂ (EdgeL2 G) := by simp [Pvec]; rfl
    have hPadd : ∀ s t : ℝ, Pvec (s + t) = (Pvec s).comp (Pvec t) := fun s t ↦ by
      let 𝔸 := EdgeL2 G →L[ℂ] EdgeL2 G
      dsimp only [Pvec]; rw [neg_add, add_smul]
      exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (𝔸 := 𝔸)
        (((Commute.refl A).smul_left (-s)).smul_right (-t))
        ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
    refine ⟨Pvec, hP0, fun s t _ _ ↦ hPadd s t, ?_, ?_, ?_, ?_⟩
    · intro ξ t _
      exact (G.hasDerivAt_vecExp_apply Lvec ξ t).continuousAt.continuousWithinAt
    · intro t _ f
      have hpow_grad : ∀ (k : ℕ) (g : VertexL2 G), G.grad ((G.laplacianCLM ^ k) g) =
          (A ^ k) (G.grad g) := by
        intro k; induction k with
        | zero => intro g; simp
        | succ k ih =>
          intro g
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← ih]
          exact (LinearMap.congr_fun hinter ((G.laplacianCLM ^ k) g)).symm
      have hsumV : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (((-t) • G.laplacianCLM) ^ k))
          (G.heatSemigroup t) := by
        simpa [heatSemigroup_def] using
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • G.laplacianCLM)
      have hsumE : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (((-t) • A) ^ k)) (Pvec t) := by
        simpa [Pvec] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • A)
      let gradR : VertexL2 G →L[ℝ] EdgeL2 G := G.grad.toContinuousLinearMap.restrictScalars ℝ
      let ev1 : (VertexL2 G →L[ℂ] VertexL2 G) →L[ℝ] EdgeL2 G :=
        gradR.comp ((ContinuousLinearMap.apply ℂ (VertexL2 G) f).restrictScalars ℝ)
      let ev2 : (EdgeL2 G →L[ℂ] EdgeL2 G) →L[ℝ] EdgeL2 G :=
        (ContinuousLinearMap.apply ℂ (EdgeL2 G) (G.grad f)).restrictScalars ℝ
      refine (hsumV.map ev1 ev1.continuous).unique ((hsumE.map ev2 ev2.continuous).congr_fun
        fun k ↦ ?_)
      change gradR (((k.factorial : ℝ)⁻¹ • (((-t) • G.laplacianCLM) ^ k)) f) =
        ((k.factorial : ℝ)⁻¹ • (((-t) • A) ^ k)) (G.grad f)
      simp_rw [smul_pow, FunLike.coe_smul, Pi.smul_apply]
      rw [gradR.map_smul, gradR.map_smul]
      exact congrArg _ (congrArg _ (hpow_grad k f))
    · intro t _ ξ
      have hpow_J : ∀ (k : ℕ) (η : EdgeL2 G), (A ^ k) (G.edgeInvolution η) =
          G.edgeInvolution ((A ^ k) η) := by
        intro k; induction k with
        | zero => intro η; simp
        | succ k ih =>
          intro η
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply, ih]
          exact hJ ((A ^ k) η)
      have hsumE : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (((-t) • A) ^ k)) (Pvec t) := by
        simpa [Pvec] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • A)
      let ev1 : (EdgeL2 G →L[ℂ] EdgeL2 G) →L[ℝ] EdgeL2 G :=
        (ContinuousLinearMap.apply ℂ (EdgeL2 G) (G.edgeInvolution ξ)).restrictScalars ℝ
      let ev2 : (EdgeL2 G →L[ℂ] EdgeL2 G) →L[ℝ] EdgeL2 G :=
        Jclm.comp ((ContinuousLinearMap.apply ℂ (EdgeL2 G) ξ).restrictScalars ℝ)
      refine (hsumE.map ev1 ev1.continuous).unique ((hsumE.map ev2 ev2.continuous).congr_fun
        fun k ↦ ?_)
      change ((k.factorial : ℝ)⁻¹ • (((-t) • A) ^ k)) (G.edgeInvolution ξ) =
        Jclm (((k.factorial : ℝ)⁻¹ • (((-t) • A) ^ k)) ξ)
      simp_rw [smul_pow, FunLike.coe_smul, Pi.smul_apply]
      rw [Jclm.map_smul, Jclm.map_smul, hpow_J k ξ]; rfl
    · intro t ht ξ x
      rcases eq_or_lt_of_le ht with rfl | _
      · simp [hP0]
      · let γ : ℝ → EdgeL2 G := fun u ↦ Pvec (t - u) ξ
        let φ : ℝ → ℝ := fun s ↦ Real.exp (-2 * K * s) *
          G.heatSemigroupReal s (G.vecCarreDuChampDiag (γ s)) x
        let φ' : ℝ → ℝ := fun s ↦ 2 * Real.exp (-2 * K * s) * G.heatSemigroupReal s
          (fun y ↦ G.vecCarreDuChamp₂ Lvec (γ s) y - K * G.vecCarreDuChampDiag (γ s) y) x
        have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
          have hP_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * K * u))
              (-2 * K * Real.exp (-2 * K * s)) s := by
            simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-2 * K)).exp
          have hsum_eq : ∀ (u : ℝ) (g : X → ℝ), G.heatSemigroupReal u g x =
              ∑ y : X, (G.heatSemigroup u (VertexL2.basis G y) x).re * g y := fun u g ↦ by
            rw [heatSemigroupReal_def, VertexL2.ofReal_eq_sum_basis, map_sum,
              ← VertexL2.evalCLM_apply G x, map_sum, Complex.re_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by
              rw [VertexL2.evalCLM_apply, ContinuousLinearMap.map_smul, VertexL2.smul_apply,
                Complex.re_ofReal_mul, mul_comm]
          have hterm : ∀ y : X, HasDerivAt
              (fun u : ℝ ↦ (G.heatSemigroup u (VertexL2.basis G y) x).re *
                G.vecCarreDuChampDiag (γ u) y)
              ((-(G.laplacian (G.heatSemigroup s (VertexL2.basis G y)) x).re) *
                  G.vecCarreDuChampDiag (γ s) y + (G.heatSemigroup s (VertexL2.basis G y) x).re *
                  (2 * (G.vecCarreDuChamp (γ s) (Lvec (γ s)) y).re)) s := fun y ↦
            (by simpa only [Function.comp_def, Complex.reCLM_apply, map_neg] using
                Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
                  (G.hasDerivAt_heatSemigroup_eval (VertexL2.basis G y) x s) :
              HasDerivAt (fun u : ℝ ↦ (G.heatSemigroup u (VertexL2.basis G y) x).re)
                (-(G.laplacian (G.heatSemigroup s (VertexL2.basis G y)) x).re) s).mul
              (((G.hasDerivAt_vecCarreDuChampDiag_vecExp Lvec ξ y (t - s)).comp s
                ((hasDerivAt_const s t).sub (hasDerivAt_id' s))).congr_deriv (by ring))
          have hsum_deriv : HasDerivAt
              (fun u : ℝ ↦ G.heatSemigroupReal u (G.vecCarreDuChampDiag (γ u)) x)
              (-(G.heatSemigroupReal s (G.laplacianReal (G.vecCarreDuChampDiag (γ s))) x) +
                G.heatSemigroupReal s (fun y ↦ 2 * (G.vecCarreDuChamp (γ s)
                  (Lvec (γ s)) y).re) x) s := by
            rw [show (fun u : ℝ ↦ G.heatSemigroupReal u (G.vecCarreDuChampDiag (γ u)) x) =
              fun u : ℝ ↦ ∑ y : X, (G.heatSemigroup u (VertexL2.basis G y) x).re *
                G.vecCarreDuChampDiag (γ u) y from funext fun u ↦ hsum_eq u _]
            convert HasDerivAt.fun_sum fun y _ ↦ hterm y using 1
            rw [Finset.sum_add_distrib, ← hsum_eq s]; congr 1
            rw [heatSemigroupReal_def, G.ofReal_laplacianReal, ← G.laplacian_heatSemigroup_apply,
              VertexL2.ofReal_eq_sum_basis, map_sum, map_sum, ← VertexL2.evalCLM_apply G x,
              map_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun y _ ↦ by
              rw [VertexL2.evalCLM_apply, ContinuousLinearMap.map_smul, LinearMap.map_smul,
                VertexL2.smul_apply, Complex.re_ofReal_mul]; ring
          refine (hP_exp.mul hsum_deriv).congr_deriv ?_
          dsimp [φ']; rw [show (fun y : X ↦ G.vecCarreDuChamp₂ Lvec (γ s) y -
                K * G.vecCarreDuChampDiag (γ s) y) =
              fun y : X ↦ (1 / 2 : ℝ) * (2 * (G.vecCarreDuChamp (γ s) (Lvec (γ s)) y).re) -
                ((1 / 2 : ℝ) * G.laplacianReal (G.vecCarreDuChampDiag (γ s)) y -
                  (-K) * G.vecCarreDuChampDiag (γ s) y) from
            funext fun y ↦ by rw [G.vecCarreDuChamp₂_eq]; ring]
          simp only [heatSemigroupReal_sub, heatSemigroupReal_smul]; ring
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs; rw [(hφ_deriv s).deriv]
            exact mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
              (G.heatSemigroupReal_nonneg hs.1.le (fun y ↦ sub_nonneg.mpr (hG2 (γ s) y)) x))
        simpa [φ, γ, hP0] using hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

end FiniteWeightedGraph

/-! ### Complete weighted graphs -/

/-- Complete weighted graph on a finite set `X` associated with a strictly positive weight
function `m : X → (0, ∞)`, with off-diagonal edge weights `b(x, y) = m(x) m(y)`. -/
noncomputable def completeWeightedGraph (m : X → ℝ) (hm : ∀ x, 0 < m x) :
    FiniteWeightedGraph X where
  b x y := @ite _ (x = y) (Classical.propDecidable _) 0 (m x * m y)
  m := m
  b_nonneg x y := by classical split_ifs; exacts [le_rfl, mul_nonneg (hm x).le (hm y).le]
  b_symm x y := by classical by_cases h : x = y <;> simp [h, Ne.symm, mul_comm]
  b_diag x := by classical simp
  m_pos := hm

@[simp, grind =] theorem completeWeightedGraph_m (m : X → ℝ) (hm : ∀ x, 0 < m x) (x : X) :
    (completeWeightedGraph m hm).m x = m x := rfl

theorem completeWeightedGraph_b_of_ne (m : X → ℝ) (hm : ∀ x, 0 < m x)
    {x y : X} (hne : x ≠ y) :
    (completeWeightedGraph m hm).b x y = m x * m y := by
  change @ite _ (x = y) (Classical.propDecidable _) 0 (m x * m y) = m x * m y
  simp [hne]

/-- On `completeWeightedGraph m hm` with `∑ x, m x = 1`, the graph Laplacian acts by
`L f(x) = f(x) - ⟨1, f⟩_m`. -/
theorem laplacian_completeWeightedGraph {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hsum : ∑ x : X, m x = 1) (f : VertexL2 (completeWeightedGraph m hm)) (x : X) :
    (completeWeightedGraph m hm).laplacian f x =
      f x - ⟪VertexL2.ones (completeWeightedGraph m hm), f⟫_ℂ := by
  classical
  let G := completeWeightedGraph m hm
  have hterm : ∀ y : X, (G.b x y : ℂ) * (f x - f y) =
      (m x : ℂ) * ((m y : ℂ) * (f x - f y)) := fun y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [G.b_diag]
    · rw [completeWeightedGraph_b_of_ne m hm hxy]; push_cast; ring
  have hsumC : (∑ y : X, (m y : ℂ)) = 1 := by exact_mod_cast hsum
  rw [G.laplacian_apply, completeWeightedGraph_m]
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hm x).ne'), one_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hsumC, one_mul, VertexL2.inner_eq]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [VertexL2.ones_apply, star_one, one_mul, completeWeightedGraph_m, mul_comm]

theorem laplacianReal_completeWeightedGraph {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hsum : ∑ x : X, m x = 1) (g : X → ℝ) (x : X) :
    (completeWeightedGraph m hm).laplacianReal g x = g x - ∑ y : X, g y * m y := by
  let G := completeWeightedGraph m hm
  have h := congrArg Complex.re
    (laplacian_completeWeightedGraph hm hsum (VertexL2.ofReal G g) x)
  rw [← G.ofReal_laplacianReal, VertexL2.ofReal_apply, Complex.ofReal_re, Complex.sub_re,
    VertexL2.ofReal_apply, Complex.ofReal_re,
    show VertexL2.ones G = VertexL2.ofReal G (fun _ ↦ 1) from VertexL2.ext fun _ ↦ by simp,
    VertexL2.inner_ofReal, Complex.ofReal_re] at h
  rw [h]; congr 1; exact Finset.sum_congr rfl fun y _ ↦ by simp [G]

private lemma vecCarreDuChamp_add_left {G : FiniteWeightedGraph X} (ξ₁ ξ₂ η : EdgeL2 G) (x : X) :
    G.vecCarreDuChamp (ξ₁ + ξ₂) η x = G.vecCarreDuChamp ξ₁ η x + G.vecCarreDuChamp ξ₂ η x := by
  rw [G.vecCarreDuChamp_def, G.vecCarreDuChamp_def, G.vecCarreDuChamp_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [EdgeL2.eval_add, star_add]; ring
private lemma vecCarreDuChamp_add_right {G : FiniteWeightedGraph X} (ξ η₁ η₂ : EdgeL2 G) (x : X) :
    G.vecCarreDuChamp ξ (η₁ + η₂) x = G.vecCarreDuChamp ξ η₁ x + G.vecCarreDuChamp ξ η₂ x := by
  rw [G.vecCarreDuChamp_def, G.vecCarreDuChamp_def, G.vecCarreDuChamp_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [EdgeL2.eval_add]; ring
theorem vecCarreDuChamp_smul_right {G : FiniteWeightedGraph X} (c : ℂ) (ξ η : EdgeL2 G)
    (x : X) : G.vecCarreDuChamp ξ (c • η) x = c * G.vecCarreDuChamp ξ η x := by
  rw [G.vecCarreDuChamp_def, G.vecCarreDuChamp_def, ← mul_assoc, mul_comm c, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [EdgeL2.eval_smul]; ring

/-- On `completeWeightedGraph`, any Bakry–Émery curvature lower bound `K ≥ 1 / 2` is also an
intertwining curvature lower bound. -/
theorem completeWeightedGraph_hasIntertwiningCurvature_of_bakryEmery {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (hsum : ∑ x : X, m x = 1) {K : ℝ} (hK_half : 1 / 2 ≤ K)
    (hBE : ∀ (f : VertexL2 (completeWeightedGraph m hm)) (x : X),
      K * (completeWeightedGraph m hm).carreDuChampDiag f x ≤
        (completeWeightedGraph m hm).carreDuChamp₂ f x) :
    (completeWeightedGraph m hm).HasIntertwiningCurvature K := by
  let G := completeWeightedGraph m hm
  let U : Submodule ℂ (EdgeL2 G) := LinearMap.range G.grad
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  let P : EdgeL2 G →L[ℂ] EdgeL2 G := U.starProjection
  let Lvec : EdgeL2 G →ₗ[ℂ] EdgeL2 G :=
    P.toLinearMap + (2 * K : ℂ) • (LinearMap.id - P.toLinearMap)
  have hgrad_lap : ∀ f : VertexL2 G, G.grad (G.laplacian f) = G.grad f := fun f ↦
    EdgeL2.ext fun ⟨⟨x, y⟩, _⟩ ↦ by
      rw [G.grad_apply, G.grad_apply, laplacian_completeWeightedGraph hm hsum f x,
        laplacian_completeWeightedGraph hm hsum f y]; ring
  rw [G.hasIntertwiningCurvature_iff_exists_vecLaplacian]
  refine ⟨Lvec, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun f ↦ ?_
    have hPf : P (G.grad f) = G.grad f := Submodule.starProjection_eq_self_iff.mpr ⟨f, rfl⟩
    change P (G.grad f) + (2 * K : ℂ) • (G.grad f - P (G.grad f)) = G.grad (G.laplacian f)
    rw [hPf, sub_self, smul_zero, add_zero, hgrad_lap]
  · intro ξ
    have hP_J : ∀ ζ : EdgeL2 G, P (G.edgeInvolution ζ) = G.edgeInvolution (P ζ) := fun ζ ↦ by
      have hmem : G.edgeInvolution (P ζ) ∈ U := by
        obtain ⟨f, hf⟩ := Submodule.starProjection_apply_mem U ζ
        exact ⟨star f, by rw [← G.edgeInvolution_grad, hf]⟩
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w ⟨g, hg⟩ ↦ ?_
      subst hg
      have horth : ⟪ζ - P ζ, G.grad (star g)⟫_ℂ = 0 :=
        Submodule.starProjection_inner_eq_zero ζ (G.grad (star g)) ⟨star g, rfl⟩
      have hanti := G.edgeInvolution_antiunitary (ζ - P ζ) (G.edgeInvolution (G.grad g))
      rwa [map_sub, G.edgeInvolution_involutive, G.edgeInvolution_grad,
        inner_eq_zero_symm.mpr horth] at hanti
    change P (G.edgeInvolution ξ) + (2 * K : ℂ) • (G.edgeInvolution ξ - P (G.edgeInvolution ξ)) =
      G.edgeInvolution (P ξ + (2 * K : ℂ) • (ξ - P ξ))
    rw [hP_J ξ, map_add, G.edgeInvolution.map_smulₛₗ, map_sub]
    congr 1; rw [show (2 * K : ℂ) = ((2 * K : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  · intro ξ x
    obtain ⟨f, hf⟩ : P ξ ∈ U := Submodule.starProjection_apply_mem U ξ
    let η : EdgeL2 G := ξ - P ξ
    have hξ_split : ξ = G.grad f + η := by dsimp only [η]; rw [hf, add_sub_cancel]
    have horth : ⟪G.grad f, η⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero (K := U) ξ (G.grad f) ⟨f, rfl⟩)
    have hLvec_ξ : Lvec ξ = G.grad (G.laplacian f) + (2 * K : ℂ) • η := by
      change P ξ + (2 * K : ℂ) • η = G.grad (G.laplacian f) + (2 * K : ℂ) • η
      rw [← hf, hgrad_lap]
    have hinner_sum : ∀ ζ₁ ζ₂ : EdgeL2 G,
        ∑ y : X, (G.vecCarreDuChamp ζ₁ ζ₂ y).re * m y = (⟪ζ₁, ζ₂⟫_ℂ).re := fun ζ₁ ζ₂ ↦ by
      have hid := congrArg Complex.re (G.inner_vecCarreDuChamp (VertexL2.ones G) ζ₁ ζ₂)
      rw [show G.edgeMul (tensorFun (⇑(VertexL2.ones G)) 1) ζ₁ = ζ₁ from
        EdgeL2.ext fun ⟨⟨_, _⟩, _⟩ ↦ by simp, VertexL2.inner_eq, Complex.re_sum] at hid
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans hid
      rw [VertexL2.ones_apply, star_one, one_mul, VertexL2.ofFun_apply,
        completeWeightedGraph_m, mul_comm _ (m y : ℂ), Complex.re_ofReal_mul, mul_comm]
    have horth_re : ∑ y : X, (G.vecCarreDuChamp (G.grad f) η y).re * m y = 0 := by
      rw [hinner_sum, horth, Complex.zero_re]
    have hη_norm : ∑ y : X, G.vecCarreDuChampDiag η y * m y = (⟪η, η⟫_ℂ).re := by
      rw [← hinner_sum η η]; exact Finset.sum_congr rfl fun y _ ↦ by
        rw [← G.ofReal_vecCarreDuChampDiag, Complex.ofReal_re]
    have hdiag_split : ∀ y : X, G.vecCarreDuChampDiag ξ y =
        G.carreDuChampDiag f y + 2 * (G.vecCarreDuChamp (G.grad f) η y).re +
          G.vecCarreDuChampDiag η y := fun y ↦ by
      have hre := congrArg Complex.re (G.ofReal_vecCarreDuChampDiag ξ y)
      rw [Complex.ofReal_re] at hre
      conv_rhs at hre =>
        rw [hξ_split, vecCarreDuChamp_add_left, vecCarreDuChamp_add_right,
          vecCarreDuChamp_add_right, G.vecCarreDuChamp_conj_symm (G.grad f) η y,
          G.vecCarreDuChamp_grad, ← G.ofReal_carreDuChampDiag, ← G.ofReal_vecCarreDuChampDiag]
      rw [hre]; simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]
      ring
    have hLdiag : G.laplacianReal (G.vecCarreDuChampDiag ξ) x =
        G.laplacianReal (G.carreDuChampDiag f) x +
          2 * (G.vecCarreDuChamp (G.grad f) η x).re + G.vecCarreDuChampDiag η x -
          (⟪η, η⟫_ℂ).re := by
      rw [laplacianReal_completeWeightedGraph hm hsum (G.vecCarreDuChampDiag ξ) x,
        laplacianReal_completeWeightedGraph hm hsum (G.carreDuChampDiag f) x]
      have hsum_split : (∑ y : X, G.vecCarreDuChampDiag ξ y * m y) =
          (∑ y : X, G.carreDuChampDiag f y * m y) +
            2 * (∑ y : X, (G.vecCarreDuChamp (G.grad f) η y).re * m y) +
            ∑ y : X, G.vecCarreDuChampDiag η y * m y := by
        simp_rw [hdiag_split, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsum_split, horth_re, hη_norm, hdiag_split x]; ring
    have hvec_L : (G.vecCarreDuChamp ξ (Lvec ξ) x).re =
        (G.carreDuChamp f (G.laplacian f) x).re +
          (1 + 2 * K) * (G.vecCarreDuChamp (G.grad f) η x).re +
          2 * K * G.vecCarreDuChampDiag η x := by
      rw [hLvec_ξ, hξ_split, vecCarreDuChamp_add_left, vecCarreDuChamp_add_right,
        vecCarreDuChamp_add_right, vecCarreDuChamp_smul_right, vecCarreDuChamp_smul_right,
        G.vecCarreDuChamp_grad, hgrad_lap f, G.vecCarreDuChamp_conj_symm (G.grad f) η x,
        ← G.ofReal_vecCarreDuChampDiag, show (2 * K : ℂ) = ((2 * K : ℝ) : ℂ) by push_cast; rfl]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re,
        Complex.ofReal_re]; ring
    have hident : G.vecCarreDuChamp₂ Lvec ξ x - K * G.vecCarreDuChampDiag ξ x =
        (G.carreDuChamp₂ f x - K * G.carreDuChampDiag f x) +
          (K - 1 / 2) * G.vecCarreDuChampDiag η x + (1 / 2 : ℝ) * (⟪η, η⟫_ℂ).re := by
      rw [G.vecCarreDuChamp₂_eq, G.carreDuChamp₂_eq, VertexL2.ofFun_coe, hvec_L, hLdiag,
        hdiag_split x]; ring
    have h1 := sub_nonneg.mpr (hBE f x)
    have h2 := mul_nonneg (sub_nonneg.mpr hK_half) (G.vecCarreDuChampDiag_nonneg η x)
    have h3 : 0 ≤ (⟪η, η⟫_ℂ).re := inner_self_nonneg (𝕜 := ℂ) (x := η)
    linarith

private lemma completeWeightedGraph_gamma2_eq {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hsum : ∑ x : X, m x = 1) (f : VertexL2 (completeWeightedGraph m hm)) (x : X) :
    2 * (completeWeightedGraph m hm).carreDuChamp₂ f x =
      (completeWeightedGraph m hm).carreDuChampDiag f x +
        ∑ y : X, (completeWeightedGraph m hm).carreDuChampDiag f y * m y := by
  let G := completeWeightedGraph m hm
  have hgrad_lap : G.grad (G.laplacian f) = G.grad f := EdgeL2.ext fun ⟨⟨u, v⟩, _⟩ ↦ by
    rw [G.grad_apply, G.grad_apply, laplacian_completeWeightedGraph hm hsum f u,
      laplacian_completeWeightedGraph hm hsum f v]; ring
  have hGfL : (G.carreDuChamp f (G.laplacian f) x).re = G.carreDuChampDiag f x := by
    rw [← G.vecCarreDuChamp_grad, hgrad_lap, G.vecCarreDuChamp_grad,
      ← G.ofReal_carreDuChampDiag, Complex.ofReal_re]
  rw [G.carreDuChamp₂_eq, VertexL2.ofFun_coe, hGfL,
    laplacianReal_completeWeightedGraph hm hsum (G.carreDuChampDiag f) x]; ring

/-- Every complete weighted graph `completeWeightedGraph m hm` with `∑ x, m x = 1` satisfies
`Γ₂(f)(x) ≥ (1 / 2) Γ(f)(x)` (`2 Γ₂(f)(x) ≥ Γ(f)(x)`) for every vertex `x`. -/
theorem completeWeightedGraph_gamma2_ge_half_gamma {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hsum : ∑ x : X, m x = 1) (f : VertexL2 (completeWeightedGraph m hm)) (x : X) :
    (1 / 2 : ℝ) * (completeWeightedGraph m hm).carreDuChampDiag f x ≤
      (completeWeightedGraph m hm).carreDuChamp₂ f x := by
  have hsum_nn : 0 ≤ ∑ y : X, (completeWeightedGraph m hm).carreDuChampDiag f y * m y :=
    Finset.sum_nonneg fun y _ ↦
      mul_nonneg ((completeWeightedGraph m hm).carreDuChampDiag_nonneg f y) (hm y).le
  linarith [completeWeightedGraph_gamma2_eq hm hsum f x]

/-- Explicit Bakry–Émery curvature criterion on `completeWeightedGraph`:
`Γ₂(f)(x) ≥ K Γ(f)(x)` holds for all `f` and `x` if and only if
`⟨1, Γ(f)⟩_m ≥ (2K - 1) Γ(f)(x)` for all `f` and `x`. -/
theorem completeWeightedGraph_bakryEmery_iff {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hsum : ∑ x : X, m x = 1) (K : ℝ) :
    (∀ (f : VertexL2 (completeWeightedGraph m hm)) (x : X),
      K * (completeWeightedGraph m hm).carreDuChampDiag f x ≤
        (completeWeightedGraph m hm).carreDuChamp₂ f x) ↔
      ∀ (f : VertexL2 (completeWeightedGraph m hm)) (x : X),
        (2 * K - 1) * (completeWeightedGraph m hm).carreDuChampDiag f x ≤
          ∑ y : X, (completeWeightedGraph m hm).carreDuChampDiag f y * m y := by
  refine ⟨fun hBE f x ↦ ?_, fun hsum_le f x ↦ ?_⟩
  · linarith [hBE f x, completeWeightedGraph_gamma2_eq hm hsum f x]
  · linarith [hsum_le f x, completeWeightedGraph_gamma2_eq hm hsum f x]

/-- Complete weighted graphs satisfy the intertwining curvature lower bound
`1 / 2 + inf_x m(x)`. -/
theorem completeWeightedGraph_hasIntertwiningCurvature [Nonempty X] {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (hsum : ∑ x : X, m x = 1) :
    (completeWeightedGraph m hm).HasIntertwiningCurvature
      (1 / 2 + Finset.univ.inf' Finset.univ_nonempty m) := by
  classical
  let G := completeWeightedGraph m hm
  let minM := Finset.univ.inf' Finset.univ_nonempty m
  have hmin_pos : 0 < minM := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hm x
  refine completeWeightedGraph_hasIntertwiningCurvature_of_bakryEmery hm hsum (by linarith) ?_
  rw [completeWeightedGraph_bakryEmery_iff hm hsum]
  intro f x
  have hsum_gamma : ∑ y : X, G.carreDuChampDiag f y * m y =
      (1 / 2 : ℝ) * ∑ y : X, ∑ z : X, G.b y z * ‖f y - f z‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [G.carreDuChampDiag_def, completeWeightedGraph_m]; field_simp [(hm y).ne']
  have hlower : 2 * m x * G.carreDuChampDiag f x ≤ ∑ y : X, G.carreDuChampDiag f y * m y := by
    rw [hsum_gamma, show 2 * m x * G.carreDuChampDiag f x = ∑ z : X, G.b x z * ‖f x - f z‖ ^ 2 by
      rw [G.carreDuChampDiag_def, completeWeightedGraph_m]; field_simp [(hm x).ne']]
    have herase_ge : (∑ z : X, G.b x z * ‖f x - f z‖ ^ 2) ≤
        ∑ y ∈ Finset.univ.erase x, ∑ z : X, G.b y z * ‖f y - f z‖ ^ 2 := by
      calc ∑ z : X, G.b x z * ‖f x - f z‖ ^ 2
          = G.b x x * ‖f x - f x‖ ^ 2 +
              ∑ y ∈ Finset.univ.erase x, G.b x y * ‖f x - f y‖ ^ 2 :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)).symm
        _ = ∑ y ∈ Finset.univ.erase x, G.b y x * ‖f y - f x‖ ^ 2 := by
            rw [G.b_diag x, zero_mul, zero_add]
            exact Finset.sum_congr rfl fun y _ ↦ by rw [G.b_symm x y, norm_sub_rev (f x) (f y)]
        _ ≤ ∑ y ∈ Finset.univ.erase x, ∑ z : X, G.b y z * ‖f y - f z‖ ^ 2 :=
            Finset.sum_le_sum fun y _ ↦
              Finset.single_le_sum (f := fun z ↦ G.b y z * ‖f y - f z‖ ^ 2)
                (fun z _ ↦ mul_nonneg (G.b_nonneg y z) (sq_nonneg _)) (Finset.mem_univ x)
    linarith [(Finset.add_sum_erase Finset.univ
      (fun y ↦ ∑ z : X, G.b y z * ‖f y - f z‖ ^ 2) (Finset.mem_univ x)).symm]
  linarith [mul_le_mul_of_nonneg_right (by linarith [Finset.inf'_le m (Finset.mem_univ x)] :
    2 * minM ≤ 2 * m x) (G.carreDuChampDiag_nonneg f x)]

/-- Complete weighted graph on `Fin n` (`[NeZero n]`) with uniform vertex measure `m(x) = 1 / n`. -/
noncomputable def uniformCompleteWeightedGraph (n : ℕ) [NeZero n] :
    FiniteWeightedGraph (Fin n) :=
  completeWeightedGraph (fun _ ↦ (1 / (n : ℝ)))
    (fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))

theorem uniformCompleteWeightedGraph_def (n : ℕ) [NeZero n] :
    uniformCompleteWeightedGraph n =
      completeWeightedGraph (fun _ ↦ (1 / (n : ℝ)))
        (fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))) := rfl

/-- The uniform complete weighted graph on `Fin n` (`[NeZero n]`) has intertwining curvature
bounded below by `1 / 2 + 1 / n`. -/
theorem uniformCompleteWeightedGraph_hasIntertwiningCurvature (n : ℕ) [NeZero n] :
    (uniformCompleteWeightedGraph n).HasIntertwiningCurvature (1 / 2 + 1 / (n : ℝ)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  simpa [uniformCompleteWeightedGraph] using completeWeightedGraph_hasIntertwiningCurvature
    (X := Fin n) (m := fun _ ↦ 1 / (n : ℝ))
    (fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))) (by simp)

/-- Optimality of `1 / 2 + inf_x m(x)` on `completeWeightedGraph`: when `2 ≤ Fintype.card X`,
every Bakry–Émery curvature lower bound `K` (and hence every intertwining curvature lower bound)
satisfies `K ≤ 1 / 2 + inf_x m(x)`. -/
theorem completeWeightedGraph_bakryEmery_le {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hsum : ∑ x : X, m x = 1) (hcard : 2 ≤ Fintype.card X) {K : ℝ}
    (hBE : ∀ (f : VertexL2 (completeWeightedGraph m hm)) (x : X),
      K * (completeWeightedGraph m hm).carreDuChampDiag f x ≤
        (completeWeightedGraph m hm).carreDuChamp₂ f x) :
    K ≤ 1 / 2 + Finset.univ.inf' (Finset.card_pos.mp (lt_of_lt_of_le zero_lt_two hcard)) m := by
  classical
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.card_pos.mp (lt_of_lt_of_le zero_lt_two hcard)) m
  let G := completeWeightedGraph m hm
  let f : VertexL2 G := VertexL2.basis G x₀
  have hsplit_m := Finset.add_sum_erase Finset.univ m (Finset.mem_univ x₀)
  have hmx₀_lt : m x₀ < 1 := by
    obtain ⟨y₀, hy₀⟩ : (Finset.univ.erase x₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]; omega
    linarith [hsum, hsplit_m, Finset.sum_pos (fun y _ ↦ hm y) ⟨y₀, hy₀⟩]
  have hg_x₀ : G.carreDuChampDiag f x₀ = (1 / 2 : ℝ) * (1 - m x₀) := by
    rw [G.carreDuChampDiag_def, completeWeightedGraph_m,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀), G.b_diag x₀, zero_mul, zero_add]
    have hterm : ∀ y ∈ Finset.univ.erase x₀, G.b x₀ y * ‖f x₀ - f y‖ ^ 2 = m x₀ * m y :=
      fun y hy ↦ by
        have hyx := Finset.ne_of_mem_erase hy
        rw [completeWeightedGraph_b_of_ne m hm hyx.symm,
          VertexL2.basis_apply_self, VertexL2.basis_apply_ne G hyx]; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      show (∑ y ∈ Finset.univ.erase x₀, m y) = 1 - m x₀ by linarith [hsum, hsplit_m]]
    field_simp [(hm x₀).ne']
  have hsum_g : ∑ y : X, G.carreDuChampDiag f y * m y = m x₀ * (1 - m x₀) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀), hg_x₀]
    have herase_g : ∀ y ∈ Finset.univ.erase x₀,
        G.carreDuChampDiag f y * m y = (1 / 2 : ℝ) * m x₀ * m y := fun y hy ↦ by
      have hyx := Finset.ne_of_mem_erase hy
      rw [G.carreDuChampDiag_def, completeWeightedGraph_m,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
        Finset.sum_eq_zero fun z hz ↦ by
          rw [VertexL2.basis_apply_ne G hyx,
            VertexL2.basis_apply_ne G (Finset.ne_of_mem_erase hz)]; simp,
        add_zero, completeWeightedGraph_b_of_ne m hm hyx,
        VertexL2.basis_apply_ne G hyx, VertexL2.basis_apply_self]
      simp only [zero_sub, norm_neg, norm_one, one_pow, mul_one]; field_simp [(hm y).ne']
    rw [Finset.sum_congr rfl herase_g, ← Finset.mul_sum,
      show (∑ y ∈ Finset.univ.erase x₀, m y) = 1 - m x₀ by linarith [hsum, hsplit_m]]
    ring
  have hsum_ineq := (completeWeightedGraph_bakryEmery_iff hm hsum K).mp hBE f x₀
  have h2ineq : (2 * K - 1) * G.carreDuChampDiag f x₀ ≤
      (2 * m x₀) * G.carreDuChampDiag f x₀ := by
    linarith [hsum_ineq, show ∑ y : X, G.carreDuChampDiag f y * m y =
      (2 * m x₀) * G.carreDuChampDiag f x₀ by rw [hsum_g, hg_x₀]; ring]
  have hKle := le_of_mul_le_mul_right h2ineq (by rw [hg_x₀]; linarith)
  rw [hx₀]; linarith

/-- Optimality of `1 / 2 + inf_x m(x)` for intertwining curvature on `completeWeightedGraph`
when `2 ≤ Fintype.card X`. -/
theorem completeWeightedGraph_intertwiningCurvature_le {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hsum : ∑ x : X, m x = 1) (hcard : 2 ≤ Fintype.card X) {K : ℝ}
    (hK : (completeWeightedGraph m hm).HasIntertwiningCurvature K) :
    K ≤ 1 / 2 + Finset.univ.inf'
      (Finset.card_pos.mp (lt_of_lt_of_le zero_lt_two hcard)) m :=
  completeWeightedGraph_bakryEmery_le hm hsum hcard hK.bakryEmery_gamma2

end IntertwiningAndGradEst
end WeightedGraphCurvature
end Papers.arxiv_2401_05179
