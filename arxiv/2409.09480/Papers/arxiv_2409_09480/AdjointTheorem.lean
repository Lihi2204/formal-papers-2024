module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Liu, Fukai Chen, Junqing Chen,
   Lingyun Qiu, Zuoqiang Shi, "Neumann Series-based Neural Operator for Solving Inverse Medium
   Problem", arXiv:2409.09480 (v1), https://arxiv.org/abs/2409.09480v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09480.NeumannSeries
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conjugate-Adjoint Symmetry of `S(q)`, Fréchet Derivative, and Adjoint-State Gradient

Formalization of Appendix A of `arXiv:2409.09480v1`:
1. **Theorem A.1**: Conjugate-adjoint symmetry `S(q)† = conjOp (S(q))` of the
   nonlinear Lippmann–Schwinger forward scattering operator `S(q) = (I - \hat{S} M_q)^{-1} \hat{S}`
   whenever `\hat{S}† = conjOp \hat{S}`, proved directly via the Lippmann–Schwinger equation and
   Hermitian inner products.
2. **Second-Resolvent Perturbation & Fréchet Derivative**: Exact difference identity
   `S(q + δq)((q + δq) u^i) - S(q)(q u^i) = S(q + δq)(δq u^i) + S(q)(δq S(q + δq)(q u^i))`
   and the Fréchet derivative `D_q [S(q)(q u^i)](δq) = S(q)((u^i + S(q)(q u^i)) δq)`.
3. **Algorithm 1**: Adjoint-state gradient
   `\nabla_q J_j(q) = Re(u_2 (u_j^i + u_1))` where `u_1 = S(q)(q u_j^i)` and
   `u_2 = S(q)(\overline{T† (T u_1 - d_j)})`, verified as the exact Fréchet derivative of the
   single-source and multi-source inverse-medium least-squares misfit functionals `J_j(q)` and
   `J(q) = \sum_{j=1}^M J_j(q)` (`eq. \eqref{inverse_set}`).

## Main declarations

* `Papers.arxiv_2409_09480.scatteringOp_adjoint`: Theorem A.1,
  `(scatteringOp Shat q)† = conjOp (scatteringOp Shat q)`.
* `Papers.arxiv_2409_09480.scatteringOp_perturbation`: exact second-resolvent perturbation
  identity for `S(q + δq)((q + δq) u^i) - S(q)(q u^i)`.
* `Papers.arxiv_2409_09480.hasFDerivAt_forwardState`: Fréchet derivative of
  `q ↦ scatteringOp Shat q (mulOp q uᵢ)` at `q`.
* `Papers.arxiv_2409_09480.singleSourceMisfit`, `multiSourceMisfit`: inverse-medium data misfit
  functionals `J_j(q)` and `J(q)` (`eq. \eqref{inverse_set}`).
* `Papers.arxiv_2409_09480.adjointStateGradient`, `multiSourceAdjointGradient`: Algorithm 1
  adjoint-state gradient fields `\nabla_q J_j(q)` and `\nabla_q J(q)` in `L¹(μ; ℝ)`.
* `Papers.arxiv_2409_09480.hasFDerivAt_singleSourceMisfit`, `hasFDerivAt_multiSourceMisfit`:
  exact Fréchet differentiability of `J_j` and `J` on `L^∞(μ; ℝ)` via the adjoint-state formula.

## Source correspondence

* `main.tex` (`arXiv:2409.09480v1`):
  - Section 1, eq. `\eqref{inverse_set}`: multi-source objective `J(q) = \sum_{j=1}^M J_j(q)`.
  - Appendix A (`\section{Adjoint state method}`): variational perturbation identity, Fréchet
    derivative `D_q[S(q)(q u_j^i)](\delta q)`, Theorem A.1, and Algorithm 1.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ENNReal NNReal InnerProduct InnerProductSpace BigOperators

namespace Papers.arxiv_2409_09480

/-! ### 1. Theorem A.1: Conjugate-Adjoint Symmetry `S(q)† = conjOp (S(q))` -/

section TheoremA1

variable {μ : Measure E2}

private lemma inner_mulOp_comm (q : LInf μ) (u v : H2 μ) :
    ⟪v, star (mulOp q u)⟫_ℂ = ⟪u, star (mulOp q v)⟫_ℂ := by
  have h1 : ⟪star (mulOp q u), v⟫_ℂ = ⟪star (mulOp q v), u⟫_ℂ := by
    rw [inner_star_left_eq_integral_mul, inner_star_left_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [mulOp_coeFn q u, mulOp_coeFn q v] with x hqu hqv
    rw [hqu, hqv]
    ring
  calc ⟪v, star (mulOp q u)⟫_ℂ
      = star ⟪star (mulOp q u), v⟫_ℂ := (inner_conj_symm _ _).symm
    _ = star ⟪star (mulOp q v), u⟫_ℂ := by rw [h1]
    _ = ⟪u, star (mulOp q v)⟫_ℂ := inner_conj_symm _ _

private lemma star_add_H2' (a b : H2 μ) : star (a + b) = star a + star b := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (a + b), Lp.coeFn_add a b,
    Lp.coeFn_add (star a) (star b), Lp.coeFn_star a, Lp.coeFn_star b] with x h1 h2 h3 h4 h5
  simp only [Pi.star_apply, Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h2, h3, h4, h5, star_add]

/-- **Theorem A.1**: If `\hat{S}† = conjOp \hat{S}` and `I - \hat{S} M_q` is
invertible, then the forward scattering operator `S(q) = (I - \hat{S} M_q)^{-1} \hat{S}` satisfies
`S(q)† = \overline{S(q)}` (`conjOp (scatteringOp Shat q)`).

The proof follows Appendix A of `arXiv:2409.09480v1`: setting `u = S(q) f` and `v = S(q)(star g)`
and substituting the Lippmann–Schwinger equation `u = \hat{S}(q u) + \hat{S}(f)`,
`v = \hat{S}(q v) + \hat{S}(star g)` yields `⟪S(q) f, g⟫ = ⟪f, conjOp (S(q)) g⟫`. -/
theorem scatteringOp_adjoint {Shat : H2 μ →L[ℂ] H2 μ}
    (hShat : Shat† = conjOp Shat) {q : LInf μ}
    (hq : IsLippmannSchwingerInvertible Shat q) :
    (scatteringOp Shat q)† = conjOp (scatteringOp Shat q) := by
  have hShat_inner : ∀ a b : H2 μ, ⟪Shat a, b⟫_ℂ = ⟪a, star (Shat (star b))⟫_ℂ := by
    intro a b
    rw [← ContinuousLinearMap.adjoint_inner_right, hShat, conjOp_apply]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g f
  set u : H2 μ := scatteringOp Shat q f
  set v : H2 μ := scatteringOp Shat q (star g)
  have hu : u = Shat (mulOp q u) + Shat f := by
    rw [← map_add]
    exact scatteringOp_lippmannSchwinger hq f
  have hv : v = Shat (mulOp q v) + Shat (star g) := by
    rw [← map_add]
    exact scatteringOp_lippmannSchwinger hq (star g)
  have hterm2 : ⟪Shat f, g⟫_ℂ = ⟪f, star (Shat (star g))⟫_ℂ :=
    hShat_inner f g
  have hterm1 : ⟪Shat (mulOp q u), g⟫_ℂ = ⟪f, star (Shat (mulOp q v))⟫_ℂ := by
    have hstep1 : ⟪Shat (mulOp q u), g⟫_ℂ = ⟪Shat (star g), star (mulOp q u)⟫_ℂ := by
      rw [hShat_inner (mulOp q u) g]
      simpa only [star_star] using inner_star_star (star (mulOp q u)) (Shat (star g))
    have hstep2 : ⟪Shat (star g), star (mulOp q u)⟫_ℂ =
        ⟪v, star (mulOp q u)⟫_ℂ - ⟪Shat (mulOp q v), star (mulOp q u)⟫_ℂ := by
      have hsg : Shat (star g) = v - Shat (mulOp q v) := eq_sub_of_add_eq' hv.symm
      rw [hsg, inner_sub_left]
    have hstep3 : ⟪Shat (mulOp q v), star (mulOp q u)⟫_ℂ =
        ⟪Shat (mulOp q u), star (mulOp q v)⟫_ℂ := by
      rw [hShat_inner (mulOp q v) (star (mulOp q u)), star_star]
      simpa only [star_star] using inner_star_star (star (mulOp q v)) (Shat (mulOp q u))
    have hstep4 : ⟪Shat (mulOp q u), g⟫_ℂ = ⟪Shat f, star (mulOp q v)⟫_ℂ := by
      rw [hstep1, hstep2, inner_mulOp_comm q u v, hstep3, ← inner_sub_left,
        eq_sub_of_add_eq' hu.symm]
    rw [hstep4, hShat_inner f (star (mulOp q v)), star_star]
  have hstar_v : star v = star (Shat (mulOp q v)) + star (Shat (star g)) := by
    conv_lhs => rw [hv]
    exact star_add_H2' _ _
  have hlhs : ⟪u, g⟫_ℂ = ⟪Shat (mulOp q u), g⟫_ℂ + ⟪Shat f, g⟫_ℂ := by
    conv_lhs => rw [hu]
    exact inner_add_left _ _ _
  have hrhs : ⟪f, star v⟫_ℂ = ⟪f, star (Shat (mulOp q v))⟫_ℂ + ⟪f, star (Shat (star g))⟫_ℂ := by
    rw [hstar_v]
    exact inner_add_right _ _ _
  have hmain : ⟪u, g⟫_ℂ = ⟪f, star v⟫_ℂ := by
    rw [hlhs, hrhs, hterm1, hterm2]
  rw [conjOp_apply]
  change ⟪star v, f⟫_ℂ = ⟪g, u⟫_ℂ
  calc ⟪star v, f⟫_ℂ
      = star ⟪f, star v⟫_ℂ := (inner_conj_symm _ _).symm
    _ = star ⟪u, g⟫_ℂ := by rw [hmain]
    _ = ⟪g, u⟫_ℂ := inner_conj_symm _ _

end TheoremA1

/-! ### 2. Second-Resolvent Perturbation and Fréchet Derivative of `S(q)(q u^i)` -/

section FrechetDerivative

variable {μ : Measure E2}

private lemma mulOp_add (q₁ q₂ : LInf μ) : mulOp (q₁ + q₂) = mulOp q₁ + mulOp q₂ := by
  simpa only [mulOpCLM_apply] using map_add (mulOpCLM (μ := μ)) q₁ q₂

/-- Second-resolvent difference formula for `S(q + δq) - S(q)`:
`S(q + δq) - S(q) = S(q) ∘L mulOp δq ∘L S(q + δq)`. -/
theorem scatteringOp_sub_scatteringOp {Shat : H2 μ →L[ℂ] H2 μ} {q dq : LInf μ}
    (hq : IsLippmannSchwingerInvertible Shat q)
    (hq' : IsLippmannSchwingerInvertible Shat (q + dq)) :
    scatteringOp Shat (q + dq) - scatteringOp Shat q =
      scatteringOp Shat q ∘L mulOp dq ∘L scatteringOp Shat (q + dq) := by
  set A : H2 μ →L[ℂ] H2 μ := 1 - Shat ∘L mulOp q
  set B : H2 μ →L[ℂ] H2 μ := 1 - Shat ∘L mulOp (q + dq)
  have hAB : A - B = Shat ∘L mulOp dq := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [A, B, mulOp_add, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_add]
    abel
  have h1 : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hq
  have h2 : B * Ring.inverse B = 1 := Ring.mul_inverse_cancel B hq'
  have hinv_diff : Ring.inverse B - Ring.inverse A =
      Ring.inverse A * (Shat ∘L mulOp dq) * Ring.inverse B := by
    have hL : Ring.inverse B = Ring.inverse A * (A * Ring.inverse B) := by
      rw [← mul_assoc, h1, one_mul]
    have hR : Ring.inverse A = Ring.inverse A * (B * Ring.inverse B) := by
      rw [h2, mul_one]
    calc Ring.inverse B - Ring.inverse A
        = Ring.inverse A * (A * Ring.inverse B) - Ring.inverse A * (B * Ring.inverse B) := by
          rw [← hL, ← hR]
      _ = Ring.inverse A * (A - B) * Ring.inverse B := by
          rw [← mul_sub, ← sub_mul, mul_assoc]
      _ = Ring.inverse A * (Shat ∘L mulOp dq) * Ring.inverse B := by rw [hAB]
  calc scatteringOp Shat (q + dq) - scatteringOp Shat q
      = (Ring.inverse B - Ring.inverse A) * Shat := by
        change Ring.inverse B * Shat - Ring.inverse A * Shat = _
        rw [sub_mul]
    _ = Ring.inverse A * (Shat ∘L mulOp dq) * Ring.inverse B * Shat := by rw [hinv_diff]
    _ = scatteringOp Shat q ∘L mulOp dq ∘L scatteringOp Shat (q + dq) := by
        change Ring.inverse A * (Shat * mulOp dq) * Ring.inverse B * Shat =
          (Ring.inverse A * Shat) * (mulOp dq * (Ring.inverse B * Shat))
        simp only [mul_assoc]

/-- Exact variational perturbation identity from Appendix A of `arXiv:2409.09480v1`:
`S(q + δq)((q + δq) u^i) - S(q)(q u^i) = S(q + δq)(δq u^i) + S(q)(δq S(q + δq)(q u^i))`. -/
theorem scatteringOp_perturbation {Shat : H2 μ →L[ℂ] H2 μ} {q dq : LInf μ}
    (hq : IsLippmannSchwingerInvertible Shat q)
    (hq' : IsLippmannSchwingerInvertible Shat (q + dq)) (uᵢ : H2 μ) :
    scatteringOp Shat (q + dq) (mulOp (q + dq) uᵢ) - scatteringOp Shat q (mulOp q uᵢ) =
      scatteringOp Shat (q + dq) (mulOp dq uᵢ) +
        scatteringOp Shat q (mulOp dq (scatteringOp Shat (q + dq) (mulOp q uᵢ))) := by
  have hmul : mulOp (q + dq) uᵢ = mulOp q uᵢ + mulOp dq uᵢ := by
    rw [mulOp_add, add_apply]
  have hdiff := congrArg (fun A : H2 μ →L[ℂ] H2 μ ↦ A (mulOp q uᵢ))
    (scatteringOp_sub_scatteringOp hq hq')
  simp only [sub_apply, ContinuousLinearMap.comp_apply] at hdiff
  calc scatteringOp Shat (q + dq) (mulOp (q + dq) uᵢ) - scatteringOp Shat q (mulOp q uᵢ)
      = scatteringOp Shat (q + dq) (mulOp dq uᵢ) +
          (scatteringOp Shat (q + dq) (mulOp q uᵢ) - scatteringOp Shat q (mulOp q uᵢ)) := by
        rw [hmul, map_add]
        abel
    _ = scatteringOp Shat (q + dq) (mulOp dq uᵢ) +
          scatteringOp Shat q (mulOp dq (scatteringOp Shat (q + dq) (mulOp q uᵢ))) := by
        rw [hdiff]

/-- Fréchet derivative of the forward scattered-field map `q ↦ S(q)(q u^i)` at `q`
(Appendix A of `arXiv:2409.09480v1`):
`D_q [S(q)(q u^i)](δq) = S(q)((u^i + S(q)(q u^i)) δq)`. -/
theorem hasFDerivAt_forwardState {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ}
    (hq : IsLippmannSchwingerInvertible Shat q) (uᵢ : H2 μ) :
    HasFDerivAt (fun q' : LInf μ ↦ scatteringOp Shat q' (mulOp q' uᵢ))
      (scatteringOp Shat q ∘L mulOpCLM.flip (uᵢ + scatteringOp Shat q (mulOp q uᵢ))) q := by
  obtain ⟨u₀, hu₀⟩ := hq
  let compBilin := ContinuousLinearMap.compL ℂ (H2 μ) (H2 μ) (H2 μ)
  let L_left : (H2 μ →L[ℂ] H2 μ) →L[ℂ] (H2 μ →L[ℂ] H2 μ) := compBilin Shat
  let L_right : (H2 μ →L[ℂ] H2 μ) →L[ℂ] (H2 μ →L[ℂ] H2 μ) := compBilin.flip Shat
  let A_inv : H2 μ →L[ℂ] H2 μ := Ring.inverse (1 - Shat ∘L mulOp q)
  let L_inv : (H2 μ →L[ℂ] H2 μ) →L[ℂ] (H2 μ →L[ℂ] H2 μ) :=
    (compBilin A_inv) ∘L (compBilin.flip A_inv)
  have hmul_Shat : HasFDerivAt (fun q' : LInf μ ↦ 1 - Shat ∘L mulOp q')
      (-(L_left ∘L mulOpCLM)) q := by
    have h1 : HasFDerivAt (fun _ : LInf μ ↦ (1 : H2 μ →L[ℂ] H2 μ)) 0 q :=
      hasFDerivAt_const (𝕜 := ℂ) (1 : H2 μ →L[ℂ] H2 μ) q
    have h2 : HasFDerivAt (fun q' : LInf μ ↦ L_left (mulOpCLM q')) (L_left ∘L mulOpCLM) q :=
      (L_left ∘L mulOpCLM).hasFDerivAt
    have hsub := h1.sub h2
    have hfun : ((fun _ : LInf μ ↦ (1 : H2 μ →L[ℂ] H2 μ)) -
        fun q' : LInf μ ↦ L_left (mulOpCLM q')) =
        (fun q' : LInf μ ↦ 1 - Shat ∘L mulOp q') := by
      ext q'
      simp [L_left, compBilin]
    rw [hfun] at hsub
    refine hsub.congr_fderiv ?_
    ext dq
    simp
  have hinv_u₀ : (↑u₀⁻¹ : H2 μ →L[ℂ] H2 μ) = A_inv := by
    dsimp only [A_inv]
    rw [← hu₀, Ring.inverse_unit]
  have hinv_raw : HasFDerivAt (Ring.inverse : (H2 μ →L[ℂ] H2 μ) → (H2 μ →L[ℂ] H2 μ))
      (-L_inv) (1 - Shat ∘L mulOp q) := by
    rw [← hu₀]
    refine (hasFDerivAt_ringInverse (𝕜 := ℂ) u₀).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun T ↦ ?_
    simp only [L_inv, compBilin, hinv_u₀, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mulLeftRight_apply]
    rfl
  have hinv : HasFDerivAt (fun q' : LInf μ ↦ Ring.inverse (1 - Shat ∘L mulOp q'))
      ((-L_inv) ∘L (-(L_left ∘L mulOpCLM))) q := by
    change HasFDerivAt (Ring.inverse ∘ fun q' : LInf μ ↦ 1 - Shat ∘L mulOp q') _ q
    exact HasFDerivAt.comp q hinv_raw hmul_Shat
  have hS : HasFDerivAt (fun q' : LInf μ ↦ scatteringOp Shat q')
      (L_right ∘L ((-L_inv) ∘L (-(L_left ∘L mulOpCLM)))) q := by
    change HasFDerivAt (L_right ∘ fun q' : LInf μ ↦ Ring.inverse (1 - Shat ∘L mulOp q')) _ q
    exact HasFDerivAt.comp q L_right.hasFDerivAt hinv
  have hrhs : HasFDerivAt (fun q' : LInf μ ↦ mulOp q' uᵢ) (mulOpCLM.flip uᵢ) q := by
    have h0 : HasFDerivAt (fun q' : LInf μ ↦ (mulOpCLM.flip uᵢ) q') (mulOpCLM.flip uᵢ) q :=
      (mulOpCLM.flip uᵢ).hasFDerivAt
    simpa only [ContinuousLinearMap.flip_apply, mulOpCLM_apply] using h0
  have hcomp := hS.clm_apply hrhs
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dq ↦ ?_
  have hS_def : Ring.inverse (1 - Shat ∘L mulOp q) * Shat = scatteringOp Shat q := rfl
  have halg : -(A_inv * (-(Shat * mulOp dq)) * A_inv) * Shat =
      scatteringOp Shat q * mulOp dq * scatteringOp Shat q := by
    dsimp only [A_inv]
    rw [mul_neg, neg_mul, neg_mul, neg_mul, neg_neg, ← hS_def]
    simp only [mul_assoc]
  have hterm : ((L_right ∘L ((-L_inv) ∘L (-(L_left ∘L mulOpCLM)))).flip (mulOp q uᵢ)) dq =
      scatteringOp Shat q (mulOp dq (scatteringOp Shat q (mulOp q uᵢ))) := by
    simp only [L_left, L_right, L_inv, compBilin, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.compL_apply, mulOpCLM_apply]
    change (-(A_inv * (-(Shat * mulOp dq)) * A_inv) * Shat) (mulOp q uᵢ) = _
    rw [halg]
    rfl
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply,
    mulOpCLM_apply, hterm, map_add]

end FrechetDerivative

/-! ### 3. Objective Functionals `J_j`, `J` and Algorithm 1 Adjoint-State Gradient -/

section AdjointStateAlgorithm

variable {μ : Measure E2}

/-- Single-source least-squares data misfit functional
`J_j(q) = (1 / 2) ‖T S(q)(q u_j^i) - d_j‖_2^2` (`eq. \eqref{inverse_set}`). -/
@[expose] def singleSourceMisfit {N : ℕ} (Shat : H2 μ →L[ℂ] H2 μ)
    (T : H2 μ →L[ℂ] EuclideanSpace ℂ (Fin N)) (uᵢ : H2 μ)
    (d : EuclideanSpace ℂ (Fin N)) (q : LInfReal μ) : ℝ :=
  (1 / 2 : ℝ) * ‖T (scatteringOp Shat (ofRealLInf q) (mulOp (ofRealLInf q) uᵢ)) - d‖ ^ 2

/-- Multi-source least-squares objective functional
`J(q) = \sum_{j=1}^M J_j(q)` (`eq. \eqref{inverse_set}`). -/
@[expose] def multiSourceMisfit {M N : ℕ} (Shat : H2 μ →L[ℂ] H2 μ)
    (T : H2 μ →L[ℂ] EuclideanSpace ℂ (Fin N)) (uᵢ : Fin M → H2 μ)
    (d : Fin M → EuclideanSpace ℂ (Fin N)) (q : LInfReal μ) : ℝ :=
  ∑ j : Fin M, singleSourceMisfit Shat T (uᵢ j) (d j) q

/-- Pointwise adjoint-state gradient expression from Algorithm 1:
`Re(u_2 (u_j^i + u_1))` where `u_1 = S(q)(q u_j^i)` and
`u_2 = S(q)(\overline{T†(T u_1 - d_j)})`. -/
@[expose] def adjointStateGradientFn {N : ℕ} (Shat : H2 μ →L[ℂ] H2 μ)
    (T : H2 μ →L[ℂ] EuclideanSpace ℂ (Fin N)) (q : LInfReal μ)
    (uᵢ : H2 μ) (d : EuclideanSpace ℂ (Fin N)) (x : E2) : ℝ :=
  let u₁ : H2 μ := scatteringOp Shat (ofRealLInf q) (mulOp (ofRealLInf q) uᵢ)
  let u₂ : H2 μ := scatteringOp Shat (ofRealLInf q) (star ((T†) (T u₁ - d)))
  (u₂ x * (uᵢ x + u₁ x)).re

private lemma integrable_mul_H2 (f g : H2 μ) : Integrable (fun x ↦ f x * g x) μ := by
  have h1 : Integrable (fun x ↦ inner ℂ (star g x) (f x)) μ :=
    L2.integrable_inner (star g) f
  refine h1.congr ?_
  filter_upwards [Lp.coeFn_star g] with x hxg
  simp [hxg]

/-- Integrability of the Algorithm 1 adjoint-state gradient `Re(u_2 (u_j^i + u_1))`
in `L¹(μ; ℝ)`. -/
theorem integrable_adjointStateGradientFn {N : ℕ} (Shat : H2 μ →L[ℂ] H2 μ)
    (T : H2 μ →L[ℂ] EuclideanSpace ℂ (Fin N)) (q : LInfReal μ)
    (uᵢ : H2 μ) (d : EuclideanSpace ℂ (Fin N)) :
    Integrable (adjointStateGradientFn Shat T q uᵢ d) μ := by
  set u₁ : H2 μ := scatteringOp Shat (ofRealLInf q) (mulOp (ofRealLInf q) uᵢ)
  set u₂ : H2 μ := scatteringOp Shat (ofRealLInf q) (star ((T†) (T u₁ - d)))
  have hprod : Integrable (fun x ↦ u₂ x * (uᵢ + u₁) x) μ := integrable_mul_H2 u₂ (uᵢ + u₁)
  have hprod' : Integrable (fun x ↦ u₂ x * (uᵢ x + u₁ x)) μ := by
    refine hprod.congr ?_
    filter_upwards [Lp.coeFn_add uᵢ u₁] with x hx
    simp only [Pi.add_apply] at hx
    rw [hx]
  exact Complex.reCLM.integrable_comp hprod'

/-- Algorithm 1 single-source adjoint-state gradient
`\nabla_q J_j(q) = Re(u_2 (u_j^i + u_1))` as an element of `L¹(μ; ℝ)`. -/
def adjointStateGradient {N : ℕ} (Shat : H2 μ →L[ℂ] H2 μ)
    (T : H2 μ →L[ℂ] EuclideanSpace ℂ (Fin N)) (q : LInfReal μ)
    (uᵢ : H2 μ) (d : EuclideanSpace ℂ (Fin N)) : MeasureTheory.Lp ℝ 1 μ :=
  (memLp_one_iff_integrable.mpr (integrable_adjointStateGradientFn Shat T q uᵢ d)).toLp
    (adjointStateGradientFn Shat T q uᵢ d)

/-- Pointwise a.e. evaluation of `adjointStateGradient`. -/
theorem adjointStateGradient_coeFn {N : ℕ} (Shat : H2 μ →L[ℂ] H2 μ)
    (T : H2 μ →L[ℂ] EuclideanSpace ℂ (Fin N)) (q : LInfReal μ)
    (uᵢ : H2 μ) (d : EuclideanSpace ℂ (Fin N)) :
    (adjointStateGradient Shat T q uᵢ d : E2 → ℝ) =ᵐ[μ] adjointStateGradientFn Shat T q uᵢ d :=
  (memLp_one_iff_integrable.mpr (integrable_adjointStateGradientFn Shat T q uᵢ d)).coeFn_toLp

/-- Algorithm 1 (`\label{algorithm}`, line 8) multi-source adjoint-state gradient
`\nabla_q J(q) = \sum_{j=1}^M \nabla_q J_j(q)` in `L¹(μ; ℝ)`. -/
def multiSourceAdjointGradient {M N : ℕ} (Shat : H2 μ →L[ℂ] H2 μ)
    (T : H2 μ →L[ℂ] EuclideanSpace ℂ (Fin N)) (q : LInfReal μ)
    (uᵢ : Fin M → H2 μ) (d : Fin M → EuclideanSpace ℂ (Fin N)) : MeasureTheory.Lp ℝ 1 μ :=
  ∑ j : Fin M, adjointStateGradient Shat T q (uᵢ j) (d j)

private lemma ae_norm_le_LInfReal (dq : LInfReal μ) : ∀ᵐ x ∂μ, ‖dq x‖ ≤ ‖dq‖ := by
  have h1 : ∀ᵐ x ∂μ, ‖dq x‖ₑ ≤ eLpNormEssSup (dq : E2 → ℝ) μ := ae_le_eLpNormEssSup
  have h2 : eLpNormEssSup (dq : E2 → ℝ) μ = ENNReal.ofReal ‖dq‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable dq), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top dq)]
  filter_upwards [h1] with x hx
  rw [h2, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg dq)] at hx
  exact hx

private lemma integrable_LInfReal_mul {g : E2 → ℝ} (hg : Integrable g μ) (dq : LInfReal μ) :
    Integrable (fun x ↦ dq x * g x) μ := by
  refine (hg.norm.const_mul ‖dq‖).mono'
    ((Lp.aestronglyMeasurable dq).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_norm_le_LInfReal dq] with x hdq
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hdq (norm_nonneg _)

private def LInfRealIntegralLinearMap {g : E2 → ℝ} (hg : Integrable g μ) :
    LInfReal μ →ₗ[ℝ] ℝ where
  toFun dq := ∫ x, dq x * g x ∂μ
  map_add' dq₁ dq₂ := by
    have h1 := integrable_LInfReal_mul hg dq₁
    have h2 := integrable_LInfReal_mul hg dq₂
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add dq₁ dq₂] with x hx
    simp only [Pi.add_apply] at hx
    rw [hx, add_mul]
  map_smul' c dq := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c dq] with x hx
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    rw [hx, mul_assoc]

/-- Bounded `ℝ`-linear functional `δq ↦ ∫ δq(x) g(x) dμ(x)` pairing `L^∞(μ; ℝ)` with
`g ∈ L¹(μ; ℝ)`. -/
def LInfRealPairingCLM {g : E2 → ℝ} (hg : Integrable g μ) : LInfReal μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous (LInfRealIntegralLinearMap hg) (∫ x, ‖g x‖ ∂μ) (fun dq ↦ by
    calc ‖LInfRealIntegralLinearMap hg dq‖
        ≤ ∫ x, ‖dq x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖dq‖ * ‖g x‖ ∂μ := by
          refine integral_mono_ae
            (integrable_LInfReal_mul hg dq).norm (hg.norm.const_mul ‖dq‖) ?_
          filter_upwards [ae_norm_le_LInfReal dq] with x hdq
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hdq (norm_nonneg _)
      _ = (∫ x, ‖g x‖ ∂μ) * ‖dq‖ := by
          rw [integral_const_mul, mul_comm])

/-- Evaluation of `LInfRealPairingCLM`. -/
@[simp, grind =]
theorem LInfRealPairingCLM_apply {g : E2 → ℝ} (hg : Integrable g μ) (dq : LInfReal μ) :
    LInfRealPairingCLM hg dq = ∫ x, dq x * g x ∂μ :=
  LinearMap.mkContinuous_apply _ _ _ dq

private def ofRealLInfCLM : LInfReal μ →L[ℝ] LInf μ :=
  LinearMap.mkContinuous
    { toFun := ofRealLInf
      map_add' := ofRealLInf_add
      map_smul' := fun c q ↦ by
        simp only [RingHom.id_apply]
        exact ofRealLInf_smul c q }
    1
    (fun q ↦ by
      dsimp
      rw [one_mul, norm_ofRealLInf])

private lemma hasFDerivAt_ofRealLInf (q : LInfReal μ) :
    HasFDerivAt (ofRealLInf (μ := μ)) ofRealLInfCLM q := by
  have hfun : (ofRealLInfCLM (μ := μ) : LInfReal μ → LInf μ) = ofRealLInf :=
    funext fun q' ↦ LinearMap.mkContinuous_apply _ _ _ q'
  rw [← hfun]
  exact ofRealLInfCLM.hasFDerivAt

/-- **Algorithm 1 Fréchet Gradient Theorem (Single Source)**:
Under the conjugate-adjoint symmetry `\hat{S}† = conjOp \hat{S}` (Theorem A.1), the single-source
inverse-medium misfit `J_j(q) = (1/2) ‖T S(q)(q u_j^i) - d_j‖_2^2` is Fréchet differentiable at
`q ∈ L^∞(μ; ℝ)` with derivative
`D_q J_j(q)(δq) = ∫ δq(x) Re(u_2(x) (u_j^i(x) + u_1(x))) dμ(x)`,
where `u_1 = S(q)(q u_j^i)` and `u_2 = S(q)(\overline{T† (T u_1 - d_j)})`. -/
theorem hasFDerivAt_singleSourceMisfit {N : ℕ} {Shat : H2 μ →L[ℂ] H2 μ}
    (hShat : Shat† = conjOp Shat) (T : H2 μ →L[ℂ] EuclideanSpace ℂ (Fin N))
    {q : LInfReal μ} (hq : IsLippmannSchwingerInvertible Shat (ofRealLInf q))
    (uᵢ : H2 μ) (d : EuclideanSpace ℂ (Fin N)) :
    HasFDerivAt (singleSourceMisfit Shat T uᵢ d)
      (LInfRealPairingCLM (integrable_adjointStateGradientFn Shat T q uᵢ d)) q := by
  let dFwd : LInfReal μ →L[ℝ] H2 μ :=
    ((scatteringOp Shat (ofRealLInf q) ∘L
        mulOpCLM.flip
          (uᵢ + scatteringOp Shat (ofRealLInf q) (mulOp (ofRealLInf q) uᵢ))).restrictScalars
      ℝ).comp ofRealLInfCLM
  have hfwd_ℝ : HasFDerivAt
      (fun q' : LInfReal μ ↦ scatteringOp Shat (ofRealLInf q') (mulOp (ofRealLInf q') uᵢ))
      dFwd q :=
    ((hasFDerivAt_forwardState hq uᵢ).restrictScalars ℝ).comp (x := q) (hasFDerivAt_ofRealLInf q)
  have hres : HasFDerivAt
      (fun q' : LInfReal μ ↦ T (scatteringOp Shat (ofRealLInf q') (mulOp (ofRealLInf q') uᵢ)) - d)
      ((T.restrictScalars ℝ).comp dFwd) q :=
    ((T.restrictScalars ℝ).hasFDerivAt.comp (x := q) hfwd_ℝ).sub_const d
  have hJ : HasFDerivAt (singleSourceMisfit Shat T uᵢ d)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (T (scatteringOp Shat (ofRealLInf q)
          (mulOp (ofRealLInf q) uᵢ)) - d)).comp ((T.restrictScalars ℝ).comp dFwd))) q :=
    (hres.norm_sq).const_smul (1 / 2 : ℝ)
  refine hJ.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dq ↦ ?_
  rw [LInfRealPairingCLM_apply]
  set u₁ : H2 μ := scatteringOp Shat (ofRealLInf q) (mulOp (ofRealLInf q) uᵢ)
  set r : EuclideanSpace ℂ (Fin N) := T u₁ - d
  set w : H2 μ := mulOp (ofRealLInf dq) (uᵢ + u₁)
  have hof : ofRealLInfCLM dq = ofRealLInf dq := LinearMap.mkContinuous_apply _ _ _ dq
  have hlin : ((1 / 2 : ℝ) • (2 • (innerSL ℝ r).comp ((T.restrictScalars ℝ).comp dFwd))) dq =
      (@inner ℂ _ _ r (T (scatteringOp Shat (ofRealLInf q) w))).re := by
    simp only [dFwd, smul_apply, smul_eq_mul, two_nsmul, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.flip_apply,
      mulOpCLM_apply, hof]
    have hre : @inner ℝ _ _ r (T (scatteringOp Shat (ofRealLInf q) w)) =
        (@inner ℂ _ _ r (T (scatteringOp Shat (ofRealLInf q) w))).re := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.inner, Complex.re_sum]
    change (1 / 2 : ℝ) * (@inner ℝ _ _ r (T (scatteringOp Shat (ofRealLInf q) w)) +
        @inner ℝ _ _ r (T (scatteringOp Shat (ofRealLInf q) w))) = _
    rw [hre]
    ring
  rw [hlin]
  have hadj : @inner ℂ _ _ r (T (scatteringOp Shat (ofRealLInf q) w)) =
      ⟪star (scatteringOp Shat (ofRealLInf q) (star (ContinuousLinearMap.adjoint T r))), w⟫_ℂ := by
    calc @inner ℂ _ _ r (T (scatteringOp Shat (ofRealLInf q) w))
        = ⟪ContinuousLinearMap.adjoint T r, scatteringOp Shat (ofRealLInf q) w⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left T (scatteringOp Shat (ofRealLInf q) w) r).symm
      _ = ⟪ContinuousLinearMap.adjoint (scatteringOp Shat (ofRealLInf q))
            (ContinuousLinearMap.adjoint T r), w⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left (scatteringOp Shat (ofRealLInf q)) w
            (ContinuousLinearMap.adjoint T r)).symm
      _ = ⟪conjOp (scatteringOp Shat (ofRealLInf q))
            (ContinuousLinearMap.adjoint T r), w⟫_ℂ := by
          rw [scatteringOp_adjoint hShat hq]
      _ = ⟪star (scatteringOp Shat (ofRealLInf q)
            (star (ContinuousLinearMap.adjoint T r))), w⟫_ℂ := by
          rw [conjOp_apply]
  rw [hadj]
  set u₂ : H2 μ := scatteringOp Shat (ofRealLInf q) (star (ContinuousLinearMap.adjoint T r))
  rw [inner_star_left_eq_integral_mul w u₂]
  have hint_prod : Integrable (fun x ↦ w x * u₂ x) μ := integrable_mul_H2 w u₂
  change Complex.reCLM (∫ x, w x * u₂ x ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm hint_prod]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_coeFn (ofRealLInf dq) (uᵢ + u₁), ofRealLInf_coeFn dq,
    Lp.coeFn_add uᵢ u₁] with x hx1 hx2 hx3
  simp only [Complex.reCLM_apply, Pi.add_apply] at hx3 ⊢
  rw [hx1, hx2, hx3]
  have hring : (dq x : ℂ) * (uᵢ x + u₁ x) * u₂ x = (dq x : ℂ) * (u₂ x * (uᵢ x + u₁ x)) := by ring
  rw [hring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- **Algorithm 1 Fréchet Gradient Theorem (Multi-Source)**:
The total objective `J(q) = \sum_{j=1}^M J_j(q)` is Fréchet differentiable at `q ∈ L^∞(μ; ℝ)`
with derivative `D_q J(q)(δq) = \sum_{j=1}^M ∫ δq(x) (\nabla_q J_j(q))(x) dμ(x)`. -/
theorem hasFDerivAt_multiSourceMisfit {M N : ℕ} {Shat : H2 μ →L[ℂ] H2 μ}
    (hShat : Shat† = conjOp Shat) (T : H2 μ →L[ℂ] EuclideanSpace ℂ (Fin N))
    {q : LInfReal μ} (hq : IsLippmannSchwingerInvertible Shat (ofRealLInf q))
    (uᵢ : Fin M → H2 μ) (d : Fin M → EuclideanSpace ℂ (Fin N)) :
    HasFDerivAt (multiSourceMisfit Shat T uᵢ d)
      (∑ j ∈ Finset.univ,
        LInfRealPairingCLM (integrable_adjointStateGradientFn Shat T q (uᵢ j) (d j))) q := by
  have hsum : multiSourceMisfit Shat T uᵢ d =
      ∑ j ∈ Finset.univ, singleSourceMisfit Shat T (uᵢ j) (d j) := by
    ext q'
    simp [multiSourceMisfit]
  rw [hsum]
  exact HasFDerivAt.sum fun j _ ↦ hasFDerivAt_singleSourceMisfit hShat T hq (uᵢ j) (d j)

end AdjointStateAlgorithm

end Papers.arxiv_2409_09480
