module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v3, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-!
# Quadratic Matrix Polynomials, Weighted Pseudospectra, and Pseudospectral Abscissa

Core definitions and structural properties for Section 1 of Mehrmann and Mengi
(`arXiv:2409.04297`):
- `RectQuadraticMatrixPoly`, `QuadraticMatrixPoly`, `eval`, `derivEval`
- `ParamQuadraticMatrixPoly`, `atParam`
- `PerturbWeights`, `scalingFun`, `scalingSq`
- `QuadraticMatrixPoly.pseudospectrum`, `RectQuadraticMatrixPoly.svPseudospectrum`,
  `QuadraticMatrixPoly.mem_pseudospectrum_iff_svPseudospectrum`
- `RectQuadraticMatrixPoly.pseudospectralAbscissa`,
  `RectQuadraticMatrixPoly.pseudospectralAbscissaEReal`
- Hermitian symmetry (`IsHermitian.conj_mem_svPseudospectrum_iff`) and real-analyticity of
  `s ↦ p_w(‖s‖)` away from zeros of `p_w`.

## Main declarations

- `Papers.arxiv_2409_04297.RectQuadraticMatrixPoly`
- `Papers.arxiv_2409_04297.QuadraticMatrixPoly`
- `Papers.arxiv_2409_04297.ParamQuadraticMatrixPoly`
- `Papers.arxiv_2409_04297.PerturbWeights`
- `Papers.arxiv_2409_04297.QuadraticMatrixPoly.mem_pseudospectrum_iff_svPseudospectrum`
- `Papers.arxiv_2409_04297.RectQuadraticMatrixPoly.exists_rightmost_mem_svPseudospectrum`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 1 and Section 2.2 Hermitian symmetry remark.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Complex Matrix
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

/-! ### Real analyticity helper for `Real.sqrt` -/

/-- `Real.sqrt` is real-analytic at any strictly positive real `x₀`. -/
theorem analyticAt_real_sqrt {x₀ : ℝ} (hx₀ : 0 < x₀) : AnalyticAt ℝ Real.sqrt x₀ := by
  let divCLM : ℝ →L[ℝ] ℝ := x₀⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hdiv_eq : (divCLM : ℝ → ℝ) = fun t ↦ t / x₀ := by
    ext t; simp [divCLM, div_eq_inv_mul]
  have hdiv : AnalyticAt ℝ (fun t : ℝ ↦ t / x₀) x₀ := by
    rw [← hdiv_eq]; exact divCLM.analyticAt x₀
  have hnear : AnalyticAt ℝ (TauCeti.sqrtNearOne ℝ) (x₀ / x₀) := by
    simpa [div_self hx₀.ne'] using (TauCeti.analyticAt_sqrtNearOne (A := ℝ))
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ Real.sqrt x₀ * TauCeti.sqrtNearOne ℝ (t / x₀)) x₀ :=
    analyticAt_const.mul (hnear.comp_of_eq hdiv rfl)
  refine hcomp.congr ?_
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t / x₀) (𝓝 x₀) (𝓝 1) := by
    rw [show (1 : ℝ) = x₀ / x₀ from (div_self hx₀.ne').symm]
    exact (continuousAt_id.div_const x₀).tendsto
  have hev_sq : ∀ᶠ t in 𝓝 x₀,
      TauCeti.sqrtNearOne ℝ (t / x₀) * TauCeti.sqrtNearOne ℝ (t / x₀) = t / x₀ :=
    hlim.eventually (TauCeti.eventually_mul_self_sqrtNearOne (A := ℝ))
  have hev_pos : ∀ᶠ t in 𝓝 x₀, 0 < TauCeti.sqrtNearOne ℝ (t / x₀) := by
    have hc : ContinuousAt (fun t : ℝ ↦ TauCeti.sqrtNearOne ℝ (t / x₀)) x₀ := by
      have hs : ContinuousAt (TauCeti.sqrtNearOne ℝ) (x₀ / x₀) := by
        simpa [div_self hx₀.ne'] using (TauCeti.continuousAt_sqrtNearOne (A := ℝ))
      exact hs.comp_of_eq (continuousAt_id.div_const x₀) rfl
    refine hc.eventually (IsOpen.mem_nhds isOpen_Ioi ?_)
    simp [div_self hx₀.ne', TauCeti.sqrtNearOne_one]
  filter_upwards [hev_sq, hev_pos] with t hsq htpos
  have hprod_eq : (Real.sqrt x₀ * TauCeti.sqrtNearOne ℝ (t / x₀)) *
      (Real.sqrt x₀ * TauCeti.sqrtNearOne ℝ (t / x₀)) = t := by
    calc (Real.sqrt x₀ * TauCeti.sqrtNearOne ℝ (t / x₀)) *
          (Real.sqrt x₀ * TauCeti.sqrtNearOne ℝ (t / x₀))
        = (Real.sqrt x₀ * Real.sqrt x₀) *
          (TauCeti.sqrtNearOne ℝ (t / x₀) * TauCeti.sqrtNearOne ℝ (t / x₀)) := by ring
      _ = x₀ * (t / x₀) := by rw [Real.mul_self_sqrt hx₀.le, hsq]
      _ = t := mul_div_cancel₀ t hx₀.ne'
  have hrt : 0 ≤ Real.sqrt x₀ * TauCeti.sqrtNearOne ℝ (t / x₀) :=
    mul_nonneg (Real.sqrt_nonneg _) htpos.le
  conv_rhs => rw [← hprod_eq, Real.sqrt_mul_self hrt]

/-! ### Quadratic matrix polynomials and parameter-dependent families -/

/-- A quadratic matrix polynomial $P(\lambda) = \lambda^2 M + \lambda C + K$ with
$M, C, K \in \mathbb{C}^{m \times n}$ (square when $m = n$, tall when projected). -/
@[ext]
structure RectQuadraticMatrixPoly (m n : ℕ) where
  /-- Leading quadratic coefficient matrix `M`. -/
  M : Matrix (Fin m) (Fin n) ℂ
  /-- Linear coefficient matrix `C`. -/
  C : Matrix (Fin m) (Fin n) ℂ
  /-- Constant coefficient matrix `K`. -/
  K : Matrix (Fin m) (Fin n) ℂ

/-- Square quadratic matrix polynomial $P(\lambda) = \lambda^2 M + \lambda C + K$ on `Fin n`. -/
abbrev QuadraticMatrixPoly (n : ℕ) := RectQuadraticMatrixPoly n n

namespace RectQuadraticMatrixPoly

variable {m n : ℕ}

/-- Evaluate `P` at `z : ℂ`: $P(z) = z^2 M + z C + K$. -/
def eval (P : RectQuadraticMatrixPoly m n) (z : ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  z ^ 2 • P.M + z • P.C + P.K

theorem eval_def (P : RectQuadraticMatrixPoly m n) (z : ℂ) :
    P.eval z = z ^ 2 • P.M + z • P.C + P.K := rfl

/-- Evaluate the derivative polynomial $P'(z) = 2 z M + C$. -/
def derivEval (P : RectQuadraticMatrixPoly m n) (z : ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  (2 * z) • P.M + P.C

theorem derivEval_def (P : RectQuadraticMatrixPoly m n) (z : ℂ) :
    P.derivEval z = (2 * z) • P.M + P.C := rfl

/-- Evaluate `P` at `s : Fin 2 → ℝ` as $P(s_0 + i s_1)$. -/
def evalReal (P : RectQuadraticMatrixPoly m n) (s : Fin 2 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  P.eval ((s 0 : ℂ) + (s 1 : ℂ) * I)

theorem evalReal_def (P : RectQuadraticMatrixPoly m n) (s : Fin 2 → ℝ) :
    P.evalReal s = P.eval ((s 0 : ℂ) + (s 1 : ℂ) * I) := rfl

/-- $P(z)$ is continuous in `z : ℂ`. -/
theorem continuous_eval (P : RectQuadraticMatrixPoly m n) : Continuous P.eval := by
  unfold eval
  fun_prop

/-- $P(z)$ is complex analytic everywhere on `ℂ`. -/
theorem analyticOnNhd_eval (P : RectQuadraticMatrixPoly m n) : AnalyticOnNhd ℂ P.eval Set.univ := by
  intro z _
  unfold eval
  exact (((analyticAt_id.pow 2).smul analyticAt_const).add
    (analyticAt_id.smul analyticAt_const)).add analyticAt_const

/-- Real-coordinate Taylor identity $P(x + i y) = P(x) + i y P'(x) + (i y)^2 M$. -/
theorem eval_add_mul_I (P : RectQuadraticMatrixPoly m n) (x y : ℝ) :
    P.eval ((x : ℂ) + (y : ℂ) * I) =
      P.eval (x : ℂ) + ((y : ℂ) * I) • P.derivEval (x : ℂ) + ((y : ℂ) * I) ^ 2 • P.M := by
  simp only [eval, derivEval, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Imaginary-coordinate Taylor identity $P(x + i y) = P(iy) + x P'(iy) + x^2 M$. -/
theorem eval_real_add_imag (P : RectQuadraticMatrixPoly m n) (x y : ℝ) :
    P.eval ((x : ℂ) + (y : ℂ) * I) =
      P.eval ((y : ℂ) * I) + (x : ℂ) • P.derivEval ((y : ℂ) * I) + (x : ℂ) ^ 2 • P.M := by
  simp only [eval, derivEval, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `P` is Hermitian when `M`, `C`, and `K` are Hermitian. -/
def IsHermitian (P : QuadraticMatrixPoly n) : Prop :=
  P.M.IsHermitian ∧ P.C.IsHermitian ∧ P.K.IsHermitian

theorem IsHermitian_iff (P : QuadraticMatrixPoly n) :
    P.IsHermitian ↔ P.M.IsHermitian ∧ P.C.IsHermitian ∧ P.K.IsHermitian := Iff.rfl

theorem IsHermitian.eval_conj {P : QuadraticMatrixPoly n} (hP : P.IsHermitian) (z : ℂ) :
    P.eval (starRingEnd ℂ z) = (P.eval z)ᴴ := by
  rcases hP with ⟨hM, hC, hK⟩
  ext i j
  have hMij : starRingEnd ℂ (P.M j i) = P.M i j := by
    change star (P.M j i) = P.M i j; exact hM.apply i j
  have hCij : starRingEnd ℂ (P.C j i) = P.C i j := by
    change star (P.C j i) = P.C i j; exact hC.apply i j
  have hKij : starRingEnd ℂ (P.K j i) = P.K i j := by
    change star (P.K j i) = P.K i j; exact hK.apply i j
  simp only [eval, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply,
    ← starRingEnd_apply]
  rw [map_add, map_add, map_mul, map_mul, map_pow, hMij, hCij, hKij]

end RectQuadraticMatrixPoly

/-- Parameter-dependent quadratic matrix polynomial (`eq:par_dep_mat_poly`, `eq:par_dependent_mats`)
defined on an open set `Ω ⊆ (Fin d → ℝ)` as real-analytic linear combinations of fixed matrices
$M_i, C_j, K_\ell \in \mathbb{C}^{n \times n}$. -/
structure ParamQuadraticMatrixPoly (n d sm sc sk : ℕ) where
  /-- Open parameter domain `Ω ⊆ ℝ^d`. -/
  domain : Set (Fin d → ℝ)
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Mass basis matrices $M_i$. -/
  MMat : Fin sm → Matrix (Fin n) (Fin n) ℂ
  /-- Damping basis matrices $C_j$. -/
  CMat : Fin sc → Matrix (Fin n) (Fin n) ℂ
  /-- Stiffness basis matrices $K_\ell$. -/
  KMat : Fin sk → Matrix (Fin n) (Fin n) ℂ
  /-- Scalar mass coefficients $\psi_i$. -/
  psi : Fin sm → (Fin d → ℝ) → ℝ
  /-- Scalar damping coefficients $\zeta_j$. -/
  zeta : Fin sc → (Fin d → ℝ) → ℝ
  /-- Scalar stiffness coefficients $\kappa_\ell$. -/
  kappa : Fin sk → (Fin d → ℝ) → ℝ
  /-- Real-analyticity of $\psi_i$ on `domain`. -/
  analyticOnNhd_psi : ∀ i, AnalyticOnNhd ℝ (psi i) domain
  /-- Real-analyticity of $\zeta_j$ on `domain`. -/
  analyticOnNhd_zeta : ∀ j, AnalyticOnNhd ℝ (zeta j) domain
  /-- Real-analyticity of $\kappa_\ell$ on `domain`. -/
  analyticOnNhd_kappa : ∀ l, AnalyticOnNhd ℝ (kappa l) domain

namespace ParamQuadraticMatrixPoly

variable {n d sm sc sk : ℕ} (P : ParamQuadraticMatrixPoly n d sm sc sk)

/-- Mass matrix $M(\nu) = \sum_{i=1}^{\mathsf{m}} \psi_i(\nu) M_i$. -/
def M (ν : Fin d → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ i, (P.psi i ν : ℂ) • P.MMat i

theorem M_def (ν : Fin d → ℝ) : P.M ν = ∑ i, (P.psi i ν : ℂ) • P.MMat i := rfl

/-- Damping matrix $C(\nu) = \sum_{j=1}^{\mathsf{c}} \zeta_j(\nu) C_j$. -/
def C (ν : Fin d → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j, (P.zeta j ν : ℂ) • P.CMat j

theorem C_def (ν : Fin d → ℝ) : P.C ν = ∑ j, (P.zeta j ν : ℂ) • P.CMat j := rfl

/-- Stiffness matrix $K(\nu) = \sum_{\ell=1}^{\mathsf{k}} \kappa_\ell(\nu) K_\ell$. -/
def K (ν : Fin d → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ l, (P.kappa l ν : ℂ) • P.KMat l

theorem K_def (ν : Fin d → ℝ) : P.K ν = ∑ l, (P.kappa l ν : ℂ) • P.KMat l := rfl

/-- Evaluated quadratic matrix polynomial $P(\cdot; \nu)$ at parameter $\nu$. -/
def atParam (ν : Fin d → ℝ) : QuadraticMatrixPoly n where
  M := P.M ν
  C := P.C ν
  K := P.K ν

theorem atParam_def (ν : Fin d → ℝ) :
    P.atParam ν = ⟨P.M ν, P.C ν, P.K ν⟩ := rfl

@[simp]
theorem atParam_M (ν : Fin d → ℝ) : (P.atParam ν).M = P.M ν := rfl

@[simp]
theorem atParam_C (ν : Fin d → ℝ) : (P.atParam ν).C = P.C ν := rfl

@[simp]
theorem atParam_K (ν : Fin d → ℝ) : (P.atParam ν).K = P.K ν := rfl

theorem eval_atParam (ν : Fin d → ℝ) (z : ℂ) :
    (P.atParam ν).eval z = z ^ 2 • P.M ν + z • P.C ν + P.K ν := rfl

theorem analyticOnNhd_M : AnalyticOnNhd ℝ P.M P.domain := by
  intro ν hν
  unfold M
  refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
  have hre : AnalyticAt ℝ (fun μ ↦ (P.psi i μ : ℂ)) ν :=
    (Complex.ofRealCLM.analyticAt _).comp (P.analyticOnNhd_psi i ν hν)
  exact hre.smul analyticAt_const

theorem analyticOnNhd_C : AnalyticOnNhd ℝ P.C P.domain := by
  intro ν hν
  unfold C
  refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  have hre : AnalyticAt ℝ (fun μ ↦ (P.zeta j μ : ℂ)) ν :=
    (Complex.ofRealCLM.analyticAt _).comp (P.analyticOnNhd_zeta j ν hν)
  exact hre.smul analyticAt_const

theorem analyticOnNhd_K : AnalyticOnNhd ℝ P.K P.domain := by
  intro ν hν
  unfold K
  refine Finset.analyticAt_fun_sum _ fun l _ ↦ ?_
  have hre : AnalyticAt ℝ (fun μ ↦ (P.kappa l μ : ℂ)) ν :=
    (Complex.ofRealCLM.analyticAt _).comp (P.analyticOnNhd_kappa l ν hν)
  exact hre.smul analyticAt_const

private def coordCLM (k : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  { toFun := fun s ↦ s k
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_apply k }

/-- The joint map $(\nu, s) \mapsto P(s_0 + i s_1; \nu)$ is real-analytic on `P.domain ×ˢ univ`. -/
theorem analyticOnNhd_evalJoint :
    AnalyticOnNhd ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ (P.atParam p.1).evalReal p.2)
      (P.domain ×ˢ Set.univ) := by
  intro p hp
  have hM : AnalyticAt ℝ (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.M q.1) p :=
    (P.analyticOnNhd_M p.1 hp.1).comp analyticAt_fst
  have hC : AnalyticAt ℝ (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.C q.1) p :=
    (P.analyticOnNhd_C p.1 hp.1).comp analyticAt_fst
  have hK : AnalyticAt ℝ (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.K q.1) p :=
    (P.analyticOnNhd_K p.1 hp.1).comp analyticAt_fst
  let zFun : (Fin 2 → ℝ) → ℂ := fun s ↦ (s 0 : ℂ) + (s 1 : ℂ) * I
  have hz_s : AnalyticAt ℝ zFun p.2 := by
    have h0 : AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ (s 0 : ℂ)) p.2 :=
      (Complex.ofRealCLM.analyticAt _).comp ((coordCLM 0).analyticAt p.2)
    have h1 : AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ (s 1 : ℂ)) p.2 :=
      (Complex.ofRealCLM.analyticAt _).comp ((coordCLM 1).analyticAt p.2)
    exact h0.add (h1.mul analyticAt_const)
  have hz : AnalyticAt ℝ (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ zFun q.2) p :=
    hz_s.comp analyticAt_snd
  change AnalyticAt ℝ (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦
    zFun q.2 ^ 2 • P.M q.1 + zFun q.2 • P.C q.1 + P.K q.1) p
  have hsmul : ∀ (a : ((Fin d → ℝ) × (Fin 2 → ℝ)) → ℂ)
      (B : ((Fin d → ℝ) × (Fin 2 → ℝ)) → Matrix (Fin n) (Fin n) ℂ),
      AnalyticAt ℝ a p → AnalyticAt ℝ B p → AnalyticAt ℝ (fun q ↦ a q • B q) p := by
    intro a B ha hB
    let L : ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      ContinuousLinearMap.lsmul ℝ ℂ
    exact (L.analyticAt_bilinear (a p, B p)).comp₂ ha hB
  exact ((hsmul _ _ (hz.pow 2) hM).add (hsmul _ _ hz hC)).add hK

end ParamQuadraticMatrixPoly

/-! ### Perturbation weights and scaling function $p_w$ -/

/-- Nonnegative perturbation weights $(w_m, w_c, w_k)$ (`eq:defn_psa`, `eq:scaling_function`). -/
@[ext]
structure PerturbWeights where
  /-- Weight on quadratic perturbations $\Delta M$. -/
  wm : ℝ
  /-- Weight on linear perturbations $\Delta C$. -/
  wc : ℝ
  /-- Weight on constant perturbations $\Delta K$. -/
  wk : ℝ
  /-- Nonnegativity of `wm`. -/
  wm_nonneg : 0 ≤ wm
  /-- Nonnegativity of `wc`. -/
  wc_nonneg : 0 ≤ wc
  /-- Nonnegativity of `wk`. -/
  wk_nonneg : 0 ≤ wk

namespace PerturbWeights

/-- Polynomial $p_w^2(r) = w_m^2 r^4 + w_c^2 r^2 + w_k^2$. -/
def scalingSq (w : PerturbWeights) (r : ℝ) : ℝ :=
  w.wm ^ 2 * r ^ 4 + w.wc ^ 2 * r ^ 2 + w.wk ^ 2

theorem scalingSq_def (w : PerturbWeights) (r : ℝ) :
    w.scalingSq r = w.wm ^ 2 * r ^ 4 + w.wc ^ 2 * r ^ 2 + w.wk ^ 2 := rfl

theorem scalingSq_nonneg (w : PerturbWeights) (r : ℝ) : 0 ≤ w.scalingSq r := by
  unfold scalingSq; positivity

/-- Scaling function $p_w(r) = \sqrt{w_m^2 r^4 + w_c^2 r^2 + w_k^2}$ (`eq:scaling_function`). -/
def scalingFun (w : PerturbWeights) (r : ℝ) : ℝ :=
  Real.sqrt (w.scalingSq r)

theorem scalingFun_def (w : PerturbWeights) (r : ℝ) :
    w.scalingFun r = Real.sqrt (w.scalingSq r) := rfl

@[simp]
theorem scalingFun_sq (w : PerturbWeights) (r : ℝ) : w.scalingFun r ^ 2 = w.scalingSq r :=
  Real.sq_sqrt (w.scalingSq_nonneg r)

theorem scalingFun_nonneg (w : PerturbWeights) (r : ℝ) : 0 ≤ w.scalingFun r :=
  Real.sqrt_nonneg _

theorem continuous_scalingFun (w : PerturbWeights) : Continuous w.scalingFun := by
  unfold scalingFun scalingSq; fun_prop

theorem scalingFun_pos_iff (w : PerturbWeights) (r : ℝ) :
    0 < w.scalingFun r ↔ w.scalingFun r ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (w.scalingFun_nonneg r) h.symm⟩

private def coordCLM2 (k : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  { toFun := fun s ↦ s k
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_apply k }

/-- Real-analyticity of $s \mapsto p_w(\|s\|)$ at every $s \in \mathbb{R}^2$ where
$p_w(\|s\|) \neq 0$. Notice $\|s\|^2 = s_0^2 + s_1^2$ is polynomial, so no singularity occurs at
$s = 0$ when $w_k > 0$. -/
theorem analyticAt_scalingFun_norm (w : PerturbWeights) {s₀ : Fin 2 → ℝ}
    (hs₀ : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0) :
    AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2))) s₀ := by
  have hsq : ∀ s : Fin 2 → ℝ,
      w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2)) =
        Real.sqrt (w.wm ^ 2 * (s 0 ^ 2 + s 1 ^ 2) ^ 2 +
          w.wc ^ 2 * (s 0 ^ 2 + s 1 ^ 2) + w.wk ^ 2) := by
    intro s
    have hnn : 0 ≤ s 0 ^ 2 + s 1 ^ 2 := by positivity
    simp only [scalingFun, scalingSq]
    have h4 : Real.sqrt (s 0 ^ 2 + s 1 ^ 2) ^ 4 = (s 0 ^ 2 + s 1 ^ 2) ^ 2 := by
      calc Real.sqrt (s 0 ^ 2 + s 1 ^ 2) ^ 4
          = (Real.sqrt (s 0 ^ 2 + s 1 ^ 2) ^ 2) ^ 2 := by ring
        _ = (s 0 ^ 2 + s 1 ^ 2) ^ 2 := by rw [Real.sq_sqrt hnn]
    rw [h4, Real.sq_sqrt hnn]
  simp_rw [hsq]
  have hpoly : AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦
      w.wm ^ 2 * (s 0 ^ 2 + s 1 ^ 2) ^ 2 + w.wc ^ 2 * (s 0 ^ 2 + s 1 ^ 2) + w.wk ^ 2) s₀ := by
    have h0 : AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ s 0) s₀ := (coordCLM2 0).analyticAt s₀
    have h1 : AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ s 1) s₀ := (coordCLM2 1).analyticAt s₀
    have hn : AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ s 0 ^ 2 + s 1 ^ 2) s₀ :=
      (h0.pow 2).add (h1.pow 2)
    exact ((analyticAt_const.mul (hn.pow 2)).add (analyticAt_const.mul hn)).add analyticAt_const
  have hpos : 0 < w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) ^ 2 +
      w.wc ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wk ^ 2 := by
    have hne : Real.sqrt (w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) ^ 2 +
        w.wc ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wk ^ 2) ≠ 0 := by
      simpa [hsq s₀] using hs₀
    exact lt_of_le_of_ne (by positivity) (fun h ↦ hne (by rw [← h, Real.sqrt_zero]))
  exact (analyticAt_real_sqrt hpos).comp_of_eq hpoly rfl

end PerturbWeights

/-! ### Weighted $\epsilon$-pseudospectrum, characterization (`eq:char`), and abscissa -/

section Pseudospectrum

/-- Horizontal block concatenation $[\Delta M \;\; \Delta C \;\; \Delta K]$ as an
$m \times (3 n)$ matrix. -/
def horizBlock3 {m n : ℕ} (ΔM ΔC ΔK : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m) (Fin 3 × Fin n) ℂ :=
  Matrix.of fun i p ↦ match p.1 with
    | 0 => ΔM i p.2
    | 1 => ΔC i p.2
    | 2 => ΔK i p.2

/-- Perturbation-based weighted $\epsilon$-pseudospectrum $\Lambda_\epsilon(P)$ (`eq:defn_psa`). -/
def QuadraticMatrixPoly.pseudospectrum {n : ℕ} (P : QuadraticMatrixPoly n) (w : PerturbWeights)
    (ε : ℝ) : Set ℂ :=
  { z : ℂ | ∃ ΔM ΔC ΔK : Matrix (Fin n) (Fin n) ℂ,
      ‖horizBlock3 ΔM ΔC ΔK‖ ≤ ε ∧
      (P.eval z + ((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC +
        (w.wk : ℂ) • ΔK).det = 0 }

@[simp]
theorem QuadraticMatrixPoly.mem_pseudospectrum_iff {n : ℕ} (P : QuadraticMatrixPoly n)
    (w : PerturbWeights) (ε : ℝ) (z : ℂ) :
    z ∈ P.pseudospectrum w ε ↔
      ∃ ΔM ΔC ΔK : Matrix (Fin n) (Fin n) ℂ,
        ‖horizBlock3 ΔM ΔC ΔK‖ ≤ ε ∧
        (P.eval z + ((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC +
          (w.wk : ℂ) • ΔK).det = 0 :=
  Iff.rfl

/-- Finite eigenvalues $\Lambda(P) := \{ z \in \mathbb{C} \mid \det(P(z)) = 0 \}$ of a square
quadratic matrix polynomial. -/
def QuadraticMatrixPoly.eigenvalues {n : ℕ} (P : QuadraticMatrixPoly n) : Set ℂ :=
  { z : ℂ | (P.eval z).det = 0 }

@[simp]
theorem QuadraticMatrixPoly.mem_eigenvalues_iff {n : ℕ} (P : QuadraticMatrixPoly n) (z : ℂ) :
    z ∈ P.eigenvalues ↔ (P.eval z).det = 0 := Iff.rfl

/-- Singular-value characterization of $\Lambda_\epsilon(P)$ (valid for square `n × n` and tall
rectangular `m × n` projected polynomials, `eq:char` and `eq:red_psa`). -/
def RectQuadraticMatrixPoly.svPseudospectrum {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε : ℝ) : Set ℂ :=
  { z : ℂ | (P.eval z).minSingularValue ≤ ε * w.scalingFun ‖z‖ }

@[simp]
theorem RectQuadraticMatrixPoly.mem_svPseudospectrum_iff {m n : ℕ}
    (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε : ℝ) (z : ℂ) :
    z ∈ P.svPseudospectrum w ε ↔ (P.eval z).minSingularValue ≤ ε * w.scalingFun ‖z‖ :=
  Iff.rfl

/-- A tall or square complex matrix `A : Matrix (Fin m) (Fin n) ℂ` (`0 < n ≤ m`) admits consistent
unit left and right singular vectors `u, v` realizing `σ_min(A)`. -/
theorem exists_unit_singularVectors_minSingularValue {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ u : EuclideanSpace ℂ (Fin m), ∃ v : EuclideanSpace ℂ (Fin n),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      A.toEuclideanLin v = (A.minSingularValue : ℂ) • u ∧
      A.toEuclideanLin.adjoint u = (A.minSingularValue : ℂ) • v := by
  have hdn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have hdm : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = m := finrank_euclideanSpace_fin
  let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
    ⟨n - 1, by rw [hdn]; exact Nat.sub_lt hn zero_lt_one⟩
  let v := A.toEuclideanLin.rightSingularBasis i₀
  have hv_norm : ‖v‖ = 1 := A.toEuclideanLin.rightSingularBasis.norm_eq_one i₀
  have hσ_eq : A.toEuclideanLin.singularValues i₀ = A.minSingularValue := by
    simp [Matrix.minSingularValue_def, i₀]
  obtain ⟨w, hw⟩ := A.toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector
  let j₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin m))) :=
    ⟨n - 1, by rw [hdm]; exact lt_of_lt_of_le (Nat.sub_lt hn zero_lt_one) hnm⟩
  refine ⟨w j₀, v, w.norm_eq_one j₀, hv_norm, ?_, ?_⟩
  · by_cases hσ0 : A.toEuclideanLin.singularValues i₀ = 0
    · rw [hσ_eq] at hσ0
      rw [hσ0, Complex.ofReal_zero, zero_smul]
      exact A.toEuclideanLin.apply_rightSingularBasis_eq_zero_iff.mpr (by simpa [hσ_eq] using hσ0)
    · have hwj : w j₀ = A.toEuclideanLin.leftSingularVector i₀ := hw i₀ j₀ rfl hσ0
      rw [hwj, ← hσ_eq]
      exact A.toEuclideanLin.apply_rightSingularBasis i₀
  · by_cases hσ0 : A.toEuclideanLin.singularValues i₀ = 0
    · rw [hσ_eq] at hσ0
      rw [hσ0, Complex.ofReal_zero, zero_smul]
      apply ext_inner_right ℂ
      intro x
      rw [LinearMap.adjoint_inner_left, inner_zero_left]
      have hx : A.toEuclideanLin x =
          ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))),
            ((A.toEuclideanLin.singularValues (k : ℕ) : ℝ) : ℂ) •
              ⟪A.toEuclideanLin.rightSingularBasis k, x⟫_ℂ •
                A.toEuclideanLin.leftSingularVector k :=
        A.toEuclideanLin.apply_eq_sum_singularValues_smul x
      rw [hx, inner_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hσk : A.toEuclideanLin.singularValues k = 0
      · simp [hσk]
      · have hkne : k.1 ≠ j₀.1 := by
          intro heq
          have hk0 : k = i₀ := Fin.ext heq
          exact hσk (by simpa [hk0, hσ_eq] using hσ0)
        have hkm : (k : ℕ) < Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) :=
          Nat.lt_of_lt_of_eq (lt_of_lt_of_le (Nat.lt_of_lt_of_eq k.isLt hdn) hnm) hdm.symm
        let jk : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin m))) := ⟨k.1, hkm⟩
        have hwk := hw k jk rfl hσk
        rw [← hwk, inner_smul_right, inner_smul_right]
        have horth : ⟪w j₀, w jk⟫_ℂ = 0 :=
          (orthonormal_iff_ite.mp w.orthonormal j₀ jk).trans
            (ite_eq_right_iff.mpr fun heq ↦ absurd (congrArg Fin.val heq) hkne.symm)
        rw [horth, mul_zero, mul_zero]
    · have hwj : w j₀ = A.toEuclideanLin.leftSingularVector i₀ := hw i₀ j₀ rfl hσ0
      rw [hwj, ← hσ_eq]
      exact A.toEuclideanLin.adjoint_leftSingularVector i₀

/-- **Characterization of the weighted $\epsilon$-pseudospectrum (`eq:char`)**: for $n \ge 1$ and
$\epsilon \ge 0$, $\Lambda_\epsilon(P) = \{ z \in \mathbb{C} \mid \sigma_{\min}(P(z)) \le
\epsilon p_w(|z|) \}$. -/
theorem QuadraticMatrixPoly.mem_pseudospectrum_iff_svPseudospectrum {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε) (z : ℂ) :
    z ∈ P.pseudospectrum w ε ↔ z ∈ P.svPseudospectrum w ε := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rintro ⟨ΔM, ΔC, ΔK, hnorm, hdet⟩
    rw [RectQuadraticMatrixPoly.svPseudospectrum, Set.mem_ofPred_eq]
    set A := P.eval z + ((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC +
      (w.wk : ℂ) • ΔK
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm v
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hv_ne
      exact congrArg (EuclideanSpace.equiv (Fin n) ℂ) hx0
    have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let y : EuclideanSpace ℂ (Fin 3 × Fin n) := WithLp.toLp 2 fun p ↦ match p.1 with
      | 0 => ((w.wm : ℂ) * z ^ 2) * x.ofLp p.2
      | 1 => ((w.wc : ℂ) * z) * x.ofLp p.2
      | 2 => (w.wk : ℂ) * x.ofLp p.2
    have hAy : (horizBlock3 ΔM ΔC ΔK).toEuclideanLin y =
        (((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC + (w.wk : ℂ) • ΔK).toEuclideanLin
          x := by
      ext i
      change ((horizBlock3 ΔM ΔC ΔK) *ᵥ y.ofLp) i =
        ((((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC + (w.wk : ℂ) • ΔK) *ᵥ x.ofLp) i
      simp only [Matrix.mulVec, dotProduct, horizBlock3, Matrix.of_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, y]
      have hterm : ∀ (c : ℂ) (B : Matrix (Fin n) (Fin n) ℂ),
          ∑ j : Fin n, B i j * (c * x.ofLp j) = ∑ j : Fin n, c * B i j * x.ofLp j := by
        intro c B; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hterm, hterm, hterm]
    have hPx : (P.eval z).toEuclideanLin x = -((horizBlock3 ΔM ΔC ΔK).toEuclideanLin y) := by
      rw [hAy]
      ext i
      have hi : (A *ᵥ v) i = 0 := congrFun hv_ker i
      change ((P.eval z) *ᵥ x.ofLp) i =
        -((((((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC + (w.wk : ℂ) • ΔK) *ᵥ
          x.ofLp) i))
      have hxof : x.ofLp = v := rfl
      rw [hxof]
      simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      linear_combination hi
    have hy_norm : ‖y‖ = w.scalingFun ‖z‖ * ‖x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg y) (mul_nonneg (w.scalingFun_nonneg _) (norm_nonneg x))]
      rw [mul_pow, w.scalingFun_sq, PerturbWeights.scalingSq]
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_three,
        y, Complex.norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg w.wm_nonneg,
        Real.norm_of_nonneg w.wc_nonneg, Real.norm_of_nonneg w.wk_nonneg, mul_pow,
        ← Finset.mul_sum]
      ring
    have hle : (P.eval z).minSingularValue * ‖x‖ ≤ ε * w.scalingFun ‖z‖ * ‖x‖ := by
      calc (P.eval z).minSingularValue * ‖x‖
          ≤ ‖(P.eval z).toEuclideanLin x‖ := (P.eval z).minSingularValue_mul_norm_le x
        _ = ‖(horizBlock3 ΔM ΔC ΔK).toEuclideanLin y‖ := by rw [hPx, norm_neg]
        _ ≤ ‖horizBlock3 ΔM ΔC ΔK‖ * ‖y‖ := (horizBlock3 ΔM ΔC ΔK).l2_opNorm_mulVec y
        _ ≤ ε * (w.scalingFun ‖z‖ * ‖x‖) := by
          rw [hy_norm]
          exact mul_le_mul_of_nonneg_right hnorm
            (mul_nonneg (w.scalingFun_nonneg _) (norm_nonneg _))
        _ = ε * w.scalingFun ‖z‖ * ‖x‖ := by ring
    exact le_of_mul_le_mul_right hle hx_norm_pos
  · intro hz
    rw [RectQuadraticMatrixPoly.svPseudospectrum, Set.mem_ofPred_eq] at hz
    rw [QuadraticMatrixPoly.pseudospectrum, Set.mem_ofPred_eq]
    by_cases hpw : w.scalingFun ‖z‖ = 0
    · rw [hpw, mul_zero] at hz
      have hσ0 : (P.eval z).minSingularValue = 0 :=
        le_antisymm hz (P.eval z).minSingularValue_nonneg
      have hnot_inj : ¬ Function.Injective (P.eval z).toEuclideanLin := by
        intro hinj
        have hpos : 0 < (P.eval z).minSingularValue :=
          ((P.eval z).minSingularValue_pos_iff).mpr ⟨inferInstance, hinj⟩
        exact hpos.ne' hσ0
      have hdet : (P.eval z).det = 0 := by
        by_contra hdet0
        have hinj : Function.Injective (P.eval z).toEuclideanLin := by
          intro x₁ x₂ hx
          have hmv : (P.eval z) *ᵥ x₁.ofLp = (P.eval z) *ᵥ x₂.ofLp := congrArg WithLp.ofLp hx
          have h12 : (P.eval z) *ᵥ (x₁.ofLp - x₂.ofLp) = 0 := by
            rw [Matrix.mulVec_sub, hmv, sub_self]
          have heq0 : x₁.ofLp - x₂.ofLp = 0 :=
            Matrix.eq_zero_of_mulVec_eq_zero hdet0 h12
          exact WithLp.ofLp_injective 2 (sub_eq_zero.mp heq0)
        exact hnot_inj hinj
      refine ⟨0, 0, 0, ?_, by simpa using hdet⟩
      have hz3 : horizBlock3 (0 : Matrix (Fin n) (Fin n) ℂ) 0 0 = 0 := by
        ext i ⟨b, j⟩; fin_cases b <;> simp [horizBlock3]
      rw [hz3, norm_zero]
      exact hε
    · have hpw_pos : 0 < w.scalingFun ‖z‖ := (w.scalingFun_pos_iff ‖z‖).mpr hpw
      obtain ⟨u, v, hu_norm, hv_norm, hAv, _⟩ :=
        exists_unit_singularVectors_minSingularValue hn le_rfl (P.eval z)
      set σ := (P.eval z).minSingularValue
      set c : ℂ := -((σ / w.scalingFun ‖z‖ ^ 2 : ℝ) : ℂ)
      let ΔM : Matrix (Fin n) (Fin n) ℂ :=
        (c * (w.wm : ℂ) * star z ^ 2) • Matrix.vecMulVec u.ofLp (star v.ofLp)
      let ΔC : Matrix (Fin n) (Fin n) ℂ :=
        (c * (w.wc : ℂ) * star z) • Matrix.vecMulVec u.ofLp (star v.ofLp)
      let ΔK : Matrix (Fin n) (Fin n) ℂ :=
        (c * (w.wk : ℂ)) • Matrix.vecMulVec u.ofLp (star v.ofLp)
      refine ⟨ΔM, ΔC, ΔK, ?_, ?_⟩
      · rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ hε fun x ↦ ?_
        have hmul : (horizBlock3 ΔM ΔC ΔK).toEuclideanLin x =
            (c * ∑ p : Fin 3 × Fin n,
              (match p.1 with
                | 0 => (w.wm : ℂ) * star z ^ 2
                | 1 => (w.wc : ℂ) * star z
                | 2 => (w.wk : ℂ)) * star (v.ofLp p.2) * x.ofLp p) • u := by
          ext i
          rw [PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          change ((horizBlock3 ΔM ΔC ΔK) *ᵥ x.ofLp) i = _
          simp only [Matrix.mulVec, dotProduct, horizBlock3, Matrix.of_apply,
            ΔM, ΔC, ΔK, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rcases p with ⟨b, j⟩
          fin_cases b <;> dsimp <;> ring
        let y : EuclideanSpace ℂ (Fin 3 × Fin n) := WithLp.toLp 2 fun p ↦ match p.1 with
          | 0 => ((w.wm : ℂ) * z ^ 2) * v.ofLp p.2
          | 1 => ((w.wc : ℂ) * z) * v.ofLp p.2
          | 2 => (w.wk : ℂ) * v.ofLp p.2
        have hinner : ∑ p : Fin 3 × Fin n,
              (match p.1 with
                | 0 => (w.wm : ℂ) * star z ^ 2
                | 1 => (w.wc : ℂ) * star z
                | 2 => (w.wk : ℂ)) * star (v.ofLp p.2) * x.ofLp p = ⟪y, x⟫_ℂ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rcases p with ⟨b, j⟩
          fin_cases b <;> simp [y, mul_comm, mul_assoc, mul_left_comm]
        have hy_norm : ‖y‖ = w.scalingFun ‖z‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg y) (w.scalingFun_nonneg _), w.scalingFun_sq,
            PerturbWeights.scalingSq]
          have hvsq : ∑ j : Fin n, ‖v.ofLp j‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq v, hv_norm, one_pow]
          simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_three, y,
            Complex.norm_mul, Complex.norm_pow, Complex.norm_real,
            Real.norm_of_nonneg w.wm_nonneg, Real.norm_of_nonneg w.wc_nonneg,
            Real.norm_of_nonneg w.wk_nonneg, mul_pow, ← Finset.mul_sum, hvsq, mul_one]
          ring
        change ‖(horizBlock3 ΔM ΔC ΔK).toEuclideanLin x‖ ≤ ε * ‖x‖
        rw [hmul, hinner, norm_smul, hu_norm, mul_one, norm_mul]
        have hcs : ‖⟪y, x⟫_ℂ‖ ≤ ‖y‖ * ‖x‖ := norm_inner_le_norm y x
        have hσ_nn : 0 ≤ σ := (P.eval z).minSingularValue_nonneg
        have hc_norm : ‖c‖ = σ / w.scalingFun ‖z‖ ^ 2 := by
          simp only [c, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          exact abs_of_nonneg (div_nonneg hσ_nn (sq_nonneg _))
        calc ‖c‖ * ‖⟪y, x⟫_ℂ‖
            ≤ ‖c‖ * (‖y‖ * ‖x‖) := mul_le_mul_of_nonneg_left hcs (norm_nonneg c)
          _ = (σ / w.scalingFun ‖z‖ ^ 2) * (w.scalingFun ‖z‖ * ‖x‖) := by rw [hc_norm, hy_norm]
          _ = (σ / w.scalingFun ‖z‖) * ‖x‖ := by
              have hne : w.scalingFun ‖z‖ ≠ 0 := hpw_pos.ne'
              field_simp [hne]
          _ ≤ ε * ‖x‖ := by
              have hdiv : σ / w.scalingFun ‖z‖ ≤ ε := (div_le_iff₀ hpw_pos).mpr hz
              exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg x)
      · refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v.ofLp, ?_, ?_⟩
        · intro hv0
          have : ‖v‖ = 0 := by simp [show v = 0 from WithLp.ofLp_injective 2 hv0]
          linarith [hv_norm]
        · have hrank1_base : ∀ (i : Fin n),
              ((Matrix.vecMulVec u.ofLp (star v.ofLp)) *ᵥ v.ofLp) i =
                ⟪v, v⟫_ℂ * u.ofLp i := by
            intro i
            simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
            have hsum_v : ∑ j : Fin n, u.ofLp i * (star (v.ofLp j) * v.ofLp j) =
                ⟪v, v⟫_ℂ * u.ofLp i := by
              rw [mul_comm ⟪v, v⟫_ℂ (u.ofLp i), EuclideanSpace.inner_eq_star_dotProduct,
                dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.star_apply]; ring
            simp_rw [mul_assoc]
            exact hsum_v
          have hv_lin : (P.eval z + ((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC +
              (w.wk : ℂ) • ΔK).toEuclideanLin v = 0 := by
            have hsum : (P.eval z + ((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC +
                (w.wk : ℂ) • ΔK).toEuclideanLin v =
                (P.eval z).toEuclideanLin v +
                  (c * ((w.scalingFun ‖z‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ) • u := by
              ext i
              change ((P.eval z + ((w.wm : ℂ) * z ^ 2) • ΔM + ((w.wc : ℂ) * z) • ΔC +
                (w.wk : ℂ) • ΔK) *ᵥ v.ofLp) i =
                ((P.eval z).toEuclideanLin v).ofLp i +
                  (c * ((w.scalingFun ‖z‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ) * u.ofLp i
              simp only [ΔM, ΔC, ΔK, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul, hrank1_base]
              have hpw_complex : ((w.wm : ℂ) * z ^ 2) * (c * (w.wm : ℂ) * star z ^ 2) +
                  ((w.wc : ℂ) * z) * (c * (w.wc : ℂ) * star z) + (w.wk : ℂ) * (c * (w.wk : ℂ)) =
                  c * ((w.scalingFun ‖z‖ ^ 2 : ℝ) : ℂ) := by
                rw [w.scalingFun_sq, PerturbWeights.scalingSq]
                have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
                  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
                have hzz2 : z ^ 2 * star z ^ 2 = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
                  calc z ^ 2 * star z ^ 2 = (z * star z) ^ 2 := by ring
                    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by rw [hzz]
                    _ = ((‖z‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
                calc ((w.wm : ℂ) * z ^ 2) * (c * (w.wm : ℂ) * star z ^ 2) +
                      ((w.wc : ℂ) * z) * (c * (w.wc : ℂ) * star z) +
                      (w.wk : ℂ) * (c * (w.wk : ℂ))
                    = c * ((w.wm : ℂ) ^ 2 * (z ^ 2 * star z ^ 2) + (w.wc : ℂ) ^ 2 * (z * star z) +
                      (w.wk : ℂ) ^ 2) := by ring
                  _ = _ := by rw [hzz, hzz2]; push_cast; ring
              have hPv : (P.eval z *ᵥ v.ofLp) i = ((P.eval z).toEuclideanLin v).ofLp i := rfl
              rw [hPv, ← hpw_complex]
              ring
            have hvv : ⟪v, v⟫_ℂ = 1 := by
              simp [inner_self_eq_norm_sq_to_K, hv_norm]
            rw [hsum, hAv, hvv, mul_one]
            have hcval : c * ((w.scalingFun ‖z‖ ^ 2 : ℝ) : ℂ) = -(σ : ℂ) := by
              simp only [c]
              push_cast
              have hne : (w.scalingFun ‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpw_pos.ne'
              field_simp [hne]
            rw [hcval, neg_smul, add_neg_cancel]
          exact congrArg WithLp.ofLp hv_lin

end Pseudospectrum

/-! ### Weyl continuity of singular values, compactness, abscissa, and Hermitian symmetry -/

section AbscissaAndSymmetry

private theorem singularValues_le_add_norm_sub {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    X.toEuclideanLin.singularValues k ≤ Y.toEuclideanLin.singularValues k + ‖X - Y‖ := by
  by_cases hkn : n ≤ k
  · have h0 : X.toEuclideanLin.singularValues k = 0 :=
      X.toEuclideanLin.singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace_fin] using hkn)
    rw [h0]
    exact add_nonneg (Y.toEuclideanLin.singularValues_nonneg k) (norm_nonneg _)
  · have hk_lt : k < n := Nat.lt_of_not_le hkn
    let E := EuclideanSpace ℂ (Fin n)
    have hE : Module.finrank ℂ E = n := finrank_euclideanSpace_fin
    let bx := X.toEuclideanLin.rightSingularBasis
    let by_ := Y.toEuclideanLin.rightSingularBasis
    let f₁ : Finset (Fin (Module.finrank ℂ E)) := Finset.univ.filter fun i ↦ (i : ℕ) ≤ k
    let f₂ : Finset (Fin (Module.finrank ℂ E)) := Finset.univ.filter fun j ↦ k ≤ (j : ℕ)
    have hf₁ : (f₁ : Set (Fin (Module.finrank ℂ E))) =
        {i : Fin (Module.finrank ℂ E) | (i : ℕ) ≤ k} := by
      ext i; simp [f₁]
    have hf₂ : (f₂ : Set (Fin (Module.finrank ℂ E))) =
        {j : Fin (Module.finrank ℂ E) | k ≤ (j : ℕ)} := by
      ext j; simp [f₂]
    let S₁ : Submodule ℂ E := bx.spanIndices (f₁ : Set _)
    let S₂ : Submodule ℂ E := by_.spanIndices (f₂ : Set _)
    have hcard1 : f₁.card = k + 1 := by
      have hsub : f₁ = Finset.univ.image fun j : Fin (k + 1) ↦
          (⟨j.1, by rw [hE]; omega⟩ : Fin (Module.finrank ℂ E)) := by
        ext i
        simp only [f₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.ext_iff]
        constructor
        · intro hi; exact ⟨⟨i.1, Nat.lt_succ_of_le hi⟩, rfl⟩
        · rintro ⟨a, ha⟩
          have h2 := a.isLt
          omega
      rw [hsub, Finset.card_image_of_injective _ fun a b h ↦
        Fin.ext (by simpa [Fin.ext_iff] using h)]
      simp
    have hcard2 : f₂.card = n - k := by
      let flt : Finset (Fin (Module.finrank ℂ E)) := Finset.univ.filter fun j ↦ (j : ℕ) < k
      have hunion : f₂ ∪ flt = Finset.univ := by
        ext j
        simp only [f₂, flt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        omega
      have hdisj : Disjoint f₂ flt := by
        refine Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega
      have hsum : f₂.card + flt.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin, hE]
      have hlt_card : flt.card = k := by
        have hsub : flt = Finset.univ.image fun j : Fin k ↦
            (⟨j.1, by rw [hE]; omega⟩ : Fin (Module.finrank ℂ E)) := by
          ext i
          simp only [flt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.ext_iff]
          constructor
          · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
          · rintro ⟨a, ha⟩
            have h2 := a.isLt
            omega
        rw [hsub, Finset.card_image_of_injective _ fun a b h ↦
          Fin.ext (by simpa [Fin.ext_iff] using h)]
        simp
      omega
    have hfin1 : Module.finrank ℂ S₁ = k + 1 := by
      simpa [S₁, hcard1] using bx.finrank_spanIndices f₁
    have hfin2 : Module.finrank ℂ S₂ = n - k := by
      simpa [S₂, hcard2] using by_.finrank_spanIndices f₂
    have hbot : S₁ ⊓ S₂ ≠ ⊥ := by
      intro heq
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
      rw [heq, finrank_bot, add_zero, hfin1, hfin2] at hsum
      have hle : Module.finrank ℂ ↥(S₁ ⊔ S₂) ≤ n :=
        (Submodule.finrank_le (S₁ ⊔ S₂)).trans_eq hE
      omega
    obtain ⟨v₀, hv₀, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let x : E := ((‖(v₀ : E)‖⁻¹ : ℝ) : ℂ) • (v₀ : E)
    have hv₀_coe_ne : (v₀ : E) ≠ 0 := by simpa using hv₀_ne
    have hx_norm : ‖x‖ = 1 := by
      simp [x, norm_smul, hv₀_coe_ne]
    have hx1'' : x ∈ S₁ := S₁.smul_mem _ hv₀.1
    have hx1 : x ∈ bx.spanIndices {i : Fin (Module.finrank ℂ E) | (i : ℕ) ≤ k} := by
      dsimp only [S₁] at hx1''
      rwa [← hf₁]
    have hx2'' : x ∈ S₂ := S₂.smul_mem _ hv₀.2
    have hx2 : x ∈ by_.spanIndices {j : Fin (Module.finrank ℂ E) | k ≤ (j : ℕ)} := by
      dsimp only [S₂] at hx2''
      rwa [← hf₂]
    have hlow : X.toEuclideanLin.singularValues k ≤ ‖X.toEuclideanLin x‖ := by
      have h := X.toEuclideanLin.singularValues_mul_norm_le_norm_apply hx1
      rwa [hx_norm, mul_one] at h
    have hhigh : ‖Y.toEuclideanLin x‖ ≤ Y.toEuclideanLin.singularValues k := by
      have h := Y.toEuclideanLin.norm_apply_le_singularValues_mul_norm hx2
      rwa [hx_norm, mul_one] at h
    have hdiff : ‖(X - Y).toEuclideanLin x‖ ≤ ‖X - Y‖ := by
      have h := (X - Y).l2_opNorm_mulVec x
      rwa [hx_norm, mul_one] at h
    have htri : ‖X.toEuclideanLin x‖ ≤ ‖Y.toEuclideanLin x‖ + ‖(X - Y).toEuclideanLin x‖ := by
      have heq : X.toEuclideanLin x = Y.toEuclideanLin x + (X - Y).toEuclideanLin x := by
        ext i; change (X *ᵥ x.ofLp) i = (Y *ᵥ x.ofLp) i + ((X - Y) *ᵥ x.ofLp) i
        simp [Matrix.sub_mulVec]
      rw [heq]; exact norm_add_le _ _
    linarith

/-- **Weyl perturbation inequality** for singular values of matrices:
`|σ_k(A) - σ_k(B)| ≤ ‖A - B‖`. -/
theorem abs_singularValues_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    |A.toEuclideanLin.singularValues k - B.toEuclideanLin.singularValues k| ≤ ‖A - B‖ :=
  abs_sub_le_iff.mpr ⟨by linarith [singularValues_le_add_norm_sub A B k], by
    rw [norm_sub_rev]
    linarith [singularValues_le_add_norm_sub B A k]⟩

/-- Weyl perturbation inequality for `Matrix.minSingularValue`. -/
theorem abs_minSingularValue_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    |A.minSingularValue - B.minSingularValue| ≤ ‖A - B‖ := by
  simp only [Matrix.minSingularValue_def]
  exact abs_singularValues_sub_le A B _

/-- `Matrix.minSingularValue` is 1-Lipschitz with respect to the matrix `ℓ²` operator norm. -/
theorem continuous_minSingularValue {m n : ℕ} :
    Continuous (Matrix.minSingularValue (m := Fin m) (n := Fin n) (𝕜 := ℂ)) := by
  refine continuous_iff_continuousAt.mpr fun A ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {B} hB ↦ ?_⟩
  simpa [Real.dist_eq, abs_sub_comm] using
    (abs_minSingularValue_sub_le B A).trans_lt (by simpa [dist_eq_norm] using hB)

namespace RectQuadraticMatrixPoly

variable {m n : ℕ}

/-- Continuous map `z ↦ σ_min(P(z)) - ε p_w(|z|)` defining the $\epsilon$-pseudospectrum. -/
def pseudospectrumGap (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε : ℝ) (z : ℂ) :
    ℝ :=
  (P.eval z).minSingularValue - ε * w.scalingFun ‖z‖

theorem pseudospectrumGap_def (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε : ℝ) (z : ℂ) :
    P.pseudospectrumGap w ε z = (P.eval z).minSingularValue - ε * w.scalingFun ‖z‖ := rfl

theorem continuous_pseudospectrumGap (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε : ℝ) : Continuous (P.pseudospectrumGap w ε) := by
  unfold pseudospectrumGap
  exact (continuous_minSingularValue.comp P.continuous_eval).sub
    (continuous_const.mul (w.continuous_scalingFun.comp continuous_norm))

theorem mem_svPseudospectrum_iff_gap_nonpos (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε : ℝ) (z : ℂ) : z ∈ P.svPseudospectrum w ε ↔ P.pseudospectrumGap w ε z ≤ 0 := by
  simp [svPseudospectrum, pseudospectrumGap]

/-- `P.svPseudospectrum w ε` is always a closed subset of `ℂ`. -/
theorem isClosed_svPseudospectrum (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε : ℝ) : IsClosed (P.svPseudospectrum w ε) := by
  have heq : P.svPseudospectrum w ε = (P.pseudospectrumGap w ε) ⁻¹' Set.Iic 0 := by
    ext z; exact P.mem_svPseudospectrum_iff_gap_nonpos w ε z
  rw [heq]
  exact isClosed_Iic.preimage (P.continuous_pseudospectrumGap w ε)

/-- Extended-real $\epsilon$-pseudospectral abscissa $\alpha_\epsilon(P) \in [-\infty, +\infty]$
(`eq:defn_ps_abs`), mapping empty $\Lambda_\epsilon(P)$ to `⊥` ($-\infty$). -/
def pseudospectralAbscissaEReal (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε : ℝ) : EReal :=
  ⨆ z ∈ P.svPseudospectrum w ε, (z.re : EReal)

theorem pseudospectralAbscissaEReal_def (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε : ℝ) :
    P.pseudospectralAbscissaEReal w ε = ⨆ z ∈ P.svPseudospectrum w ε, (z.re : EReal) := rfl

/-- Real-valued $\epsilon$-pseudospectral abscissa $\alpha_\epsilon(P) \in \mathbb{R}$
(`eq:defn_ps_abs`), well-defined when $\Lambda_\epsilon(P)$ is nonempty and bounded. -/
def pseudospectralAbscissa (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε : ℝ) : ℝ :=
  sSup (Complex.re '' P.svPseudospectrum w ε)

theorem pseudospectralAbscissa_def (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights)
    (ε : ℝ) :
    P.pseudospectralAbscissa w ε = sSup (Complex.re '' P.svPseudospectrum w ε) := rfl

/-- Under boundedness (`ass:bounded_ps`) and nonemptiness, a rightmost point in
$\Lambda_\epsilon(P)$ exists and lies on the boundary $\sigma_{\min}(P(z_\ast)) =
\epsilon p_w(|z_\ast|)$. -/
theorem exists_rightmost_mem_svPseudospectrum {P : RectQuadraticMatrixPoly m n}
    {w : PerturbWeights} {ε : ℝ} (hne : (P.svPseudospectrum w ε).Nonempty)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) :
    ∃ z ∈ P.svPseudospectrum w ε, z.re = P.pseudospectralAbscissa w ε ∧
      (P.eval z).minSingularValue = ε * w.scalingFun ‖z‖ := by
  have hcomp : IsCompact (P.svPseudospectrum w ε) :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.isClosed_svPseudospectrum w ε, hbdd⟩)
  obtain ⟨z, hz, hmax⟩ := hcomp.exists_isMaxOn hne Complex.continuous_re.continuousOn
  have hz_eq : z.re = P.pseudospectralAbscissa w ε := by
    refine le_antisymm ?_ ?_
    · exact le_csSup (hcomp.image Complex.continuous_re).bddAbove ⟨z, hz, rfl⟩
    · refine csSup_le (hne.image Complex.re) ?_
      rintro _ ⟨w', hw', rfl⟩
      exact hmax hw'
  refine ⟨z, hz, hz_eq, ?_⟩
  refine le_antisymm hz ?_
  by_contra hlt
  push Not at hlt
  have hgap_neg : P.pseudospectrumGap w ε z < 0 := sub_neg.mpr hlt
  have hev : ∀ᶠ z' in 𝓝 z, P.pseudospectrumGap w ε z' < 0 :=
    (P.continuous_pseudospectrumGap w ε).continuousAt.eventually_lt continuousAt_const hgap_neg
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let z' : ℂ := z + ((r / 2 : ℝ) : ℂ)
  have hdist : dist z' z < r := by
    rw [dist_eq_norm]
    have hsub : z' - z = ((r / 2 : ℝ) : ℂ) := by simp [z']
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]
    linarith
  have hz'_mem : z' ∈ P.svPseudospectrum w ε :=
    (P.mem_svPseudospectrum_iff_gap_nonpos w ε z').mpr (hr hdist).le
  have hz'_re : z'.re = z.re + r / 2 := by simp [z']
  have hle : z'.re ≤ z.re := hmax hz'_mem
  linarith

/-- When $\Lambda_\epsilon(P)$ is nonempty and bounded (`ass:bounded_ps`), `pseudospectralAbscissa`
coincides with `pseudospectralAbscissaEReal`. -/
theorem coe_pseudospectralAbscissa_eq_EReal {P : RectQuadraticMatrixPoly m n}
    {w : PerturbWeights} {ε : ℝ} (hne : (P.svPseudospectrum w ε).Nonempty)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) :
    (P.pseudospectralAbscissa w ε : EReal) = P.pseudospectralAbscissaEReal w ε := by
  have hcomp : IsCompact (P.svPseudospectrum w ε) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.isClosed_svPseudospectrum w ε, hbdd⟩
  have hbdd_re : BddAbove (Complex.re '' P.svPseudospectrum w ε) :=
    (hcomp.image Complex.continuous_re).bddAbove
  obtain ⟨z₀, hz₀, hz₀_eq, _⟩ := P.exists_rightmost_mem_svPseudospectrum hne hbdd
  apply le_antisymm
  · rw [← hz₀_eq]
    exact le_iSup₂_of_le z₀ hz₀ le_rfl
  · refine iSup₂_le fun z hz ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd_re ⟨z, hz, rfl⟩)

/-- For a Hermitian quadratic matrix polynomial, $\Lambda_\epsilon(P)$ is symmetric with respect
to the real axis (Section 2.2 remark). -/
theorem IsHermitian.conj_mem_svPseudospectrum_iff {P : QuadraticMatrixPoly n}
    (hP : P.IsHermitian) (w : PerturbWeights) (ε : ℝ) (z : ℂ) :
    starRingEnd ℂ z ∈ P.svPseudospectrum w ε ↔ z ∈ P.svPseudospectrum w ε := by
  have hev : (P.eval (starRingEnd ℂ z)).minSingularValue = (P.eval z).minSingularValue := by
    rw [hP.eval_conj]
    simp only [Matrix.minSingularValue_def, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.singularValues_adjoint]
  simp [svPseudospectrum, hev]

end RectQuadraticMatrixPoly

/-- For a nonempty square matrix `A : Matrix (Fin n) (Fin n) ℂ` (`0 < n`), `σ_min(A) = 0` if and
only if `det A = 0`. -/
theorem minSingularValue_eq_zero_iff_det_eq_zero {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    A.minSingularValue = 0 ↔ A.det = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro hσ0
    by_contra hdet0
    have hinj : Function.Injective A.toEuclideanLin := by
      intro x₁ x₂ hx
      have hmv : A *ᵥ x₁.ofLp = A *ᵥ x₂.ofLp := congrArg WithLp.ofLp hx
      have h12 : A *ᵥ (x₁.ofLp - x₂.ofLp) = 0 := by rw [Matrix.mulVec_sub, hmv, sub_self]
      exact WithLp.ofLp_injective 2 (sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet0 h12))
    have hpos : 0 < A.minSingularValue := A.minSingularValue_pos_iff.mpr ⟨inferInstance, hinj⟩
    exact hpos.ne' hσ0
  · intro hdet
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm v
    have hx_ne : x ≠ 0 := fun hx0 ↦ hv_ne (congrArg (EuclideanSpace.equiv (Fin n) ℂ) hx0)
    have hAx : A.toEuclideanLin x = 0 := by
      ext i
      exact congrFun hv_ker i
    have hnot_inj : ¬ Function.Injective A.toEuclideanLin := by
      intro hinj
      exact hx_ne (hinj (by simpa using hAx))
    by_contra hne0
    have hpos : 0 < A.minSingularValue := lt_of_le_of_ne A.minSingularValue_nonneg (Ne.symm hne0)
    exact hnot_inj (A.minSingularValue_pos_iff.mp hpos).2

/-- Every finite eigenvalue of a square quadratic matrix polynomial ($n \ge 1$) lies in
$\Lambda_\epsilon(P)$ whenever $\epsilon \ge 0$. -/
theorem QuadraticMatrixPoly.eigenvalues_subset_svPseudospectrum {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε) :
    P.eigenvalues ⊆ P.svPseudospectrum w ε := by
  intro z hz
  rw [QuadraticMatrixPoly.mem_eigenvalues_iff] at hz
  rw [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff,
    (minSingularValue_eq_zero_iff_det_eq_zero hn (P.eval z)).mpr hz]
  exact mul_nonneg hε (w.scalingFun_nonneg _)

/-- Spectral abscissa $\alpha(P) := \sup \{ \mathrm{Re}(z) \mid z \in \Lambda(P) \}$ of a
quadratic matrix polynomial. -/
def QuadraticMatrixPoly.spectralAbscissa {n : ℕ} (P : QuadraticMatrixPoly n) : ℝ :=
  sSup (Complex.re '' P.eigenvalues)

theorem QuadraticMatrixPoly.spectralAbscissa_def {n : ℕ} (P : QuadraticMatrixPoly n) :
    P.spectralAbscissa = sSup (Complex.re '' P.eigenvalues) := rfl

end AbscissaAndSymmetry

end Papers.arxiv_2409_04297
