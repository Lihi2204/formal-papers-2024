module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v2, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.Basic
public import Papers.arxiv_2409_04297.SingularValueAnalyticity
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Variational Abscissa Reformulation, Lagrangian, and KKT Optimality

Formalizes the rectangular parameter-dependent quadratic matrix polynomial interface and Section 2.2
variational/KKT foundation (`eq:psa_opt`, `eq:KKT_poly_psa`) of Mehrmann and Mengi
(`arXiv:2409.04297`), plus the reduced subspace problem reformulation `eq:psa_red_opt` from
Section 4.1:

- `RectParamQuadraticMatrixPoly` and its singular-value / pseudospectrum-gap analyticity and
  first partial derivatives
- Variational reformulation `eq:psa_opt` (`pseudospectralAbscissa_eq_sSup_paramGap`), Lagrangian
  `psaLagrangian`, multiplier `psaMultiplier`, and KKT optimality `eq:KKT_poly_psa` via
  `Optimization.NonlinearProgram`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2409_04297.RectParamQuadraticMatrixPoly`
- `Papers.arxiv_2409_04297.RectQuadraticMatrixPoly.pseudospectralAbscissa_eq_sSup_paramGap`
- `Papers.arxiv_2409_04297.RectParamQuadraticMatrixPoly.IsNonDegeneratePSAPoint`
- `Papers.arxiv_2409_04297.existsUnique_kkt_multiplier_of_isLocalMaxOn_paramGap`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 2.2 and Section 4.1.
-/

public section

noncomputable section

open Complex Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

/-! ### 1. Rectangular Parameter-Dependent Quadratic Matrix Polynomials -/

/-- Rectangular parameter-dependent quadratic matrix polynomial
$P(\lambda; \nu) = \lambda^2 M(\nu) + \lambda C(\nu) + K(\nu)$ with $M_i, C_j, K_\ell \in
\mathbb{C}^{m \times n}$ and real-analytic scalar coefficient functions on an open domain
$\Omega \subseteq \mathbb{R}^d$. -/
structure RectParamQuadraticMatrixPoly (m n d sm sc sk : ℕ) where
  /-- Open parameter domain `Ω ⊆ ℝ^d`. -/
  domain : Set (Fin d → ℝ)
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Mass basis matrices $M_i \in \mathbb{C}^{m \times n}$. -/
  MMat : Fin sm → Matrix (Fin m) (Fin n) ℂ
  /-- Damping basis matrices $C_j \in \mathbb{C}^{m \times n}$. -/
  CMat : Fin sc → Matrix (Fin m) (Fin n) ℂ
  /-- Stiffness basis matrices $K_\ell \in \mathbb{C}^{m \times n}$. -/
  KMat : Fin sk → Matrix (Fin m) (Fin n) ℂ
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

/-- View a square `ParamQuadraticMatrixPoly` as a rectangular `RectParamQuadraticMatrixPoly`. -/
def ParamQuadraticMatrixPoly.toRect {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) :
    RectParamQuadraticMatrixPoly n n d sm sc sk where
  domain := P.domain
  isOpen_domain := P.isOpen_domain
  MMat := P.MMat
  CMat := P.CMat
  KMat := P.KMat
  psi := P.psi
  zeta := P.zeta
  kappa := P.kappa
  analyticOnNhd_psi := P.analyticOnNhd_psi
  analyticOnNhd_zeta := P.analyticOnNhd_zeta
  analyticOnNhd_kappa := P.analyticOnNhd_kappa

@[simp] theorem ParamQuadraticMatrixPoly.toRect_domain {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) : P.toRect.domain = P.domain := by rfl
@[simp] theorem ParamQuadraticMatrixPoly.toRect_MMat {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) : P.toRect.MMat = P.MMat := by rfl
@[simp] theorem ParamQuadraticMatrixPoly.toRect_CMat {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) : P.toRect.CMat = P.CMat := by rfl
@[simp] theorem ParamQuadraticMatrixPoly.toRect_KMat {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) : P.toRect.KMat = P.KMat := by rfl
@[simp] theorem ParamQuadraticMatrixPoly.toRect_psi {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) : P.toRect.psi = P.psi := by rfl
@[simp] theorem ParamQuadraticMatrixPoly.toRect_zeta {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) : P.toRect.zeta = P.zeta := by rfl
@[simp] theorem ParamQuadraticMatrixPoly.toRect_kappa {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) : P.toRect.kappa = P.kappa := by rfl

namespace RectParamQuadraticMatrixPoly

variable {m n d sm sc sk : ℕ} (P : RectParamQuadraticMatrixPoly m n d sm sc sk)

/-- Mass matrix $M(\nu) = \sum_{i} \psi_i(\nu) M_i$. -/
def M (ν : Fin d → ℝ) : Matrix (Fin m) (Fin n) ℂ := ∑ i, (P.psi i ν : ℂ) • P.MMat i

theorem M_def (ν : Fin d → ℝ) : P.M ν = ∑ i, (P.psi i ν : ℂ) • P.MMat i := by rfl

/-- Damping matrix $C(\nu) = \sum_{j} \zeta_j(\nu) C_j$. -/
def C (ν : Fin d → ℝ) : Matrix (Fin m) (Fin n) ℂ := ∑ j, (P.zeta j ν : ℂ) • P.CMat j

theorem C_def (ν : Fin d → ℝ) : P.C ν = ∑ j, (P.zeta j ν : ℂ) • P.CMat j := by rfl

/-- Stiffness matrix $K(\nu) = \sum_{\ell} \kappa_\ell(\nu) K_\ell$. -/
def K (ν : Fin d → ℝ) : Matrix (Fin m) (Fin n) ℂ := ∑ l, (P.kappa l ν : ℂ) • P.KMat l

theorem K_def (ν : Fin d → ℝ) : P.K ν = ∑ l, (P.kappa l ν : ℂ) • P.KMat l := by rfl

/-- Evaluated rectangular quadratic matrix polynomial $P(\cdot; \nu)$ at parameter $\nu$. -/
def atParam (ν : Fin d → ℝ) : RectQuadraticMatrixPoly m n where
  M := P.M ν
  C := P.C ν
  K := P.K ν

theorem atParam_def (ν : Fin d → ℝ) :
    P.atParam ν = { M := P.M ν, C := P.C ν, K := P.K ν } := by rfl

@[simp] theorem atParam_M (ν : Fin d → ℝ) : (P.atParam ν).M = P.M ν := by rfl
@[simp] theorem atParam_C (ν : Fin d → ℝ) : (P.atParam ν).C = P.C ν := by rfl
@[simp] theorem atParam_K (ν : Fin d → ℝ) : (P.atParam ν).K = P.K ν := by rfl

theorem eval_atParam (ν : Fin d → ℝ) (z : ℂ) :
    (P.atParam ν).eval z = z ^ 2 • P.M ν + z • P.C ν + P.K ν := by rfl

private theorem analyticOnNhd_linComb {s : ℕ} (A : Fin s → Matrix (Fin m) (Fin n) ℂ)
    (c : Fin s → (Fin d → ℝ) → ℝ) (hc : ∀ i, AnalyticOnNhd ℝ (c i) P.domain) :
    AnalyticOnNhd ℝ (fun ν ↦ ∑ i, (c i ν : ℂ) • A i) P.domain := fun ν hν ↦
  Finset.analyticAt_fun_sum _ fun i _ ↦
    ((Complex.ofRealCLM.analyticAt _).comp (hc i ν hν)).smul analyticAt_const

theorem analyticOnNhd_M : AnalyticOnNhd ℝ P.M P.domain :=
  P.analyticOnNhd_linComb P.MMat P.psi P.analyticOnNhd_psi

theorem analyticOnNhd_C : AnalyticOnNhd ℝ P.C P.domain :=
  P.analyticOnNhd_linComb P.CMat P.zeta P.analyticOnNhd_zeta

theorem analyticOnNhd_K : AnalyticOnNhd ℝ P.K P.domain :=
  P.analyticOnNhd_linComb P.KMat P.kappa P.analyticOnNhd_kappa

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
  have hz : AnalyticAt ℝ (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ zFun q.2) p := by
    have h0 := (Complex.ofRealCLM.analyticAt _).comp ((coordCLM 0).analyticAt p.2)
    have h1 := (Complex.ofRealCLM.analyticAt _).comp ((coordCLM 1).analyticAt p.2)
    exact (h0.add (h1.mul analyticAt_const)).comp analyticAt_snd
  have heq : (fun q : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ (P.atParam q.1).evalReal q.2) =
      fun q ↦ zFun q.2 ^ 2 • P.M q.1 + zFun q.2 • P.C q.1 + P.K q.1 := by
    ext q i j; simp [RectQuadraticMatrixPoly.evalReal_def, eval_atParam, zFun]
  rw [heq]
  have hsmul : ∀ (a : ((Fin d → ℝ) × (Fin 2 → ℝ)) → ℂ)
      (B : ((Fin d → ℝ) × (Fin 2 → ℝ)) → Matrix (Fin m) (Fin n) ℂ),
      AnalyticAt ℝ a p → AnalyticAt ℝ B p → AnalyticAt ℝ (fun q ↦ a q • B q) p := fun a B ha hB ↦
    ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] Matrix (Fin m) (Fin n) ℂ →L[ℝ]
      Matrix (Fin m) (Fin n) ℂ).analyticAt_bilinear (a p, B p)).comp₂ ha hB
  exact ((hsmul _ _ (hz.pow 2) hM).add (hsmul _ _ hz hC)).add hK

/-- Pseudospectrum gap function $g(s; \nu) := \sigma_{\min}(P(\nu, s)) - \epsilon p_w(\|s\|)$
(`eq:defn_g2`) for rectangular parameter-dependent QMPs. -/
def paramGap (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ) (s : Fin 2 → ℝ) : ℝ :=
  ((P.atParam ν).evalReal s).minSingularValue - ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2))

theorem paramGap_def (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ) (s : Fin 2 → ℝ) :
    P.paramGap w ε ν s = ((P.atParam ν).evalReal s).minSingularValue -
      ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2)) := by rfl

/-- Identification of `RectParamQuadraticMatrixPoly.paramGap` with `pseudospectrumGap`. -/
theorem paramGap_eq_pseudospectrumGap (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ)
    (s : Fin 2 → ℝ) :
    P.paramGap w ε ν s =
      (P.atParam ν).pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) := by
  have hnorm : ‖(s 0 : ℂ) + (s 1 : ℂ) * Complex.I‖ = Real.sqrt (s 0 ^ 2 + s 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, sq]
  simp [paramGap_def, RectQuadraticMatrixPoly.pseudospectrumGap_def,
    RectQuadraticMatrixPoly.evalReal_def, hnorm]

/-- Joint continuity of $(\nu, s) \mapsto g(s; \nu)$ on `P.domain ×ˢ Set.univ`. -/
theorem continuousOn_paramGap (w : PerturbWeights) (ε : ℝ) :
    ContinuousOn (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.paramGap w ε p.1 p.2)
      (P.domain ×ˢ Set.univ) := by
  have heq : (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.paramGap w ε p.1 p.2) =
      fun p ↦ ((P.atParam p.1).evalReal p.2).minSingularValue -
        ε * w.scalingFun (Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2)) :=
    funext fun p ↦ P.paramGap_def w ε p.1 p.2
  rw [heq]
  exact (continuous_minSingularValue.comp_continuousOn P.analyticOnNhd_evalJoint.continuousOn).sub
    (ContinuousOn.mul continuousOn_const (w.continuous_scalingFun.comp (by fun_prop)).continuousOn)

end RectParamQuadraticMatrixPoly

@[simp] theorem ParamQuadraticMatrixPoly.toRect_M {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (ν : Fin d → ℝ) :
    P.toRect.M ν = P.M ν := by rfl
@[simp] theorem ParamQuadraticMatrixPoly.toRect_C {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (ν : Fin d → ℝ) :
    P.toRect.C ν = P.C ν := by rfl
@[simp] theorem ParamQuadraticMatrixPoly.toRect_K {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (ν : Fin d → ℝ) :
    P.toRect.K ν = P.K ν := by rfl
@[simp] theorem ParamQuadraticMatrixPoly.toRect_atParam {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (ν : Fin d → ℝ) :
    P.toRect.atParam ν = P.atParam ν := by rfl
@[simp] theorem ParamQuadraticMatrixPoly.toRect_paramGap {n d sm sc sk : ℕ}
    (P : ParamQuadraticMatrixPoly n d sm sc sk) (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ)
    (s : Fin 2 → ℝ) : P.toRect.paramGap w ε ν s = P.paramGap w ε ν s := by rfl

section RectGapDerivatives

variable {m n d sm sc sk : ℕ} (P : RectParamQuadraticMatrixPoly m n d sm sc sk)

theorem analyticAt_evalReal_s_rect (Q : RectQuadraticMatrixPoly m n) (s₀ : Fin 2 → ℝ) :
    AnalyticAt ℝ Q.evalReal s₀ := by
  let zCLM : (Fin 2 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight (1 : ℂ) +
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight Complex.I
  let smM := ((ContinuousLinearMap.id ℂ ℂ).smulRight Q.M).restrictScalars ℝ
  let smC := ((ContinuousLinearMap.id ℂ ℂ).smulRight Q.C).restrictScalars ℝ
  have hz := zCLM.analyticAt s₀
  exact ((((smM.analyticAt _).fun_comp (hz.pow 2)).add ((smC.analyticAt _).fun_comp hz)).add
    (analyticAt_const (v := Q.K))).congr (Eventually.of_forall fun s ↦ by
      ext i j; simp [smM, smC, zCLM, RectQuadraticMatrixPoly.evalReal_def,
        RectQuadraticMatrixPoly.eval_def, Complex.real_smul])

private theorem analyticAt_paramEvalReal_param_rect {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (s₀ : Fin 2 → ℝ) : AnalyticAt ℝ (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀ := by
  have heq : (fun ν ↦ (P.atParam ν).evalReal s₀) =
      fun ν ↦ ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) ^ 2 • P.M ν +
        ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • P.C ν + P.K ν := by
    ext ν i j; simp [RectQuadraticMatrixPoly.evalReal_def, P.eval_atParam]
  rw [heq]
  exact ((((ContinuousLinearMap.lsmul ℝ ℂ (((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) ^ 2)).analyticAt
      _).fun_comp (P.analyticOnNhd_M ν₀ hν₀)).add
    (((ContinuousLinearMap.lsmul ℝ ℂ ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).analyticAt
      _).fun_comp (P.analyticOnNhd_C ν₀ hν₀))).add (P.analyticOnNhd_K ν₀ hν₀)

/-- Parameter partial derivative `∂_{ν_k} P(ν, s₀) = z₀^2 ∂_k M + z₀ ∂_k C + ∂_k K`. -/
theorem partialDeriv_paramEvalReal_param_rect {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (s₀ : Fin 2 → ℝ) (k : Fin d) :
    partialDeriv k (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀ =
      ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) ^ 2 • partialDeriv k P.M ν₀ +
        ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I) • partialDeriv k P.C ν₀ +
        partialDeriv k P.K ν₀ := by
  let z₀ : ℂ := (s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I
  have heq : (fun ν ↦ (P.atParam ν).evalReal s₀) =
      fun ν ↦ z₀ ^ 2 • P.M ν + z₀ • P.C ν + P.K ν := by
    ext ν i j; simp [RectQuadraticMatrixPoly.evalReal_def, P.eval_atParam, z₀]
  have htot : HasFDerivAt (fun ν ↦ z₀ ^ 2 • P.M ν + z₀ • P.C ν + P.K ν) _ ν₀ :=
    (((ContinuousLinearMap.lsmul ℝ ℂ (z₀ ^ 2)).hasFDerivAt.comp ν₀
        (P.analyticOnNhd_M ν₀ hν₀).differentiableAt.hasFDerivAt).add
      ((ContinuousLinearMap.lsmul ℝ ℂ z₀).hasFDerivAt.comp ν₀
        (P.analyticOnNhd_C ν₀ hν₀).differentiableAt.hasFDerivAt)).add
      (P.analyticOnNhd_K ν₀ hν₀).differentiableAt.hasFDerivAt
  rw [heq, partialDeriv_def, htot.fderiv]
  simp [partialDeriv_def, add_smul, z₀]

/-- Joint real-analyticity of `(ν, s) ↦ σ_min(P(ν, s))` for rectangular QMPs. -/
theorem analyticAt_minSingularValue_paramEvalReal_rect {ν₀ : Fin d → ℝ} (hν₀ : ν₀ ∈ P.domain)
    (s₀ : Fin 2 → ℝ) (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1)) :
    AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦
      ((P.atParam p.1).evalReal p.2).minSingularValue) (ν₀, s₀) :=
  (analyticAt_singularValues_of_isSimple (P.analyticOnNhd_evalJoint (ν₀, s₀) ⟨hν₀, Set.mem_univ _⟩)
    (by simpa [minSingularValue_eq_singularValues] using hσ_pos) hsimp).congr
    (Eventually.of_forall fun p ↦ (minSingularValue_eq_singularValues _).symm)

/-- Partial derivative `∂_{s_0} σ_min(P(ν₀, s₀)) = Re ⟨u, P'(s₀ + i s₁; ν₀) v⟩`. -/
theorem partialDeriv_minSingularValue_paramEvalReal_s_zero_rect (ν₀ : Fin d → ℝ) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    {u : EuclideanSpace ℂ (Fin m)} {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    partialDeriv 0 (fun s ↦ ((P.atParam ν₀).evalReal s).minSingularValue) s₀ = Complex.re ⟪u,
      ((P.atParam ν₀).derivEval ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ := by
  simp_rw [minSingularValue_eq_singularValues] at hσ_pos hAv hAadju ⊢
  rw [partialDeriv_singularValues_eq (analyticAt_evalReal_s_rect (P.atParam ν₀) s₀) hσ_pos hsimp hv
    hAv hAadju 0, partialDeriv_evalReal_zero]

/-- Partial derivative `∂_{s_1} σ_min(P(ν₀, s₀)) = -Im ⟨u, P'(s₀ + i s₁; ν₀) v⟩`. -/
theorem partialDeriv_minSingularValue_paramEvalReal_s_one_rect (ν₀ : Fin d → ℝ) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    {u : EuclideanSpace ℂ (Fin m)} {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    partialDeriv 1 (fun s ↦ ((P.atParam ν₀).evalReal s).minSingularValue) s₀ = -Complex.im ⟪u,
      ((P.atParam ν₀).derivEval ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ := by
  simp_rw [minSingularValue_eq_singularValues] at hσ_pos hAv hAadju ⊢
  rw [partialDeriv_singularValues_eq (analyticAt_evalReal_s_rect (P.atParam ν₀) s₀) hσ_pos hsimp hv
    hAv hAadju 1, partialDeriv_evalReal_one]
  have hsm : (Complex.I • (P.atParam ν₀).derivEval
      ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin =
      Complex.I • ((P.atParam ν₀).derivEval
        ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin := by
    ext x i; simp [PiLp.smul_apply]
  rw [hsm]; simp [inner_smul_right]

/-- Partial derivative `∂_{ν_k} σ_min(P(ν₀, s₀)) = Re ⟨u, (∂_{ν_k} P(ν₀, s₀)) v⟩`. -/
theorem partialDeriv_minSingularValue_paramEvalReal_param_rect {ν₀ : Fin d → ℝ}
    (hν₀ : ν₀ ∈ P.domain) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    {u : EuclideanSpace ℂ (Fin m)} {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) (k : Fin d) :
    partialDeriv k (fun ν ↦ ((P.atParam ν).evalReal s₀).minSingularValue) ν₀ = Complex.re ⟪u,
      (partialDeriv k (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀).toEuclideanLin v⟫_ℂ := by
  simp_rw [minSingularValue_eq_singularValues] at hσ_pos hAv hAadju ⊢
  exact partialDeriv_singularValues_eq (analyticAt_paramEvalReal_param_rect P hν₀ s₀) hσ_pos hsimp
    hv hAv hAadju k

/-- Joint real-analyticity of `(ν, s) ↦ g(s; ν)` for rectangular QMPs. -/
theorem analyticAt_paramGap_rect (w : PerturbWeights) (ε : ℝ) {ν₀ : Fin d → ℝ}
    (hν₀ : ν₀ ∈ P.domain) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    (hpw : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0) :
    AnalyticAt ℝ (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.paramGap w ε p.1 p.2) (ν₀, s₀) := by
  have heq : (fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦ P.paramGap w ε p.1 p.2) =
      fun p ↦ ((P.atParam p.1).evalReal p.2).minSingularValue -
        ε * w.scalingFun (Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2)) :=
    funext fun p ↦ P.paramGap_def w ε p.1 p.2
  rw [heq]
  exact (analyticAt_minSingularValue_paramEvalReal_rect P hν₀ s₀ hσ_pos hsimp).sub
    (analyticAt_const.mul ((w.analyticAt_scalingFun_norm hpw).comp_of_eq analyticAt_snd rfl))

/-- Parameter partial derivative `∂_{ν_k} g(s₀; ν₀) = Re ⟨u, (∂_{ν_k} P(ν₀, s₀)) v⟩`. -/
theorem partialDeriv_paramGap_param_rect (w : PerturbWeights) (ε : ℝ) {ν₀ : Fin d → ℝ}
    (hν₀ : ν₀ ∈ P.domain) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    {u : EuclideanSpace ℂ (Fin m)} {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) (k : Fin d) :
    partialDeriv k (fun ν ↦ P.paramGap w ε ν s₀) ν₀ = Complex.re ⟪u,
      (partialDeriv k (fun ν ↦ (P.atParam ν).evalReal s₀) ν₀).toEuclideanLin v⟫_ℂ := by
  have hσ : AnalyticAt ℝ (fun ν ↦ ((P.atParam ν).evalReal s₀).minSingularValue) ν₀ :=
    (analyticAt_singularValues_of_isSimple (analyticAt_paramEvalReal_param_rect P hν₀ s₀)
      (by simpa [minSingularValue_eq_singularValues] using hσ_pos) hsimp).congr
      (Eventually.of_forall fun ν ↦ (minSingularValue_eq_singularValues _).symm)
  have heq : (fun ν ↦ P.paramGap w ε ν s₀) = fun ν ↦
      ((P.atParam ν).evalReal s₀).minSingularValue -
        ε * w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) :=
    funext fun ν ↦ P.paramGap_def w ε ν s₀
  rw [heq, partialDeriv_sub hσ.differentiableAt (differentiableAt_const _),
    partialDeriv_minSingularValue_paramEvalReal_param_rect P hν₀ s₀ hσ_pos hsimp hv hAv hAadju k]
  simp [partialDeriv_def]

private theorem partialDeriv_paramGap_s_rect (w : PerturbWeights) (ε : ℝ) (ν₀ : Fin d → ℝ)
    (s₀ : Fin 2 → ℝ) (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    (hpw : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0) (k : Fin 2) :
    partialDeriv k (fun s ↦ P.paramGap w ε ν₀ s) s₀ =
      partialDeriv k (fun s ↦ ((P.atParam ν₀).evalReal s).minSingularValue) s₀ - ε * ((2 * w.wm ^ 2
        * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ k / w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)))
    := by
  have hσ : AnalyticAt ℝ (fun s ↦ ((P.atParam ν₀).evalReal s).minSingularValue) s₀ :=
    (analyticAt_singularValues_of_isSimple (analyticAt_evalReal_s_rect (P.atParam ν₀) s₀)
      (by simpa [minSingularValue_eq_singularValues] using hσ_pos) hsimp).congr
      (Eventually.of_forall fun s ↦ (minSingularValue_eq_singularValues _).symm)
  have hpw_an := w.analyticAt_scalingFun_norm hpw
  rw [show (fun s ↦ P.paramGap w ε ν₀ s) = fun s ↦ ((P.atParam ν₀).evalReal s).minSingularValue -
      ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2)) from funext fun s ↦ P.paramGap_def w ε ν₀ s,
    partialDeriv_sub hσ.differentiableAt (hpw_an.differentiableAt.const_mul ε),
    partialDeriv_const_mul hpw_an.differentiableAt, partialDeriv_scalingFun_norm w hpw k]

/-- Partial derivative `∂_{s_0} g(s₀; ν₀) = Re ⟨u, P'(s₀ + i s₁; ν₀) v⟩ - ε ∂_{s_0} p_w`. -/
theorem partialDeriv_paramGap_s_zero_rect (w : PerturbWeights) (ε : ℝ) (ν₀ : Fin d → ℝ)
    (s₀ : Fin 2 → ℝ) (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    (hpw : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0)
    {u : EuclideanSpace ℂ (Fin m)} {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    partialDeriv 0 (fun s ↦ P.paramGap w ε ν₀ s) s₀ = Complex.re ⟪u, ((P.atParam ν₀).derivEval
        ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ - ε * ((2 * w.wm ^ 2 *
          (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 / w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)))
    := by
  rw [partialDeriv_paramGap_s_rect P w ε ν₀ s₀ hσ_pos hsimp hpw 0,
    partialDeriv_minSingularValue_paramEvalReal_s_zero_rect P ν₀ s₀ hσ_pos hsimp hv hAv hAadju]

/-- Partial derivative `∂_{s_1} g(s₀; ν₀) = -Im ⟨u, P'(s₀ + i s₁; ν₀) v⟩ - ε ∂_{s_1} p_w`. -/
theorem partialDeriv_paramGap_s_one_rect (w : PerturbWeights) (ε : ℝ) (ν₀ : Fin d → ℝ)
    (s₀ : Fin 2 → ℝ) (hσ_pos : 0 < ((P.atParam ν₀).evalReal s₀).minSingularValue)
    (hsimp : IsSimpleSingularValue ((P.atParam ν₀).evalReal s₀) (n - 1))
    (hpw : w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0)
    {u : EuclideanSpace ℂ (Fin m)} {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1)
    (hAv : ((P.atParam ν₀).evalReal s₀).toEuclideanLin v =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • u)
    (hAadju : ((P.atParam ν₀).evalReal s₀).toEuclideanLin.adjoint u =
      (((P.atParam ν₀).evalReal s₀).minSingularValue : ℂ) • v) :
    partialDeriv 1 (fun s ↦ P.paramGap w ε ν₀ s) s₀ = -Complex.im ⟪u, ((P.atParam ν₀).derivEval
        ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)).toEuclideanLin v⟫_ℂ - ε * ((2 * w.wm ^ 2 *
          (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 1 / w.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)))
    := by
  rw [partialDeriv_paramGap_s_rect P w ε ν₀ s₀ hσ_pos hsimp hpw 1,
    partialDeriv_minSingularValue_paramEvalReal_s_one_rect P ν₀ s₀ hσ_pos hsimp hv hAv hAadju]

end RectGapDerivatives

/-! ### 2. Optimization Reformulation (`eq:psa_opt`), Lagrangian, and KKT (`eq:KKT_poly_psa`) -/

section OptimizationAndKKT

/-- Real-coordinate optimization reformulation (`eq:psa_opt`) of $\alpha_\epsilon(P)$. -/
theorem RectQuadraticMatrixPoly.pseudospectralAbscissa_eq_sSup_paramGap {m n : ℕ}
    (P : RectQuadraticMatrixPoly m n) (w : PerturbWeights) (ε : ℝ) :
    P.pseudospectralAbscissa w ε =
      sSup { r : ℝ | ∃ s : Fin 2 → ℝ,
        P.pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ≤ 0 ∧ r = s 0 } := by
  rw [RectQuadraticMatrixPoly.pseudospectralAbscissa_def]; congr 1; ext r
  simp only [Set.mem_image, P.mem_svPseudospectrum_iff_gap_nonpos, Set.mem_ofPred_eq]
  exact ⟨fun ⟨z, hz, hzr⟩ ↦ ⟨![z.re, z.im], by simpa [Complex.re_add_im] using hz, hzr.symm⟩,
    fun ⟨s, hs, hsr⟩ ↦ ⟨(s 0 : ℂ) + (s 1 : ℂ) * Complex.I, hs, by simp [hsr]⟩⟩

/-- Parameter-dependent real-coordinate optimization reformulation (`eq:psa_opt`). -/
theorem RectParamQuadraticMatrixPoly.pseudospectralAbscissa_eq_sSup_paramGap
    {m n d sm sc sk : ℕ} (P : RectParamQuadraticMatrixPoly m n d sm sc sk)
    (w : PerturbWeights) (ε : ℝ) (ν : Fin d → ℝ) :
    (P.atParam ν).pseudospectralAbscissa w ε =
      sSup { r : ℝ | ∃ s : Fin 2 → ℝ, P.paramGap w ε ν s ≤ 0 ∧ r = s 0 } := by
  rw [(P.atParam ν).pseudospectralAbscissa_eq_sSup_paramGap w ε]
  simp_rw [P.paramGap_eq_pseudospectrumGap w ε ν]

/-- Uniqueness of the global optimizer $s_0 \in \mathbb{R}^2$ of (`eq:psa_opt`) at $\nu$. -/
def RectParamQuadraticMatrixPoly.IsUniquePSAOptimizer {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) : Prop :=
  P.paramGap w ε ν s₀ ≤ 0 ∧
    ∀ s : Fin 2 → ℝ, P.paramGap w ε ν s ≤ 0 → s 0 ≤ s₀ 0 ∧ (s 0 = s₀ 0 → s = s₀)

theorem RectParamQuadraticMatrixPoly.isUniquePSAOptimizer_def {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) :
    P.IsUniquePSAOptimizer w ε ν s₀ = (P.paramGap w ε ν s₀ ≤ 0 ∧
      ∀ s : Fin 2 → ℝ, P.paramGap w ε ν s ≤ 0 → s 0 ≤ s₀ 0 ∧ (s 0 = s₀ 0 → s = s₀)) := by rfl

@[simp] theorem RectParamQuadraticMatrixPoly.isUniquePSAOptimizer_iff {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) :
    P.IsUniquePSAOptimizer w ε ν s₀ ↔ (P.paramGap w ε ν s₀ ≤ 0 ∧
      ∀ s : Fin 2 → ℝ, P.paramGap w ε ν s ≤ 0 → s 0 ≤ s₀ 0 ∧ (s 0 = s₀ 0 → s = s₀)) := by rfl

/-- At a unique optimizer $s_0$ of (`eq:psa_opt`), $\alpha_\epsilon(P(\cdot; \nu)) = (s_0)_0$. -/
theorem RectParamQuadraticMatrixPoly.IsUniquePSAOptimizer.pseudospectralAbscissa_eq
    {m n d sm sc sk : ℕ} {P : RectParamQuadraticMatrixPoly m n d sm sc sk}
    {w : PerturbWeights} {ε : ℝ} {ν : Fin d → ℝ} {s₀ : Fin 2 → ℝ}
    (h : P.IsUniquePSAOptimizer w ε ν s₀) :
    (P.atParam ν).pseudospectralAbscissa w ε = s₀ 0 := by
  rw [P.pseudospectralAbscissa_eq_sSup_paramGap w ε ν]
  exact le_antisymm
    (csSup_le ⟨s₀ 0, ⟨s₀, h.1, rfl⟩⟩ fun _ ⟨s, hs, hsr⟩ ↦ hsr ▸ (h.2 s hs).1)
    (le_csSup ⟨s₀ 0, fun _ ⟨s, hs, hsr⟩ ↦ hsr ▸ (h.2 s hs).1⟩ ⟨s₀, h.1, rfl⟩)

/-- Lagrangian $\mathcal{L}(\nu, s, \mu) := s_0 - \mu\, g(s; \nu)$ for (`eq:psa_opt`). -/
def RectParamQuadraticMatrixPoly.psaLagrangian {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (y : (Fin 2 → ℝ) × ℝ) : ℝ :=
  y.1 0 - y.2 * P.paramGap w ε ν y.1

theorem RectParamQuadraticMatrixPoly.psaLagrangian_def {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) :
    P.psaLagrangian w ε ν = fun y : (Fin 2 → ℝ) × ℝ ↦ y.1 0 - y.2 * P.paramGap w ε ν y.1 := by
  rfl

@[simp] theorem RectParamQuadraticMatrixPoly.psaLagrangian_apply {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (y : (Fin 2 → ℝ) × ℝ) :
    P.psaLagrangian w ε ν y = y.1 0 - y.2 * P.paramGap w ε ν y.1 := by rfl

/-- Lagrange multiplier $\mu = (\partial_{s_0} g(s_0; \nu))^{-1}$ (`eq:KKT_poly_psa`). -/
def RectParamQuadraticMatrixPoly.psaMultiplier {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) : ℝ :=
  (partialDeriv 0 (fun s ↦ P.paramGap w ε ν s) s₀)⁻¹

theorem RectParamQuadraticMatrixPoly.psaMultiplier_def {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) :
    P.psaMultiplier w ε ν s₀ = (partialDeriv 0 (fun s ↦ P.paramGap w ε ν s) s₀)⁻¹ := by rfl

@[simp] theorem RectParamQuadraticMatrixPoly.psaMultiplier_apply {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) :
    P.psaMultiplier w ε ν s₀ = (partialDeriv 0 (fun s ↦ P.paramGap w ε ν s) s₀)⁻¹ := by rfl

/-- Non-degeneracy of a primal-dual point $(\nu, s_0, \mu_0)$ for (`eq:psa_opt`). -/
def RectParamQuadraticMatrixPoly.IsNonDegeneratePSAPoint {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) (μ₀ : ℝ) : Prop :=
  P.IsUniquePSAOptimizer w ε ν s₀ ∧
    IsSimpleSingularValue ((P.atParam ν).evalReal s₀) (n - 1) ∧
    fderiv ℝ (P.psaLagrangian w ε ν) (s₀, μ₀) = 0 ∧
    (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν) y)
      (s₀, μ₀)).IsInvertible

theorem RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_def {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) (μ₀ : ℝ) :
    P.IsNonDegeneratePSAPoint w ε ν s₀ μ₀ = (P.IsUniquePSAOptimizer w ε ν s₀ ∧
      IsSimpleSingularValue ((P.atParam ν).evalReal s₀) (n - 1) ∧
      fderiv ℝ (P.psaLagrangian w ε ν) (s₀, μ₀) = 0 ∧
      (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν) y)
        (s₀, μ₀)).IsInvertible) := by rfl

@[simp] theorem RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) (s₀ : Fin 2 → ℝ) (μ₀ : ℝ) :
    P.IsNonDegeneratePSAPoint w ε ν s₀ μ₀ ↔ (P.IsUniquePSAOptimizer w ε ν s₀ ∧
      IsSimpleSingularValue ((P.atParam ν).evalReal s₀) (n - 1) ∧
      fderiv ℝ (P.psaLagrangian w ε ν) (s₀, μ₀) = 0 ∧
      (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (P.psaLagrangian w ε ν) y)
        (s₀, μ₀)).IsInvertible) := by rfl

theorem hasFDerivAt_psaLagrangian {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) {s : Fin 2 → ℝ} (μ : ℝ)
    (hg : DifferentiableAt ℝ (fun s' ↦ P.paramGap w ε ν s') s) :
    HasFDerivAt (P.psaLagrangian w ε ν)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ) -
        (μ • ((fderiv ℝ (fun s' ↦ P.paramGap w ε ν s') s).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)) +
          (P.paramGap w ε ν s) • ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ)) (s, μ) := by
  let p0 : ((Fin 2 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)
  have h1 : HasFDerivAt (fun y : (Fin 2 → ℝ) × ℝ ↦ y.2)
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ) (s, μ) :=
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).hasFDerivAt
  have hfst : HasFDerivAt (fun y : (Fin 2 → ℝ) × ℝ ↦ y.1)
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ) (s, μ) := hasFDerivAt_fst
  have h2 := hg.hasFDerivAt.comp (s, μ) hfst
  exact p0.hasFDerivAt.sub (h1.mul h2)

/-- Fréchet derivative of `psaLagrangian` evaluated on `(ds, dμ)`. -/
theorem fderiv_psaLagrangian_apply {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) {s : Fin 2 → ℝ} (μ : ℝ)
    (hg : DifferentiableAt ℝ (fun s' ↦ P.paramGap w ε ν s') s) (ds : Fin 2 → ℝ) (dμ : ℝ) :
    fderiv ℝ (P.psaLagrangian w ε ν) (s, μ) (ds, dμ) =
      ds 0 - dμ * P.paramGap w ε ν s -
        μ * fderiv ℝ (fun s' ↦ P.paramGap w ε ν s') s ds := by
  rw [(hasFDerivAt_psaLagrangian P w ε ν μ hg).fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

theorem fin2_vec_decomp (ds : Fin 2 → ℝ) :
    ds = ds 0 • Pi.single (0 : Fin 2) 1 + ds 1 • Pi.single (1 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp

/-- Componentwise characterization of `fderiv ℝ (P.psaLagrangian w ε ν) (s, μ) = 0`. -/
theorem fderiv_psaLagrangian_eq_zero_iff {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) {s : Fin 2 → ℝ} (μ : ℝ)
    (hg : DifferentiableAt ℝ (fun s' ↦ P.paramGap w ε ν s') s) :
    fderiv ℝ (P.psaLagrangian w ε ν) (s, μ) = 0 ↔
      P.paramGap w ε ν s = 0 ∧
      1 - μ * partialDeriv 0 (fun s' ↦ P.paramGap w ε ν s') s = 0 ∧
      μ * partialDeriv 1 (fun s' ↦ P.paramGap w ε ν s') s = 0 := by
  constructor
  · intro h0
    refine ⟨?_, ?_, ?_⟩
    · have := DFunLike.congr_fun h0 (0, 1)
      rw [fderiv_psaLagrangian_apply P w ε ν μ hg 0 1] at this; simpa using this
    · have := DFunLike.congr_fun h0 (Pi.single 0 1, 0)
      rw [fderiv_psaLagrangian_apply P w ε ν μ hg (Pi.single 0 1) 0, ← partialDeriv_def] at this
      simpa using this
    · have := DFunLike.congr_fun h0 (Pi.single 1 1, 0)
      rw [fderiv_psaLagrangian_apply P w ε ν μ hg (Pi.single 1 1) 0, ← partialDeriv_def] at this
      simpa using this
  · rintro ⟨hgap, h0, h1⟩
    refine ContinuousLinearMap.ext fun ⟨ds, dμ⟩ ↦ ?_
    rw [fderiv_psaLagrangian_apply P w ε ν μ hg ds dμ, zero_apply]
    have hlin : fderiv ℝ (fun s' ↦ P.paramGap w ε ν s') s ds =
        ds 0 * partialDeriv 0 (fun s' ↦ P.paramGap w ε ν s') s +
          ds 1 * partialDeriv 1 (fun s' ↦ P.paramGap w ε ν s') s := by
      conv_lhs => rw [fin2_vec_decomp ds]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, partialDeriv_def, partialDeriv_def]
    rw [hlin, hgap]
    linear_combination ds 0 * h0 - ds 1 * h1

/-- Consequences of `fderiv ℝ (P.psaLagrangian w ε ν) (s, μ) = 0`. -/
theorem kkt_stationarity_imp_equations {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) {s : Fin 2 → ℝ} {μ : ℝ}
    (hg : DifferentiableAt ℝ (fun s' ↦ P.paramGap w ε ν s') s)
    (hkkt : fderiv ℝ (P.psaLagrangian w ε ν) (s, μ) = 0) :
    P.paramGap w ε ν s = 0 ∧ μ ≠ 0 ∧
      partialDeriv 0 (fun s' ↦ P.paramGap w ε ν s') s ≠ 0 ∧
      μ = P.psaMultiplier w ε ν s ∧
      partialDeriv 1 (fun s' ↦ P.paramGap w ε ν s') s = 0 := by
  obtain ⟨hgap, h0, h1⟩ := (fderiv_psaLagrangian_eq_zero_iff P w ε ν μ hg).mp hkkt
  have hmul : μ * partialDeriv 0 (fun s' ↦ P.paramGap w ε ν s') s = 1 := by linarith
  have hμ_ne : μ ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  refine ⟨hgap, hμ_ne, right_ne_zero_of_mul_eq_one hmul, ?_,
    (mul_eq_zero.mp h1).resolve_left hμ_ne⟩
  rw [P.psaMultiplier_apply]; exact eq_inv_of_mul_eq_one_left hmul

/-- **First-order KKT optimality (`eq:KKT_poly_psa`)**: at any local maximizer $s$ of
$s' \mapsto s'_0$ subject to $g(s'; \nu) \le 0$ where $g(\cdot; \nu)$ is real-analytic and
$g_s(s; \nu) \neq 0$, there exists a unique Lagrange multiplier $\mu \in \mathbb{R}$ such that
$\mathcal{L}_y(\nu, s, \mu) = 0$; moreover $\mu > 0$, $g(s; \nu) = 0$,
$\partial_{s_0} g(s; \nu) = \mu^{-1}$, and $\partial_{s_1} g(s; \nu) = 0$. -/
theorem existsUnique_kkt_multiplier_of_isLocalMaxOn_paramGap {m n d sm sc sk : ℕ}
    (P : RectParamQuadraticMatrixPoly m n d sm sc sk) (w : PerturbWeights) (ε : ℝ)
    (ν : Fin d → ℝ) {s : Fin 2 → ℝ} (hfeas : P.paramGap w ε ν s ≤ 0)
    (hmax : IsLocalMaxOn (fun s' : Fin 2 → ℝ ↦ s' 0) { s' | P.paramGap w ε ν s' ≤ 0 } s)
    (hg_an : AnalyticAt ℝ (fun s' ↦ P.paramGap w ε ν s') s)
    (hgs : fderiv ℝ (fun s' ↦ P.paramGap w ε ν s') s ≠ 0) :
    ∃! μ : ℝ, fderiv ℝ (P.psaLagrangian w ε ν) (s, μ) = 0 ∧ 0 < μ ∧
      P.paramGap w ε ν s = 0 ∧
      partialDeriv 0 (fun s' ↦ P.paramGap w ε ν s') s = μ⁻¹ ∧
      partialDeriv 1 (fun s' ↦ P.paramGap w ε ν s') s = 0 ∧
      μ = P.psaMultiplier w ε ν s := by
  let nlp : Optimization.NonlinearProgram (Fin 2 → ℝ) Empty (Fin 1) :=
    { obj := fun s' ↦ -(s' 0)
      eqCon := Empty.elim
      ineqCon := fun _ s' ↦ -(P.paramGap w ε ν s') }
  have hnlp_feas : nlp.IsFeasible s := ⟨fun i ↦ Empty.elim i, fun _ ↦ neg_nonneg.mpr hfeas⟩
  have hfeas_eq : nlp.feasibleSet = { s' : Fin 2 → ℝ | P.paramGap w ε ν s' ≤ 0 } := by
    ext s'; simp [nlp, Optimization.NonlinearProgram.mem_feasibleSet_iff]
  have hnlp_min : IsLocalMinOn nlp.obj nlp.feasibleSet s := hfeas_eq ▸ hmax.neg
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := -(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))
  have hobj_clm : nlp.obj = p₀ := rfl
  have hobj_diff : DifferentiableAt ℝ nlp.obj s := by rw [hobj_clm]; exact p₀.differentiableAt
  have hobj_fd : fderiv ℝ nlp.obj s = p₀ := by rw [hobj_clm]; exact p₀.hasFDerivAt.fderiv
  have hineq_fd : fderiv ℝ (nlp.ineqCon 0) s = -fderiv ℝ (fun s' ↦ P.paramGap w ε ν s') s :=
    fderiv_neg
  have hlicq : nlp.HasLICQ s := by
    rw [nlp.hasLICQ_iff_forall_sum_eq_zero s]
    intro _ lam _ hsum
    refine ⟨funext fun i ↦ Empty.elim i, funext fun j ↦ ?_⟩
    fin_cases j
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hineq_fd, smul_neg, neg_eq_zero, smul_eq_zero]
      at hsum
    exact hsum.resolve_right hgs
  obtain ⟨_, lam, hkkt⟩ := nlp.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    hnlp_feas hnlp_min hobj_diff (fun i ↦ Empty.elim i)
    (fun _ ↦ (hg_an.contDiffAt.of_le le_top).neg) hlicq
  obtain ⟨_, hlam_nn, hcompl, hstat⟩ := hkkt
  have hstat0 : (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) -
      lam 0 • fderiv ℝ (fun s' ↦ P.paramGap w ε ν s') s = 0 := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hobj_fd, hineq_fd, smul_neg, sub_neg_eq_add]
      at hstat
    rw [sub_eq_add_neg]
    simpa [p₀, neg_add_rev, add_comm] using congrArg Neg.neg hstat
  have h0_eq : 1 - lam 0 * partialDeriv 0 (fun s' ↦ P.paramGap w ε ν s') s = 0 := by
    simpa [partialDeriv_def] using DFunLike.congr_fun hstat0 (Pi.single 0 1)
  have h1_eq : lam 0 * partialDeriv 1 (fun s' ↦ P.paramGap w ε ν s') s = 0 := by
    simpa [partialDeriv_def, sub_eq_iff_eq_add] using DFunLike.congr_fun hstat0 (Pi.single 1 1)
  have hlam_ne : lam 0 ≠ 0 := by
    intro hz; simp [hz] at h0_eq
  have hgap0 : P.paramGap w ε ν s = 0 := by
    have hc := hcompl 0; simp only [nlp, mul_neg, neg_eq_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left hlam_ne
  have hL0 : fderiv ℝ (P.psaLagrangian w ε ν) (s, lam 0) = 0 :=
    (fderiv_psaLagrangian_eq_zero_iff P w ε ν (lam 0) hg_an.differentiableAt).mpr
      ⟨hgap0, h0_eq, h1_eq⟩
  obtain ⟨_, _, _, hμ_eq, hg1_eq⟩ :=
    kkt_stationarity_imp_equations P w ε ν hg_an.differentiableAt hL0
  refine ⟨lam 0, ⟨hL0, lt_of_le_of_ne (hlam_nn 0) hlam_ne.symm, hgap0,
    eq_inv_of_mul_eq_one_right (by linarith), hg1_eq, hμ_eq⟩, ?_⟩
  rintro μ' ⟨hL', _, _, _, _, _⟩
  exact (kkt_stationarity_imp_equations P w ε ν hg_an.differentiableAt hL').2.2.2.1.trans hμ_eq.symm

end OptimizationAndKKT

end Papers.arxiv_2409_04297
