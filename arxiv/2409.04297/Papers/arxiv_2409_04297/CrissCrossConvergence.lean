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

public import Papers.arxiv_2409_04297.CrissCross

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# At-Least-Quadratic Convergence of the Criss-Cross Algorithm

Formalizes the At Least Quadratic Convergence theorem for Algorithm 1 (`alg:criss-cross`) in
Section 2.1 of Mehrmann and Mengi (`arXiv:2409.04297`): if at every globally rightmost point
$z_* = x_* + i y_*$ of $\Lambda_\epsilon(P)$, the smallest singular value $\sigma_{\min}(P(z_*))$
is simple and $\nabla g(x_*, y_*) \neq 0$, then the root-split criss-cross iterates satisfy
$|x^{(k+1)} - \alpha_\epsilon(P)| \le \mathcal{C} |x^{(k)} - \alpha_\epsilon(P)|^2$ for some
$\mathcal{C} \ge 0$ and all $k \ge 0$. Notice that $p_w(|z_*|) \neq 0$ (and hence
$\sigma_{\min}(P(z_*)) > 0$) is proved automatically from simplicity of $\sigma_{\min}(P(z_*))$
and $\nabla g(x_*, y_*) \neq 0$.

## Main declarations

- `Papers.arxiv_2409_04297.IsSimpleMinSingularValue`
- `Papers.arxiv_2409_04297.analyticAt_minSingularValue_sq_evalReal`
- `Papers.arxiv_2409_04297.analyticAt_minSingularValue_evalReal`
- `Papers.arxiv_2409_04297.QuadraticMatrixPoly.crissCrossSeq_quadratic_convergence`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 2.1 (`alg:criss-cross`,
  At Least Quadratic Convergence).

## Formalization Notes

As in `CrissCross.lean`, quadratic convergence is established for the root-split vertical scan
(`crissCrossSeq`), since the unsplit maximal-connected-interval variant can stall at
$0 < \alpha_\epsilon(P)$.
-/

@[expose] public section

noncomputable section

open Complex Matrix Filter Metric Set
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

private lemma norm_real_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private lemma re_le_pseudospectralAbscissa {m n : ℕ} {P : RectQuadraticMatrixPoly m n}
    {w : PerturbWeights} {ε : ℝ} (hcomp : IsCompact (P.svPseudospectrum w ε))
    {z : ℂ} (hz : z ∈ P.svPseudospectrum w ε) : z.re ≤ P.pseudospectralAbscissa w ε :=
  le_csSup (hcomp.image Complex.continuous_re).bddAbove ⟨z, hz, rfl⟩

private lemma bddAbove_crissCrossSet {m n : ℕ} (P : RectQuadraticMatrixPoly m n)
    (w : PerturbWeights) (ε x : ℝ) (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε))
    (M : ℝ → Set ℝ) :
    BddAbove (insert x { r : ℝ | ∃ mid ∈ M x, ∃ z ∈ P.horizSlice w ε mid, r = z.re }) := by
  obtain ⟨R, hR⟩ := hbdd.subset_ball 0
  refine ⟨max x R, fun r hr ↦ hr.elim (fun h0 ↦ h0 ▸ le_max_left x R) ?_⟩
  rintro ⟨_, _, z, hz, rfl⟩
  exact ((Complex.re_le_norm z).trans (mem_ball_zero_iff.mp (hR hz.1)).le).trans (le_max_right x R)

private lemma half_mem_ball_real {c r : ℝ} (hr : 0 < r) : c + r / 2 ∈ Metric.ball c r := by
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

private lemma sub_half_mem_ball_real {c r : ℝ} (hr : 0 < r) : c - r / 2 ∈ Metric.ball c r := by
  rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

section QuadraticConvergence

private def coordCLM (k : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  { toFun := fun s ↦ s k
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_apply k }

private lemma hasDerivAt_comp_x {f : (Fin 2 → ℝ) → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f ![x, y]) :
    HasDerivAt (fun t ↦ f ![t, y]) (fderiv ℝ f ![x, y] (Pi.single 0 1)) x := by
  let l : ℝ →L[ℝ] (Fin 2 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1)
  have harg : HasDerivAt (fun t : ℝ ↦ ![t, y]) (Pi.single 0 1) x := by
    refine (((hasDerivAt_const x ![x, y]).fun_add
      (l.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).sub_const x))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by simp [l])
    ext i; fin_cases i <;> simp [l]
  exact hf.hasFDerivAt.comp_hasDerivAt x harg

private lemma hasDerivAt_comp_y {f : (Fin 2 → ℝ) → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f ![x, y]) :
    HasDerivAt (fun t ↦ f ![x, t]) (fderiv ℝ f ![x, y] (Pi.single 1 1)) y := by
  let l : ℝ →L[ℝ] (Fin 2 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 1 1)
  have harg : HasDerivAt (fun t : ℝ ↦ ![x, t]) (Pi.single 1 1) y := by
    refine (((hasDerivAt_const y ![x, y]).fun_add
      (l.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id y).sub_const y))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by simp [l])
    ext i; fin_cases i <;> simp [l]
  exact hf.hasFDerivAt.comp_hasDerivAt y harg

/-- Simplicity of $\sigma_{\min}(A)$: either $n = 1$ or $\sigma_{\min}(A) < \sigma_{n-2}(A)$. -/
def IsSimpleMinSingularValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  n = 1 ∨ A.minSingularValue < A.toEuclideanLin.singularValues (n - 2)

theorem isSimpleMinSingularValue_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    IsSimpleMinSingularValue A ↔
      n = 1 ∨ A.minSingularValue < A.toEuclideanLin.singularValues (n - 2) := Iff.rfl

/-- Real-analyticity of $s \mapsto \sigma_{\min}(P(s))^2$ at any simple minimum singular value
(including $\sigma_{\min}(P(s_0)) = 0$). -/
theorem analyticAt_minSingularValue_sq_evalReal {m n : ℕ} (hn : 0 < n)
    (P : RectQuadraticMatrixPoly m n) (s₀ : Fin 2 → ℝ)
    (hsimp : IsSimpleMinSingularValue (P.evalReal s₀)) :
    AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ (P.evalReal s).minSingularValue ^ 2) s₀ := by
  let A₀ := P.evalReal s₀; let μ₀ := A₀.minSingularValue ^ 2
  let F : (Fin 2 → ℝ) × ℝ → ℝ := fun p ↦
    (((p.2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (P.evalReal p.1)ᴴ * P.evalReal p.1).det).re
  have hz_an : AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ (s 0 : ℂ) + (s 1 : ℂ) * I) s₀ :=
    ((Complex.ofRealCLM.analyticAt _).comp ((coordCLM 0).analyticAt s₀)).add
      (((Complex.ofRealCLM.analyticAt _).comp ((coordCLM 1).analyticAt s₀)).mul analyticAt_const)
  have hP_entry : ∀ i : Fin m, ∀ j : Fin n, AnalyticAt ℝ (fun s ↦ P.evalReal s i j) s₀ :=
    fun i j ↦ (((hz_an.pow 2).mul analyticAt_const).add (hz_an.mul analyticAt_const)).add
      analyticAt_const
  have hM_entry : ∀ i j : Fin n, AnalyticAt ℝ (fun p : (Fin 2 → ℝ) × ℝ ↦
      ((p.2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (P.evalReal p.1)ᴴ * P.evalReal p.1) i j)
      (s₀, μ₀) := fun i j ↦ by
    refine (((Complex.ofRealCLM.analyticAt _).comp analyticAt_snd).mul analyticAt_const).sub ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply]
    refine Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
    exact (((Complex.conjCLE.analyticAt _).comp ((hP_entry k i).comp analyticAt_fst)).congr
      (Eventually.of_forall fun _ ↦ rfl)).mul ((hP_entry k j).comp (analyticAt_fst (p := (s₀, μ₀))))
  have hF_an : AnalyticAt ℝ F (s₀, μ₀) := by
    refine (Complex.reCLM.analyticAt _).comp ?_
    simp only [Matrix.det_apply]
    refine Finset.analyticAt_fun_sum _ fun σ _ ↦ ?_
    have heq : (fun p : (Fin 2 → ℝ) × ℝ ↦ Equiv.Perm.sign σ • ∏ i : Fin n,
        ((p.2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          (P.evalReal p.1)ᴴ * P.evalReal p.1) (σ i) i) =
        fun p ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n,
        ((p.2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          (P.evalReal p.1)ᴴ * P.evalReal p.1) (σ i) i := by
      ext p; rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]; exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ hM_entry (σ i) i)
  let T := A₀.toEuclideanLin; let b := T.rightSingularBasis.toBasis
  have hF_prod : ∀ μ : ℝ, F (s₀, μ) =
      ∏ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))),
        (μ - T.singularValues (j : ℕ) ^ 2) := fun μ ↦ by
    let Mμ : Matrix (Fin n) (Fin n) ℂ := (μ : ℂ) • 1 - A₀ᴴ * A₀
    have hAT : (A₀ᴴ * A₀).toEuclideanLin = T.adjoint ∘ₗ T := by
      simp only [T, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hdiag : LinearMap.toMatrix b b Mμ.toEuclideanLin = Matrix.diagonal
        fun j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) ↦
          ((μ - T.singularValues (j : ℕ) ^ 2 : ℝ) : ℂ) := by
      ext i j
      have happly : Mμ.toEuclideanLin (b j) =
          ((μ - T.singularValues (j : ℕ) ^ 2 : ℝ) : ℂ) • b j := by
        have hM_lin : Mμ.toEuclideanLin = (μ : ℂ) • LinearMap.id - T.adjoint ∘ₗ T := by
          ext v r; change (Mμ *ᵥ v.ofLp) r = (((μ : ℂ) • v - (T.adjoint ∘ₗ T) v).ofLp r)
          simp only [Mμ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hAT]; rfl
        have hbj : b j = T.rightSingularBasis j := rfl
        rw [hM_lin, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hbj,
          T.adjoint_comp_self_rightSingularBasis j, ← hbj, ← sub_smul, Complex.ofReal_sub]; rfl
      rw [LinearMap.toMatrix_apply, happly, map_smul, b.repr_self, Finsupp.smul_single,
        Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have hdet : Mμ.det = ∏ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))),
        ((μ - T.singularValues (j : ℕ) ^ 2 : ℝ) : ℂ) := by
      rw [← LinearMap.det_toLpLin, ← LinearMap.det_toMatrix b, hdiag, Matrix.det_diagonal]
    have hprod_re : (∏ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))),
        ((μ - T.singularValues (j : ℕ) ^ 2 : ℝ) : ℂ)) =
        ((∏ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))),
          (μ - T.singularValues (j : ℕ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    change (Mμ.det).re = _; rw [hdet, hprod_re, Complex.ofReal_re]
  let j₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
    ⟨n - 1, by rw [finrank_euclideanSpace_fin]; exact Nat.sub_lt hn zero_lt_one⟩
  have hμ₀_eq : T.singularValues (j₀ : ℕ) ^ 2 = μ₀ := by
    simp [μ₀, A₀, Matrix.minSingularValue_def, T, j₀]
  have hF0 : F (s₀, μ₀) = 0 := by
    rw [hF_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hμ₀_eq, sub_self])
  have hF_deriv : deriv (fun μ ↦ F (s₀, μ)) μ₀ ≠ 0 := by
    have hhd := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))) _ ↦
        (hasDerivAt_id μ₀).sub_const (T.singularValues (j : ℕ) ^ 2))
    simp only [id_eq, smul_eq_mul, mul_one] at hhd
    rw [funext hF_prod, hhd.deriv, Finset.sum_eq_single j₀
      (fun j _ hj ↦ Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₀⟩)
        (by rw [hμ₀_eq, sub_self]))
      (fun h ↦ absurd (Finset.mem_univ j₀) h), Finset.prod_ne_zero_iff]
    intro k hk
    have hkne : (k : ℕ) ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
    have hk_lt : (k : ℕ) < n := by simpa [finrank_euclideanSpace_fin] using k.isLt
    have hlt_min : A₀.minSingularValue < T.singularValues (k : ℕ) := by
      rcases hsimp with rfl | hlt
      · omega
      · exact hlt.trans_le (T.singularValues_antitone (by omega))
    exact sub_ne_zero.mpr
      (ne_of_lt (pow_lt_pow_left₀ hlt_min A₀.minSingularValue_nonneg two_ne_zero))
  obtain ⟨μ_fun, hμ_an, _, _, hμ_iff⟩ :=
    hF_an.exists_analyticAt_eventually_eq_zero_iff hF0 hF_deriv
  have hcont_σ : ContinuousAt (fun s : Fin 2 → ℝ ↦ (P.evalReal s).minSingularValue ^ 2) s₀ :=
    ((continuous_minSingularValue.comp (P.continuous_eval.comp
      ((Complex.continuous_ofReal.comp (continuous_apply 0)).add
        ((Complex.continuous_ofReal.comp
          (continuous_apply 1)).mul continuous_const)))).pow 2).continuousAt
  have hev_μ : (fun s : Fin 2 → ℝ ↦ (P.evalReal s).minSingularValue ^ 2) =ᶠ[𝓝 s₀] μ_fun := by
    filter_upwards [(continuousAt_id.tendsto.prodMk_nhds hcont_σ.tendsto).eventually hμ_iff]
      with s hs
    have h0 : ((P.evalReal s)ᴴ * P.evalReal s -
        (((P.evalReal s).minSingularValue ^ 2 : ℝ) : ℂ) • 1).det = 0 :=
      (RectQuadraticMatrixPoly.det_conjTranspose_mul_sub_sq_eq_zero_iff (P.evalReal s)
        (P.evalReal s).minSingularValue_nonneg).mpr
        ⟨n - 1, Nat.sub_lt hn zero_lt_one, by simp [Matrix.minSingularValue_def]⟩
    have hneg : (((P.evalReal s).minSingularValue ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (P.evalReal s)ᴴ * P.evalReal s =
        -(((P.evalReal s)ᴴ * P.evalReal s -
          (((P.evalReal s).minSingularValue ^ 2 : ℝ) : ℂ) • 1)) := by abel
    have hdet0 : F (s, (P.evalReal s).minSingularValue ^ 2) = 0 := by
      simp only [F, hneg, Matrix.det_neg, h0, mul_zero, Complex.zero_re]
    exact (hs.mp hdet0).symm
  exact hμ_an.congr hev_μ.symm

/-- **Real-analyticity of a simple positive minimum singular value** (`lem:sval_der`). -/
theorem analyticAt_minSingularValue_evalReal {m n : ℕ} (hn : 0 < n)
    (P : RectQuadraticMatrixPoly m n) (s₀ : Fin 2 → ℝ)
    (hσ_pos : 0 < (P.evalReal s₀).minSingularValue)
    (hsimp : IsSimpleMinSingularValue (P.evalReal s₀)) :
    AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ (P.evalReal s).minSingularValue) s₀ :=
  ((analyticAt_real_sqrt (sq_pos_of_pos hσ_pos)).comp_of_eq
    (analyticAt_minSingularValue_sq_evalReal hn P s₀ hsimp) rfl).congr
    (Eventually.of_forall fun s ↦ Real.sqrt_sq (P.evalReal s).minSingularValue_nonneg)

private lemma even_order_nonneg_analytic_factor {ψ : ℝ → ℝ} {y₀ : ℝ}
    (hψ_an : AnalyticAt ℝ ψ y₀) (hψ0 : ψ y₀ = 0)
    (hψ_nn : ∀ᶠ y in 𝓝 y₀, 0 ≤ ψ y) (hψ_ne_top : analyticOrderAt ψ y₀ ≠ ⊤) :
    ∃ (N : ℕ) (h : ℝ → ℝ) (δ c₀ M₀ L : ℝ),
      2 ≤ N ∧ Even N ∧ 0 < δ ∧ 0 < c₀ ∧ c₀ ≤ M₀ ∧ 0 ≤ L ∧
      (∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ), ψ y = (y - y₀) ^ N * h y) ∧
      (∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ), c₀ ≤ h y ∧ h y ≤ M₀) ∧
      (∀ y₁ ∈ Set.Icc (y₀ - δ) (y₀ + δ), ∀ y₂ ∈ Set.Icc (y₀ - δ) (y₀ + δ),
        |h y₁ - h y₂| ≤ L * |y₁ - y₂|) ∧
      ContinuousOn ψ (Set.Icc (y₀ - δ) (y₀ + δ)) ∧
      StrictAntiOn ψ (Set.Icc (y₀ - δ) y₀) ∧
      StrictMonoOn ψ (Set.Icc y₀ (y₀ + δ)) := by
  obtain ⟨h, hh_an, hh0, hfac₀⟩ := hψ_an.analyticOrderAt_ne_top.mp hψ_ne_top
  set N := analyticOrderNatAt ψ y₀
  have hfac : ∀ᶠ y in 𝓝 y₀, ψ y = (y - y₀) ^ N * h y := by
    filter_upwards [hfac₀] with y hy; simpa [smul_eq_mul] using hy
  have hN_pos : 1 ≤ N := by
    by_contra hlt; have hN0 : N = 0 := by omega
    have hself := hfac.self_of_nhds; simp [hN0, hψ0] at hself; exact hh0 hself.symm
  have hh_pos : 0 < h y₀ := by
    refine lt_of_le_of_ne (not_lt.mp fun hh_neg ↦ ?_) hh0.symm
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hh_an.continuousAt.eventually_lt continuousAt_const hh_neg).and (hfac.and hψ_nn))
    obtain ⟨h1, h2, h3⟩ := hball (half_mem_ball_real hr)
    linarith [mul_neg_of_pos_of_neg (pow_pos (by linarith : 0 < y₀ + r / 2 - y₀) N) h1]
  have hN_even : Even N := by
    rcases Nat.even_or_odd N with hev | hodd
    · exact hev
    · exfalso
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
        ((continuousAt_const.eventually_lt hh_an.continuousAt hh_pos).and (hfac.and hψ_nn))
      obtain ⟨h1, h2, h3⟩ := hball (sub_half_mem_ball_real hr)
      have hpow : (y₀ - r / 2 - y₀) ^ N < 0 := by
        rw [show y₀ - r / 2 - y₀ = -(r / 2) by ring, hodd.neg_pow]
        exact neg_lt_zero.mpr (pow_pos (half_pos hr) N)
      linarith [mul_neg_of_neg_of_pos hpow h1]
  have hN2 : 2 ≤ N := by rcases hN_even with ⟨k, hk⟩; omega
  let c₀ := h y₀ / 2; let M₀ := 2 * h y₀; let L := |deriv h y₀| + 1
  have hcont_d : ContinuousAt (fun y ↦ (N : ℝ) * h y + (y - y₀) * deriv h y) y₀ :=
    (continuousAt_const.mul hh_an.continuousAt).add
      ((continuousAt_id.sub continuousAt_const).mul hh_an.deriv.continuousAt)
  have hd_pos0 : 0 < (N : ℝ) * h y₀ + (y₀ - y₀) * deriv h y₀ := by
    rw [sub_self, zero_mul, add_zero]; positivity
  have hev_all : ∀ᶠ y in 𝓝 y₀,
      AnalyticAt ℝ h y ∧ (c₀ ≤ h y ∧ h y ≤ M₀) ∧ |deriv h y| ≤ L ∧
      0 < (N : ℝ) * h y + (y - y₀) * deriv h y ∧ (∀ᶠ t in 𝓝 y, ψ t = (t - y₀) ^ N * h t) := by
    filter_upwards [hh_an.eventually_analyticAt,
      continuousAt_const.eventually_lt hh_an.continuousAt (half_lt_self hh_pos : c₀ < h y₀),
      hh_an.continuousAt.eventually_lt continuousAt_const (lt_two_mul_self hh_pos : h y₀ < M₀),
      hh_an.deriv.continuousAt.norm.eventually_lt continuousAt_const
        (by simp [L] : ‖deriv h y₀‖ < L),
      continuousAt_const.eventually_lt hcont_d hd_pos0,
      eventually_eventually_nhds.mpr hfac] with y hy_an hlow hhigh hL hdp hfy
    exact ⟨hy_an, ⟨hlow.le, hhigh.le⟩, by simpa [Real.norm_eq_abs] using hL.le, hdp, hfy⟩
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev_all
  let δ := r / 2; have hδ : 0 < δ := half_pos hr
  have hIcc_sub : Set.Icc (y₀ - δ) (y₀ + δ) ⊆ Metric.ball y₀ r := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [δ] at hy
    constructor <;> linarith [hy.1, hy.2, hr]
  have hψ_deriv : ∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ),
      HasDerivAt ψ ((y - y₀) ^ (N - 1) * ((N : ℝ) * h y + (y - y₀) * deriv h y)) y :=
    fun y hy ↦ by
      obtain ⟨hy_an, _, _, _, hfy⟩ := hr_ball (hIcc_sub hy)
      have hpow_d := ((hasDerivAt_id y).sub_const y₀).fun_pow N
      refine ((hpow_d.mul hy_an.differentiableAt.hasDerivAt).congr_of_eventuallyEq
        hfy).congr_deriv ?_
      simp only [id_eq]
      have hpow_eq : (y - y₀) ^ N = (y - y₀) ^ (N - 1) * (y - y₀) := by
        calc (y - y₀) ^ N = (y - y₀) ^ (N - 1 + 1) := by congr 1; omega
          _ = (y - y₀) ^ (N - 1) * (y - y₀) := pow_succ _ _
      rw [hpow_eq]; ring
  have hψ_cont : ContinuousOn ψ (Set.Icc (y₀ - δ) (y₀ + δ)) := fun y hy ↦
    (hψ_deriv y hy).continuousAt.continuousWithinAt
  have hN1_odd : Odd (N - 1) := by rcases hN_even with ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; omega
  refine ⟨N, h, δ, c₀, M₀, L, hN2, hN_even, hδ, by positivity, by dsimp [c₀, M₀]; linarith,
    by positivity, fun y hy ↦ (hr_ball (hIcc_sub hy)).2.2.2.2.self_of_nhds,
    fun y hy ↦ (hr_ball (hIcc_sub hy)).2.1, fun y₁ hy₁ y₂ hy₂ ↦ ?_, hψ_cont, ?_, ?_⟩
  · simpa [Real.norm_eq_abs, Real.dist_eq] using
      (convex_Icc (y₀ - δ) (y₀ + δ)).norm_image_sub_le_of_norm_deriv_le
        (fun y hy ↦ (hr_ball (hIcc_sub hy)).1.differentiableAt)
        (fun y hy ↦ by simpa [Real.norm_eq_abs] using (hr_ball (hIcc_sub hy)).2.2.1) hy₂ hy₁
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hψ_cont.mono (Set.Icc_subset_Icc_right (by linarith))) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hψ_deriv y ⟨hy.1.le, hy.2.le.trans (by linarith)⟩).deriv]
    have hpow_neg : (y - y₀) ^ (N - 1) < 0 := by
      rw [show y - y₀ = -(y₀ - y) by ring, hN1_odd.neg_pow]
      exact neg_lt_zero.mpr (pow_pos (sub_pos.mpr hy.2) _)
    exact mul_neg_of_neg_of_pos hpow_neg (hr_ball (hIcc_sub ⟨hy.1.le, by linarith [hy.2]⟩)).2.2.2.1
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hψ_cont.mono (Set.Icc_subset_Icc_left (by linarith))) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hψ_deriv y ⟨hy.1.le.trans' (by linarith), hy.2.le⟩).deriv]
    exact mul_pos (pow_pos (sub_pos.mpr hy.1) _)
      (hr_ball (hIcc_sub ⟨by linarith [hy.1], hy.2.le⟩)).2.2.2.1

/-- If $z \in \Lambda_\epsilon(P)$ has simple $\sigma_{\min}(P(z))$ and nonzero gradient
$\nabla g(\mathrm{Re}(z), \mathrm{Im}(z)) \neq 0$, then automatically $p_w(|z|) \neq 0$. -/
private lemma scalingFun_ne_zero_of_isSimple_fderiv_ne_zero {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (w : PerturbWeights) {ε : ℝ} {zStar : ℂ}
    (hzStar_mem : zStar ∈ P.svPseudospectrum w ε)
    (hsimp : IsSimpleMinSingularValue (P.eval zStar))
    (hgrad : fderiv ℝ (fun s : Fin 2 → ℝ ↦ P.pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * I))
      ![zStar.re, zStar.im] ≠ 0) : w.scalingFun ‖zStar‖ ≠ 0 := by
  intro hpw0
  let gReal : (Fin 2 → ℝ) → ℝ := fun s ↦ P.pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * I)
  let sStar : Fin 2 → ℝ := ![zStar.re, zStar.im]
  have hsStar_z : (sStar 0 : ℂ) + (sStar 1 : ℂ) * I = zStar :=
    Complex.ext (by simp [sStar]) (by simp [sStar])
  have hσ0 : (P.eval zStar).minSingularValue = 0 := le_antisymm
    (by simpa [hpw0] using (P.mem_svPseudospectrum_iff w ε zStar).mp hzStar_mem)
    (P.eval zStar).minSingularValue_nonneg
  have hsq0 : w.wm ^ 2 * ‖zStar‖ ^ 4 + w.wc ^ 2 * ‖zStar‖ ^ 2 + w.wk ^ 2 = 0 := by
    rw [← w.scalingSq_def, ← w.scalingFun_sq, hpw0, zero_pow two_ne_zero]
  have hwk0 : w.wk = 0 := sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg w.wm, sq_nonneg w.wc, sq_nonneg w.wk,
      pow_nonneg (norm_nonneg zStar) 4, sq_nonneg ‖zStar‖])
  by_cases hz0 : zStar = 0
  · subst hz0
    have hs0 : ![(0 : ℂ).re, (0 : ℂ).im] = (0 : Fin 2 → ℝ) := by ext i; fin_cases i <;> simp
    change fderiv ℝ gReal ![(0 : ℂ).re, (0 : ℂ).im] ≠ 0 at hgrad
    rw [hs0] at hgrad
    by_cases hd : DifferentiableAt ℝ gReal 0
    · apply hgrad; ext v
      let linV : ℝ →L[ℝ] (Fin 2 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
      let γ : ℝ → ℝ := fun t ↦ (P.evalReal (linV t)).minSingularValue ^ 2
      have hγ_an : AnalyticAt ℝ γ 0 := (analyticAt_minSingularValue_sq_evalReal hn P 0
        (by simpa [P.evalReal_def] using hsimp)).comp_of_eq (linV.analyticAt 0) (map_zero linV)
      have hγ0 : γ 0 = 0 := by dsimp [γ]; rw [map_zero, P.evalReal_def]; simp [hσ0]
      let q : ℝ → ℝ := fun t ↦ Real.sqrt (γ t) - Real.sqrt (γ (-t))
      have hq_eq : ∀ t : ℝ, q t = gReal (linV t) - gReal (linV (-t)) := fun t ↦ by
        have hz2 : ((linV (-t) 0 : ℝ) : ℂ) + ((linV (-t) 1 : ℝ) : ℂ) * I =
            -(((linV t 0 : ℝ) : ℂ) + ((linV t 1 : ℝ) : ℂ) * I) := by
          simp [map_neg]; ring
        dsimp only [q, γ, gReal]
        rw [Real.sqrt_sq (P.evalReal _).minSingularValue_nonneg,
          Real.sqrt_sq (P.evalReal _).minSingularValue_nonneg,
          P.pseudospectrumGap_def, P.pseudospectrumGap_def, P.evalReal_def, P.evalReal_def,
          hz2, norm_neg]
        ring
      have hq0 : q 0 = 0 := by simp [q]
      have hq_deriv : HasDerivAt q (2 * fderiv ℝ gReal 0 v) 0 := by
        have hlin1 : HasDerivAt linV v 0 := by
          simpa [linV] using (linV.hasFDerivAt (x := 0)).hasDerivAt
        have hlin2 : HasDerivAt (fun t : ℝ ↦ linV (-t)) (-v) 0 :=
          (((-linV).hasFDerivAt (x := 0)).hasDerivAt.congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ map_neg linV t)).congr_deriv (by simp [linV])
        have hd1 : HasFDerivAt gReal (fderiv ℝ gReal 0) (linV 0) := by
          rw [map_zero]; exact hd.hasFDerivAt
        have hd2 : HasFDerivAt gReal (fderiv ℝ gReal 0) (linV (-(0 : ℝ))) := by
          rw [neg_zero, map_zero]; exact hd.hasFDerivAt
        have h1 : HasDerivAt (fun t : ℝ ↦ gReal (linV t)) (fderiv ℝ gReal 0 v) 0 :=
          hd1.comp_hasDerivAt 0 hlin1
        have h2 : HasDerivAt (fun t : ℝ ↦ gReal (linV (-t))) (-(fderiv ℝ gReal 0 v)) 0 := by
          simpa only [Function.comp_def, map_neg] using hd2.comp_hasDerivAt 0 hlin2
        exact ((h1.sub h2).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ hq_eq t)).congr_deriv (by ring)
      have hslope1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (q t - q 0)) (𝓝[>] 0)
          (𝓝 (2 * fderiv ℝ gReal 0 v)) := by
        simpa only [zero_add] using hq_deriv.tendsto_slope_zero_right
      have hslope0 : Tendsto (fun t : ℝ ↦ t⁻¹ • (q t - q 0)) (𝓝[>] 0) (𝓝 0) := by
        by_cases htop : analyticOrderAt γ 0 = ⊤
        · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (analyticOrderAt_eq_top.mp htop)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hr] with t ht
          have ht1 : γ t = 0 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2)
          have ht2 : γ (-t) = 0 :=
            hball (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht.1]; exact ht.2)
          simp [q, hq0, ht1, ht2]
        · obtain ⟨N, h, δ, _, _, L, hN2, hN_even, hδ, _, _, hL, hfac, _, hlip, _, _, _⟩ :=
            even_order_nonneg_analytic_factor hγ_an hγ0
              (Eventually.of_forall fun t ↦ sq_nonneg _) htop
          obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hN_even
          have hm1 : 1 ≤ m := by omega
          have hh_cont : ContinuousAt h 0 := Metric.continuousAt_iff.mpr fun η hη ↦
            ⟨min δ (η / (L + 1)), lt_min hδ (div_pos hη (by linarith)), fun {t} ht ↦ by
              rw [Real.dist_eq] at ht ⊢
              have ht_lt : |t - 0| < min δ (η / (L + 1)) := ht
              rw [sub_zero] at ht_lt
              have ht_mem : t ∈ Set.Icc (0 - δ) (0 + δ) := by
                have := abs_lt.mp (ht_lt.trans_le (min_le_left _ _))
                constructor <;> linarith
              calc |h t - h 0| ≤ L * |t - 0| := hlip t ht_mem 0 ⟨by linarith, by linarith⟩
                _ ≤ (L + 1) * |t| := by rw [sub_zero]; nlinarith [abs_nonneg t]
                _ < (L + 1) * (η / (L + 1)) :=
                    mul_lt_mul_of_pos_left (ht_lt.trans_le (min_le_right _ _)) (by linarith)
                _ = η := mul_div_cancel₀ η (by linarith)⟩
          have hlim_prod :
              Tendsto (fun t : ℝ ↦ t ^ (m - 1) * (Real.sqrt (h t) - Real.sqrt (h (-t))))
                (𝓝[>] 0) (𝓝 0) := by
            have hc1 : ContinuousAt (fun t : ℝ ↦ t ^ (m - 1)) 0 :=
              (continuous_pow (m - 1)).continuousAt
            have hc2 : ContinuousAt (fun t : ℝ ↦ Real.sqrt (h t) - Real.sqrt (h (-t))) 0 :=
              (Real.continuous_sqrt.continuousAt.comp hh_cont).sub
                (Real.continuous_sqrt.continuousAt.comp
                  (hh_cont.comp_of_eq continuous_neg.continuousAt neg_zero))
            have hc : ContinuousAt
                (fun t : ℝ ↦ t ^ (m - 1) * (Real.sqrt (h t) - Real.sqrt (h (-t)))) 0 :=
              hc1.mul hc2
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          refine hlim_prod.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
          have ht_mem : t ∈ Set.Icc (0 - δ) (0 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hnt_mem : -t ∈ Set.Icc (0 - δ) (0 + δ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          have h1 : Real.sqrt (γ t) = t ^ m * Real.sqrt (h t) := by
            rw [hfac t ht_mem, sub_zero, mul_comm 2 m, pow_mul,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg ht.1.le m)]
          have h2 : Real.sqrt (γ (-t)) = t ^ m * Real.sqrt (h (-t)) := by
            rw [hfac (-t) hnt_mem, sub_zero, hN_even.neg_pow, mul_comm 2 m, pow_mul,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg ht.1.le m)]
          have hpm : t ^ m = t * t ^ (m - 1) := by
            calc t ^ m = t ^ (m - 1 + 1) := by congr 1; omega
              _ = t * t ^ (m - 1) := by rw [pow_succ, mul_comm]
          rw [hq0, sub_zero]; dsimp only [q]
          rw [h1, h2, hpm, smul_eq_mul]
          field_simp [ht.1.ne']
      have heq0 := tendsto_nhds_unique hslope1 hslope0
      simp only [zero_apply]; linarith
    · exact hgrad (fderiv_zero_of_not_differentiableAt hd)
  · have hnpos : 0 < ‖zStar‖ := norm_pos_iff.mpr hz0
    have hwm0 : w.wm = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg w.wm, sq_nonneg w.wc, sq_nonneg w.wk,
        pow_pos hnpos 4, sq_nonneg ‖zStar‖])
    have hwc0 : w.wc = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg w.wm, sq_nonneg w.wc, sq_nonneg w.wk,
        pow_nonneg (norm_nonneg zStar) 4, sq_pos_of_pos hnpos])
    have hpw_all : ∀ r : ℝ, w.scalingFun r = 0 := fun r ↦ by
      simp [PerturbWeights.scalingFun_def, PerturbWeights.scalingSq_def, hwm0, hwc0, hwk0]
    have hg_min : IsLocalMin gReal sStar := Filter.Eventually.of_forall fun s ↦ by
      simp [gReal, P.pseudospectrumGap_def, hsStar_z, hpw_all, hσ0,
        (P.eval _).minSingularValue_nonneg]
    exact hgrad hg_min.fderiv_eq_zero

private lemma sub_pow_ge_mul_min_pow {s u v : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hs : 0 ≤ s) (hsu : s ≤ u) (hsv : s ≤ v) (huv : u ≤ v) :
    (v - u) * s ^ (N - 1) ≤ v ^ N - u ^ N := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hid : v ^ (k + 1) - u ^ (k + 1) = v * (v ^ k - u ^ k) + (v - u) * u ^ k := by ring
      have h1 : 0 ≤ (v - u) * u ^ k := mul_nonneg (sub_nonneg.mpr huv) (pow_nonneg (hs.trans hsu) k)
      have h2 : s * (v ^ k - u ^ k) ≤ v * (v ^ k - u ^ k) :=
        mul_le_mul_of_nonneg_right hsv (sub_nonneg.mpr (pow_le_pow_left₀ (hs.trans hsu) huv k))
      have h3 : (v - u) * s ^ k = s * ((v - u) * s ^ (k - 1)) := by
        rw [show s ^ k = s ^ (k - 1) * s from by rw [← pow_succ, Nat.sub_add_cancel hk]]; ring
      rw [Nat.add_sub_cancel, hid, h3]; nlinarith [mul_le_mul_of_nonneg_left (ih hk) hs]

private lemma even_power_midpoint_quadratic_bound {N : ℕ} {h : ℝ → ℝ} {y₀ δ c₀ M₀ L u v Δ : ℝ}
    (hN2 : 2 ≤ N) (hu : 0 < u) (hv : 0 < v) (hu_le : u ≤ δ) (hv_le : v ≤ δ)
    (hΔ : 0 < Δ) (hc₀ : 0 < c₀) (hL : 0 ≤ L)
    (hu_eq : u ^ N * h (y₀ + u) = Δ) (hv_eq : v ^ N * h (y₀ - v) = Δ)
    (hbounds : ∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ), c₀ ≤ h y ∧ h y ≤ M₀)
    (hlip : ∀ y₁ ∈ Set.Icc (y₀ - δ) (y₀ + δ), ∀ y₂ ∈ Set.Icc (y₀ - δ) (y₀ + δ),
      |h y₁ - h y₂| ≤ L * |y₁ - y₂|) :
    |((u - v) / 2)| ^ N * M₀ ≤
      (M₀ * (2 * L * max 1 (M₀ / c₀) / c₀ ^ 2) ^ N * M₀ ^ (N - 2)) * Δ ^ 2 := by
  let s := min u v; let M := max u v
  have hs_pos : 0 < s := lt_min hu hv
  have hbu_mem : y₀ + u ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
  have hbv_mem : y₀ - v ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨hcu, hMu⟩ := hbounds _ hbu_mem
  obtain ⟨hcv, hMv⟩ := hbounds _ hbv_mem
  have hcM : c₀ * M ^ N ≤ Δ := by
    rcases le_total u v with huv | hvu
    · dsimp [M]; rw [max_eq_right huv]
      exact (mul_le_mul_of_nonneg_right hcv (pow_nonneg hv.le N)).trans (by linarith)
    · dsimp [M]; rw [max_eq_left hvu]
      exact (mul_le_mul_of_nonneg_right hcu (pow_nonneg hu.le N)).trans (by linarith)
  have hΔMs : Δ ≤ M₀ * s ^ N := by
    rcases le_total u v with huv | hvu
    · dsimp [s]; rw [min_eq_left huv]
      exact (by linarith : Δ ≤ u ^ N * h (y₀ + u)).trans
        ((mul_le_mul_of_nonneg_left hMu (pow_nonneg hu.le N)).trans (by rw [mul_comm]))
    · dsimp [s]; rw [min_eq_right hvu]
      exact (by linarith : Δ ≤ v ^ N * h (y₀ - v)).trans
        ((mul_le_mul_of_nonneg_left hMv (pow_nonneg hv.le N)).trans (by rw [mul_comm]))
  have hM₀_pos : 0 < M₀ := hc₀.trans_le (hcu.trans hMu)
  let K₀ := max 1 (M₀ / c₀)
  have hM_le_Ks : M ≤ K₀ * s := by
    have hpow : M ^ N ≤ (K₀ * s) ^ N := by
      calc M ^ N ≤ Δ / c₀ := (le_div_iff₀ hc₀).mpr (by linarith)
        _ ≤ (M₀ * s ^ N) / c₀ := div_le_div_of_nonneg_right hΔMs hc₀.le
        _ = (M₀ / c₀) * s ^ N := by ring
        _ ≤ K₀ * s ^ N := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hs_pos.le N)
        _ ≤ K₀ ^ N * s ^ N :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ (le_max_left 1 _) (by omega))
              (pow_nonneg hs_pos.le N)
        _ = (K₀ * s) ^ N := (mul_pow K₀ s N).symm
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
  have hsub_pow : |u ^ N - v ^ N| ≤ (2 * L * K₀ / c₀ ^ 2) * Δ * s := by
    have hid : (u ^ N - v ^ N) * h (y₀ + u) = v ^ N * (h (y₀ - v) - h (y₀ + u)) := by linarith
    have huv_abs : |(y₀ - v) - (y₀ + u)| ≤ 2 * K₀ * s := by
      rw [show (y₀ - v) - (y₀ + u) = -(u + v) by ring, abs_neg, abs_of_pos (add_pos hu hv)]
      linarith [le_max_left u v, le_max_right u v]
    have hmul : |u ^ N - v ^ N| * c₀ ≤ (Δ / c₀) * (L * (2 * K₀ * s)) := by
      calc |u ^ N - v ^ N| * c₀ ≤ |u ^ N - v ^ N| * |h (y₀ + u)| := by
            rw [abs_of_nonneg (hc₀.le.trans hcu)]
            exact mul_le_mul_of_nonneg_left hcu (abs_nonneg _)
        _ = v ^ N * |h (y₀ - v) - h (y₀ + u)| := by
            rw [← abs_mul, hid, abs_mul, abs_of_nonneg (pow_nonneg hv.le N)]
        _ ≤ (Δ / c₀) * (L * |(y₀ - v) - (y₀ + u)|) := mul_le_mul ((le_div_iff₀ hc₀).mpr
            (by nlinarith [pow_nonneg hv.le N])) (hlip _ hbv_mem _ hbu_mem)
            (abs_nonneg _) (div_nonneg hΔ.le hc₀.le)
        _ ≤ (Δ / c₀) * (L * (2 * K₀ * s)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left huv_abs hL) (div_nonneg hΔ.le hc₀.le)
    convert (le_div_iff₀ hc₀).mpr hmul using 1; ring
  have hmin_pow : |u - v| * s ^ (N - 1) ≤ |u ^ N - v ^ N| := by
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv), abs_sub_comm (u ^ N) (v ^ N),
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu.le huv N))]
      exact sub_pow_ge_mul_min_pow (by omega) hs_pos.le (min_le_left u v) (min_le_right u v) huv
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu),
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv.le hvu N))]
      exact sub_pow_ge_mul_min_pow (by omega) hs_pos.le (min_le_right u v) (min_le_left u v) hvu
  set C₁ := 2 * L * K₀ / c₀ ^ 2
  have hstep1 : |u - v| * s ^ (N - 2) ≤ C₁ * Δ := by
    have hs_fac : s ^ (N - 1) = s ^ (N - 2) * s := by
      rw [show N - 1 = N - 2 + 1 by omega, pow_succ]
    have hmul : (|u - v| * s ^ (N - 2)) * s ≤ (C₁ * Δ) * s := by
      calc (|u - v| * s ^ (N - 2)) * s = |u - v| * s ^ (N - 1) := by rw [hs_fac]; ring
        _ ≤ C₁ * Δ * s := hmin_pow.trans hsub_pow
    exact le_of_mul_le_mul_right hmul hs_pos
  have hstepN : |u - v| ^ N ≤ C₁ ^ N * M₀ ^ (N - 2) * Δ ^ 2 := by
    have hpowN := pow_le_pow_left₀ (by positivity) hstep1 N
    have hΔN2 : Δ ^ (N - 2) ≤ M₀ ^ (N - 2) * (s ^ N) ^ (N - 2) := by
      simpa [mul_pow] using pow_le_pow_left₀ hΔ.le hΔMs (N - 2)
    have hΔpow : Δ ^ N = Δ ^ (N - 2) * Δ ^ 2 := by rw [← pow_add]; congr 2; omega
    have hmul_s : |u - v| ^ N * (s ^ N) ^ (N - 2) ≤
        (C₁ ^ N * M₀ ^ (N - 2) * Δ ^ 2) * (s ^ N) ^ (N - 2) := by
      calc |u - v| ^ N * (s ^ N) ^ (N - 2)
          = (|u - v| * s ^ (N - 2)) ^ N := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N (N - 2)]
        _ ≤ C₁ ^ N * Δ ^ N := by simpa [mul_pow] using hpowN
        _ = C₁ ^ N * Δ ^ (N - 2) * Δ ^ 2 := by rw [hΔpow]; ring
        _ ≤ C₁ ^ N * (M₀ ^ (N - 2) * (s ^ N) ^ (N - 2)) * Δ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hΔN2 (by positivity)) (sq_nonneg Δ)
        _ = (C₁ ^ N * M₀ ^ (N - 2) * Δ ^ 2) * (s ^ N) ^ (N - 2) := by ring
    exact le_of_mul_le_mul_right hmul_s (pow_pos (pow_pos hs_pos N) _)
  have hdiv2 : |(u - v) / 2| ^ N ≤ |u - v| ^ N := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (abs_nonneg _) (by norm_num)) N
  calc |((u - v) / 2)| ^ N * M₀ ≤ |u - v| ^ N * M₀ := mul_le_mul_of_nonneg_right hdiv2 hM₀_pos.le
    _ ≤ (C₁ ^ N * M₀ ^ (N - 2) * Δ ^ 2) * M₀ := mul_le_mul_of_nonneg_right hstepN hM₀_pos.le
    _ = (M₀ * C₁ ^ N * M₀ ^ (N - 2)) * Δ ^ 2 := by ring

private lemma right_boundary_implicit_graph {n : ℕ} (hn : 0 < n) (P : QuadraticMatrixPoly n)
    (w : PerturbWeights) {ε : ℝ} (hε : 0 < ε)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε))
    (hS_ne : (P.svPseudospectrum w ε).Nonempty)
    (hsimp : ∀ z ∈ P.svPseudospectrum w ε, z.re = P.pseudospectralAbscissa w ε →
      IsSimpleMinSingularValue (P.eval z))
    (hgrad : ∀ z ∈ P.svPseudospectrum w ε, z.re = P.pseudospectralAbscissa w ε →
      fderiv ℝ (fun s : Fin 2 → ℝ ↦ P.pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * I))
        ![z.re, z.im] ≠ 0) :
    ∃ (yStar : ℝ) (φ : ℝ → ℝ),
      let α := P.pseudospectralAbscissa w ε
      let gReal : (Fin 2 → ℝ) → ℝ := fun s ↦ P.pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * I)
      AnalyticAt ℝ gReal ![α, yStar] ∧ 0 < fderiv ℝ gReal ![α, yStar] (Pi.single 0 1) ∧
      AnalyticAt ℝ φ yStar ∧ φ yStar = α ∧ (∀ᶠ y in 𝓝 yStar, gReal ![φ y, y] = 0) ∧
      (∀ᶠ y in 𝓝 yStar, 0 ≤ α - φ y) ∧ analyticOrderAt (fun y ↦ α - φ y) yStar ≠ ⊤ := by
  let α := P.pseudospectralAbscissa w ε
  have hcomp := Metric.isCompact_iff_isClosed_bounded.mpr ⟨P.isClosed_svPseudospectrum w ε, hbdd⟩
  obtain ⟨zStar, hzStar_mem, hzStar_re, hzStar_bd⟩ :=
    P.exists_rightmost_mem_svPseudospectrum hS_ne hbdd
  let yStar := zStar.im; let sStar : Fin 2 → ℝ := ![α, yStar]
  have hsStar_z : (sStar 0 : ℂ) + (sStar 1 : ℂ) * I = zStar :=
    Complex.ext (by simp [sStar, hzStar_re, α]) (by simp [sStar, yStar])
  have hsStar_eq : sStar = ![zStar.re, zStar.im] := by
    ext i; fin_cases i <;> simp [sStar, hzStar_re, yStar, α]
  let gReal : (Fin 2 → ℝ) → ℝ := fun s ↦ P.pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * I)
  have hpwStar : w.scalingFun ‖zStar‖ ≠ 0 := scalingFun_ne_zero_of_isSimple_fderiv_ne_zero hn P w
    hzStar_mem (hsimp zStar hzStar_mem hzStar_re) (hgrad zStar hzStar_mem hzStar_re)
  have hσ_pos : 0 < (P.evalReal sStar).minSingularValue := by
    rw [P.evalReal_def, hsStar_z, hzStar_bd]
    exact mul_pos hε ((w.scalingFun_pos_iff _).mpr hpwStar)
  have hg_an : AnalyticAt ℝ gReal sStar := by
    have hpw_s : w.scalingFun (Real.sqrt (sStar 0 ^ 2 + sStar 1 ^ 2)) ≠ 0 := by
      have hnr : Real.sqrt (sStar 0 ^ 2 + sStar 1 ^ 2) = ‖zStar‖ := by
        simpa [sStar, hzStar_re, yStar, α, norm_real_add_mul_I] using
          (norm_real_add_mul_I zStar.re zStar.im).symm.trans
            (congrArg norm (Complex.re_add_im zStar))
      exact hnr ▸ hpwStar
    have h1 := analyticAt_minSingularValue_evalReal hn P sStar hσ_pos
      (by rw [P.evalReal_def, hsStar_z]; exact hsimp zStar hzStar_mem hzStar_re)
    have h2 : AnalyticAt ℝ (fun s : Fin 2 → ℝ ↦ ε * w.scalingFun (Real.sqrt (s 0 ^ 2 + s 1 ^ 2)))
        sStar := analyticAt_const.mul (w.analyticAt_scalingFun_norm hpw_s)
    exact (h1.sub h2).congr (Eventually.of_forall fun s ↦ by
      simp [gReal, P.pseudospectrumGap_def, P.evalReal_def, norm_real_add_mul_I])
  have hgs_zero : gReal sStar = 0 := by
    dsimp [gReal]; rw [hsStar_z, P.pseudospectrumGap_def, hzStar_bd, sub_self]
  have hgy : fderiv ℝ gReal sStar (Pi.single 1 1) = 0 := by
    have hγ_nn : ∀ t : ℝ, gReal ![α, yStar] ≤ gReal ![α, t] := fun t ↦ by
      rw [show (![α, yStar] : Fin 2 → ℝ) = sStar from rfl, hgs_zero]
      by_contra hlt; push Not at hlt
      have hcont : ContinuousAt (fun ξ : ℝ ↦ P.pseudospectrumGap w ε ((ξ : ℂ) + (t : ℂ) * I)) α :=
        ((P.continuous_pseudospectrumGap w ε).comp
          (Complex.continuous_ofReal.add continuous_const)).continuousAt
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp
        (hcont.eventually_lt continuousAt_const hlt)
      have hle := re_le_pseudospectralAbscissa hcomp
        ((P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mpr (hδ_lt (half_mem_ball_real hδ)).le)
      simp at hle; linarith
    exact (hasDerivAt_comp_y hg_an.differentiableAt).deriv.symm.trans
      (IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hγ_nn))
  have hgx_pos : 0 < fderiv ℝ gReal sStar (Pi.single 0 1) := by
    have hne : fderiv ℝ gReal sStar (Pi.single 0 1) ≠ 0 := fun hgx0 ↦
      hgrad zStar hzStar_mem hzStar_re (hsStar_eq ▸ ContinuousLinearMap.ext fun v ↦ by
        rw [show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp,
          map_add, map_smul, map_smul, hgx0, hgy]; simp)
    have hη_pos : ∀ t > 0, 0 < gReal ![α + t, yStar] := fun t ht ↦ by
      by_contra hle; push Not at hle
      have hre_le := re_le_pseudospectralAbscissa hcomp
        ((P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mpr hle)
      simp at hre_le; linarith
    have hη_fd : HasDerivAt (fun t ↦ gReal ![t, yStar]) (fderiv ℝ gReal sStar (Pi.single 0 1)) α :=
      hasDerivAt_comp_x hg_an.differentiableAt
    have hge : 0 ≤ fderiv ℝ gReal sStar (Pi.single 0 1) := by
      refine ge_of_tendsto hη_fd.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [smul_eq_mul, show (![α, yStar] : Fin 2 → ℝ) = sStar from rfl, hgs_zero, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr ht.le) (hη_pos t ht).le
    exact lt_of_le_of_ne hge hne.symm
  let sCLM : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pi.single 0 1) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single 1 1)
  have hsCLM_app : ∀ y x' : ℝ, sCLM (y, x') = ![x', y] := fun y x' ↦ by
    ext i; fin_cases i <;> simp [sCLM]
  let G : (ℝ × ℝ) → ℝ := fun p ↦ gReal (sCLM p)
  have hG_an : AnalyticAt ℝ G (yStar, α) := hg_an.comp_of_eq (sCLM.analyticAt _) (hsCLM_app yStar α)
  have hG0 : G (yStar, α) = 0 := by
    dsimp [G]; rw [hsCLM_app, show (![α, yStar] : Fin 2 → ℝ) = sStar from rfl, hgs_zero]
  have hG_deriv : deriv (fun x' ↦ G (yStar, x')) α ≠ 0 := by
    have heq : (fun x' ↦ G (yStar, x')) = fun x' ↦ gReal ![x', yStar] := by
      ext x'; simp [G, hsCLM_app]
    rw [heq, (hasDerivAt_comp_x hg_an.differentiableAt).deriv]; exact hgx_pos.ne'
  obtain ⟨φ, hφ_an, hφ0, hφ_eq, _⟩ := hG_an.exists_analyticAt_eventually_eq_zero_iff hG0 hG_deriv
  have hφ_eq' : ∀ᶠ y in 𝓝 yStar, gReal ![φ y, y] = 0 := by
    filter_upwards [hφ_eq] with y hy; simpa [G, hsCLM_app] using hy
  have hψ_nn : ∀ᶠ y in 𝓝 yStar, 0 ≤ α - φ y := by
    filter_upwards [hφ_eq'] with y hy
    have hle := re_le_pseudospectralAbscissa hcomp
      ((P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mpr (le_of_eq (by simpa [gReal] using hy)))
    simp at hle; linarith
  have hψ_ne_top : analyticOrderAt (fun y ↦ α - φ y) yStar ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]; intro hev
    have hfin := P.finite_vertSlice_boundary w hn hε.le hbdd α
    obtain ⟨δ, hδ, hδ_eq⟩ := Metric.eventually_nhds_iff.mp (hev.and hφ_eq')
    have hsub : Set.Ioo (yStar - δ) (yStar + δ) ⊆ P.vertSliceBoundary w ε α := fun y hy ↦ by
      have hyb : y ∈ Metric.ball yStar δ := by rw [Real.ball_eq_Ioo]; exact hy
      have hφy : φ y = α := (sub_eq_zero.mp (hδ_eq hyb).1).symm
      have h2 := (hδ_eq hyb).2; rw [hφy] at h2
      exact sub_eq_zero.mp (by simpa [gReal, P.pseudospectrumGap_def] using h2)
    exact (hfin.subset hsub).not_infinite (Set.Ioo_infinite (by linarith))
  exact ⟨yStar, φ, hg_an, hgx_pos, hφ_an, hφ0, hφ_eq', hψ_nn, hψ_ne_top⟩

private lemma crissCrossStep_quadratic_tail_step {n : ℕ} (P : QuadraticMatrixPoly n)
    (w : PerturbWeights) (ε : ℝ) (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε))
    {yStar α : ℝ} {φ h : ℝ → ℝ} {N : ℕ} {δ δ_fac δ_x c₀ M₀ L : ℝ}
    (hN2 : 2 ≤ N) (hN_even : Even N) (hδ : 0 < δ) (hδ_fac_le : δ ≤ δ_fac)
    (hδ_x_le : δ ≤ δ_x / 2) (hc₀ : 0 < c₀) (hL : 0 ≤ L) (hφ0 : φ yStar = α)
    (hψ_fac : ∀ y ∈ Set.Icc (yStar - δ_fac) (yStar + δ_fac), α - φ y = (y - yStar) ^ N * h y)
    (hbounds : ∀ y ∈ Set.Icc (yStar - δ_fac) (yStar + δ_fac), c₀ ≤ h y ∧ h y ≤ M₀)
    (hlip : ∀ y₁ ∈ Set.Icc (yStar - δ_fac) (yStar + δ_fac),
      ∀ y₂ ∈ Set.Icc (yStar - δ_fac) (yStar + δ_fac), |h y₁ - h y₂| ≤ L * |y₁ - y₂|)
    (hψ_cont : ContinuousOn (fun y ↦ α - φ y) (Set.Icc (yStar - δ_fac) (yStar + δ_fac)))
    (hanti : StrictAntiOn (fun y ↦ α - φ y) (Set.Icc (yStar - δ_fac) yStar))
    (hmono : StrictMonoOn (fun y ↦ α - φ y) (Set.Icc yStar (yStar + δ_fac)))
    (hφ_icc : ∀ y ∈ Set.Icc (yStar - δ) (yStar + δ),
      φ y ∈ Set.Icc (α - δ_x / 2) (α + δ_x / 2) ∧
        P.pseudospectrumGap w ε ((φ y : ℂ) + (y : ℂ) * I) = 0)
    (hbox_mono : ∀ y ∈ Set.Icc (yStar - δ) (yStar + δ),
      StrictMonoOn (fun x' : ℝ ↦ P.pseudospectrumGap w ε ((x' : ℂ) + (y : ℂ) * I))
        (Set.Icc (α - δ_x / 2) (α + δ_x / 2)))
    {xk : ℝ} (hxk_lt : xk < α)
    (hΔ_lt : α - xk < min (δ_x / 2) (min (α - φ (yStar - δ)) (α - φ (yStar + δ)))) :
    α - P.crissCrossStep w ε xk ≤
      (M₀ * (2 * L * max 1 (M₀ / c₀) / c₀ ^ 2) ^ N * M₀ ^ (N - 2)) * |xk - α| ^ 2 := by
  set Δ := α - xk; have hΔ_pos : 0 < Δ := sub_pos.mpr hxk_lt
  have hψ0 : α - φ yStar = 0 := by rw [hφ0, sub_self]
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' (by linarith : yStar - δ ≤ yStar)
    (hψ_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))
    (⟨by linarith, hΔ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ :
      Δ ∈ Set.Icc (α - φ yStar) (α - φ (yStar - δ)))
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc (by linarith : yStar ≤ yStar + δ)
    (hψ_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))
    (⟨by linarith, hΔ_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ :
      Δ ∈ Set.Icc (α - φ yStar) (α - φ (yStar + δ)))
  dsimp only at ha_eq hb_eq
  have ha_lt_y : a < yStar := lt_of_le_of_ne ha_mem.2 fun h ↦ by linarith [h ▸ ha_eq]
  have hy_lt_b : yStar < b := lt_of_le_of_ne hb_mem.1 fun h ↦ by linarith [h.symm ▸ hb_eq]
  have hxk_box : xk ∈ Set.Icc (α - δ_x / 2) (α + δ_x / 2) := by
    have := hΔ_lt.le.trans (min_le_left _ _); constructor <;> linarith
  have ha_bd : a ∈ P.vertSliceBoundary w ε xk := by
    have hφa : φ a = xk := by dsimp [Δ] at ha_eq; linarith
    exact sub_eq_zero.mp (hφa ▸ (hφ_icc a ⟨ha_mem.1, ha_mem.2.trans (by linarith)⟩).2)
  have hb_bd : b ∈ P.vertSliceBoundary w ε xk := by
    have hφb : φ b = xk := by dsimp [Δ] at hb_eq; linarith
    exact sub_eq_zero.mp (hφb ▸ (hφ_icc b ⟨hb_mem.1.trans' (by linarith), hb_mem.2⟩).2)
  have hψ_le_Δ : ∀ y ∈ Set.Icc a b, α - φ y ≤ Δ := fun y hy ↦ by
    rcases le_total y yStar with hyy | hyy
    · rcases eq_or_lt_of_le hy.1 with rfl | hay
      · exact ha_eq.le
      · exact (hanti ⟨by linarith [ha_mem.1], by linarith [ha_mem.2]⟩
          ⟨by linarith [ha_mem.1, hy.1], hyy⟩ hay).le.trans ha_eq.le
    · rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · exact hb_eq.le
      · exact (hmono ⟨hyy, by linarith [hb_mem.2, hy.2]⟩
          ⟨by linarith [hb_mem.1], by linarith [hb_mem.2]⟩ hyb).le.trans hb_eq.le
  have hψ_lt_Δ : ∀ y ∈ Set.Ioo a b, α - φ y < Δ := fun y hy ↦ by
    rcases le_total y yStar with hyy | hyy
    · exact (hanti ⟨by linarith [ha_mem.1], by linarith [ha_mem.2]⟩
        ⟨by linarith [ha_mem.1, hy.1], hyy⟩ hy.1).trans_eq ha_eq
    · exact (hmono ⟨hyy, by linarith [hb_mem.2, hy.2]⟩
        ⟨by linarith [hb_mem.1], by linarith [hb_mem.2]⟩ hy.2).trans_eq hb_eq
  have hIcc_ab : Set.Icc a b ⊆ P.vertSlice w ε xk := fun y hy ↦ by
    have hy_d : y ∈ Set.Icc (yStar - δ) (yStar + δ) :=
      ⟨by linarith [ha_mem.1, hy.1], by linarith [hb_mem.2, hy.2]⟩
    have hφ_ge : xk ≤ φ y := by have := hψ_le_Δ y hy; dsimp [Δ] at this; linarith
    have hle := (hbox_mono y hy_d).monotoneOn hxk_box (hφ_icc y hy_d).1 hφ_ge
    rw [(hφ_icc y hy_d).2] at hle
    exact (P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mpr hle
  have hdisj_ab : Disjoint (Set.Ioo a b) (P.vertSliceBoundary w ε xk) :=
    Set.disjoint_left.mpr fun y hy hbd ↦ by
      have hy_d : y ∈ Set.Icc (yStar - δ) (yStar + δ) :=
        ⟨by linarith [ha_mem.1, hy.1], by linarith [hb_mem.2, hy.2]⟩
      have hφ_gt : xk < φ y := by have := hψ_lt_Δ y hy; dsimp [Δ] at this; linarith
      have hlt := hbox_mono y hy_d hxk_box (hφ_icc y hy_d).1 hφ_gt
      dsimp only at hlt; rw [(hφ_icc y hy_d).2] at hlt
      exact hlt.ne (sub_eq_zero.mpr hbd)
  let m := (a + b) / 2
  have hm_d : m ∈ Set.Icc (yStar - δ) (yStar + δ) := by
    dsimp [m]; constructor <;> linarith [ha_mem.1, ha_mem.2, hb_mem.1, hb_mem.2]
  have hm_mid : m ∈ P.rootSplitMidpoints w ε xk :=
    ⟨a, b, ha_lt_y.trans hy_lt_b, ha_bd, hb_bd, hIcc_ab, hdisj_ab, rfl⟩
  have hz_hor : (φ m : ℂ) + (m : ℂ) * I ∈ P.horizSlice w ε m :=
    ⟨(P.mem_svPseudospectrum_iff_gap_nonpos w ε _).mpr (le_of_eq (hφ_icc m hm_d).2), by simp⟩
  have hφm_le : φ m ≤ P.crissCrossStep w ε xk := le_csSup
    (bddAbove_crissCrossSet P w ε xk hbdd (P.rootSplitMidpoints w ε))
    (Set.mem_insert_of_mem _ ⟨m, hm_mid, _, hz_hor, by simp⟩)
  set u := b - yStar; set v := yStar - a
  have hu_eq : u ^ N * h (yStar + u) = Δ := by
    have hb_eq_u : yStar + u = b := by dsimp [u]; ring
    have hfac_b := hψ_fac b ⟨by linarith [hb_mem.1, hδ_fac_le], by linarith [hb_mem.2, hδ_fac_le]⟩
    rw [show b - yStar = u by dsimp [u]] at hfac_b; rw [hb_eq_u, ← hfac_b]; exact hb_eq
  have hv_eq : v ^ N * h (yStar - v) = Δ := by
    have ha_eq_v : yStar - v = a := by dsimp [v]; ring
    have hfac_a := hψ_fac a ⟨by linarith [ha_mem.1, hδ_fac_le], by linarith [ha_mem.2, hδ_fac_le]⟩
    rw [show a - yStar = -v by dsimp [v]; ring, hN_even.neg_pow] at hfac_a
    rw [ha_eq_v, ← hfac_a]; exact ha_eq
  have hm_fac : α - φ m ≤ |((u - v) / 2)| ^ N * M₀ := by
    have hm_fac_d : m ∈ Set.Icc (yStar - δ_fac) (yStar + δ_fac) :=
      ⟨by linarith [hm_d.1, hδ_fac_le], by linarith [hm_d.2, hδ_fac_le]⟩
    rw [hψ_fac m hm_fac_d, show m - yStar = (u - v) / 2 by dsimp [m, u, v]; ring]
    calc ((u - v) / 2) ^ N * h m ≤ |((u - v) / 2) ^ N| * h m :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hc₀.le.trans (hbounds m hm_fac_d).1)
      _ = |((u - v) / 2)| ^ N * h m := by rw [abs_pow]
      _ ≤ |((u - v) / 2)| ^ N * M₀ :=
          mul_le_mul_of_nonneg_left (hbounds m hm_fac_d).2 (by positivity)
  have hquad := even_power_midpoint_quadratic_bound hN2 (sub_pos.mpr hy_lt_b) (sub_pos.mpr ha_lt_y)
    (by linarith [hb_mem.2, hδ_fac_le]) (by linarith [ha_mem.1, hδ_fac_le])
    hΔ_pos hc₀ hL hu_eq hv_eq hbounds hlip
  rw [show |xk - α| = Δ by rw [abs_sub_comm, abs_of_nonneg hΔ_pos.le]]
  exact (by linarith : α - P.crissCrossStep w ε xk ≤ α - φ m).trans (hm_fac.trans hquad)

/-- **At Least Quadratic Convergence** (`alg:criss-cross`): if at every globally rightmost point
$z_* = x_* + i y_*$ of $\Lambda_\epsilon(P)$, $\sigma_{\min}(P(z_*))$ is simple and
$\nabla g(x_*, y_*) \neq 0$, then $|x^{(k+1)} - \alpha_\epsilon(P)| \le
\mathcal{C} |x^{(k)} - \alpha_\epsilon(P)|^2$ for some $\mathcal{C} \ge 0$ and all $k \ge 0$. -/
theorem QuadraticMatrixPoly.crissCrossSeq_quadratic_convergence {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (w : PerturbWeights) {ε : ℝ} (hε : 0 < ε)
    (hbdd : Bornology.IsBounded (P.svPseudospectrum w ε)) (hne_eig : P.eigenvalues.Nonempty)
    {x₀ : ℝ} (hx₀_ge : P.spectralAbscissa ≤ x₀) (hx₀_le : x₀ ≤ P.pseudospectralAbscissa w ε)
    (hsimp : ∀ z ∈ P.svPseudospectrum w ε, z.re = P.pseudospectralAbscissa w ε →
      IsSimpleMinSingularValue (P.eval z))
    (hgrad : ∀ z ∈ P.svPseudospectrum w ε, z.re = P.pseudospectralAbscissa w ε →
      fderiv ℝ (fun s : Fin 2 → ℝ ↦ P.pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * I))
        ![z.re, z.im] ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      |P.crissCrossSeq w ε x₀ (k + 1) - P.pseudospectralAbscissa w ε| ≤
        C * |P.crissCrossSeq w ε x₀ k - P.pseudospectralAbscissa w ε| ^ 2 := by
  let x := P.crissCrossSeq w ε x₀; let α := P.pseudospectralAbscissa w ε
  have hS_ne := hne_eig.mono (P.eigenvalues_subset_svPseudospectrum hn w hε.le)
  obtain ⟨hx_mono, hx_tend⟩ := P.tendsto_crissCrossSeq hn w hε hbdd hne_eig hx₀_ge hx₀_le
  have hx_le : ∀ k, x k ≤ α := fun k ↦ by
    induction k with
    | zero => exact hx₀_le
    | succ k ih => exact P.crissCrossStep_le_pseudospectralAbscissa w ε (x k) hbdd ih
  obtain ⟨yStar, φ, hg_an, hgx_pos, hφ_an, hφ0, hφ_eq, hψ_nn, hψ_ne_top⟩ :=
    right_boundary_implicit_graph hn P w hε hbdd hS_ne hsimp hgrad
  let gReal : (Fin 2 → ℝ) → ℝ := fun s ↦ P.pseudospectrumGap w ε ((s 0 : ℂ) + (s 1 : ℂ) * I)
  let sStar : Fin 2 → ℝ := ![α, yStar]
  obtain ⟨N, h, δ_fac, c₀, M₀, L, hN2, hN_even, hδ_fac, hc₀, _, hL, hψ_fac, hbounds, hlip,
    hψ_cont, hanti, hmono⟩ := even_order_nonneg_analytic_factor
      (analyticAt_const.sub hφ_an) (by simp [hφ0]) hψ_nn hψ_ne_top
  have hbox_ev : ∀ᶠ s in 𝓝 sStar, AnalyticAt ℝ gReal s ∧ 0 < fderiv ℝ gReal s (Pi.single 0 1) :=
    hg_an.eventually_analyticAt.and (continuousAt_const.eventually_lt
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).continuous.continuousAt.comp
        hg_an.fderiv.continuousAt) hgx_pos)
  obtain ⟨δ_x, hδ_x, hbox_ball⟩ := Metric.eventually_nhds_iff.mp hbox_ev
  have hφ_d : ∀ᶠ y in 𝓝 yStar, |φ y - α| < δ_x / 2 :=
    (hφ_an.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const
      (by simpa [Real.norm_eq_abs, hφ0] using half_pos hδ_x)
  obtain ⟨δ_y, hδ_y, hφ_ball⟩ := Metric.eventually_nhds_iff.mp (hφ_d.and hφ_eq)
  let δ := min δ_fac (min (δ_x / 2) (δ_y / 2))
  have hδ : 0 < δ := lt_min hδ_fac (lt_min (half_pos hδ_x) (half_pos hδ_y))
  have hδ_fac_le : δ ≤ δ_fac := min_le_left _ _
  have hδ_x_le : δ ≤ δ_x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_y_le : δ ≤ δ_y / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hφ_icc : ∀ y ∈ Set.Icc (yStar - δ) (yStar + δ),
      φ y ∈ Set.Icc (α - δ_x / 2) (α + δ_x / 2) ∧ gReal ![φ y, y] = 0 := fun y hy ↦ by
    have hyb : y ∈ Metric.ball yStar δ_y := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, hδ_y_le, hδ_y]
    obtain ⟨h1, h2⟩ := hφ_ball hyb; rw [abs_lt] at h1; exact ⟨⟨by linarith, by linarith⟩, h2⟩
  have hbox_mono : ∀ y ∈ Set.Icc (yStar - δ) (yStar + δ),
      StrictMonoOn (fun x' : ℝ ↦ gReal ![x', y]) (Set.Icc (α - δ_x / 2) (α + δ_x / 2)) :=
    fun y hy ↦ by
      have hs_in : ∀ x' ∈ Set.Icc (α - δ_x / 2) (α + δ_x / 2), ![x', y] ∈ Metric.ball sStar δ_x :=
        fun x' hx' ↦ by
          rw [Metric.mem_ball, dist_pi_lt_iff hδ_x]; intro i; fin_cases i
          · simp [sStar, Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1, hx'.2, hδ_x]
          · simp [sStar, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hδ_x_le, hδ_x]
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x' hx' ↦ (hasDerivAt_comp_x
        (hbox_ball (hs_in x' hx')).1.differentiableAt).continuousAt.continuousWithinAt)
        fun x' hx' ↦ ?_
      rw [interior_Icc] at hx'
      rw [(hasDerivAt_comp_x (hbox_ball (hs_in x' ⟨hx'.1.le, hx'.2.le⟩)).1.differentiableAt).deriv]
      exact (hbox_ball (hs_in x' ⟨hx'.1.le, hx'.2.le⟩)).2
  let δ₂ := min (δ_x / 2) (min (α - φ (yStar - δ)) (α - φ (yStar + δ)))
  have hψ_left_pos : 0 < α - φ (yStar - δ) := by
    have h0 : α - φ yStar = 0 := by rw [hφ0, sub_self]
    exact h0 ▸ hanti ⟨by linarith [hδ_fac_le], by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hψ_right_pos : 0 < α - φ (yStar + δ) := by
    have h0 : α - φ yStar = 0 := by rw [hφ0, sub_self]
    exact h0 ▸ hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith [hδ_fac_le]⟩ (by linarith)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hx_tend.eventually
    (Ioi_mem_nhds (by linarith [lt_min (half_pos hδ_x) (lt_min hψ_left_pos hψ_right_pos)] :
      α - δ₂ < α)))
  let C_tail := M₀ * (2 * L * max 1 (M₀ / c₀) / c₀ ^ 2) ^ N * M₀ ^ (N - 2)
  have hM₀_pos : 0 < M₀ := hc₀.trans_le ((hbounds yStar ⟨by linarith, by linarith⟩).1.trans
    (hbounds yStar ⟨by linarith, by linarith⟩).2)
  have hC_tail_nn : 0 ≤ C_tail := by positivity
  have htail : ∀ k ≥ K, |x (k + 1) - α| ≤ C_tail * |x k - α| ^ 2 := fun k hk ↦ by
    rcases eq_or_lt_of_le (hx_le k) with hxk_eq | hxk_lt
    · have hsucc_eq : x (k + 1) = α :=
        le_antisymm (hx_le (k + 1)) (hxk_eq ▸ hx_mono (Nat.le_succ k))
      rw [hxk_eq, hsucc_eq, sub_self, abs_zero, zero_pow two_ne_zero, mul_zero]
    · rw [abs_sub_comm (x (k + 1)) α, abs_of_nonneg (sub_nonneg.mpr (hx_le (k + 1)))]
      exact crissCrossStep_quadratic_tail_step P w ε hbdd hN2 hN_even hδ hδ_fac_le hδ_x_le hc₀ hL
        hφ0 hψ_fac hbounds hlip hψ_cont hanti hmono hφ_icc hbox_mono hxk_lt
        (by dsimp [δ₂] at hK; linarith [hK k hk])
  let C := C_tail + ∑ j ∈ Finset.range K, |x (j + 1) - α| / |x j - α| ^ 2
  refine ⟨C, add_nonneg hC_tail_nn (Finset.sum_nonneg fun _ _ ↦ by positivity), fun k ↦ ?_⟩
  rcases le_or_gt K k with hKk | hkK
  · exact (htail k hKk).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)) (sq_nonneg _))
  · rcases eq_or_lt_of_le (hx_le k) with hxk_eq | hxk_lt
    · have hsucc_eq : x (k + 1) = α :=
        le_antisymm (hx_le (k + 1)) (hxk_eq ▸ hx_mono (Nat.le_succ k))
      change |x (k + 1) - α| ≤ C * |x k - α| ^ 2
      rw [hxk_eq, hsucc_eq, sub_self, abs_zero, zero_pow two_ne_zero, mul_zero]
    · have hden_pos : 0 < |x k - α| ^ 2 :=
        sq_pos_iff.mpr (abs_ne_zero.mpr (sub_ne_zero.mpr hxk_lt.ne))
      exact (div_le_iff₀ hden_pos).mp ((Finset.single_le_sum (f := fun j ↦
        |x (j + 1) - α| / |x j - α| ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr hkK)).trans (le_add_of_nonneg_left hC_tail_nn))

end QuadraticConvergence

end Papers.arxiv_2409_04297
