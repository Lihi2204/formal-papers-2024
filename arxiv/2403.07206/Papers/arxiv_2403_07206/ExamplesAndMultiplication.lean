module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todor D. Todorov, "Non-Standard Version of
   Egorov Algebra of Generalized Functions", arXiv:2403.07206, https://arxiv.org/abs/2403.07206,
   DOI: https://doi.org/10.1007/978-3-031-48579-4-21. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07206.DiffeomorphismInvariance
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Order.Filter.FilterProduct
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Section 5, Examples 5.3(1)–(3) and Corollary 5.4(i), (iii), (iv)

This module formalizes Examples 5.3(1)–(3) and Corollary 5.4(i), (iii), (iv) of Todor D.
Todorov, *Non-Standard Version of
Egorov Algebra of Generalized Functions* (`arXiv:2403.07206v1`). Example 5.3(4) (coordinate-axis
restriction) is formalized in `Papers.arxiv_2403_07206.AxisRestriction`.

1. **Example 5.3(1)**: $\iota_{\mathbb{R}^d}(\partial^\alpha\delta) = \partial^\alpha
   \widehat{\Delta} = \widehat{\partial^\alpha \Delta}$ (`distEmbedding_diracDelta`,
   `distEmbedding_multiDeriv_diracDelta`).
2. **Example 5.3(2)**: Powers $(\widehat{\Delta})^n = \widehat{\Delta^n}$
   (`hatDelta_pow_eq_mkEgorov`, `egorovEval_hatDelta_pow`).
3. **Example 5.3(3)**: Exponential $\widehat{e^\Delta} \in \widehat{{}^*\mathcal{E}}(\mathbb{R}^d)$
   (`hatExpDelta`, `hatExpDeltaR2`) and smoothness of $e^{x+iy}$ on $\mathbb{R}^2 \simeq \mathbb{C}$
   (`expComplexCoord`, `contDiff_expComplexCoordFun`).
4. **Corollary 5.4(i), (iii), (iv)**: Polynomial multiplication
   (`distEmbedding_schwartz_poly_mul`, `distEmbedding_schwartz_mul_of_mem_polynomialSubalgebra`),
   standard-point product of continuous functions
   (`egorovEval_distEmbedding_schwartzCont_mul_standard`), and weak equality for smooth/polynomial
   multiplication of distributions (`weaklyEqual_distEmbedding_smulSmooth`,
   `weaklyEqual_distEmbedding_smulPoly`,
   `weaklyEqual_distEmbedding_smul_of_mem_polynomialSubalgebra`).
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Distributions Papers.arxiv_2403_07206

universe u
variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Section 5, Examples 5.3(1)–(3): Dirac Delta, Powers, and Exponential -/

/-- Example 5.3(1):
The complex-valued Dirac delta distribution $\delta \in \mathcal{D}'(\mathbb{R}^d, \mathbb{C})$
concentrated at the origin $0 \in \mathbb{R}^d$. -/
def diracDeltaDist : 𝓓'((⊤ : Opens (EucSpace d)), ℂ) :=
  Complex.ofRealCLM.comp (Distribution.delta (0 : EucSpace d))

@[simp]
theorem diracDeltaDist_apply (φ : 𝓓((⊤ : Opens (EucSpace d)), ℝ)) :
    diracDeltaDist φ = (φ 0 : ℂ) := by rfl

@[simp]
theorem complexPairing_diracDeltaDist (φ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    diracDeltaDist.complexPairing φ = φ 0 := by
  rw [Distribution.complexPairing_apply, diracDeltaDist_apply, diracDeltaDist_apply]
  change ((φ 0).re : ℂ) + Complex.I * ((φ 0).im : ℂ) = φ 0
  rw [mul_comm Complex.I, Complex.re_add_im]

@[simp]
theorem stdDistConv_diracDeltaDist (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) (x : EucSpace d) :
    stdDistConv diracDeltaDist ψ x = ψ x := by
  have hx : MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ))
      (⊤ : Opens (EucSpace d)) := mapsTo_univ _ _
  rw [stdDistConv_eq_complexPairing diracDeltaDist ψ hx, complexPairing_diracDeltaDist,
    translateReflectTest_apply, sub_zero]

/-- Example 5.3(1):
The canonical generalized function $\widehat{\Delta} \in \widehat{{}^*\mathcal{E}}(\mathbb{R}^d)$
associated with a non-standard delta function $\Delta \in {}^*\mathcal{D}(\mathbb{R}^d)$. -/
def hatDelta (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    EgorovAlgebra U (⊤ : Opens (EucSpace d)) :=
  mkEgorov U ⊤ (starTestToSmooth U ⊤ Δ)

theorem hatDelta_def (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    hatDelta U Δ = mkEgorov U ⊤ (starTestToSmooth U ⊤ Δ) := by rfl

@[simp]
theorem egorovEval_hatDelta (Δ : StarTestFunction U (⊤ : Opens (EucSpace d)))
    (ξ : nearstandardSet U ((⊤ : Opens (EucSpace d)) : Set (EucSpace d))) :
    egorovEval U (hatDelta U Δ) ξ = starTestEval U Δ ξ.1 := by
  rw [hatDelta, egorovEval_mk]
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ.1 using Filter.Germ.inductionOn with | h x =>
    rw [starTestToSmooth_coe, starSmoothEval_coe, starTestEval_coe]
    exact congr_arg Filter.Germ.ofFun (funext fun i ↦ testToSmooth_extend ⊤ (ψ i) (x i))

/-- Example 5.3(1):
$\iota_{\mathbb{R}^d}(\delta) = \widehat{\Delta}$ in $\widehat{{}^*\mathcal{E}}(\mathbb{R}^d)$
($d \ge 1$). -/
theorem distEmbedding_diracDelta [NeZero d]
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    distEmbedding U (⊤ : Opens (EucSpace d)) Δ diracDeltaDist = hatDelta U Δ := by
  apply egorovAlgebra_ext U; intro ξ
  rw [egorovEval_distEmbedding U ⊤ hΔ, egorovEval_hatDelta]
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ.1 using Filter.Germ.inductionOn with | h x =>
    rw [starDistConvEval_coe, starTestEval_coe]
    exact congr_arg Filter.Germ.ofFun (funext fun i ↦ stdDistConv_diracDeltaDist (ψ i) (x i))

/-- Example 5.3(1):
For every multi-index $\alpha \in \mathbb{N}_0^d$ ($d \ge 1$),
$\iota_{\mathbb{R}^d}(\partial^\alpha \delta) = \partial^\alpha \widehat{\Delta} =
\widehat{\partial^\alpha \Delta}$ in $\widehat{{}^*\mathcal{E}}(\mathbb{R}^d)$. -/
theorem distEmbedding_multiDeriv_diracDelta [NeZero d]
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (α : Fin d → ℕ) :
    distEmbedding U (⊤ : Opens (EucSpace d)) Δ (distMultiDeriv α diracDeltaDist) =
      egorovMultiDeriv U α (hatDelta U Δ) ∧
    egorovMultiDeriv U α (hatDelta U Δ) =
      mkEgorov U ⊤ (starSmoothMultiDeriv U α (starTestToSmooth U ⊤ Δ)) := by
  refine ⟨?_, by rw [hatDelta, egorovMultiDeriv_mk]⟩
  rw [← egorovMultiDeriv_distEmbedding U ⊤ hΔ α diracDeltaDist, distEmbedding_diracDelta U hΔ]

/-- Example 5.3(2):
Powers $(\widehat{\Delta})^n = \widehat{\Delta^n} \in \widehat{{}^*\mathcal{E}}(\mathbb{R}^d)$
of the embedded Dirac delta generalized function. -/
theorem hatDelta_pow_eq_mkEgorov (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) (n : ℕ) :
    (hatDelta U Δ) ^ n = mkEgorov U ⊤ ((starTestToSmooth U ⊤ Δ) ^ n) := by
  rw [hatDelta, ← map_pow]

@[simp]
theorem egorovEval_hatDelta_pow (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) (n : ℕ)
    (ξ : nearstandardSet U ((⊤ : Opens (EucSpace d)) : Set (EucSpace d))) :
    egorovEval U ((hatDelta U Δ) ^ n) ξ = (starTestEval U Δ ξ.1) ^ n := by
  rw [← egorovEvalAlgHom_apply, map_pow, Pi.pow_apply, egorovEvalAlgHom_apply, egorovEval_hatDelta]

/-- Example 5.3(3):
Composition of a smooth function $f \in \mathcal{E}(\Omega, \mathbb{C})$ with the complex
exponential $\exp : \mathbb{C} \to \mathbb{C}$. -/
def smoothExp {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) : SmoothMap Ω ℂ :=
  SmoothMap.ofContDiffOn (fun x ↦ Complex.exp (f.extend x))
    (Complex.contDiff_exp.comp_contDiffOn f.contDiffOn_extend)

@[simp]
theorem smoothExp_apply {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) (x : Ω) :
    smoothExp f x = Complex.exp (f x) := by
  rw [smoothExp, SmoothMap.ofContDiffOn_apply, SmoothMap.extend_apply_of_mem _ x.2]

/-- Example 5.3(3): Internal exponential $e^f \in {}^*\mathcal{E}(\Omega)$ of an internal smooth
function $f \in {}^*\mathcal{E}(\Omega)$. -/
def starSmoothExp {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω) : StarSmoothMap U Ω :=
  Filter.Germ.map smoothExp f

/-- Example 5.3(3):
The exponential generalized function $\widehat{e^\Delta} \in
\widehat{{}^*\mathcal{E}}(\mathbb{R}^d)$ (and in particular for $d = 2$,
$\widehat{e^\Delta} \in \widehat{{}^*\mathcal{E}}(\mathbb{C})$). -/
def hatExpDelta (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    EgorovAlgebra U (⊤ : Opens (EucSpace d)) :=
  mkEgorov U ⊤ (starSmoothExp U (starTestToSmooth U ⊤ Δ))

@[simp]
theorem egorovEval_hatExpDelta (Δ : StarTestFunction U (⊤ : Opens (EucSpace d)))
    (ξ : nearstandardSet U ((⊤ : Opens (EucSpace d)) : Set (EucSpace d))) :
    egorovEval U (hatExpDelta U Δ) ξ = Filter.Germ.map Complex.exp (starTestEval U Δ ξ.1) := by
  rw [hatExpDelta, egorovEval_mk]
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ.1 using Filter.Germ.inductionOn with | h x =>
    rw [starTestToSmooth_coe, starSmoothExp, Filter.Germ.map_coe, starSmoothEval_coe,
      starTestEval_coe, Filter.Germ.map_coe]
    refine congr_arg Filter.Germ.ofFun (funext fun i ↦ ?_)
    have hxi : x i ∈ (⊤ : Opens (EucSpace d)) := Set.mem_univ (x i)
    rw [SmoothMap.extend_apply_of_mem _ hxi]
    change smoothExp (testToSmooth ⊤ (ψ i)) ⟨x i, hxi⟩ = Complex.exp (ψ i (x i))
    rw [smoothExp_apply, testToSmooth_apply]

/-- Example 5.3(3): Specialization of $\widehat{e^\Delta}$ to $d = 2$ ($\mathbb{R}^2 \simeq
\mathbb{C}$). -/
abbrev hatExpDeltaR2 (Δ : StarTestFunction U (⊤ : Opens (EucSpace 2))) :
    EgorovAlgebra U (⊤ : Opens (EucSpace 2)) :=
  hatExpDelta U Δ

/-- The canonical real-linear identification $(x, y) \mapsto x + iy$ from $\mathbb{R}^2$ to
$\mathbb{C}$. -/
def euc2ToComplexCLM : EucSpace 2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2) : EucSpace 2 →L[ℝ] ℝ) +
    ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) Complex.I).comp
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2) : EucSpace 2 →L[ℝ] ℝ))

/-- The function $(x, y) \mapsto e^{x+iy}$ on $\mathbb{R}^2 \simeq \mathbb{C}$
(Example 5.3(3)). -/
def expComplexCoordFun (x : EucSpace 2) : ℂ :=
  Complex.exp (euc2ToComplexCLM x)

theorem contDiff_expComplexCoordFun : ContDiff ℝ ∞ expComplexCoordFun :=
  Complex.contDiff_exp.comp euc2ToComplexCLM.contDiff

/-- Example 5.3(3): $e^{x+iy} \in \mathcal{E}(\mathbb{R}^2)$. -/
def expComplexCoord : SmoothMap (⊤ : Opens (EucSpace 2)) ℂ :=
  SmoothMap.ofContDiff expComplexCoordFun contDiff_expComplexCoordFun

@[simp]
theorem expComplexCoord_apply (x : (⊤ : Opens (EucSpace 2))) :
    expComplexCoord x = Complex.exp ((x.1 0 : ℂ) + Complex.I * (x.1 1 : ℂ)) := by
  change Complex.exp (euc2ToComplexCLM x.1) = _
  simp [euc2ToComplexCLM]

/-! ### Section 5, Corollary 5.4(i), (iii), (iv): Multiplication of Classical Functions -/

/-- Corollary 5.4(i):
For any two polynomials $P, Q \in \mathbb{C}[x_1,\dots,x_d]$ ($d \ge 1$),
$(\iota_\Omega \circ \mathcal{S}_\Omega)((P \cdot Q)\upharpoonright\Omega) =
(\iota_\Omega \circ \mathcal{S}_\Omega)(P\upharpoonright\Omega) \cdot
(\iota_\Omega \circ \mathcal{S}_\Omega)(Q\upharpoonright\Omega)$ in
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem distEmbedding_schwartz_poly_mul [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (P Q : MvPolynomial (Fin d) ℂ) :
    distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (polyToSmooth Ω (P * Q))) =
      distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (polyToSmooth Ω P)) *
        distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (polyToSmooth Ω Q)) := by
  rw [distEmbedding_schwartz_polyToSmooth_eq_sigma U Ω hΔ (P * Q),
    distEmbedding_schwartz_polyToSmooth_eq_sigma U Ω hΔ P,
    distEmbedding_schwartz_polyToSmooth_eq_sigma U Ω hΔ Q, map_mul, map_mul]

/-- Corollary 5.4(i):
For any two polynomial functions $f, g \in \mathbb{C}[\Omega]$ ($d \ge 1$),
$(\iota_\Omega \circ \mathcal{S}_\Omega)(f \cdot g) =
(\iota_\Omega \circ \mathcal{S}_\Omega)(f) \cdot
(\iota_\Omega \circ \mathcal{S}_\Omega)(g)$ in $\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem distEmbedding_schwartz_mul_of_mem_polynomialSubalgebra [NeZero d]
    (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    {f g : SmoothMap Ω ℂ} (hf : f ∈ polynomialSubalgebra Ω)
    (hg : g ∈ polynomialSubalgebra Ω) :
    distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (f * g)) =
      distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω f) *
        distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω g) := by
  rcases mem_polynomialSubalgebra_iff.mp hf with ⟨P, rfl⟩
  rcases mem_polynomialSubalgebra_iff.mp hg with ⟨Q, rfl⟩
  rw [← map_mul (polyToSmooth Ω) P Q]
  exact distEmbedding_schwartz_poly_mul U Ω hΔ P Q

/-- Corollary 5.4(iii):
For any two continuous functions $f, g \in \mathcal{C}(\Omega)$ ($d \ge 1$), the product
$(\iota_\Omega \circ \mathcal{S}_\Omega)(f \cdot g)$ agrees with
$(\iota_\Omega \circ \mathcal{S}_\Omega)(f) \cdot (\iota_\Omega \circ \mathcal{S}_\Omega)(g)$ and
with $f(x)g(x)$ at every standard point $x \in \Omega$. -/
theorem egorovEval_distEmbedding_schwartzCont_mul_standard [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (f g : C(Ω, ℂ)) (x : Ω) :
    egorovEval U (distEmbedding U Ω Δ (schwartzEmbeddingCont Ω (f * g)))
        ⟨(x.1 : StarEuc U d), const_mem_nearstandardSet U x.2⟩ =
      egorovEval U
        (distEmbedding U Ω Δ (schwartzEmbeddingCont Ω f) *
          distEmbedding U Ω Δ (schwartzEmbeddingCont Ω g))
        ⟨(x.1 : StarEuc U d), const_mem_nearstandardSet U x.2⟩ ∧
    egorovEval U (distEmbedding U Ω Δ (schwartzEmbeddingCont Ω (f * g)))
        ⟨(x.1 : StarEuc U d), const_mem_nearstandardSet U x.2⟩ =
      (f x * g x : StarComplex U) := by
  have hfg := egorovEval_distEmbedding_schwartzCont_standard U Ω hΔ (f * g) x
  have hf := egorovEval_distEmbedding_schwartzCont_standard U Ω hΔ f x
  have hg := egorovEval_distEmbedding_schwartzCont_standard U Ω hΔ g x
  refine ⟨?_, hfg⟩
  rw [egorovEval_mul, hfg, hf, hg]; rfl

private theorem contDiffOn_extend_re {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) :
    ContDiffOn ℝ ∞ (fun x ↦ (f.extend x).re) Ω :=
  Complex.reCLM.contDiff.comp_contDiffOn f.contDiffOn_extend

private theorem contDiffOn_extend_im {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) :
    ContDiffOn ℝ ∞ (fun x ↦ (f.extend x).im) Ω :=
  Complex.imCLM.contDiff.comp_contDiffOn f.contDiffOn_extend

/-- Multiplication of a complex test function $\varphi \in \mathcal{D}(\Omega, \mathbb{C})$ by a
smooth function $f \in \mathcal{E}(\Omega, \mathbb{C})$. -/
def testMulSmooth {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) (φ : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  smulLeftOnCLM (contDiffOn_extend_re f) φ +
    TestFunction.postcompCLM (𝕜 := ℝ)
      ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) Complex.I)
      (smulLeftOnCLM (contDiffOn_extend_im f) φ)

@[simp]
theorem testMulSmooth_apply {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) (φ : 𝓓(Ω, ℂ))
    (x : EucSpace d) :
    testMulSmooth f φ x = f.extend x * φ x := by
  change smulLeftOnCLM (contDiffOn_extend_re f) φ x +
    Complex.I * smulLeftOnCLM (contDiffOn_extend_im f) φ x = f.extend x * φ x
  rw [smulLeftOnCLM_apply, smulLeftOnCLM_apply]
  calc (f.extend x).re • φ x + Complex.I * ((f.extend x).im • φ x)
      = ((f.extend x).re + (f.extend x).im * Complex.I) * φ x := by
        rw [Complex.real_smul, Complex.real_smul]; ring
    _ = f.extend x * φ x := by rw [Complex.re_add_im]

/-- Multiplication $f T \in \mathcal{D}'(\Omega, \mathbb{C})$ of a distribution
$T \in \mathcal{D}'(\Omega, \mathbb{C})$ by a smooth function
$f \in \mathcal{E}(\Omega, \mathbb{C})$. -/
def distSmulSmooth {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) (T : 𝓓'(Ω, ℂ)) : 𝓓'(Ω, ℂ) :=
  T.comp (smulLeftOnCLM (contDiffOn_extend_re f)) +
    Complex.I • T.comp (smulLeftOnCLM (contDiffOn_extend_im f))

@[simp]
theorem complexPairing_distSmulSmooth {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ)
    (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (distSmulSmooth f T).complexPairing φ = T.complexPairing (testMulSmooth f φ) := by
  let φ_re : 𝓓(Ω, ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM φ
  let φ_im : 𝓓(Ω, ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM φ
  let ψ : 𝓓(Ω, ℂ) := testMulSmooth f φ
  have hψ_re : TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ =
      smulLeftOnCLM (contDiffOn_extend_re f) φ_re -
        smulLeftOnCLM (contDiffOn_extend_im f) φ_im := by
    ext x
    change (testMulSmooth f φ x).re =
      smulLeftOnCLM (contDiffOn_extend_re f) φ_re x -
        smulLeftOnCLM (contDiffOn_extend_im f) φ_im x
    rw [testMulSmooth_apply, smulLeftOnCLM_apply, smulLeftOnCLM_apply, Complex.mul_re]; rfl
  have hψ_im : TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ =
      smulLeftOnCLM (contDiffOn_extend_re f) φ_im +
        smulLeftOnCLM (contDiffOn_extend_im f) φ_re := by
    ext x
    change (testMulSmooth f φ x).im =
      smulLeftOnCLM (contDiffOn_extend_re f) φ_im x +
        smulLeftOnCLM (contDiffOn_extend_im f) φ_re x
    rw [testMulSmooth_apply, smulLeftOnCLM_apply, smulLeftOnCLM_apply, Complex.mul_im]; rfl
  rw [Distribution.complexPairing_apply, Distribution.complexPairing_apply]
  change (distSmulSmooth f T φ_re : ℂ) + Complex.I * (distSmulSmooth f T φ_im : ℂ) =
    (T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ) : ℂ) +
      Complex.I * (T (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ) : ℂ)
  rw [hψ_re, hψ_im, map_sub, map_add]
  change (T (smulLeftOnCLM (contDiffOn_extend_re f) φ_re) +
        Complex.I * T (smulLeftOnCLM (contDiffOn_extend_im f) φ_re)) +
      Complex.I * (T (smulLeftOnCLM (contDiffOn_extend_re f) φ_im) +
        Complex.I * T (smulLeftOnCLM (contDiffOn_extend_im f) φ_im)) =
    (T (smulLeftOnCLM (contDiffOn_extend_re f) φ_re) -
        T (smulLeftOnCLM (contDiffOn_extend_im f) φ_im)) +
      Complex.I * (T (smulLeftOnCLM (contDiffOn_extend_re f) φ_im) +
        T (smulLeftOnCLM (contDiffOn_extend_im f) φ_re))
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (T (smulLeftOnCLM (contDiffOn_extend_im f) φ_im) : ℂ) * hI2

theorem egorovPairing_sigmaEmbedding_mul {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ)
    (g : EgorovAlgebra U Ω) (φ : 𝓓(Ω, ℂ)) :
    egorovPairing U (sigmaEmbedding U Ω f * g) φ =
      egorovPairing U g (testMulSmooth f φ) := by
  rcases mkEgorov_surjective U Ω g with ⟨h, rfl⟩
  induction h using Filter.Germ.inductionOn with | h h =>
    rw [sigmaEmbedding_apply, ← map_mul, egorovPairing_mk, egorovPairing_mk]
    change starSmoothPairing U (((fun _ : I ↦ f) : StarSmoothMap U Ω) * (h : StarSmoothMap U Ω))
        φ = starSmoothPairing U (h : StarSmoothMap U Ω) (testMulSmooth f φ)
    rw [← Filter.Germ.coe_mul, starSmoothPairing_coe, starSmoothPairing_coe]
    refine congr_arg Filter.Germ.ofFun (funext fun i ↦ ?_)
    congr 1; ext x
    change (f * h i).extend x * φ x = (h i).extend x * testMulSmooth f φ x
    rw [testMulSmooth_apply]
    by_cases hx : x ∈ Ω
    · rw [SmoothMap.extend_apply_of_mem _ hx, mul_apply,
        SmoothMap.extend_apply_of_mem _ hx, SmoothMap.extend_apply_of_mem _ hx]
      ring
    · have hφx : φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hsupp ↦ hx (φ.tsupport_subset hsupp)
      simp [hφx]

/-- Corollary 5.4(iv):
For every smooth function $f \in \mathcal{E}(\Omega)$ and distribution $T \in \mathcal{D}'(\Omega)$
($d \ge 1$), $\iota_\Omega(f T) \cong \sigma(f) \cdot \iota_\Omega(T)$ in
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem weaklyEqual_distEmbedding_smulSmooth [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (f : SmoothMap Ω ℂ) (T : 𝓓'(Ω, ℂ)) :
    WeaklyEqual U (distEmbedding U Ω Δ (distSmulSmooth f T))
      (sigmaEmbedding U Ω f * distEmbedding U Ω Δ T) := by
  rw [weaklyEqual_iff]; intro φ
  rw [egorovPairing_distEmbedding U Ω hΔ, complexPairing_distSmulSmooth,
    egorovPairing_sigmaEmbedding_mul, egorovPairing_distEmbedding U Ω hΔ]

/-- Corollary 5.4(iv):
For every polynomial $P \in \mathbb{C}[x_1,\dots,x_d]$ and distribution
$T \in \mathcal{D}'(\Omega)$ ($d \ge 1$),
$\iota_\Omega((P\upharpoonright\Omega) T) \cong
(\iota_\Omega \circ \mathcal{S}_\Omega)(P\upharpoonright\Omega) \cdot \iota_\Omega(T)$ in
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem weaklyEqual_distEmbedding_smulPoly [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (P : MvPolynomial (Fin d) ℂ) (T : 𝓓'(Ω, ℂ)) :
    WeaklyEqual U (distEmbedding U Ω Δ (distSmulSmooth (polyToSmooth Ω P) T))
      (distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (polyToSmooth Ω P)) *
        distEmbedding U Ω Δ T) := by
  rw [distEmbedding_schwartz_polyToSmooth_eq_sigma U Ω hΔ P]
  exact weaklyEqual_distEmbedding_smulSmooth U Ω hΔ (polyToSmooth Ω P) T

/-- Corollary 5.4(iv):
For every polynomial function $f \in \mathbb{C}[\Omega]$ and distribution
$T \in \mathcal{D}'(\Omega)$ ($d \ge 1$),
$\iota_\Omega(f T) \cong (\iota_\Omega \circ \mathcal{S}_\Omega)(f) \cdot \iota_\Omega(T)$ in
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem weaklyEqual_distEmbedding_smul_of_mem_polynomialSubalgebra [NeZero d]
    (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    {f : SmoothMap Ω ℂ} (hf : f ∈ polynomialSubalgebra Ω) (T : 𝓓'(Ω, ℂ)) :
    WeaklyEqual U (distEmbedding U Ω Δ (distSmulSmooth f T))
      (distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω f) * distEmbedding U Ω Δ T) := by
  rcases mem_polynomialSubalgebra_iff.mp hf with ⟨P, rfl⟩
  exact weaklyEqual_distEmbedding_smulPoly U Ω hΔ P T

end Papers.arxiv_2403_07206
