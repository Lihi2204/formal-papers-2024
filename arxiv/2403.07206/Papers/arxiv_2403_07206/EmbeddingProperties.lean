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

public import Papers.arxiv_2403_07206.DistributionEmbedding
public import TauCeti.Analysis.Distribution.Gluing
import Mathlib.Order.Filter.FilterProduct
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Section 5, Theorem 5.2(ii)–(v): Properties of the Distribution Embedding

This module formalizes Section 5, Theorem 5.2 ("Properties of the Embedding", items (ii)–(v)) of
Todor D. Todorov,
*Non-Standard Version of Egorov Algebra of Generalized Functions* (`arXiv:2403.07206v1`).
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory LineDeriv
open scoped ContDiff Topology Distributions Papers.arxiv_2403_07206

universe u
variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Section 5, Theorem 5.2(ii): Differential Stability and Weak Equality -/

private theorem integral_lineDeriv_mul_eq_neg {Ω : Opens (EucSpace d)} {g : EucSpace d → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ω) (φ : 𝓓(Ω, ℝ)) (v : EucSpace d) :
    (∫ x, ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x) * g x) =
      - ∫ x, φ x * fderiv ℝ g x v := by
  rcases TestFunction.exists_coe_eq_smul_of_contDiffOn hg φ with ⟨ψ, hψ⟩
  have hzero : (∫ x, lineDeriv ℝ (ψ : EucSpace d → ℝ) x v) = 0 :=
    TestFunction.integral_lineDeriv_eq_zero (μ := volume) ψ v
  have hrule : (fun x ↦ lineDeriv ℝ (ψ : EucSpace d → ℝ) x v) =
      fun x ↦ ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x) * g x + φ x * fderiv ℝ g x v := by
    ext x
    rw [hψ, TestFunction.lineDeriv_fun_smul_of_differentiableOn
      (hg.differentiableOn (by simp)) φ x v, TestFunction.coe_lineDerivCLM]
    simp [smul_eq_mul, mul_comm]
  let ψ' : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ v ψ
  have hint_ψ : Integrable (fun x ↦ lineDeriv ℝ (ψ : EucSpace d → ℝ) x v) volume := by
    rw [← TestFunction.coe_lineDerivCLM]
    exact ψ'.continuous.integrable_of_hasCompactSupport ψ'.hasCompactSupport
  have hg_loc : LocallyIntegrableOn g Ω volume :=
    hg.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hint₁ : Integrable (fun x ↦ ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x) * g x) volume :=
    (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).integrable_smul hg_loc
  have hint₂ : Integrable (fun x ↦ φ x * fderiv ℝ g x v) volume :=
    (hint_ψ.sub hint₁).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp; rw [congr_fun hrule x]; ring)
  rw [hrule, integral_add hint₁ hint₂] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- Integration by parts for $\mathcal{S}_\Omega : \mathcal{E}(\Omega) \to \mathcal{D}'(\Omega)$:
$\partial_j(\mathcal{S}_\Omega(f)) = \mathcal{S}_\Omega(\partial_j f)$. -/
theorem distPartialDeriv_schwartzEmbeddingSmooth (Ω : Opens (EucSpace d)) (j : Fin d)
    (f : SmoothMap Ω ℂ) :
    distPartialDeriv j (schwartzEmbeddingSmooth Ω f) =
      schwartzEmbeddingSmooth Ω (smoothPartialDeriv j f) := by
  ext φ
  let v : EucSpace d := EuclideanSpace.single j (1 : ℝ)
  let g_re : EucSpace d → ℝ := fun x ↦ (f.extend x).re
  let g_im : EucSpace d → ℝ := fun x ↦ (f.extend x).im
  have hg_re : ContDiffOn ℝ ∞ g_re Ω := Complex.reCLM.contDiff.comp_contDiffOn f.contDiffOn_extend
  have hg_im : ContDiffOn ℝ ∞ g_im Ω := Complex.imCLM.contDiff.comp_contDiffOn f.contDiffOn_extend
  simp only [distPartialDeriv_def, Distribution.lineDerivCLM_apply, schwartzEmbeddingSmooth_def,
    schwartzEmbedding_def, Distribution.ofFun_apply (locallyIntegrableOn_extend_smooth f),
    Distribution.ofFun_apply (locallyIntegrableOn_extend_smooth (smoothPartialDeriv j f))]
  have hre := integral_lineDeriv_mul_eq_neg hg_re φ v
  have him := integral_lineDeriv_mul_eq_neg hg_im φ v
  apply Complex.ext
  · have h₁ : (- ∫ x, ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x) • f.extend x).re =
        - ∫ x, ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x) * g_re x := by
      rw [Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).integrable_smul
          (locallyIntegrableOn_extend_smooth f))]
      congr 2; ext x; simp [g_re]
    have h₂ : (∫ x, φ x • (smoothPartialDeriv j f).extend x).re =
        ∫ x, φ x * fderiv ℝ g_re x v := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        (φ.integrable_smul (locallyIntegrableOn_extend_smooth (smoothPartialDeriv j f)))]
      congr 1; ext x
      by_cases hx : x ∈ tsupport (φ : EucSpace d → ℝ)
      · have hxΩ : x ∈ Ω := φ.tsupport_subset hx
        have hdf := (f.contDiffAt_extend hxΩ).differentiableAt (by simp)
        have hfderiv_re : fderiv ℝ g_re x = Complex.reCLM.comp (fderiv ℝ f.extend x) :=
          (Complex.reCLM.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
        rw [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, SmoothMap.extend_apply_of_mem _ hxΩ,
          smoothPartialDeriv_apply_eq_fderiv, hfderiv_re]; rfl
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [h₁, h₂, hre, neg_neg]
  · have h₁ : (- ∫ x, ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x) • f.extend x).im =
        - ∫ x, ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x) * g_im x := by
      rw [Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm
        ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).integrable_smul
          (locallyIntegrableOn_extend_smooth f))]
      congr 2; ext x; simp [g_im]
    have h₂ : (∫ x, φ x • (smoothPartialDeriv j f).extend x).im =
        ∫ x, φ x * fderiv ℝ g_im x v := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm
        (φ.integrable_smul (locallyIntegrableOn_extend_smooth (smoothPartialDeriv j f)))]
      congr 1; ext x
      by_cases hx : x ∈ tsupport (φ : EucSpace d → ℝ)
      · have hxΩ : x ∈ Ω := φ.tsupport_subset hx
        have hdf := (f.contDiffAt_extend hxΩ).differentiableAt (by simp)
        have hfderiv_im : fderiv ℝ g_im x = Complex.imCLM.comp (fderiv ℝ f.extend x) :=
          (Complex.imCLM.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
        rw [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, SmoothMap.extend_apply_of_mem _ hxΩ,
          smoothPartialDeriv_apply_eq_fderiv, hfderiv_im]; rfl
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [h₁, h₂, him, neg_neg]

theorem smoothPartialDeriv_testToSmooth (Ω : Opens (EucSpace d)) (j : Fin d) (φ : 𝓓(Ω, ℂ)) :
    smoothPartialDeriv j (testToSmooth Ω φ) =
      testToSmooth Ω (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) φ) := by
  ext x
  rw [smoothPartialDeriv_apply_eq_fderiv, testToSmooth_apply, TestFunction.coe_lineDerivCLM]
  dsimp only
  rw [(φ.contDiff.differentiable (by simp) x.1).lineDeriv_eq_fderiv,
    show (testToSmooth Ω φ).extend = (φ : EucSpace d → ℂ) from funext (testToSmooth_extend Ω φ)]

/-- Theorem 5.2(ii): $(\iota_\Omega \circ \mathcal{S}_\Omega)$ commutes with coordinate partial
derivatives $\partial_j$ on $\mathcal{E}(\Omega)$. -/
theorem egorovPartialDeriv_distEmbedding_schwartzSmooth [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (j : Fin d) (f : SmoothMap Ω ℂ) :
    egorovPartialDeriv U j (distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω f)) =
      distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (smoothPartialDeriv j f)) := by
  rw [egorovPartialDeriv_distEmbedding U Ω hΔ, distPartialDeriv_schwartzEmbeddingSmooth]

private theorem egorovPartialDeriv_pow_distEmbedding_schwartzSmooth [NeZero d]
    (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (j : Fin d) (n : ℕ) (f : SmoothMap Ω ℂ) :
    ((egorovPartialDeriv U j) ^ n) (distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω f)) =
      distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (((smoothPartialDeriv j) ^ n) f)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih,
      egorovPartialDeriv_distEmbedding_schwartzSmooth U Ω hΔ]

private theorem egorovFoldr_distEmbedding_schwartzSmooth [NeZero d]
    (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (α : Fin d → ℕ) (L : List (Fin d)) (f : SmoothMap Ω ℂ) :
    (L.foldr (fun j (acc : EgorovAlgebra U Ω →ₗ[StarComplex U] EgorovAlgebra U Ω) ↦
        ((egorovPartialDeriv U (Ω := Ω) j) ^ (α j)).comp acc) LinearMap.id)
      (distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω f)) =
      distEmbedding U Ω Δ
        (schwartzEmbeddingSmooth Ω
          (L.foldr (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp acc)
            LinearMap.id f)) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, ih,
      egorovPartialDeriv_pow_distEmbedding_schwartzSmooth U Ω hΔ]

/-- Theorem 5.2(ii): $(\iota_\Omega \circ \mathcal{S}_\Omega)$ commutes with multi-index partial
derivatives $\partial^\alpha$ on $\mathcal{E}(\Omega)$. -/
theorem egorovMultiDeriv_distEmbedding_schwartzSmooth [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (α : Fin d → ℕ) (f : SmoothMap Ω ℂ) :
    egorovMultiDeriv U α (distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω f)) =
      distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (smoothMultiDeriv α f)) := by
  rw [egorovMultiDeriv_eq_foldr, smoothMultiDeriv_def]
  exact egorovFoldr_distEmbedding_schwartzSmooth U Ω hΔ α (List.finRange d) f

/-- Theorem 5.2(ii): $(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{E}(\Omega)]$ is stable
under coordinate partial derivatives $\partial_j$. -/
theorem egorovPartialDeriv_mem_distEmbeddingSmoothRange [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (j : Fin d) {g : EgorovAlgebra U Ω} (hg : g ∈ distEmbeddingSmoothRange U Ω Δ) :
    egorovPartialDeriv U j g ∈ distEmbeddingSmoothRange U Ω Δ := by
  rcases (mem_distEmbeddingSmoothRange_iff U).mp hg with ⟨f, rfl⟩
  exact (mem_distEmbeddingSmoothRange_iff U).mpr
    ⟨smoothPartialDeriv j f, (egorovPartialDeriv_distEmbedding_schwartzSmooth U Ω hΔ j f).symm⟩

/-- Theorem 5.2(ii): $(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{E}(\Omega)]$ is stable
under multi-index partial derivatives $\partial^\alpha$, making it a differential
$\mathbb{C}$-vector subspace of $\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem egorovMultiDeriv_mem_distEmbeddingSmoothRange [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (α : Fin d → ℕ) {g : EgorovAlgebra U Ω} (hg : g ∈ distEmbeddingSmoothRange U Ω Δ) :
    egorovMultiDeriv U α g ∈ distEmbeddingSmoothRange U Ω Δ := by
  rcases (mem_distEmbeddingSmoothRange_iff U).mp hg with ⟨f, rfl⟩
  exact (mem_distEmbeddingSmoothRange_iff U).mpr
    ⟨smoothMultiDeriv α f, (egorovMultiDeriv_distEmbedding_schwartzSmooth U Ω hΔ α f).symm⟩

/-- Theorem 5.2(ii): $(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{D}(\Omega)]$ is stable
under coordinate partial derivatives $\partial_j$. -/
theorem egorovPartialDeriv_mem_distEmbeddingTestRange [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (j : Fin d) {g : EgorovAlgebra U Ω} (hg : g ∈ distEmbeddingTestRange U Ω Δ) :
    egorovPartialDeriv U j g ∈ distEmbeddingTestRange U Ω Δ := by
  rcases (mem_distEmbeddingTestRange_iff U).mp hg with ⟨φ, rfl⟩
  refine (mem_distEmbeddingTestRange_iff U).mpr
    ⟨TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) φ, ?_⟩
  rw [← smoothPartialDeriv_testToSmooth,
    ← egorovPartialDeriv_distEmbedding_schwartzSmooth U Ω hΔ j (testToSmooth Ω φ)]

private theorem egorovPartialDeriv_pow_mem_distEmbeddingTestRange [NeZero d]
    (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (j : Fin d) (n : ℕ) {g : EgorovAlgebra U Ω} (hg : g ∈ distEmbeddingTestRange U Ω Δ) :
    ((egorovPartialDeriv U j) ^ n) g ∈ distEmbeddingTestRange U Ω Δ := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact egorovPartialDeriv_mem_distEmbeddingTestRange U Ω hΔ j ih

private theorem egorovFoldr_mem_distEmbeddingTestRange [NeZero d]
    (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (α : Fin d → ℕ) (L : List (Fin d)) {g : EgorovAlgebra U Ω}
    (hg : g ∈ distEmbeddingTestRange U Ω Δ) :
    (L.foldr (fun j (acc : EgorovAlgebra U Ω →ₗ[StarComplex U] EgorovAlgebra U Ω) ↦
        ((egorovPartialDeriv U (Ω := Ω) j) ^ (α j)).comp acc) LinearMap.id) g ∈
      distEmbeddingTestRange U Ω Δ := by
  induction L with
  | nil => exact hg
  | cons j L ih =>
    rw [List.foldr_cons, LinearMap.comp_apply]
    exact egorovPartialDeriv_pow_mem_distEmbeddingTestRange U Ω hΔ j (α j) ih

/-- Theorem 5.2(ii): $(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathcal{D}(\Omega)]$ is stable
under multi-index partial derivatives $\partial^\alpha$, making it a differential
$\mathbb{C}$-vector subspace of $\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem egorovMultiDeriv_mem_distEmbeddingTestRange [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (α : Fin d → ℕ) {g : EgorovAlgebra U Ω} (hg : g ∈ distEmbeddingTestRange U Ω Δ) :
    egorovMultiDeriv U α g ∈ distEmbeddingTestRange U Ω Δ := by
  rw [egorovMultiDeriv_eq_foldr]
  exact egorovFoldr_mem_distEmbeddingTestRange U Ω hΔ α (List.finRange d) hg

/-- Theorem 5.2(ii): For every smooth function
$f \in \mathcal{E}(\Omega)$, $(\iota_\Omega \circ \mathcal{S}_\Omega)(f) \cong \sigma(f)$
(weak equality / association in $\widehat{{}^*\mathcal{E}}(\Omega)$). -/
theorem weaklyEqual_distEmbedding_schwartzSmooth_sigma [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (f : SmoothMap Ω ℂ) :
    WeaklyEqual U (distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω f)) (sigmaEmbedding U Ω f) := by
  rw [weaklyEqual_iff]; intro φ
  rw [egorovPairing_distEmbedding U Ω hΔ, schwartzEmbeddingSmooth_def,
    schwartzEmbedding_complexPairing (locallyIntegrableOn_extend_smooth f),
    egorovPairing_sigmaEmbedding]

/-! ### Section 5, Theorem 5.2(iii): Polynomials -/

private theorem stdDistConv_schwartzEmbedding {Ω : Opens (EucSpace d)} {f : EucSpace d → ℂ}
    (hf : LocallyIntegrableOn f Ω volume) (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ))
    {x : EucSpace d}
    (hx : MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω) :
    stdDistConv (schwartzEmbedding Ω f) ψ x = ∫ y, f y * ψ (x - y) := by
  rw [stdDistConv_eq_complexPairing (schwartzEmbedding Ω f) ψ hx,
    schwartzEmbedding_complexPairing hf]
  congr 1; ext y; rw [translateReflectTest_apply]

/-- Theorem 5.2(iii): For every polynomial
$P \in \mathbb{C}[x_1,\dots,x_d]$,
$(\iota_\Omega \circ \mathcal{S}_\Omega)(P\upharpoonright\Omega) =
\sigma(P\upharpoonright\Omega)$ in $\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem distEmbedding_schwartz_polyToSmooth_eq_sigma [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (P : MvPolynomial (Fin d) ℂ) :
    distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω (polyToSmooth Ω P)) =
      sigmaEmbedding U Ω (polyToSmooth Ω P) := by
  apply egorovAlgebra_ext U; intro ξ
  rw [egorovEval_distEmbedding U Ω hΔ _ ξ, sigmaEmbedding_apply,
    ← starConvPoly_eq_polyToSmooth U hΔ P, egorovEval_mk, starConvPoly_def,
    starSmoothEval_starSmoothRestrict U (le_top : Ω ≤ ⊤) _
      (nearstandardSet_open_subset_starOpen U Ω ξ.2)]
  rcases ξ with ⟨ξ, hξ⟩
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ using Filter.Germ.inductionOn with | h x =>
    have hx4 := eventually_mem_stdInnerApproxSet_of_nearstandard U Ω hΔ
      (by positivity : (0 : ℝ) < 4) hξ
    have hr := Filter.Germ.coe_lt.mp (deltaSupportRadius_pos U hΔ)
    rw [starDistConvEval_coe, starConvContinuous_coe, starSmoothEval_coe, Filter.Germ.coe_eq]
    filter_upwards [hr, hx4] with i hri hxi4
    have hmaps := mapsTo_reflect_of_mem_stdInnerApproxSet_four Ω hri hxi4
    rw [schwartzEmbeddingSmooth_def,
      stdDistConv_schwartzEmbedding (locallyIntegrableOn_extend_smooth (polyToSmooth Ω P))
        (ψ i) hmaps,
      SmoothMap.extend_apply_of_mem _ (trivial : x i ∈ (⊤ : Opens (EucSpace d))),
      stdConvContinuous_apply]
    congr 1; ext y
    by_cases hψy : ψ i (x i - y) = 0
    · simp [hψy]
    · have hy_supp : y - x i ∈ tsupport (reflectTestFunction (ψ i) : EucSpace d → ℂ) :=
        subset_tsupport _ (by simpa [reflectTestFunction_apply, neg_sub] using hψy)
      have hyΩ : y ∈ Ω := by simpa using hmaps hy_supp
      rw [SmoothMap.extend_apply_of_mem _ hyΩ, polyToSmooth_apply]; rfl

/-- Theorem 5.2(iii): For every polynomial function $f \in \mathbb{C}[\Omega]$,
$(\iota_\Omega \circ \mathcal{S}_\Omega)(f) = \sigma(f)$. -/
theorem distEmbedding_schwartz_eq_sigma_of_mem_polynomialSubalgebra [NeZero d]
    (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    {f : SmoothMap Ω ℂ} (hf : f ∈ polynomialSubalgebra Ω) :
    distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω f) = sigmaEmbedding U Ω f := by
  rcases mem_polynomialSubalgebra_iff.mp hf with ⟨P, rfl⟩
  exact distEmbedding_schwartz_polyToSmooth_eq_sigma U Ω hΔ P

/-- Theorem 5.2(iii): The polynomial subalgebra
$(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathbb{C}[\Omega]] = \sigma[\mathbb{C}[\Omega]]$ of
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def distEmbeddingPolySubalgebra (Ω : Opens (EucSpace d)) : Subalgebra ℂ (EgorovAlgebra U Ω) :=
  (polynomialSubalgebra Ω).map (sigmaEmbedding U Ω)

theorem distEmbeddingPolySubalgebra_coe_eq_image [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    (distEmbeddingPolySubalgebra U Ω : Set (EgorovAlgebra U Ω)) =
      (distEmbedding U Ω Δ ∘ schwartzEmbeddingSmooth Ω) ''
        (polynomialSubalgebra Ω : Set (SmoothMap Ω ℂ)) := by
  ext g
  simp only [distEmbeddingPolySubalgebra, Subalgebra.coe_map, Set.mem_image, SetLike.mem_coe,
    Function.comp_apply]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  rw [distEmbedding_schwartz_eq_sigma_of_mem_polynomialSubalgebra U Ω hΔ hf]

private theorem smoothPartialDeriv_polyToSmooth_mem (Ω : Opens (EucSpace d))
    (j : Fin d) (P : MvPolynomial (Fin d) ℂ) :
    smoothPartialDeriv j (polyToSmooth Ω P) ∈ polynomialSubalgebra Ω := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    change smoothPartialDeriv j (polyToSmooth Ω (algebraMap ℂ (MvPolynomial (Fin d) ℂ) a)) ∈
      polynomialSubalgebra Ω
    rw [AlgHom.commutes (polyToSmooth Ω) a, smoothPartialDeriv_algebraMap]
    exact (polynomialSubalgebra Ω).zero_mem
  | add P Q hP hQ =>
    rw [map_add, map_add]; exact (polynomialSubalgebra Ω).add_mem hP hQ
  | mul_X P k hP =>
    rw [map_mul, smoothPartialDeriv_mul]
    have hXk : polyToSmooth Ω (MvPolynomial.X k) ∈ polynomialSubalgebra Ω :=
      mem_polynomialSubalgebra_iff.mpr ⟨MvPolynomial.X k, rfl⟩
    have hP_mem : polyToSmooth Ω P ∈ polynomialSubalgebra Ω :=
      mem_polynomialSubalgebra_iff.mpr ⟨P, rfl⟩
    refine (polynomialSubalgebra Ω).add_mem
      ((polynomialSubalgebra Ω).mul_mem hP hXk)
      ((polynomialSubalgebra Ω).mul_mem hP_mem (mem_polynomialSubalgebra_iff.mpr ?_))
    let L : EucSpace d →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (EuclideanSpace.proj k : EucSpace d →L[ℝ] ℝ)
    refine ⟨MvPolynomial.C (L (EuclideanSpace.single j (1 : ℝ))), ?_⟩
    ext x
    rw [polyToSmooth_apply, polyEvalFun_C, smoothPartialDeriv_apply_eq_fderiv]
    have hloc : (polyToSmooth Ω (MvPolynomial.X k)).extend =ᶠ[𝓝 x.1] L := by
      filter_upwards [Ω.isOpen.mem_nhds x.2] with y hy
      rw [SmoothMap.extend_apply_of_mem _ hy, polyToSmooth_apply, polyEvalFun_X]; rfl
    rw [hloc.fderiv_eq, L.fderiv]

private theorem smoothPartialDeriv_mem_polynomialSubalgebra (Ω : Opens (EucSpace d))
    (j : Fin d) {f : SmoothMap Ω ℂ} (hf : f ∈ polynomialSubalgebra Ω) :
    smoothPartialDeriv j f ∈ polynomialSubalgebra Ω := by
  rcases mem_polynomialSubalgebra_iff.mp hf with ⟨P, rfl⟩
  exact smoothPartialDeriv_polyToSmooth_mem Ω j P

/-- Theorem 5.2(iii): $(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathbb{C}[\Omega]]$ is stable
under coordinate partial derivatives $\partial_j$, making it a differential
$\mathbb{C}$-subalgebra of $\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem egorovPartialDeriv_mem_distEmbeddingPolySubalgebra (Ω : Opens (EucSpace d))
    (j : Fin d) {g : EgorovAlgebra U Ω} (hg : g ∈ distEmbeddingPolySubalgebra U Ω) :
    egorovPartialDeriv U j g ∈ distEmbeddingPolySubalgebra U Ω := by
  rcases hg with ⟨f, hf, rfl⟩
  change egorovPartialDeriv U j (sigmaEmbedding U Ω f) ∈ distEmbeddingPolySubalgebra U Ω
  rw [egorovPartialDeriv_sigmaEmbedding]
  exact ⟨smoothPartialDeriv j f, smoothPartialDeriv_mem_polynomialSubalgebra Ω j hf, rfl⟩

private theorem egorovPartialDeriv_pow_mem_distEmbeddingPolySubalgebra (Ω : Opens (EucSpace d))
    (j : Fin d) (n : ℕ) {g : EgorovAlgebra U Ω} (hg : g ∈ distEmbeddingPolySubalgebra U Ω) :
    ((egorovPartialDeriv U j) ^ n) g ∈ distEmbeddingPolySubalgebra U Ω := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact egorovPartialDeriv_mem_distEmbeddingPolySubalgebra U Ω j ih

private theorem egorovFoldr_mem_distEmbeddingPolySubalgebra (Ω : Opens (EucSpace d))
    (α : Fin d → ℕ) (L : List (Fin d)) {g : EgorovAlgebra U Ω}
    (hg : g ∈ distEmbeddingPolySubalgebra U Ω) :
    (L.foldr (fun j (acc : EgorovAlgebra U Ω →ₗ[StarComplex U] EgorovAlgebra U Ω) ↦
        ((egorovPartialDeriv U (Ω := Ω) j) ^ (α j)).comp acc) LinearMap.id) g ∈
      distEmbeddingPolySubalgebra U Ω := by
  induction L with
  | nil => exact hg
  | cons j L ih =>
    rw [List.foldr_cons, LinearMap.comp_apply]
    exact egorovPartialDeriv_pow_mem_distEmbeddingPolySubalgebra U Ω j (α j) ih

/-- Theorem 5.2(iii): $(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathbb{C}[\Omega]]$ is stable
under multi-index partial derivatives $\partial^\alpha$, making it a differential
$\mathbb{C}$-subalgebra of $\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem egorovMultiDeriv_mem_distEmbeddingPolySubalgebra (Ω : Opens (EucSpace d))
    (α : Fin d → ℕ) {g : EgorovAlgebra U Ω} (hg : g ∈ distEmbeddingPolySubalgebra U Ω) :
    egorovMultiDeriv U α g ∈ distEmbeddingPolySubalgebra U Ω := by
  rw [egorovMultiDeriv_eq_foldr]
  exact egorovFoldr_mem_distEmbeddingPolySubalgebra U Ω α (List.finRange d) hg

/-- Theorem 5.2(iii): The $\mathbb{C}$-algebra
isomorphism between $\mathbb{C}[\Omega]$ and
$(\iota_\Omega \circ \mathcal{S}_\Omega)[\mathbb{C}[\Omega]] \subseteq
\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def polynomialEquivDistEmbeddingPolySubalgebra (Ω : Opens (EucSpace d)) :
    polynomialSubalgebra Ω ≃ₐ[ℂ] distEmbeddingPolySubalgebra U Ω :=
  Subalgebra.equivMapOfInjective (polynomialSubalgebra Ω) (sigmaEmbedding U Ω)
    (sigmaEmbedding_injective U Ω)

@[simp]
theorem polynomialEquivDistEmbeddingPolySubalgebra_apply (Ω : Opens (EucSpace d))
    (f : polynomialSubalgebra Ω) :
    (polynomialEquivDistEmbeddingPolySubalgebra U Ω f : EgorovAlgebra U Ω) =
      sigmaEmbedding U Ω f.1 := by rfl

/-! ### Section 5, Theorem 5.2(iv): Subsheaf Property and Support Equality -/

private theorem stdDistConv_restrictCLM {Ω₁ Ω₂ : Opens (EucSpace d)} (h : Ω₁ ≤ Ω₂)
    (T : 𝓓'(Ω₂, ℂ)) (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) {x : EucSpace d}
    (hx : MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω₁) :
    stdDistConv (Distribution.restrictCLM T : 𝓓'(Ω₁, ℂ)) ψ x = stdDistConv T ψ x := by
  have hx₂ : MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω₂ :=
    hx.mono_right h
  rw [stdDistConv_eq_complexPairing (Distribution.restrictCLM T : 𝓓'(Ω₁, ℂ)) ψ hx,
    stdDistConv_eq_complexPairing T ψ hx₂, Distribution.complexPairing_restrictCLM]
  congr 1; ext y; simp [h]

/-- Theorem 5.2(iv): The distribution embedding
$\iota_\Omega$ commutes with restriction maps along open inclusions $\Omega_1 \subseteq \Omega_2$.
-/
theorem egorovRestrict_distEmbedding [NeZero d] {Ω₁ Ω₂ : Opens (EucSpace d)} (h : Ω₁ ≤ Ω₂)
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (T : 𝓓'(Ω₂, ℂ)) :
    egorovRestrict U h (distEmbedding U Ω₂ Δ T) =
      distEmbedding U Ω₁ Δ (Distribution.restrictCLM T) := by
  apply egorovAlgebra_ext U; intro ξ
  rw [egorovEval_egorovRestrict, egorovEval_distEmbedding U Ω₂ hΔ,
    egorovEval_distEmbedding U Ω₁ hΔ]
  rcases ξ with ⟨ξ, hξ⟩
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ using Filter.Germ.inductionOn with | h x =>
    have hx4 := eventually_mem_stdInnerApproxSet_of_nearstandard U Ω₁ hΔ
      (by positivity : (0 : ℝ) < 4) hξ
    have hr := Filter.Germ.coe_lt.mp (deltaSupportRadius_pos U hΔ)
    rw [starDistConvEval_coe, starDistConvEval_coe, Filter.Germ.coe_eq]
    filter_upwards [hr, hx4] with i hri hxi4
    exact (stdDistConv_restrictCLM h T (ψ i)
      (mapsTo_reflect_of_mem_stdInnerApproxSet_four Ω₁ hri hxi4)).symm

/-- Theorem 5.2(iv): The family
{$\iota_\Omega[\mathcal{D}'(\Omega)]$}$_{\Omega \in \mathcal{T}^d}$ is a subsheaf of
{$\widehat{{}^*\mathcal{E}}(\Omega)$}$_{\Omega \in \mathcal{T}^d}$. -/
theorem mem_range_distEmbedding_of_openCover [NeZero d] {Ω : Opens (EucSpace d)}
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    {ι : Type*} (V : ι → Opens (EucSpace d)) (hV : ∀ a, V a ≤ Ω)
    (hcov : (Ω : Set (EucSpace d)) ⊆ ⋃ a, (V a : Set (EucSpace d))) {g : EgorovAlgebra U Ω}
    (hg : ∀ a, egorovRestrict U (hV a) g ∈ Set.range (distEmbedding U (V a) Δ)) :
    g ∈ Set.range (distEmbedding U Ω Δ) := by
  choose T hT using hg
  have hsupr : (⨆ a, V a : Opens (EucSpace d)) = Ω := by
    ext x; simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe]
    exact ⟨fun ⟨a, hxa⟩ ↦ hV a hxa, fun hx ↦ Set.mem_iUnion.mp (hcov hx)⟩
  have hcompat : ∀ a b (φ : 𝓓(V a ⊓ V b, ℝ)),
      T a (TestFunction.monoCLM ℝ φ) = T b (TestFunction.monoCLM ℝ φ) := fun a b φ ↦ by
    have heq_emb :
        distEmbedding U (V a ⊓ V b) Δ (Distribution.restrictCLM (T a)) =
        distEmbedding U (V a ⊓ V b) Δ (Distribution.restrictCLM (T b)) := by
      rw [← egorovRestrict_distEmbedding U (inf_le_left : V a ⊓ V b ≤ V a) hΔ,
        ← egorovRestrict_distEmbedding U (inf_le_right : V a ⊓ V b ≤ V b) hΔ,
        hT a, hT b, egorovRestrict_comp, egorovRestrict_comp]
    have hrest := distEmbedding_injective U (V a ⊓ V b) hΔ heq_emb
    simpa only [Distribution.restrictCLM_apply] using
      congr_arg (fun S : 𝓓'(V a ⊓ V b, ℂ) ↦ S φ) hrest
  rcases Distribution.existsUnique_gluing (T := T) hsupr hcompat with ⟨S, hS, _⟩
  let S' : 𝓓'(Ω, ℂ) := S
  refine ⟨S', egorov_eq_of_openCover U V hV hcov fun a ↦ ?_⟩
  have hSa : (Distribution.restrictCLM S' : 𝓓'(V a, ℂ)) = T a := by
    ext φ; rw [Distribution.restrictCLM_apply]
    exact congr_arg (fun L : 𝓓(V a, ℝ) →L[ℝ] ℂ ↦ L φ) (hS a)
  rw [egorovRestrict_distEmbedding U (hV a) hΔ, hSa, hT a]

theorem restrictCLM_eq_zero_iff_isVanishingOn {Ω : Opens (EucSpace d)} (T : 𝓓'(Ω, ℂ))
    {O : Opens (EucSpace d)} (hO : O ≤ Ω) :
    (Distribution.restrictCLM T : 𝓓'(O, ℂ)) = 0 ↔
      Distribution.IsVanishingOn T (O : Set (EucSpace d)) := by
  constructor
  · intro hzero u hu
    let φ : 𝓓(O, ℝ) := ⟨u, u.contDiff, u.hasCompactSupport, hu⟩
    have hmono : (TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) = u := by ext x; simp [φ, hO]
    rw [← hmono, ← Distribution.restrictCLM_apply T φ, hzero, zero_apply]
  · intro hvan; ext φ
    rw [Distribution.restrictCLM_apply, zero_apply]
    refine hvan (TestFunction.monoCLM ℝ φ) ?_
    have hsub : tsupport (TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) ⊆ tsupport φ := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
      by_contra hnot; apply hx
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [hO, h0]
    exact hsub.trans φ.tsupport_subset

theorem egorovVanishesOn_distEmbedding_iff [NeZero d] {Ω : Opens (EucSpace d)}
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (T : 𝓓'(Ω, ℂ)) (O : Opens (EucSpace d)) (hO : O ≤ Ω) :
    EgorovVanishesOn U (distEmbedding U Ω Δ T) O hO ↔
      Distribution.IsVanishingOn T (O : Set (EucSpace d)) := by
  rw [egorovVanishesOn_iff, egorovRestrict_distEmbedding U hO hΔ,
    ← map_zero (distEmbedding U O Δ), (distEmbedding_injective U O hΔ).eq_iff,
    restrictCLM_eq_zero_iff_isVanishingOn T hO]

/-- Theorem 5.2(iv): For every distribution
$T \in \mathcal{D}'(\Omega)$, $\mathrm{supp}(\iota_\Omega(T))$ equals the relative support
$\Omega \cap \mathrm{supp}(T)$ in $\Omega$. -/
theorem egorovSupport_distEmbedding [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (T : 𝓓'(Ω, ℂ)) :
    egorovSupport U (distEmbedding U Ω Δ T) =
      (Ω : Set (EucSpace d)) ∩ Distribution.dsupport T := by
  ext x
  simp only [egorovSupport_def, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, SetLike.mem_coe,
    egorovVanishesOn_distEmbedding_iff U hΔ]
  refine and_congr_right fun hxΩ ↦ ?_
  rw [← not_iff_not, not_not, Distribution.notMem_dsupport_iff]
  constructor
  · rintro ⟨O, _, hvan, hxO⟩; exact ⟨O, hvan, O.isOpen, hxO⟩
  · rintro ⟨s, hvan, hs_open, hxs⟩
    let O : Opens (EucSpace d) := ⟨s ∩ Ω, hs_open.inter Ω.isOpen⟩
    exact ⟨O, Set.inter_subset_right, hvan.mono Set.inter_subset_left, ⟨hxs, hxΩ⟩⟩

/-- Theorem 5.2(iv): When $\mathrm{supp}(T) \subseteq
\Omega$, $\mathrm{supp}(\iota_\Omega(T)) = \mathrm{supp}(T)$. -/
theorem egorovSupport_distEmbedding_of_dsupport_subset [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (T : 𝓓'(Ω, ℂ)) (hsupp : Distribution.dsupport T ⊆ Ω) :
    egorovSupport U (distEmbedding U Ω Δ T) = Distribution.dsupport T := by
  rw [egorovSupport_distEmbedding U Ω hΔ T, Set.inter_eq_right.mpr hsupp]

/-! ### Section 5, Theorem 5.2(v): Pointwise Extension of Continuous and Smooth Functions -/

/-- Theorem 5.2(v): For every continuous function
$f \in \mathcal{C}(\Omega)$ and every standard point $x \in \Omega$,
$(\iota_\Omega \circ \mathcal{S}_\Omega)(f)(x) = f(x)$. -/
theorem egorovEval_distEmbedding_schwartzCont_standard [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (f : C(Ω, ℂ)) (x : Ω) :
    egorovEval U (distEmbedding U Ω Δ (schwartzEmbeddingCont Ω f))
        ⟨(x.1 : StarEuc U d), const_mem_nearstandardSet U x.2⟩ =
      (f x : StarComplex U) := by
  rcases Metric.isOpen_iff.mp Ω.isOpen x.1 x.2 with ⟨δ, hδ, hball⟩
  let b : ContDiffBump x.1 := ⟨δ / 3, 2 * δ / 3, by positivity, by linarith⟩
  have hb_supp : tsupport (b : EucSpace d → ℝ) ⊆ Ω := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change 2 * δ / 3 < δ; linarith)).trans hball
  have hF_cont : Continuous
      (fun y : EucSpace d ↦ (b y : ℂ) * Function.extend Subtype.val f 0 y) := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ tsupport (b : EucSpace d → ℝ)
    · exact (Complex.ofRealCLM.continuous.comp b.continuous).continuousAt.mul
        ((continuousOn_extend_cont f).continuousAt (Ω.isOpen.mem_nhds (hb_supp hy)))
    · refine (continuousAt_const : ContinuousAt (fun _ : EucSpace d ↦ (0 : ℂ)) y)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (b : EucSpace d → ℝ)).isOpen_compl.mem_nhds hy] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  let F : C(EucSpace d, ℂ) := ⟨fun y ↦ (b y : ℂ) * Function.extend Subtype.val f 0 y, hF_cont⟩
  have hFx : F x.1 = f x := by
    change (b x.1 : ℂ) * Function.extend Subtype.val f 0 x.1 = f x
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
      Complex.ofReal_one, one_mul, Subtype.val_injective.extend_apply f 0 x]
  rw [egorovEval_distEmbedding U Ω hΔ, ← hFx,
    ← starSmoothEval_starConvContinuous_standard U hΔ F x.1]
  dsimp only
  have hx_coe : (x.1 : StarEuc U d) = ((fun _ : I ↦ x.1) : StarEuc U d) := rfl
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
    have hr := eventually_stdSupportRadius_lt U hΔ (c := δ / 3) (by positivity)
    rw [hx_coe, starDistConvEval_coe, starConvContinuous_coe, starSmoothEval_coe,
      Filter.Germ.coe_eq]
    filter_upwards [hr] with i ⟨hr₀, hrδ⟩
    have hmaps : MapsTo (· + x.1) (tsupport (reflectTestFunction (ψ i) : EucSpace d → ℂ)) Ω := by
      intro z hz
      have hz_norm := norm_le_stdSupportRadius_of_mem_tsupport_reflect hz
      refine hball ?_; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; linarith
    rw [schwartzEmbeddingCont_def,
      stdDistConv_schwartzEmbedding (locallyIntegrableOn_extend_cont f) (ψ i) hmaps,
      SmoothMap.extend_apply_of_mem _ (trivial : x.1 ∈ (⊤ : Opens (EucSpace d))),
      stdConvContinuous_apply]
    congr 1; ext y
    by_cases hψy : ψ i (x.1 - y) = 0
    · simp [hψy]
    · have hy_dist : dist y x.1 ≤ δ / 3 := by
        rw [dist_comm, dist_eq_norm]; exact (norm_le_stdSupportRadius hψy).trans hrδ.le
      have hby : b y = 1 := b.one_of_mem_closedBall hy_dist
      simp [F, hby]

/-- Theorem 5.2(v): For every smooth function
$f \in \mathcal{E}(\Omega)$, every multi-index $\alpha \in \mathbb{N}_0^d$, and every standard
point $x \in \Omega$,
$\partial^\alpha(\iota_\Omega \circ \mathcal{S}_\Omega)(f)(x) = \partial^\alpha f(x)$. -/
theorem egorovEval_multiDeriv_distEmbedding_schwartzSmooth_standard [NeZero d]
    (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (f : SmoothMap Ω ℂ) (α : Fin d → ℕ) (x : Ω) :
    egorovEval U (egorovMultiDeriv U α (distEmbedding U Ω Δ (schwartzEmbeddingSmooth Ω f)))
        ⟨(x.1 : StarEuc U d), const_mem_nearstandardSet U x.2⟩ =
      (smoothMultiDeriv α f x : StarComplex U) := by
  rw [egorovMultiDeriv_distEmbedding_schwartzSmooth U Ω hΔ α f]
  let g : C(Ω, ℂ) := ⟨smoothMultiDeriv α f, (smoothMultiDeriv α f).continuous⟩
  have hsch : schwartzEmbeddingSmooth Ω (smoothMultiDeriv α f) = schwartzEmbeddingCont Ω g := by
    rw [schwartzEmbeddingSmooth_def, schwartzEmbeddingCont_def, SmoothMap.extend_def]; rfl
  rw [hsch]
  exact egorovEval_distEmbedding_schwartzCont_standard U Ω hΔ g x

end Papers.arxiv_2403_07206
