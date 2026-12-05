module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.WeightedSpectrum
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Morse Index of Weighted and $p$-Rayleigh Quotients

Second-order Fréchet calculus, global Hessian quadratic forms, sphere tangent-hyperplane signature
invariance, and spectral Morse-index formulas for $(\mu,\nu)$-weighted $2$-Rayleigh and graph
$p$-Rayleigh quotients (`2 < p`) from Section 3 (`Main.tex:424-572, 1825-1856`, `arXiv:2405.07056`).

## Main declarations and source correspondence
- `hasFDerivAt_weightedRayleigh`, `contDiffAt_weightedRayleigh`, `contDiffAt_pRayleigh`,
  `hasFDerivAt_weightedRayleigh_of_eigenpair`, `hessianQuadraticForm_weightedRayleigh_eq`,
  `hessianQuadraticForm_pRayleigh_apply`, `hessianQuadraticForm_pRayleigh_eq`
  (`\eqref{increasing_directions_eq.1}`, `\eqref{eq_second_derivatives}`).
- `weightedTangentSubspace`, `isCompl_span_weightedTangentSubspace`,
  `radical_hessianQuadraticForm_weightedRayleigh`,
  `sigNeg_restrict_weightedTangentSubspace_weightedRayleigh`,
  `sigNeg_restrict_weightedTangentSubspace_pRayleigh` (`Main.tex:462-471`).
- `\label{Lemma_Morse_linear_case}` (`Main.tex:424-432, 1825-1856`):
  `morseIndex_weightedRayleigh_eq_count`, `morseIndex_neg_weightedRayleigh_eq_count`,
  `morseIndex_weightedRayleigh_of_minimal_index`, `morseIndex_weightedRayleigh_of_simple`, plus
  `exists_fin_four_nonminimal_index_morseIndex_ne` for non-minimal `k₀` when `m ≥ 2`.
- `\label{increasing_directions}` (`Main.tex:473-572`): `morseIndex_pRayleigh_eq_weightedRayleigh`,
  `morseIndex_neg_pRayleigh_eq_weightedRayleigh`, `morseIndex_pRayleigh_of_minimal_index`,
  `morseIndex_pRayleigh_of_simple`.
-/

public section
open SimpleGraph
open scoped Matrix Pointwise Topology

namespace Papers.arxiv_2405_07056

/-! ### 1. Hessian Quadratic Forms of Weighted and $p$-Rayleigh Quotients -/
section RayleighHessians
private lemma hessianQuadraticForm_div_of_critical {E : Type*} [NormedAddCommGroup E] [NormedSpace
    ℝ E] {A D : E → ℝ} {f : E} {lam : ℝ} (hA : ContDiffAt ℝ 2 A f) (hD : ContDiffAt ℝ 2 D f) (hDf :
    D f ≠ 0) (hlam : A f = lam * D f) (hcrit : fderiv ℝ A f = lam • fderiv ℝ D f) : HasFDerivAt
    (fun g ↦ A g / D g) (0 : E →L[ℝ] ℝ) f ∧ TauCeti.hessianQuadraticForm (fun g ↦ A g / D g) f = (D
    f)⁻¹ • (TauCeti.hessianQuadraticForm A f - lam • TauCeti.hessianQuadraticForm D f) := by
  let Φ : E → ℝ := fun g ↦ A g - lam * D g; let ψ : E → ℝ := fun g ↦ (D g)⁻¹
  have hΦ : ContDiffAt ℝ 2 Φ f := hA.sub (contDiffAt_const.mul hD)
  have hψ : ContDiffAt ℝ 2 ψ f := hD.inv hDf; have hΦf : Φ f = 0 := by dsimp [Φ]; linarith
  have hdΦ : HasFDerivAt Φ (0 : E →L[ℝ] ℝ) f := by
    have h1 := (hA.differentiableAt (by norm_num)).hasFDerivAt.sub
      ((hD.differentiableAt (by norm_num)).hasFDerivAt.const_mul lam); rwa [hcrit, sub_self] at h1
  have hdψ : HasFDerivAt ψ (fderiv ℝ ψ f) f := (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have hdiv_eq : (fun g ↦ A g / D g) =ᶠ[𝓝 f] ((fun _ ↦ lam) + fun g ↦ ψ g * Φ g) := by
    filter_upwards [hD.continuousAt.eventually_ne hDf] with g hg; dsimp [Φ, ψ]; field_simp; ring
  have hcrit_div : HasFDerivAt (fun g ↦ A g / D g) (0 : E →L[ℝ] ℝ) f := by
    simpa [hΦf] using ((hasFDerivAt_const lam f).add (hdψ.fun_mul hdΦ)).congr_of_eventuallyEq
      hdiv_eq
  have hfd_eq : fderiv ℝ (fun g ↦ A g / D g) =ᶠ[𝓝 f] fun g ↦ ψ g • fderiv ℝ Φ g +
      Φ g • fderiv ℝ ψ g := hdiv_eq.fderiv.trans <| by
    filter_upwards [hψ.eventually (by simp), hΦ.eventually (by simp)] with g hgψ hgΦ
    simpa using ((hasFDerivAt_const lam g).add ((hgψ.differentiableAt (by
      norm_num)).hasFDerivAt.fun_mul (hgΦ.differentiableAt (by norm_num)).hasFDerivAt)).fderiv
  have hd2Φ := ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd2ψ := ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℝ (fun g ↦ A g / D g)) ((D f)⁻¹ • fderiv ℝ (fderiv ℝ Φ) f) f := by
    have hsum := (hdψ.smul hd2Φ).add (hdΦ.smul hd2ψ)
    rw [hdΦ.fderiv, hΦf, ContinuousLinearMap.smulRight_zero, zero_smul,
      ContinuousLinearMap.zero_smulRight, add_zero, add_zero, add_zero] at hsum
    exact hsum.congr_of_eventuallyEq hfd_eq
  have hΦ_hess : TauCeti.hessianQuadraticForm Φ f = TauCeti.hessianQuadraticForm A f -
      lam • TauCeti.hessianQuadraticForm D f := by
    rw [show Φ = A + (-lam) • D by ext g; simp [Φ, sub_eq_add_neg],
      TauCeti.hessianQuadraticForm_add (g := (-lam) • D) hA (hD.const_smul (-lam)),
      TauCeti.hessianQuadraticForm_smul, neg_smul, sub_eq_add_neg]
  refine ⟨hcrit_div, ?_⟩; rw [← hΦ_hess]; ext ξ
  simp [TauCeti.hessianQuadraticForm_apply, hd2.fderiv]
private lemma symmBilin_calc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : LinearMap.BilinForm ℝ E} (hM : M.IsSymm) {q : E → ℝ} (hq : ∀ x, M
    x x = q x) : ContDiff ℝ 2 q ∧ (∀ g : E, HasFDerivAt q ((2 : ℝ) •
    LinearMap.toContinuousLinearMap (M g)) g) ∧ ∀ f ξ : E, TauCeti.hessianQuadraticForm q f ξ = 2 *
    q ξ := by
  rw [← funext hq]; let Bc : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp M)
  have hBc : ∀ x y : E, Bc x y = M x y := fun _ _ ↦ rfl
  let diag : E →L[ℝ] E × E := (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
  have hfderiv : ∀ g : E, HasFDerivAt (fun x ↦ M x x)
      ((2 : ℝ) • LinearMap.toContinuousLinearMap (M g)) g := fun g ↦ by
    refine ((Bc.isBoundedBilinearMap.hasFDerivAt (diag g)).comp g
      (diag.hasFDerivAt (x := g))).congr_fderiv ?_; ext ξ
    simp only [ContinuousLinearMap.comp_apply, diag, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', smul_eq_mul, hBc, hM.eq ξ g]; ring
  refine ⟨Bc.isBoundedBilinearMap.contDiff.comp diag.contDiff, hfderiv, fun f ξ ↦ ?_⟩
  have hfd_eq : fderiv ℝ (fun x ↦ M x x) = ⇑((2 : ℝ) • Bc) := funext fun g ↦ (hfderiv g).fderiv
  rw [TauCeti.hessianQuadraticForm_apply, hfd_eq, ((2 : ℝ) • Bc).fderiv]; simp [hBc]
private lemma hasDerivAt_signedPow_sub_one {p : ℝ} (hp : 2 < p) (t : ℝ) : HasDerivAt
    (WeightedGraph.signedPow (p - 1)) ((p - 1) * |t| ^ (p - 2)) t := by
  by_cases ht : t = 0
  · subst ht; rw [abs_zero, Real.zero_rpow (by linarith), mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have htend : Filter.Tendsto (fun h : ℝ ↦ |h| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [ContinuousAt, Real.zero_rpow (by linarith : p - 2 ≠ 0)] using
        ((continuous_abs.rpow_const fun _ : ℝ ↦ Or.inr (by linarith : 0 ≤ p - 2)).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_; filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh; simp only [WeightedGraph.signedPow_def, show p - 1 - 1 = p - 2 by ring,
      smul_eq_mul, zero_add, abs_zero, mul_zero, sub_zero]; field_simp [hh0]
  · have hsq : ∀ x : ℝ, |x| ^ (p - 2) = (x ^ 2) ^ ((p - 2) / 2) := fun x ↦ by
      rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg x)]; ring_nf
    rw [show WeightedGraph.signedPow (p - 1) = fun x ↦ (x ^ 2) ^ ((p - 2) / 2) * x from funext
      fun x ↦ by rw [WeightedGraph.signedPow_def, show p - 1 - 1 = p - 2 by ring, hsq]]
    refine (((hasDerivAt_pow 2 t).rpow_const (p := (p - 2) / 2) (Or.inl
      (sq_pos_of_ne_zero ht).ne')).mul (hasDerivAt_id' t)).congr_deriv ?_
    rw [hsq]; have hpow := Real.rpow_add_one (sq_pos_of_ne_zero ht).ne' ((p - 2) / 2 - 1)
    rw [sub_add_cancel] at hpow; linear_combination -(p - 2) * hpow
private lemma hasDerivAt_abs_rpow_signedPow {p : ℝ} (hp : 1 < p) (t : ℝ) : HasDerivAt (fun x : ℝ ↦
    |x| ^ p) (p * WeightedGraph.signedPow (p - 1) t) t := by
  have h := hasDerivAt_abs_rpow t hp
  rwa [show p * |t| ^ (p - 2) * t = p * WeightedGraph.signedPow (p - 1) t by
    rw [WeightedGraph.signedPow_def]; ring_nf] at h
private lemma contDiff_abs_rpow_two {p : ℝ} (hp : 2 < p) : ContDiff ℝ 2 (fun t : ℝ ↦ |t| ^ p) := by
  have hd1 := fun t ↦ hasDerivAt_abs_rpow_signedPow (by linarith : 1 < p) t
  have hd2 := fun t ↦ (hasDerivAt_signedPow_sub_one hp t).const_mul p
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hd1 t).differentiableAt, by simp, ?_⟩
  rw [funext fun t ↦ (hd1 t).deriv, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hd2 t).differentiableAt, ?_⟩; rw [funext fun t ↦ (hd2 t).deriv]
  exact continuous_const.mul (continuous_const.mul
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)))
private lemma hessianQuadraticForm_abs_rpow {p : ℝ} (hp : 2 < p) (t v : ℝ) :
    TauCeti.hessianQuadraticForm (fun x : ℝ ↦ |x| ^ p) t v =
      p * (p - 1) * |t| ^ (p - 2) * v ^ 2 := by
  have hfd1 : fderiv ℝ (fun x : ℝ ↦ |x| ^ p) = fun x ↦ (p * WeightedGraph.signedPow (p - 1) x) •
      ContinuousLinearMap.id ℝ ℝ := by
    ext x; rw [(hasDerivAt_abs_rpow_signedPow (by linarith) x).hasFDerivAt.fderiv]; simp [mul_comm]
  have hd2 := ((hasDerivAt_signedPow_sub_one hp t).const_mul p).hasFDerivAt.smul_const
    (ContinuousLinearMap.id ℝ ℝ)
  rw [TauCeti.hessianQuadraticForm_apply, hfd1, hd2.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
private lemma hessianQuadraticForm_sum_abs_rpow {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ
    E] [Fintype ι] (L : ι → E →L[ℝ] ℝ) {p : ℝ} (hp : 2 < p) (f ξ : E) :
    TauCeti.hessianQuadraticForm (fun g : E ↦ ∑ i : ι, |L i g| ^ p) f ξ = ∑ i : ι, p * (p - 1) * |L
    i f| ^ (p - 2) * (L i ξ) ^ 2 := by
  classical
  have hterm : ∀ i : ι, ContDiff ℝ 2 (fun g : E ↦ |L i g| ^ p) :=
    fun i ↦ (contDiff_abs_rpow_two hp).comp (L i).contDiff
  refine (?_ : ∀ s : Finset ι, TauCeti.hessianQuadraticForm (fun g ↦ ∑ i ∈ s, |L i g| ^ p) f ξ =
    ∑ i ∈ s, p * (p - 1) * |L i f| ^ (p - 2) * (L i ξ) ^ 2) Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [TauCeti.hessianQuadraticForm_apply]
  | @insert a s ha ih =>
    rw [show (fun g : E ↦ ∑ i ∈ insert a s, |L i g| ^ p) = (fun g : E ↦ |L a g| ^ p) +
        (fun g : E ↦ ∑ i ∈ s, |L i g| ^ p) by ext g; simp [Finset.sum_insert ha],
      TauCeti.hessianQuadraticForm_add (hterm a).contDiffAt
        (ContDiff.sum fun i _ ↦ hterm i).contDiffAt, add_apply, ih, Finset.sum_insert ha]
    have hcomp := ContinuousLinearMap.hessianQuadraticForm_comp (L a) (f := fun t : ℝ ↦ |t| ^ p)
      (b := f) (contDiff_abs_rpow_two hp).contDiffAt
    change TauCeti.hessianQuadraticForm ((fun t : ℝ ↦ |t| ^ p) ∘ L a) f ξ + _ = _
    rw [hcomp, QuadraticMap.comp_apply, ContinuousLinearMap.coe_coe,
      hessianQuadraticForm_abs_rpow hp]
private noncomputable def extendCoordCLM' {V : Type*} (B : Set V) (v : V) :
    (InternalNode B → ℝ) →L[ℝ] ℝ := by
  classical exact if h : v ∈ B then 0 else
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨v, h⟩
private noncomputable def edgeSignedCLM {V : Type*} (G : SimpleGraph V) (B : Set V)
    (ω : V → V → ℝ) (e : G.edgeSet) : (InternalNode B → ℝ) →L[ℝ] ℝ :=
  ((ω e.1.out.1 e.1.out.2 + ω e.1.out.2 e.1.out.1) / 2) •
    (extendCoordCLM' B e.1.out.2 - extendCoordCLM' B e.1.out.1)
private lemma abs_edgeSignedCLM_apply {V : Type*} (G : SimpleGraph V) (B : Set V) (ω : V → V → ℝ)
    (e : G.edgeSet) (g : InternalNode B → ℝ) :
    |edgeSignedCLM G B ω e g| = edgeGradAbs G B ω g e := by
  have hext : ∀ v, extendCoordCLM' B v g = extendZero B g v := fun v ↦ by
    classical dsimp [extendCoordCLM']; split_ifs with hv <;> simp [hv]
  conv_rhs => rw [edgeGradAbs_def, ← Sym2.mk_fst_out_snd_out e.1]
  simp [edgeSignedCLM, Sym2.lift_mk, hext]
section ExplicitGraphNorms
variable {V : Type*} [Fintype V]
/-- For `2 < p`, `nodeLpNormPow B p` is `C^2` on `InternalNode B → ℝ`. -/
theorem contDiff_nodeLpNormPow (B : Set V) [Fintype (InternalNode B)] {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 2 (nodeLpNormPow B p) := by
  let L := fun u : InternalNode B ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) u
  rw [show nodeLpNormPow B p = fun g ↦ ∑ u, |L u g| ^ p by ext g; simp [L, nodeLpNormPow_eq_sum]]
  exact ContDiff.sum fun u _ ↦ (contDiff_abs_rpow_two hp).comp (L u).contDiff
/-- Hessian quadratic form of `nodeLpNormPow B p` (`2 < p`) in terms of `inducedNodeWeight`. -/
theorem hessianQuadraticForm_nodeLpNormPow (B : Set V) [Fintype (InternalNode B)] {p : ℝ} (hp : 2 <
    p) (f ξ : InternalNode B → ℝ) : TauCeti.hessianQuadraticForm (nodeLpNormPow B p) f ξ = p * (p -
    1) * weightedNodeNormSq B (inducedNodeWeight B p f) ξ := by
  let L := fun u : InternalNode B ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) u
  rw [show nodeLpNormPow B p = fun g ↦ ∑ u, |L u g| ^ p by ext g; simp [L, nodeLpNormPow_eq_sum],
    hessianQuadraticForm_sum_abs_rpow L hp f ξ, weightedNodeNormSq_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [L, inducedNodeWeight_def]; ring
variable (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V)
/-- Explicit Fréchet derivative of `weightedRayleigh G B ω μ ν` away from `{g | weightedNodeNormSq B
ν g = 0}` (`\eqref{increasing_directions_eq.1}`). -/
theorem hasFDerivAt_weightedRayleigh (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ)
    {g : InternalNode B → ℝ} (hg : weightedNodeNormSq B ν g ≠ 0) : HasFDerivAt (weightedRayleigh G B
    ω μ ν) ((weightedNodeNormSq B ν g)⁻¹ • ((2 : ℝ) • LinearMap.toContinuousLinearMap
    (weightedGradBilin G B ω μ g) - weightedRayleigh G B ω μ ν g • ((2 : ℝ) •
    LinearMap.toContinuousLinearMap (weightedNodeBilin B ν g)))) g := by
  classical
  have hG := symmBilin_calc (weightedGradBilin_isSymm G B ω μ) (weightedGradBilin_self G B ω μ)
  have hN := symmBilin_calc (weightedNodeBilin_isSymm B ν) (weightedNodeBilin_self B ν)
  have hprod := (hG.2.1 g).fun_mul ((hasDerivAt_inv hg).comp_hasFDerivAt g (hN.2.1 g))
  rw [show (fun x ↦ weightedGradNormSq G B ω μ x * ((fun y ↦ y⁻¹) ∘ weightedNodeNormSq B ν) x) =
    weightedRayleigh G B ω μ ν by ext x; simp [weightedRayleigh_def, div_eq_mul_inv]] at hprod
  refine hprod.congr_fderiv ?_; ext ξ; simp only [add_apply, smul_apply, sub_apply,
    Function.comp_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul, weightedRayleigh_def]
  field_simp [hg]; ring
variable [Fintype (InternalNode B)]
/-- `weightedRayleigh G B ω μ ν` is `C^2` at any `f` with `weightedNodeNormSq B ν f ≠ 0`. -/
theorem contDiffAt_weightedRayleigh (ω : V → V → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) {f
    : InternalNode B → ℝ} (hn : weightedNodeNormSq B ν f ≠ 0) : ContDiffAt ℝ 2 (weightedRayleigh G B
    ω μ ν) f := by
  rw [funext (weightedRayleigh_def G B ω μ ν)]
  exact (symmBilin_calc (weightedGradBilin_isSymm G B ω μ)
    (weightedGradBilin_self G B ω μ)).1.contDiffAt.div
    (symmBilin_calc (weightedNodeBilin_isSymm B ν) (weightedNodeBilin_self B ν)).1.contDiffAt hn
/-- For `2 < p`, `gradLpNormPow G B ω p` is `C^2` on `InternalNode B → ℝ`. -/
theorem contDiff_gradLpNormPow (ω : V → V → ℝ) {p : ℝ} (hp : 2 < p) : ContDiff ℝ 2 (gradLpNormPow G
    B ω p) := by
  rw [show gradLpNormPow G B ω p = fun g ↦ ∑ e : G.edgeSet, |edgeSignedCLM G B ω e g| ^ p by
    ext g; simp [gradLpNormPow_def, abs_edgeSignedCLM_apply]]
  exact ContDiff.sum fun e _ ↦ (contDiff_abs_rpow_two hp).comp (edgeSignedCLM G B ω e).contDiff
/-- For `2 < p`, `pRayleigh G B ω p` is `C^2` at every `f ≠ 0`. -/
theorem contDiffAt_pRayleigh (ω : V → V → ℝ) {p : ℝ} (hp : 2 < p) {f : InternalNode B → ℝ} (hf : f ≠
    0) : ContDiffAt ℝ 2 (pRayleigh G B ω p) f := by
  rw [funext (pRayleigh_def G B ω p)]
  exact (contDiff_gradLpNormPow G B ω hp).contDiffAt.div (contDiff_nodeLpNormPow B hp).contDiffAt
    ((nodeLpNormPow_pos_iff (by linarith)).mpr hf).ne'
/-- Hessian quadratic form of `gradLpNormPow G B ω p` (`2 < p`) via `inducedEdgeMeasure`. -/
theorem hessianQuadraticForm_gradLpNormPow (ω : V → V → ℝ) {p : ℝ} (hp : 2 < p) (f ξ : InternalNode
    B → ℝ) : TauCeti.hessianQuadraticForm (gradLpNormPow G B ω p) f ξ = p * (p - 1) *
    weightedGradNormSq G B ω (inducedEdgeMeasure G B ω p f) ξ := by
  rw [show gradLpNormPow G B ω p = fun g ↦ ∑ e : G.edgeSet, |edgeSignedCLM G B ω e g| ^ p by
      ext g; simp [gradLpNormPow_def, abs_edgeSignedCLM_apply],
    hessianQuadraticForm_sum_abs_rpow _ hp f ξ, weightedGradNormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [← sq_abs (edgeSignedCLM G B ω e ξ), abs_edgeSignedCLM_apply, abs_edgeSignedCLM_apply,
      inducedEdgeMeasure_def]; ring
end ExplicitGraphNorms
section CriticalHessians
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V}
  {ω : V → V → ℝ}
private lemma pLaplacian_induced_eigenpair (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp0 : 0 < p) {lam :
    ℝ} {f : InternalNode B → ℝ} (hf : IsPLaplacianEigenpair G B ω p lam f) : IsNonnegEdgeMeasure G
    (inducedEdgeMeasure G B ω p f) ∧ IsNonnegNodeWeight B (inducedNodeWeight B p f) ∧
    IsWeightedLaplacianEigenpair G B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B p f) lam
    f ∧ 0 < weightedNodeNormSq B (inducedNodeWeight B p f) f := by
  obtain ⟨_, _, hμ, hν, hweig, rfl, rfl⟩ :=
    (isPLaplacianEigenpair_iff_constrained_weightedLaplacian G B hω p).mp hf
  exact ⟨hμ, hν, hweig, (weightedNodeNormSq_inducedNodeWeight B hp0 f).symm ▸
    (nodeLpNormPow_pos_iff hp0).mpr hf.ne_zero⟩
private lemma weightedRayleigh_critical [Fintype (InternalNode B)] (hω : ∀ x y, ω x y = ω y x) {μ :
    G.edgeSet → ℝ} {ν : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode B → ℝ} (hf :
    IsWeightedLaplacianEigenpair G B ω μ ν lam f) (hn : 0 < weightedNodeNormSq B ν f) : HasFDerivAt
    (weightedRayleigh G B ω μ ν) (0 : (InternalNode B → ℝ) →L[ℝ] ℝ) f ∧
    TauCeti.hessianQuadraticForm (weightedRayleigh G B ω μ ν) f = (weightedNodeNormSq B ν f)⁻¹ •
    (TauCeti.hessianQuadraticForm (weightedGradNormSq G B ω μ) f - lam •
    TauCeti.hessianQuadraticForm (weightedNodeNormSq B ν) f) := by
  have hG := symmBilin_calc (weightedGradBilin_isSymm G B ω μ) (weightedGradBilin_self G B ω μ)
  have hN := symmBilin_calc (weightedNodeBilin_isSymm B ν) (weightedNodeBilin_self B ν)
  have hcrit : fderiv ℝ (weightedGradNormSq G B ω μ) f =
      lam • fderiv ℝ (weightedNodeNormSq B ν) f := by
    rw [(hG.2.1 f).fderiv, (hN.2.1 f).fderiv]; ext ξ
    simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
    rw [weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω, show weightedLaplacian G B ω μ f
      = fun u ↦ lam * ν u * f u from funext hf.eq,
      dotProduct_mul_weight_eq, (weightedNodeBilin_isSymm B ν).eq ξ f]; ring
  have hlam := (div_eq_iff hn.ne').mp ((weightedRayleigh_def G B ω μ ν f).symm.trans
    (hf.weightedRayleigh_eq hω hn.ne'))
  have h := hessianQuadraticForm_div_of_critical hG.1.contDiffAt hN.1.contDiffAt hn.ne' hlam hcrit
  rwa [← funext (weightedRayleigh_def G B ω μ ν)] at h
/-- Every `(μ, ν)`-weighted Laplacian eigenfunction `f` (`0 < ‖f‖_{2,ν}^2`) is a critical point of
`weightedRayleigh G B ω μ ν` (`\eqref{increasing_directions_eq.1}`). -/
theorem hasFDerivAt_weightedRayleigh_of_eigenpair (hω : ∀ x y, ω x y = ω y x) {μ : G.edgeSet → ℝ}
    {ν : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode B → ℝ} (hf : IsWeightedLaplacianEigenpair G
    B ω μ ν lam f) (hn : 0 < weightedNodeNormSq B ν f) : HasFDerivAt (weightedRayleigh G B ω μ ν)
    (0 : (InternalNode B → ℝ) →L[ℝ] ℝ) f := by
  classical exact (weightedRayleigh_critical hω hf hn).1
variable [Fintype (InternalNode B)]
/-- Global Hessian quadratic form identity for `weightedRayleigh` at a `(μ, ν)`-weighted Laplacian
eigenpair `(lam, f)` (`\eqref{eq_second_derivatives}`). -/
theorem hessianQuadraticForm_weightedRayleigh_eq (hω : ∀ x y, ω x y = ω y x) {μ : G.edgeSet → ℝ} {ν
    : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode B → ℝ} (hf : IsWeightedLaplacianEigenpair G B
    ω μ ν lam f) (hn : 0 < weightedNodeNormSq B ν f) (ξ : InternalNode B → ℝ) :
    TauCeti.hessianQuadraticForm (weightedRayleigh G B ω μ ν) f ξ = (2 / weightedNodeNormSq B ν f) *
    (weightedGradNormSq G B ω μ ξ - lam * weightedNodeNormSq B ν ξ) := by
  rw [(weightedRayleigh_critical hω hf hn).2]; simp only [smul_apply, sub_apply, smul_eq_mul,
    (symmBilin_calc (weightedGradBilin_isSymm G B ω μ) (weightedGradBilin_self G B ω μ)).2.2,
    (symmBilin_calc (weightedNodeBilin_isSymm B ν) (weightedNodeBilin_self B ν)).2.2]; ring
/-- Explicit second variation of `pRayleigh` at a $p$-Laplacian eigenpair (`2 < p`,
`\eqref{eq_second_derivatives}`). -/
theorem hessianQuadraticForm_pRayleigh_apply (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 2 < p) {lam :
    ℝ} {f : InternalNode B → ℝ} (hf : IsPLaplacianEigenpair G B ω p lam f) (ξ : InternalNode B → ℝ)
    : TauCeti.hessianQuadraticForm (pRayleigh G B ω p) f ξ = (p * (p - 1) / nodeLpNormPow B p f) *
    (weightedGradNormSq G B ω (inducedEdgeMeasure G B ω p f) ξ - lam * weightedNodeNormSq B
    (inducedNodeWeight B p f) ξ) := by
  have hden : 0 < nodeLpNormPow B p f := (nodeLpNormPow_pos_iff (by linarith)).mpr hf.ne_zero
  have hlam := (div_eq_iff hden.ne').mp
    ((pRayleigh_def G B ω p f).symm.trans (hf.pRayleigh_eq hω (by linarith)))
  have hcrit : fderiv ℝ (gradLpNormPow G B ω p) f = lam • fderiv ℝ (nodeLpNormPow B p) f := by
    rw [(hasFDerivAt_gradLpNormPow G B hω (by linarith) f).fderiv,
      (hasFDerivAt_nodeLpNormPow B (by linarith) f).fderiv]; ext η
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hf.eq u]; ring
  have hQ := (hessianQuadraticForm_div_of_critical (contDiff_gradLpNormPow G B ω hp).contDiffAt
    (contDiff_nodeLpNormPow B hp).contDiffAt hden.ne' hlam hcrit).2
  rw [← funext (pRayleigh_def G B ω p)] at hQ
  simp only [hQ, smul_apply, sub_apply, smul_eq_mul, hessianQuadraticForm_gradLpNormPow G B ω hp,
    hessianQuadraticForm_nodeLpNormPow B hp]; ring
/-- Exact Hessian proportionality identity between `pRayleigh` and the induced weighted Rayleigh
quotient (`2 < p`, `\eqref{eq_second_derivatives}`). -/
theorem hessianQuadraticForm_pRayleigh_eq (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp : 2 < p) {lam : ℝ}
    {f : InternalNode B → ℝ} (hf : IsPLaplacianEigenpair G B ω p lam f) :
    TauCeti.hessianQuadraticForm (pRayleigh G B ω p) f = ((p * (p - 1)) / 2) •
    TauCeti.hessianQuadraticForm (weightedRayleigh G B ω (inducedEdgeMeasure G B ω p f)
    (inducedNodeWeight B p f)) f := by
  obtain ⟨_, _, hweig, hn⟩ := pLaplacian_induced_eigenpair hω (by linarith) hf
  ext ξ; rw [smul_apply, smul_eq_mul, hessianQuadraticForm_pRayleigh_apply hω hp hf ξ,
    hessianQuadraticForm_weightedRayleigh_eq hω hweig hn ξ,
    weightedNodeNormSq_inducedNodeWeight B (by linarith) f]; ring
end CriticalHessians
end RayleighHessians

/-! ### 2. Sphere Tangent Hyperplanes and Restricted Signature Agreement -/
section TangentSubspace
private lemma sigNeg_restrict_eq_of_isCompl_le_radical {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (Q : QuadraticForm ℝ E) {R T : Submodule ℝ E} (hRT : IsCompl R T) (hR :
    R ≤ Q.radical) : sigNeg (Q.restrict T) = sigNeg Q := by
  have hequiv : (Q.restrict T).Equivalent (Q.lift R hR) :=
    ⟨{ (R.quotientEquivOfIsCompl T hRT).symm with
        map_app' := fun t ↦ by
          change (Q.lift R hR) ((R.quotientEquivOfIsCompl T hRT).symm t) = (Q.restrict T) t
          rw [Submodule.quotientEquivOfIsCompl_symm_apply, QuadraticMap.lift_mk,
            QuadraticMap.restrict_apply] }⟩
  exact hequiv.sigNeg_eq.trans (QuadraticForm.sigNeg_lift Q R hR)
private lemma sigNeg_restrict_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : QuadraticForm ℝ E} {T : Submodule ℝ E} {c : ℝ} (hc : 0 < c)
    (h : sigNeg (Q.restrict T) = sigNeg Q) : sigNeg ((c • Q).restrict T) = sigNeg (c • Q) := by
  rw [show (c • Q).restrict T = c • Q.restrict T by ext; rfl, QuadraticForm.sigNeg_smul_of_pos _ hc,
    QuadraticForm.sigNeg_smul_of_pos _ hc, h]
variable {V : Type*} [Fintype V]
/-- Tangent hyperplane `T_f(S_{2,ν}) = {ξ | ⟨ν ⊙ f, ξ⟩ = 0}` (`Main.tex:462-466`). -/
noncomputable def weightedTangentSubspace (B : Set V) (ν f : InternalNode B → ℝ) :
    Submodule ℝ (InternalNode B → ℝ) := LinearMap.ker (weightedNodeBilin B ν f)
lemma weightedTangentSubspace_def (B : Set V) (ν f : InternalNode B → ℝ) :
    weightedTangentSubspace B ν f = LinearMap.ker (weightedNodeBilin B ν f) := by rfl
@[simp, grind =] lemma mem_weightedTangentSubspace_iff (B : Set V) (ν f ξ : InternalNode B → ℝ) :
    ξ ∈ weightedTangentSubspace B ν f ↔ weightedNodeBilin B ν f ξ = 0 := by rfl
/-- Equality of sphere tangent hyperplanes `T_f(S_p) = T_f(S_{2,ν_f})` (`Main.tex:462-466`). -/
theorem mem_weightedTangentSubspace_inducedNodeWeight_iff (B : Set V) [Fintype (InternalNode B)] (p
    : ℝ) (f ξ : InternalNode B → ℝ) : ξ ∈ weightedTangentSubspace B (inducedNodeWeight B p f) f ↔
    (fun u ↦ WeightedGraph.signedPow (p - 1) (f u)) ⬝ᵥ ξ = 0 := by
  rw [mem_weightedTangentSubspace_iff, weightedNodeBilin_eq_sum, dotProduct]
  exact Eq.congr_left (Finset.sum_congr rfl fun u _ ↦ by
    rw [inducedNodeWeight_def, WeightedGraph.signedPow_def, show p - 1 - 1 = p - 2 by ring])
/-- Direct-sum splitting `(ℝ ∙ f) ⊕ T_f(S_{2,ν}) = InternalNode B → ℝ` (`0 < ‖f‖_{2,ν}^2`). -/
theorem isCompl_span_weightedTangentSubspace {B : Set V} {ν f : InternalNode B → ℝ} (hn : 0 <
    weightedNodeNormSq B ν f) : IsCompl (Submodule.span ℝ ({f} : Set (InternalNode B → ℝ)))
    (weightedTangentSubspace B ν f) := by
  have hself := weightedNodeBilin_self B ν f
  refine ⟨Submodule.disjoint_def.mpr fun x hxf hxt ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun ξ _ ↦ ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxf
    rw [mem_weightedTangentSubspace_iff, map_smul, smul_eq_mul, hself] at hxt
    rw [(mul_eq_zero.mp hxt).resolve_right hn.ne', zero_smul]
  · let c : ℝ := weightedNodeBilin B ν f ξ / weightedNodeNormSq B ν f
    have h2 : ξ - c • f ∈ weightedTangentSubspace B ν f := by
      rw [mem_weightedTangentSubspace_iff, map_sub, map_smul, smul_eq_mul, hself,
        div_mul_cancel₀ _ hn.ne', sub_self]
    simpa using Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self f))
      h2
private lemma ker_pencilDiff_eq_weightedEigenspace {G : SimpleGraph V} [DecidableRel G.Adj] {B :
    Set V} {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ)
    (lam : ℝ) : LinearMap.ker (weightedGradBilin G B ω μ - lam • weightedNodeBilin B ν) =
    weightedEigenspace G B ω μ ν lam := by
  classical
  ext x; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, smul_eq_mul, mem_weightedEigenspace_iff]
  have hdot : ∀ y, weightedGradBilin G B ω μ x y - lam * weightedNodeBilin B ν x y =
      y ⬝ᵥ (weightedLaplacian G B ω μ x - fun u ↦ lam * ν u * x u) := fun y ↦ by
    rw [dotProduct_sub, weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
      dotProduct_mul_weight_eq, (weightedNodeBilin_isSymm B ν).eq y x]
  simp_rw [hdot]; refine ⟨fun h u ↦ ?_, fun h y ↦ ?_⟩
  · have hu := h (Pi.single u 1)
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.sub_apply] at hu; exact sub_eq_zero.mp hu
  · simp [show (weightedLaplacian G B ω μ x - fun u ↦ lam * ν u * x u) = 0 from
      funext fun u ↦ sub_eq_zero.mpr (h u)]
section HessianTangent
variable {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V} [Fintype (InternalNode B)]
  {ω : V → V → ℝ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ} {lam : ℝ} {f : InternalNode B → ℝ}
/-- Radical of `TauCeti.hessianQuadraticForm (weightedRayleigh G B ω μ ν) f` at `(lam, f)` equals
`weightedEigenspace G B ω μ ν lam`. -/
theorem radical_hessianQuadraticForm_weightedRayleigh (hω : ∀ x y, ω x y = ω y x) (hf :
    IsWeightedLaplacianEigenpair G B ω μ ν lam f) (hn : 0 < weightedNodeNormSq B ν f) :
    (TauCeti.hessianQuadraticForm (weightedRayleigh G B ω μ ν) f).radical = weightedEigenspace G B
    ω μ ν lam := by
  let B₀ := weightedGradBilin G B ω μ - lam • weightedNodeBilin B ν
  let c : ℝ := 2 / weightedNodeNormSq B ν f; have hc : c ≠ 0 := (div_pos zero_lt_two hn).ne'
  have hsymm : (c • B₀).IsSymm := ⟨fun x y ↦ by
    dsimp [B₀]; rw [(weightedGradBilin_isSymm G B ω μ).eq, (weightedNodeBilin_isSymm B ν).eq]⟩
  have hQ : TauCeti.hessianQuadraticForm (weightedRayleigh G B ω μ ν) f = (c • B₀).toQuadraticMap :=
    QuadraticMap.ext fun ξ ↦ (hessianQuadraticForm_weightedRayleigh_eq hω hf hn ξ).trans <| by
      simp [c, B₀, LinearMap.BilinMap.toQuadraticMap_apply, weightedGradBilin_self,
        weightedNodeBilin_self]
  rw [hQ, LinearMap.BilinForm.radical_toQuadraticMap _ hsymm,
    ← ker_pencilDiff_eq_weightedEigenspace hω]; ext x; simp [LinearMap.mem_ker, hc, B₀]
/-- Restricting the Hessian of `weightedRayleigh` to `T_f(S_{2,ν})` preserves its negative index
(`Main.tex:468-471`). -/
theorem sigNeg_restrict_weightedTangentSubspace_weightedRayleigh (hω : ∀ x y, ω x y = ω y x) (hf :
    IsWeightedLaplacianEigenpair G B ω μ ν lam f) (hn : 0 < weightedNodeNormSq B ν f) : sigNeg
    ((TauCeti.hessianQuadraticForm (weightedRayleigh G B ω μ ν) f).restrict
    (weightedTangentSubspace B ν f)) = TauCeti.morseIndex (weightedRayleigh G B ω μ ν) f := by
  rw [TauCeti.morseIndex_def]
  refine sigNeg_restrict_eq_of_isCompl_le_radical _ (isCompl_span_weightedTangentSubspace hn) ?_
  rw [Submodule.span_singleton_le_iff_mem, radical_hessianQuadraticForm_weightedRayleigh hω hf hn,
    mem_weightedEigenspace_iff]; exact hf.eq
/-- Restricting the Hessian of `-weightedRayleigh` to `T_f(S_{2,ν})` preserves `sigNeg`. -/
theorem sigNeg_restrict_weightedTangentSubspace_neg_weightedRayleigh (hω : ∀ x y, ω x y = ω y x)
    (hf : IsWeightedLaplacianEigenpair G B ω μ ν lam f) (hn : 0 < weightedNodeNormSq B ν f) :
    sigNeg ((TauCeti.hessianQuadraticForm (-weightedRayleigh G B ω μ ν) f).restrict
    (weightedTangentSubspace B ν f)) = TauCeti.morseIndex (-weightedRayleigh G B ω μ ν) f := by
  rw [TauCeti.morseIndex_def, TauCeti.hessianQuadraticForm_neg]
  refine sigNeg_restrict_eq_of_isCompl_le_radical _ (isCompl_span_weightedTangentSubspace hn) ?_
  rw [QuadraticMap.radical_neg, Submodule.span_singleton_le_iff_mem,
    radical_hessianQuadraticForm_weightedRayleigh hω hf hn, mem_weightedEigenspace_iff]; exact hf.eq
/-- Restricting the Hessian of `pRayleigh` (`2 < p`) to `T_f(S_p) = T_f(S_{2,ν_f})` preserves
`sigNeg` (`Main.tex:468-471`). -/
theorem sigNeg_restrict_weightedTangentSubspace_pRayleigh (hω : ∀ x y, ω x y = ω y x) {p : ℝ} (hp :
    2 < p) (hf : IsPLaplacianEigenpair G B ω p lam f) : sigNeg ((TauCeti.hessianQuadraticForm
    (pRayleigh G B ω p) f).restrict (weightedTangentSubspace B (inducedNodeWeight B p f) f)) =
    TauCeti.morseIndex (pRayleigh G B ω p) f := by
  obtain ⟨_, _, hweig, hn⟩ := pLaplacian_induced_eigenpair hω (by linarith) hf
  rw [TauCeti.morseIndex_def, hessianQuadraticForm_pRayleigh_eq hω hp hf]
  exact sigNeg_restrict_smul_eq (by nlinarith)
    ((sigNeg_restrict_weightedTangentSubspace_weightedRayleigh hω hweig hn).trans
    TauCeti.morseIndex_def)
/-- Restricting the Hessian of `-pRayleigh` (`2 < p`) to `T_f(S_p) = T_f(S_{2,ν_f})` preserves
`sigNeg`. -/
theorem sigNeg_restrict_weightedTangentSubspace_neg_pRayleigh (hω : ∀ x y, ω x y = ω y x) {p : ℝ}
    (hp : 2 < p) (hf : IsPLaplacianEigenpair G B ω p lam f) : sigNeg ((TauCeti.hessianQuadraticForm
    (-pRayleigh G B ω p) f).restrict (weightedTangentSubspace B (inducedNodeWeight B p f) f)) =
    TauCeti.morseIndex (-pRayleigh G B ω p) f := by
  obtain ⟨_, _, hweig, hn⟩ := pLaplacian_induced_eigenpair hω (by linarith) hf
  rw [TauCeti.morseIndex_def, TauCeti.hessianQuadraticForm_neg,
    hessianQuadraticForm_pRayleigh_eq hω hp hf, ← smul_neg]
  refine sigNeg_restrict_smul_eq (by nlinarith) ?_
  rw [← TauCeti.hessianQuadraticForm_neg, ← TauCeti.morseIndex_def]
  exact sigNeg_restrict_weightedTangentSubspace_neg_weightedRayleigh hω hweig hn
end HessianTangent
end TangentSubspace

/-! ### 3. Linear Weighted Morse Index -/
section WeightedMorseIndex
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V}
  [Fintype (InternalNode B)] {ω : V → V → ℝ} {μ : G.edgeSet → ℝ} {ν : InternalNode B → ℝ}
private lemma weightedEigenvalueEReal_lt_coe_iff {k : ℕ} {lam : ℝ} : weightedEigenvalueEReal G B ω
    μ ν k < (lam : EReal) ↔ k < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) ∧
    resolventEigenvalue G B ω μ ν k < 1 ∧ weightedEigenvalue G B ω μ ν k < lam := by
  rw [weightedEigenvalueEReal_def]; split_ifs <;> simp_all
private lemma spectral_index_props (hω : ∀ x y, ω x y = ω y x) (hμ : IsNonnegEdgeMeasure G μ) (hν :
    IsNonnegNodeWeight B ν) : (∀ {i j : ℕ}, i ≤ j → j < Module.finrank ℝ (wellDefinedSubspace G B ω
    μ ν) → resolventEigenvalue G B ω μ ν j < 1 → resolventEigenvalue G B ω μ ν i < 1 ∧
    weightedEigenvalue G B ω μ ν i ≤ weightedEigenvalue G B ω μ ν j) ∧ (∀ {i j : ℕ}, i < j → j <
    Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) → resolventEigenvalue G B ω μ ν j < 1 →
    weightedEigenvalue G B ω μ ν i = weightedEigenvalue G B ω μ ν j → 2 ≤ weightedMultiplicity G B
    ω μ ν (weightedEigenvalue G B ω μ ν j)) := by
  classical
  obtain ⟨r, _, _, _, hφ_spec, hφ_mono, _, _, he_spec, _, _, _, hmult⟩ :=
    exists_simultaneous_spectral_basis G B hω hμ hν
  have hlt : ∀ {m : ℕ}, m < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) →
      resolventEigenvalue G B ω μ ν m < 1 → m < r := fun {m} _ hm ↦ by
    by_contra hge; have h1 := (he_spec ⟨m - r, by omega⟩).2.1
    rw [show r + (m - r) = m by omega] at h1; linarith
  refine ⟨fun {i j} hij hj hresj ↦ ?_, fun {i j} hij hj hresj heq ↦ ?_⟩
  · have hjr := hlt hj hresj; have hir : i < r := lt_of_le_of_lt hij hjr
    exact ⟨(hφ_spec ⟨i, hir⟩).2.1, hφ_mono (show (⟨i, hir⟩ : Fin r) ≤ ⟨j, hjr⟩ from hij)⟩
  · have hjr := hlt hj hresj; have hir : i < r := lt_trans hij hjr
    have hge2 : 2 ≤ (Finset.univ.filter fun a : Fin r ↦ weightedEigenvalue G B ω μ ν a.1 =
        weightedEigenvalue G B ω μ ν j).card :=
      Finset.one_lt_card.mpr ⟨⟨i, hir⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, ⟨j, hjr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, fun h ↦ by have := Fin.mk.inj h; omega⟩
    have hm := hmult (weightedEigenvalue G B ω μ ν j); omega
private lemma morseIndex_weightedRayleigh_master (hω : ∀ x y, ω x y = ω y x) (hμ :
    IsNonnegEdgeMeasure G μ) (hν : IsNonnegNodeWeight B ν) {lam : ℝ} {f : InternalNode B → ℝ} (hf :
    IsWeightedLaplacianEigenpair G B ω μ ν lam f) (hn : 0 < weightedNodeNormSq B ν f) :
    let numLt := (Finset.univ.filter fun k : Fin (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν))
      ↦ weightedEigenvalueEReal G B ω μ ν k.1 < (lam : EReal)).card
    TauCeti.morseIndex (weightedRayleigh G B ω μ ν) f = numLt ∧ TauCeti.morseIndex
      (-weightedRayleigh G B ω μ ν) f + numLt + weightedMultiplicity G B ω μ ν lam =
      Fintype.card (InternalNode B) := by
  classical
  let N_W := Module.finrank ℝ (wellDefinedSubspace G B ω μ ν)
  obtain ⟨r, hr, φ, e_inf, hφ_spec, _, hφ_node, hφ_grad, he_spec, he_grad, hφe_grad, _, hmult⟩ :=
    exists_simultaneous_spectral_basis G B hω hμ hν
  let B₀ := weightedGradBilin G B ω μ - lam • weightedNodeBilin B ν
  let Q₀ : QuadraticForm ℝ (InternalNode B → ℝ) := B₀.toQuadraticMap
  have hB₀_symm : B₀.IsSymm := ⟨fun x y ↦ by
    dsimp [B₀]; rw [(weightedGradBilin_isSymm G B ω μ).eq, (weightedNodeBilin_isSymm B ν).eq]⟩
  have hHess : TauCeti.hessianQuadraticForm (weightedRayleigh G B ω μ ν) f =
      (2 / weightedNodeNormSq B ν f) • Q₀ := QuadraticMap.ext fun ξ ↦
    (hessianQuadraticForm_weightedRayleigh_eq hω hf hn ξ).trans <| by
      simp [Q₀, B₀, LinearMap.BilinMap.toQuadraticMap_apply, weightedGradBilin_self,
        weightedNodeBilin_self]
  have hm_pos : TauCeti.morseIndex (weightedRayleigh G B ω μ ν) f = sigNeg Q₀ := by
    rw [TauCeti.morseIndex_def, hHess, QuadraticForm.sigNeg_smul_of_pos _ (div_pos zero_lt_two hn)]
  have hm_neg : TauCeti.morseIndex (-weightedRayleigh G B ω μ ν) f = sigPos Q₀ := by
    rw [TauCeti.morseIndex_def, TauCeti.hessianQuadraticForm_neg, hHess, ← neg_smul,
      QuadraticForm.sigNeg_smul_of_neg _ (neg_lt_zero.mpr (div_pos zero_lt_two hn))]
  let I_lt := Finset.univ.filter fun i : Fin r ↦ weightedEigenvalue G B ω μ ν i.1 < lam
  let I_eq := Finset.univ.filter fun i : Fin r ↦ weightedEigenvalue G B ω μ ν i.1 = lam
  let I_gt := Finset.univ.filter fun i : Fin r ↦ lam < weightedEigenvalue G B ω μ ν i.1
  have hle_neg : I_lt.card ≤ sigNeg Q₀ := by
    simpa only [Fintype.card_coe] using B₀.card_le_sigNeg_toQuadraticMap_of_iIsOrtho
      (v := fun a : I_lt ↦ φ a.1) (LinearMap.BilinForm.iIsOrtho_def.mpr fun a b hab ↦
        show B₀ (φ a.1) (φ b.1) = 0 by simp [B₀, hφ_grad a.1 b.1, hφ_node a.1 b.1,
          show a.1 ≠ b.1 from fun h ↦ hab (Subtype.ext h)]) fun a ↦
      show B₀ (φ a.1) (φ a.1) < 0 by simp [B₀, hφ_grad, hφ_node, (Finset.mem_filter.mp a.2).2]
  have hle_pos : I_gt.card + (N_W - r) ≤ sigPos Q₀ := by
    simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using
      B₀.card_le_sigPos_toQuadraticMap_of_iIsOrtho (v := Sum.elim (fun a : I_gt ↦ φ a.1) e_inf)
        (LinearMap.BilinForm.iIsOrtho_def.mpr fun s₁ s₂ hs ↦ by
          rcases s₁ with a | j₁ <;> rcases s₂ with b | j₂
          · change B₀ (φ a.1) (φ b.1) = 0; simp [B₀, hφ_grad a.1 b.1, hφ_node a.1 b.1,
              show a.1 ≠ b.1 from fun h ↦ hs (congrArg Sum.inl (Subtype.ext h))]
          · change B₀ (φ a.1) (e_inf j₂) = 0; simp [B₀, hφe_grad,
              (weightedNodeBilin_isSymm B ν).eq (φ a.1) (e_inf j₂), (he_spec j₂).2.2.2]
          · change B₀ (e_inf j₁) (φ b.1) = 0; simp [B₀, hφe_grad, (he_spec j₁).2.2.2,
              (weightedGradBilin_isSymm G B ω μ).eq (e_inf j₁) (φ b.1)]
          · change B₀ (e_inf j₁) (e_inf j₂) = 0; simp [B₀, he_grad j₁ j₂, (he_spec j₁).2.2.2,
              show j₁ ≠ j₂ from fun h ↦ hs (congrArg Sum.inr h)]) fun s ↦ by
          rcases s with a | j
          · change 0 < B₀ (φ a.1) (φ a.1); simp [B₀, hφ_grad, hφ_node, (Finset.mem_filter.mp a.2).2]
          · change 0 < B₀ (e_inf j) (e_inf j); simp [B₀, he_grad, (he_spec j).2.2.2]
  have hsum_in := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q₀)
  rw [LinearMap.BilinForm.radical_toQuadraticMap B₀ hB₀_symm,
    ker_pencilDiff_eq_weightedEigenspace hω, ← weightedMultiplicity_def,
    Module.finrank_pi] at hsum_in
  have hnumLt : (Finset.univ.filter fun k : Fin N_W ↦
      weightedEigenvalueEReal G B ω μ ν k.1 < (lam : EReal)).card = I_lt.card := by
    symm; refine Finset.card_bij (fun (i : Fin r) _ ↦ (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin N_W))
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, weightedEigenvalueEReal_lt_coe_iff.mpr
        ⟨lt_of_lt_of_le i.2 hr, (hφ_spec i).2.1, (Finset.mem_filter.mp hi).2⟩⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun k hk ↦ ?_
    obtain ⟨_, hresk, hltk⟩ := weightedEigenvalueEReal_lt_coe_iff.mp (Finset.mem_filter.mp hk).2
    have hkr : k.1 < r := by
      by_contra hge; have h1 := (he_spec ⟨k.1 - r, by omega⟩).2.1
      rw [show r + (k.1 - r) = k.1 by omega] at h1; linarith
    exact ⟨⟨k.1, hkr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltk⟩, rfl⟩
  have hpart : I_lt.card + I_eq.card + I_gt.card = r := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [I_lt, I_eq, Finset.mem_filter] at h1 h2; linarith),
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [I_lt, I_eq, I_gt, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> linarith),
      show (I_lt ∪ I_eq) ∪ I_gt = Finset.univ by
        ext i; simp only [I_lt, I_eq, I_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases lt_trichotomy (weightedEigenvalue G B ω μ ν i.1) lam with h | h | h <;> tauto,
      Finset.card_fin]
  have hdim : N_W + Module.finrank ℝ (degenerateKer G B ω μ ν) = Fintype.card (InternalNode B) :=
    finrank_wellDefinedSubspace_add_degenerateKer G B ω μ ν
  have hm_eq : weightedMultiplicity G B ω μ ν lam =
      I_eq.card + Module.finrank ℝ (degenerateKer G B ω μ ν) := hmult lam
  exact ⟨hm_pos.trans ((by omega : sigNeg Q₀ = I_lt.card).trans hnumLt.symm),
    by rw [hm_neg, hnumLt]; omega⟩
/-- Spectral-count formula for the Morse index of `weightedRayleigh` (`< lam`). -/
theorem morseIndex_weightedRayleigh_eq_count (hω : ∀ x y, ω x y = ω y x)
    (hμ : IsNonnegEdgeMeasure G μ) (hν : IsNonnegNodeWeight B ν) {lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsWeightedLaplacianEigenpair G B ω μ ν lam f) (hn : 0 < weightedNodeNormSq B ν f) :
    TauCeti.morseIndex (weightedRayleigh G B ω μ ν) f = (Finset.univ.filter fun k : Fin
      (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν)) ↦ weightedEigenvalueEReal G B ω μ ν k.1 <
      (lam : EReal)).card := (morseIndex_weightedRayleigh_master hω hμ hν hf hn).1
/-- Spectral-count formula for the Morse index of `-weightedRayleigh`. -/
theorem morseIndex_neg_weightedRayleigh_eq_count (hω : ∀ x y, ω x y = ω y x) (hμ :
    IsNonnegEdgeMeasure G μ) (hν : IsNonnegNodeWeight B ν) {lam : ℝ} {f : InternalNode B → ℝ} (hf :
    IsWeightedLaplacianEigenpair G B ω μ ν lam f) (hn : 0 < weightedNodeNormSq B ν f) :
    TauCeti.morseIndex (-weightedRayleigh G B ω μ ν) f = Fintype.card (InternalNode B) -
    (Finset.univ.filter fun k : Fin (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν)) ↦
    weightedEigenvalueEReal G B ω μ ν k.1 < (lam : EReal)).card - weightedMultiplicity G B ω μ ν
    lam := by
  have h := (morseIndex_weightedRayleigh_master hω hμ hν hf hn).2; omega
/-- **Lemma (`\label{Lemma_Morse_linear_case}`, `Main.tex:424-432, 1825-1856`)**: for minimal index
`k₀` of `lam = weightedEigenvalue G B ω μ ν k₀`, Morse indices equal `k₀` and `N - k₀ - m`. -/
theorem morseIndex_weightedRayleigh_of_minimal_index (hω : ∀ x y, ω x y = ω y x) (hμ :
    IsNonnegEdgeMeasure G μ) (hν : IsNonnegNodeWeight B ν) {k₀ : ℕ} (hk₀ : k₀ < Module.finrank ℝ
    (wellDefinedSubspace G B ω μ ν)) (hres : resolventEigenvalue G B ω μ ν k₀ < 1) {lam : ℝ} (hlam
    : lam = weightedEigenvalue G B ω μ ν k₀) (hmin : ∀ j < k₀, weightedEigenvalue G B ω μ ν j <
    lam) {f : InternalNode B → ℝ} (hf : IsWeightedLaplacianEigenpair G B ω μ ν lam f) (hn : 0 <
    weightedNodeNormSq B ν f) : TauCeti.morseIndex (weightedRayleigh G B ω μ ν) f = k₀ ∧
    TauCeti.morseIndex (-weightedRayleigh G B ω μ ν) f = Fintype.card (InternalNode B) - k₀ -
    weightedMultiplicity G B ω μ ν lam := by
  classical
  let N_W := Module.finrank ℝ (wellDefinedSubspace G B ω μ ν)
  obtain ⟨hmono, _⟩ := spectral_index_props hω hμ hν
  have hfilt : (Finset.univ.filter fun k : Fin N_W ↦ weightedEigenvalueEReal G B ω μ ν k.1 <
      (lam : EReal)) = Finset.Iio ⟨k₀, hk₀⟩ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def,
      weightedEigenvalueEReal_lt_coe_iff]
    refine ⟨fun ⟨_, hresk, hltk⟩ ↦ ?_, fun hlt ↦ ⟨k.2, (hmono hlt.le hk₀ hres).1, hmin k.1 hlt⟩⟩
    by_contra hge; linarith [(hmono (not_lt.mp hge) k.2 hresk).2]
  rw [morseIndex_weightedRayleigh_eq_count hω hμ hν hf hn,
    morseIndex_neg_weightedRayleigh_eq_count hω hμ hν hf hn, hfilt, Fin.card_Iio]; exact ⟨rfl, rfl⟩
/-- Simple-eigenvalue specialization (`weightedMultiplicity = 1`) of Lemma
`\label{Lemma_Morse_linear_case}`, automatically discharging index minimality. -/
theorem morseIndex_weightedRayleigh_of_simple (hω : ∀ x y, ω x y = ω y x) (hμ : IsNonnegEdgeMeasure
    G μ) (hν : IsNonnegNodeWeight B ν) {k₀ : ℕ} (hk₀ : k₀ < Module.finrank ℝ (wellDefinedSubspace G
    B ω μ ν)) (hres : resolventEigenvalue G B ω μ ν k₀ < 1) {lam : ℝ} (hlam : lam =
    weightedEigenvalue G B ω μ ν k₀) (hsimple : weightedMultiplicity G B ω μ ν lam = 1)
    {f : InternalNode B → ℝ} (hf : IsWeightedLaplacianEigenpair G B ω μ ν lam f)
    (hn : 0 < weightedNodeNormSq B ν f) : TauCeti.morseIndex (weightedRayleigh G B ω μ ν) f = k₀ ∧
      TauCeti.morseIndex (-weightedRayleigh G B ω μ ν) f =
      Fintype.card (InternalNode B) - (k₀ + 1) := by
  obtain ⟨hmono, hmult2⟩ := spectral_index_props hω hμ hν
  have hmin : ∀ j < k₀, weightedEigenvalue G B ω μ ν j < lam := fun j hj ↦
    lt_of_le_of_ne (hlam ▸ (hmono hj.le hk₀ hres).2) fun heq ↦ by
      have hge := hmult2 hj hk₀ hres (heq.trans hlam); rw [← hlam, hsimple] at hge; omega
  obtain ⟨h1, h2⟩ := morseIndex_weightedRayleigh_of_minimal_index hω hμ hν hk₀ hres hlam hmin hf hn
  rw [hsimple] at h2; exact ⟨h1, by omega⟩
end WeightedMorseIndex

/-! ### 4. Nonlinear $p$-Rayleigh Morse Index and Non-Minimal Index Counterexample -/
section PRayleighMorseIndex
section GeneralV
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {B : Set V}
  [Fintype (InternalNode B)] {ω : V → V → ℝ} {p : ℝ} {lam : ℝ} {f : InternalNode B → ℝ}
/-- **Proposition (`\label{increasing_directions}`, part 1, `Main.tex:473-482`)**: for `2 < p`,
`morseIndex (pRayleigh G B ω p) f` equals that of `weightedRayleigh G B ω μ_f ν_f`. -/
theorem morseIndex_pRayleigh_eq_weightedRayleigh (hω : ∀ x y, ω x y = ω y x) (hp : 2 < p) (hf :
    IsPLaplacianEigenpair G B ω p lam f) : TauCeti.morseIndex (pRayleigh G B ω p) f =
    TauCeti.morseIndex (weightedRayleigh G B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B
    p f)) f := by
  rw [TauCeti.morseIndex_def, TauCeti.morseIndex_def, hessianQuadraticForm_pRayleigh_eq hω hp hf,
    QuadraticForm.sigNeg_smul_of_pos _ (by nlinarith)]
/-- **Proposition (`\label{increasing_directions}`, part 2, `Main.tex:473-482`)**: for `2 < p`,
`morseIndex (-pRayleigh G B ω p) f` equals that of `-weightedRayleigh G B ω μ_f ν_f`. -/
theorem morseIndex_neg_pRayleigh_eq_weightedRayleigh (hω : ∀ x y, ω x y = ω y x) (hp : 2 < p) (hf :
    IsPLaplacianEigenpair G B ω p lam f) : TauCeti.morseIndex (-pRayleigh G B ω p) f =
    TauCeti.morseIndex (-weightedRayleigh G B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B
    p f)) f := by
  rw [TauCeti.morseIndex_def, TauCeti.morseIndex_def, TauCeti.hessianQuadraticForm_neg,
    TauCeti.hessianQuadraticForm_neg, hessianQuadraticForm_pRayleigh_eq hω hp hf, ← smul_neg,
    QuadraticForm.sigNeg_smul_of_pos _ (by nlinarith)]
/-- **Proposition (`\label{increasing_directions}`, `Main.tex:473-482`)**: Morse indices of
`±pRayleigh` (`2 < p`) at `(lam, f)` when `k₀` is the minimal index of `lam` for `(μ_f, ν_f)`. -/
theorem morseIndex_pRayleigh_of_minimal_index (hω : ∀ x y, ω x y = ω y x) (hp : 2 < p) (hf :
    IsPLaplacianEigenpair G B ω p lam f) {k₀ : ℕ} (hk₀ : k₀ < Module.finrank ℝ (wellDefinedSubspace
    G B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B p f))) (hres : resolventEigenvalue G
    B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B p f) k₀ < 1) (hlam : lam =
    weightedEigenvalue G B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B p f) k₀) (hmin : ∀
    j < k₀, weightedEigenvalue G B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B p f) j <
    lam) : TauCeti.morseIndex (pRayleigh G B ω p) f = k₀ ∧ TauCeti.morseIndex (-pRayleigh G B ω p)
    f = Fintype.card (InternalNode B) - k₀ - weightedMultiplicity G B ω (inducedEdgeMeasure G B ω p
    f) (inducedNodeWeight B p f) lam := by
  obtain ⟨hμ, hν, hweig, hn⟩ := pLaplacian_induced_eigenpair hω (by linarith) hf
  rw [morseIndex_pRayleigh_eq_weightedRayleigh hω hp hf,
    morseIndex_neg_pRayleigh_eq_weightedRayleigh hω hp hf]
  exact morseIndex_weightedRayleigh_of_minimal_index hω hμ hν hk₀ hres hlam hmin hweig hn
/-- Simple-eigenvalue corollary of Proposition `\label{increasing_directions}`. -/
theorem morseIndex_pRayleigh_of_simple (hω : ∀ x y, ω x y = ω y x) (hp : 2 < p) (hf :
    IsPLaplacianEigenpair G B ω p lam f) {k₀ : ℕ} (hk₀ : k₀ < Module.finrank ℝ (wellDefinedSubspace
    G B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B p f))) (hres : resolventEigenvalue G
    B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B p f) k₀ < 1) (hlam : lam =
    weightedEigenvalue G B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B p f) k₀) (hsimple
    : weightedMultiplicity G B ω (inducedEdgeMeasure G B ω p f) (inducedNodeWeight B p f) lam = 1)
    : TauCeti.morseIndex (pRayleigh G B ω p) f = k₀ ∧ TauCeti.morseIndex (-pRayleigh G B ω p) f =
    Fintype.card (InternalNode B) - (k₀ + 1) := by
  obtain ⟨hμ, hν, hweig, hn⟩ := pLaplacian_induced_eigenpair hω (by linarith) hf
  rw [morseIndex_pRayleigh_eq_weightedRayleigh hω hp hf,
    morseIndex_neg_pRayleigh_eq_weightedRayleigh hω hp hf]
  exact morseIndex_weightedRayleigh_of_simple hω hμ hν hk₀ hres hlam hsimple hweig hn
end GeneralV

private lemma fin3_mono_one_four {a : Fin 3 → ℝ} (hmono : Monotone a) (h1 : ∃ i, a i = 1) (h4 :
    (Finset.univ.filter fun i : Fin 3 ↦ a i = 4).card = 2) : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 4 := by
  have h01 : a 0 ≤ a 1 := hmono (by decide); have h12 : a 1 ≤ a 2 := hmono (by decide)
  rw [Finset.card_filter, Fin.sum_univ_three] at h4
  obtain ⟨⟨val, hlt⟩, hi⟩ := h1; interval_cases val
  · change a 0 = 1 at hi; split_ifs at h4 <;> refine ⟨hi, by linarith, by linarith⟩
  · change a 1 = 1 at hi; split_ifs at h4 <;> linarith
  · change a 2 = 1 at hi; split_ifs at h4 <;> linarith
/-- Non-minimal index counterexample on `Fin 4` (`K_4` with `B = {0}`, `N = 3`, `μ = 1`, `ν = 1`,
eigenvalues `1, 4, 4`, `m = 2`): at `k₀ = 2`, `weightedEigenvalue G B ω μ ν k₀ = 4`, yet
`morseIndex = 1 ≠ k₀` and `(morseIndex (-weightedRayleigh) : ℤ) = 0 ≠ N - k₀ - m`. -/
theorem exists_fin_four_nonminimal_index_morseIndex_ne : ∃ (G : SimpleGraph (Fin 4))
    (_ : DecidableRel G.Adj) (B : Set (Fin 4)) (_ : Fintype (InternalNode B))
    (ω : Fin 4 → Fin 4 → ℝ) (μ : G.edgeSet → ℝ) (ν : InternalNode B → ℝ) (k₀ : ℕ) (lam : ℝ)
    (f : InternalNode B → ℝ), G.Connected ∧ B.Nonempty ∧ IsDirichletConnected G B ∧
    HasBoundaryEdge G B ∧ G.IsPosEdgeWeight ω ∧ IsPosEdgeMeasure G μ ∧ IsPosNodeWeight B ν ∧
    degenerateKer G B ω μ ν = ⊥ ∧ Fintype.card (InternalNode B) = 3 ∧
    k₀ < Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) ∧ resolventEigenvalue G B ω μ ν k₀ < 1 ∧
    lam = weightedEigenvalue G B ω μ ν k₀ ∧ IsWeightedLaplacianEigenpair G B ω μ ν lam f ∧
    0 < weightedNodeNormSq B ν f ∧ weightedMultiplicity G B ω μ ν lam = 2 ∧
    TauCeti.morseIndex (weightedRayleigh G B ω μ ν) f = 1 ∧
    TauCeti.morseIndex (weightedRayleigh G B ω μ ν) f ≠ k₀ ∧
    TauCeti.morseIndex (-weightedRayleigh G B ω μ ν) f = 0 ∧
    (TauCeti.morseIndex (-weightedRayleigh G B ω μ ν) f : ℤ) ≠ (Fintype.card (InternalNode B) : ℤ) -
      (k₀ : ℤ) - (weightedMultiplicity G B ω μ ν lam : ℤ) := by
  let G : SimpleGraph (Fin 4) := ⊤; let B : Set (Fin 4) := {0}
  let ω : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1; let μ : G.edgeSet → ℝ := fun _ ↦ 1
  let ν : InternalNode B → ℝ := fun _ ↦ 1; let e₀ : InternalNode B → ℝ := fun _ ↦ 1
  let eInt : Fin 3 ≃ InternalNode B := ⟨fun i ↦ ⟨i.succ, by simp [B]⟩,
    fun u ↦ u.1.pred (by simpa [B] using u.2), fun i ↦ by ext; simp,
    fun u ↦ Subtype.ext (Fin.succ_pred u.1 (by simpa [B] using u.2))⟩
  have hcard : Fintype.card (InternalNode B) = 3 := (Fintype.card_congr eInt).symm.trans (by simp)
  have hG_conn : G.Connected := Connected.mk (nonempty := ⟨0⟩) fun a b ↦
    if h : a = b then h ▸ Reachable.refl _ else Adj.reachable h
  have hDir : IsDirichletConnected G B := (isDirichletConnected_iff G B).mpr
    (Connected.mk (G := G.induce Bᶜ) (nonempty := ⟨⟨1, by decide⟩⟩) fun a b ↦
      if h : a = b then h ▸ Reachable.refl _ else Adj.reachable (Subtype.coe_ne_coe.mpr h))
  have hω : G.IsPosEdgeWeight ω := G.isPosEdgeWeight_const one_pos
  have hμ := (isPosEdgeMeasure_iff G μ).mpr fun _ ↦ one_pos
  have hν := (isPosNodeWeight_iff B ν).mpr fun _ ↦ one_pos
  have hker : degenerateKer G B ω μ ν = ⊥ := eq_bot_iff.mpr fun z hz ↦ funext fun u ↦ by
    simpa [ν] using ((mem_degenerateKer_iff G B ω μ ν z).mp hz).2 u
  have hfinW : Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) = 3 := by
    have hd := finrank_wellDefinedSubspace_add_degenerateKer G B ω μ ν
    rwa [hker, finrank_bot, add_zero, hcard] at hd
  obtain ⟨r, hr, _, e_inf, hφ_spec, hφ_mono, _, _, he_spec, he_grad, _, _, hmult0⟩ :=
    exists_simultaneous_spectral_basis G B hω.symm hμ.isNonnegEdgeMeasure hν.isNonnegNodeWeight
  have hr3 : r = 3 := le_antisymm (hr.trans_eq hfinW) (by
    by_contra hlt; let j₀ : Fin (Module.finrank ℝ (wellDefinedSubspace G B ω μ ν) - r) :=
      ⟨0, by have := hr.trans_eq hfinW; omega⟩
    have he0 : e_inf j₀ = 0 := funext fun u ↦ by
      simpa [ν] using mul_eq_zero_of_weightedNodeNormSq_eq_zero hν.isNonnegNodeWeight
        ((weightedNodeBilin_self B ν _).symm.trans ((he_spec j₀).2.2.2 _)) u
    have hg1 := he_grad j₀ j₀; simp [he0] at hg1)
  subst hr3; have hmult : ∀ lam, weightedMultiplicity G B ω μ ν lam =
      (Finset.univ.filter fun i : Fin 3 ↦ weightedEigenvalue G B ω μ ν i.1 = lam).card :=
    fun lam ↦ by have hm := hmult0 lam; rwa [hker, finrank_bot, add_zero] at hm
  let u₁ : InternalNode B := ⟨1, by decide⟩; let u₂ : InternalNode B := ⟨2, by decide⟩
  let u₃ : InternalNode B := ⟨3, by decide⟩
  have hLap : ∀ (g : InternalNode B → ℝ) (u : InternalNode B),
      weightedLaplacian G B ω μ g u = 4 * g u - (g u₁ + g u₂ + g u₃) := fun g u ↦ by
    rw [show weightedLaplacian G B ω μ g u = ∑ y : Fin 4, (g u - extendZero B g y) by
      rw [weightedLaplacian_def]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : u.1 = y; · subst hy; simp [G, extendZero_apply_notMem g u.2]
      · simp [G, μ, ω, hy, extendZero_apply_notMem g u.2], Fin.sum_univ_four]
    simp [B, u₁, u₂, u₃, extendZero_apply_notMem, extendZero_apply_mem]; ring
  let f : InternalNode B → ℝ := fun u ↦ if u.1 = 2 then 1 else if u.1 = 3 then -1 else 0
  have hf_eig : IsWeightedLaplacianEigenpair G B ω μ ν 4 f :=
    (isWeightedLaplacianEigenpair_iff G B ω μ ν 4 f).mpr
      ⟨fun h ↦ by have h2 := congrFun h u₂; norm_num [f, u₂] at h2, fun u ↦ by
        rw [hLap f u, show f u₁ + f u₂ + f u₃ = 0 by norm_num [f, u₁, u₂, u₃]]; simp [ν]⟩
  have hn_f : 0 < weightedNodeNormSq B ν f := (weightedNodeNormSq_eq_sum B ν f).symm ▸
    Finset.sum_pos' (fun _ _ ↦ mul_nonneg (by simp [ν]) (sq_nonneg _))
      ⟨u₂, Finset.mem_univ _, by norm_num [ν, f, u₂]⟩
  let S : (InternalNode B → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj u₁ : (InternalNode B → ℝ) →ₗ[ℝ] ℝ) +
    LinearMap.proj u₂ + LinearMap.proj u₃
  have hesp4 : weightedEigenspace G B ω μ ν 4 = LinearMap.ker S := by
    ext g; simp only [mem_weightedEigenspace_iff, LinearMap.mem_ker, S, LinearMap.add_apply,
      LinearMap.proj_apply, ν, mul_one]
    exact ⟨fun h ↦ by have h1 := h u₁; rw [hLap g u₁] at h1; linarith,
      fun h u ↦ by rw [hLap g u, h, sub_zero]⟩
  have hmult4 : weightedMultiplicity G B ω μ ν 4 = 2 := by
    have hrangeS : LinearMap.range S = ⊤ := eq_top_iff.mpr fun c _ ↦
      ⟨(c / 3) • e₀, by simp [S, e₀]; ring⟩
    rw [weightedMultiplicity_def, hesp4]; have hrn := LinearMap.finrank_range_add_finrank_ker S
    rw [hrangeS, finrank_top, Module.finrank_self, Module.finrank_pi, hcard] at hrn; omega
  have ha1_ex : ∃ i : Fin 3, weightedEigenvalue G B ω μ ν i.1 = 1 := by
    have he₀ : e₀ ∈ weightedEigenspace G B ω μ ν 1 := (mem_weightedEigenspace_iff ..).mpr
      fun u ↦ by rw [hLap e₀ u]; simp [e₀, ν]; ring
    have : Nontrivial (weightedEigenspace G B ω μ ν 1) := ⟨⟨⟨e₀, he₀⟩, 0, fun h ↦ by
      have h1 := congrFun (congrArg Subtype.val h) u₁; norm_num [e₀] at h1⟩⟩
    have hm1 : 0 < weightedMultiplicity G B ω μ ν 1 :=
      (weightedMultiplicity_def G B ω μ ν 1).symm ▸ Module.finrank_pos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (hmult 1 ▸ hm1); exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  obtain ⟨ha0, ha1, ha2⟩ := fin3_mono_one_four hφ_mono ha1_ex ((hmult 4).symm.trans hmult4)
  obtain ⟨hm_pos, hm_neg⟩ := morseIndex_weightedRayleigh_of_minimal_index (k₀ := 1) hω.symm
    hμ.isNonnegEdgeMeasure hν.isNonnegNodeWeight (by rw [hfinW]; decide) (hφ_spec 1).2.1 ha1.symm
    (fun j hj ↦ by interval_cases j; linarith [show weightedEigenvalue G B ω μ ν 0 = 1 from ha0])
    hf_eig hn_f
  rw [hcard, hmult4] at hm_neg
  refine ⟨G, inferInstance, B, inferInstance, ω, μ, ν, 2, 4, f, hG_conn, ⟨0, rfl⟩, hDir,
    hasBoundaryEdge_of_connected hG_conn hDir ⟨0, rfl⟩, hω, hμ, hν, hker, hcard,
    by rw [hfinW]; decide, (hφ_spec 2).2.1, ha2.symm, hf_eig, hn_f, hmult4, hm_pos, by omega,
    hm_neg, by rw [hm_neg, hcard, hmult4]; norm_num⟩
end PRayleighMorseIndex

end Papers.arxiv_2405_07056
