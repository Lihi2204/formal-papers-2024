module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v2),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2411_04990.SingleTokenLinear

import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Spectral Decomposition and Leading Jordan-Block Bounds for Single-Token Dynamics

Spectral projection, complex-conjugation invariance, leading top-spectral and Jordan-block flow
components (`singleTokenZTop`, `singleTokenZSub`, `singleTokenU`, `singleTokenZRem`), generic
non-vanishing of the leading Jordan component, and uniform compact-torus lower bounds for
single-token causal self-attention trajectories.

## Main declarations

- `Papers.«arxiv-2411.04990».exists_bound_pow_mul_exp_neg`: global upper bound for `t^j e^{-ct}`
  on `[0, ∞)`.
- `Papers.«arxiv-2411.04990».torus_min_norm_pos`: uniform positive lower bound for oscillatory
  sums across generalized eigenspaces on the compact torus.
- `Papers.«arxiv-2411.04990».singleToken_exists_spectral_proj`,
  `Papers.«arxiv-2411.04990».singleToken_P_conj`,
  `Papers.«arxiv-2411.04990».singleToken_top_pow_eq_zero`: spectral projections onto maximal
  generalized eigenspaces of `(matrixToCLM V).complexify`, conjugation symmetry, and nilpotency.
- `Papers.«arxiv-2411.04990».singleToken_ae_top_jordan_ne_zero`: uniform-spherical almost-everywhere
  non-vanishing of the top Jordan-block projection.
- `Papers.«arxiv-2411.04990».singleTokenZTop`, `Papers.«arxiv-2411.04990».singleTokenZSub`,
  `Papers.«arxiv-2411.04990».singleTokenU`, `Papers.«arxiv-2411.04990».singleTokenZRem`,
  `Papers.«arxiv-2411.04990».singleToken_z_top_mem_and_split`,
  `Papers.«arxiv-2411.04990».singleToken_u_jordan_and_lb`: spectral flow decomposition and
  membership/lower-bound estimates for the leading top-spectral and Jordan-block components.
-/

public section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped BigOperators InnerProductSpace Matrix TensorProduct

section SingleTokenSpectral

private instance instFiniteDimensionalComplexification (d : ℕ) :
    FiniteDimensional ℂ (Complexification (EuclideanSpace ℝ (Fin d))) :=
  (tensorEquivComplexification (EuclideanSpace ℝ (Fin d))).finiteDimensional

/-- For every `c > 0` and `j : ℕ`, the function `t ↦ t ^ j * Real.exp (-c * t)` is bounded above
by a positive constant on `[0, ∞)`. -/
theorem exists_bound_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (j : ℕ) :
    ∃ M > 0, ∀ t ≥ 0, t ^ j * Real.exp (-c * t) ≤ M := by
  have hlim : Tendsto (fun t : ℝ ↦ (c * t) ^ j * Real.exp (-(c * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp (tendsto_id.const_mul_atTop hc)
  have hlim' : Tendsto (fun t : ℝ ↦ t ^ j * Real.exp (-c * t)) atTop (𝓝 0) := by
    have hsc := hlim.const_mul (c ^ j)⁻¹
    rw [mul_zero] at hsc
    refine hsc.congr fun t ↦ ?_
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hc.ne'), one_mul,
      neg_mul]
  have hev : ∀ᶠ t : ℝ in atTop, t ^ j * Real.exp (-c * t) ≤ 1 := hlim' (Iic_mem_nhds zero_lt_one)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  have hcont : Continuous fun t : ℝ ↦ t ^ j * Real.exp (-c * t) := by fun_prop
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_isMaxOn
    (nonempty_Icc.mpr (le_max_right R 0)) hcont.continuousOn
  refine ⟨max 1 (t₀ ^ j * Real.exp (-c * t₀)), by positivity, fun t ht ↦ ?_⟩
  by_cases htR : t ≤ max R 0
  · exact (ht₀ ⟨ht, htR⟩).trans (le_max_right _ _)
  · exact (hR t ((le_max_left R 0).trans (not_le.mp htR).le)).trans (le_max_left _ _)

/-- A finite sum of unit-modulus oscillatory modes valued in distinct maximal generalized
eigenspaces with at least one nonzero term is bounded below in norm by a uniform positive constant
for all `t : ℝ`. -/
theorem torus_min_norm_pos {d : ℕ}
    (T : Module.End ℂ (Complexification (EuclideanSpace ℝ (Fin d))))
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (hP_same : ∀ μ, ∀ v ∈ T.maxGenEigenspace μ, P μ v = v)
    (hP_ne : ∀ μ ν, ν ≠ μ → ∀ v ∈ T.maxGenEigenspace ν, P μ v = 0)
    (s : Finset ℂ) (w : ℂ → Complexification (EuclideanSpace ℝ (Fin d)))
    (hw_mem : ∀ μ ∈ s, w μ ∈ T.maxGenEigenspace μ)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ s) (hw₀ : w μ₀ ≠ 0) :
    ∃ m₀ > 0, ∀ t : ℝ,
      m₀ ≤ ‖∑ μ ∈ s, Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) • w μ‖ := by
  let _ : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let ζ₀ : s → Metric.sphere (0 : ℂ) 1 := fun _ ↦ ⟨1, by simp⟩
  let g : (s → Metric.sphere (0 : ℂ) 1) → ℝ := fun ζ ↦ ‖∑ μ : s, (ζ μ : ℂ) • w μ.1‖
  have hsum_cont : ∀ u : Finset s,
      Continuous (fun ζ : s → Metric.sphere (0 : ℂ) 1 ↦ ∑ μ ∈ u, (ζ μ : ℂ) • w μ.1) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_subtype_val.comp (continuous_apply a)).smul continuous_const).add ih
  have hg_cont : Continuous g := continuous_norm.comp (hsum_cont Finset.univ)
  obtain ⟨ζmin, -, hζmin⟩ :=
    isCompact_univ.exists_isMinOn ⟨ζ₀, mem_univ ζ₀⟩ hg_cont.continuousOn
  have hm₀_pos : 0 < g ζmin := by
    refine norm_pos_iff.mpr fun hzero ↦ ?_
    let idx₀ : s := ⟨μ₀, hμ₀⟩
    have hP_sum := congrArg (P μ₀) hzero
    rw [map_zero, map_sum, Finset.sum_eq_single idx₀] at hP_sum
    · rw [hP_same μ₀ _ (Submodule.smul_mem _ _ (hw_mem μ₀ hμ₀))] at hP_sum
      have hne0 : ((ζmin idx₀ : Metric.sphere (0 : ℂ) 1) : ℂ) ≠ 0 :=
        ne_zero_of_mem_sphere one_ne_zero _
      exact hw₀ ((smul_eq_zero.mp hP_sum).resolve_left hne0)
    · rintro ⟨μ, hμ⟩ _ hne
      have hμ_ne : μ ≠ μ₀ := fun h ↦ hne (Subtype.ext h)
      exact hP_ne μ₀ μ hμ_ne _ (Submodule.smul_mem _ _ (hw_mem μ hμ))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ idx₀))
  refine ⟨g ζmin, hm₀_pos, fun t ↦ ?_⟩
  let ζt : s → Metric.sphere (0 : ℂ) 1 := fun μ ↦
    ⟨Complex.exp (Complex.I * (μ.1.im : ℂ) * (t : ℂ)), by
      rw [mem_sphere_zero_iff_norm,
        show Complex.I * (μ.1.im : ℂ) * (t : ℂ) = ((μ.1.im * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (μ.1.im * t)⟩
  have hmin : g ζmin ≤ g ζt := hζmin (mem_univ ζt)
  have hsum_eq : ∑ μ : s, (ζt μ : ℂ) • w μ.1 =
      ∑ μ ∈ s, Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) • w μ := by
    rw [← Finset.sum_coe_sort s]
  simpa only [g, hsum_eq] using hmin

/-- Existence of spectral projection operators onto the maximal generalized eigenspaces of
`(matrixToCLM V).complexify`, resolving the identity over `complexEigenvalues V`. -/
theorem singleToken_exists_spectral_proj {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    ∃ P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
        Complexification (EuclideanSpace ℝ (Fin d)),
      (∀ μ z, P μ z ∈
        Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ) ∧
      (∀ μ, ∀ z ∈ Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ,
        P μ z = z) ∧
      (∀ μ ν, ν ≠ μ →
        ∀ z ∈ Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap ν,
          P μ z = 0) ∧
      (∀ μ ∉ complexEigenvalues V, ∀ z, P μ z = 0) ∧
      (∀ z, ∑ μ ∈ complexEigenvalues V, P μ z = z) ∧
      (∀ g : ℂ → Complexification (EuclideanSpace ℝ (Fin d)),
        (∀ μ ∈ complexEigenvalues V,
          g μ ∈ Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ) →
        ∀ μ ∈ complexEigenvalues V, P μ (∑ ν ∈ complexEigenvalues V, g ν) = g μ) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let ℂE := Complexification E
  let T : Module.End ℂ ℂE := (matrixToCLM V).complexify.toLinearMap
  have hInt : DirectSum.IsInternal (fun μ : ℂ ↦ T.maxGenEigenspace μ) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨T.independent_maxGenEigenspace, Module.End.iSup_maxGenEigenspace_eq_top T⟩
  let _ : DirectSum.Decomposition (fun μ : ℂ ↦ T.maxGenEigenspace μ) := hInt.chooseDecomposition
  let P : ℂ → ℂE →ₗ[ℂ] ℂE := fun μ ↦
    (T.maxGenEigenspace μ).subtype ∘ₗ
      DirectSum.component ℂ ℂ (fun ν ↦ T.maxGenEigenspace ν) μ ∘ₗ
        (DirectSum.decomposeLinearEquiv (fun ν ↦ T.maxGenEigenspace ν)).toLinearMap
  have hP_mem : ∀ μ z, P μ z ∈ T.maxGenEigenspace μ := fun μ z ↦ by
    change (DirectSum.decompose (fun ν ↦ T.maxGenEigenspace ν) z μ : ℂE) ∈ T.maxGenEigenspace μ
    exact (DirectSum.decompose (fun ν ↦ T.maxGenEigenspace ν) z μ).2
  have hP_same : ∀ μ, ∀ z ∈ T.maxGenEigenspace μ, P μ z = z := fun μ z hz ↦ by
    change (DirectSum.decompose (fun ν ↦ T.maxGenEigenspace ν) z μ : ℂE) = z
    exact DirectSum.decompose_of_mem_same _ hz
  have hP_ne : ∀ μ ν, ν ≠ μ → ∀ z ∈ T.maxGenEigenspace ν, P μ z = 0 := fun μ ν hne z hz ↦ by
    change (DirectSum.decompose (fun ν ↦ T.maxGenEigenspace ν) z μ : ℂE) = 0
    exact DirectSum.decompose_of_mem_ne _ hz hne
  have hP_not_mem : ∀ μ ∉ complexEigenvalues V, ∀ z, P μ z = 0 := by
    intro μ hμ z
    have hbot : T.maxGenEigenspace μ = ⊥ := by
      by_contra hne
      exact hμ ((mem_complexEigenvalues_iff_hasEigenvalue V μ).mpr
        (hasEigenvalue_of_maxGenEigenspace_ne_bot T hne))
    have hm := hP_mem μ z
    rw [hbot, Submodule.mem_bot] at hm
    exact hm
  have hP_sum : ∀ z, ∑ μ ∈ complexEigenvalues V, P μ z = z := by
    intro z
    have hsupp := DirectSum.sum_support_decompose (fun ν ↦ T.maxGenEigenspace ν) z
    have hsub : (DirectSum.decompose (fun ν ↦ T.maxGenEigenspace ν) z).support ⊆
        complexEigenvalues V := by
      intro μ hμ
      by_contra hnot
      have h0 : (DirectSum.decompose (fun ν ↦ T.maxGenEigenspace ν) z μ : ℂE) = 0 :=
        hP_not_mem μ hnot z
      rw [DFinsupp.mem_support_iff] at hμ
      exact hμ (Subtype.ext h0)
    rw [← Finset.sum_subset hsub]
    · exact hsupp
    · intro μ _ hnot
      rw [DFinsupp.notMem_support_iff] at hnot
      change (DirectSum.decompose (fun ν ↦ T.maxGenEigenspace ν) z μ : ℂE) = 0
      simp [hnot]
  have hP_unique : ∀ g : ℂ → ℂE, (∀ μ ∈ complexEigenvalues V, g μ ∈ T.maxGenEigenspace μ) →
      ∀ μ ∈ complexEigenvalues V, P μ (∑ ν ∈ complexEigenvalues V, g ν) = g μ := by
    intro g hg μ hμ
    rw [map_sum, Finset.sum_eq_single_of_mem μ hμ]
    · exact hP_same μ (g μ) (hg μ hμ)
    · intro ν hν hne
      exact hP_ne μ ν hne (g ν) (hg ν hν)
  exact ⟨P, hP_mem, hP_same, hP_ne, hP_not_mem, hP_sum, hP_unique⟩

/-- For uniform-spherical almost every initial point `x₀`, at least one top-real-part eigenvalue
`μ₁` has a nonzero leading Jordan-block component `((T - μ₁ I)^(m-1)) (P μ₁ (ofReal x₀))`. -/
theorem singleToken_ae_top_jordan_ne_zero {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (hP_same : ∀ μ, ∀ z ∈ Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ,
      P μ z = z) :
    ∀ᵐ (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)),
      ∃ μ₁ ∈ (complexEigenvalues V).filter (fun μ ↦ μ.re = topEigenRealPart hd V),
        (((matrixToCLM V).complexify.toLinearMap - μ₁ • 1) ^
          (maxTopJordanBlockSize hd V - 1))
          (P μ₁ (Complexification.ofReal (x₀ : EuclideanSpace ℝ (Fin d)))) ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let ℂE := Complexification E
  let T : Module.End ℂ ℂE := (matrixToCLM V).complexify.toLinearMap
  let S_top : Finset ℂ := (complexEigenvalues V).filter fun μ ↦ μ.re = topEigenRealPart hd V
  have hS_top_ne : S_top.Nonempty := by
    obtain ⟨μ, hμ, hμeq⟩ :=
      (complexEigenvalues V).exists_mem_eq_sup' (complexEigenvalues_nonempty hd V) Complex.re
    rw [← topEigenRealPart_def hd V] at hμeq
    exact ⟨μ, Finset.mem_filter.mpr ⟨hμ, hμeq.symm⟩⟩
  let m : ℕ := maxTopJordanBlockSize hd V
  obtain ⟨μ₀, hμ₀_top, hμ₀_max⟩ := S_top.exists_mem_eq_sup' hS_top_ne (jordanHeight V)
  have hm_eq : m = jordanHeight V μ₀ := by
    dsimp [m]
    rw [maxTopJordanBlockSize_def]
    exact hμ₀_max
  have hm_pos : 1 ≤ m := hm_eq ▸ one_le_jordanHeight_of_mem (Finset.mem_filter.mp hμ₀_top).1
  let ν : ℕ := m - 1
  let badOp : ℂ → E →ₗ[ℝ] ℂE := fun μ ↦
    (((T - μ • 1) ^ ν).comp (P μ)).restrictScalars ℝ ∘ₗ
      (Complexification.ofRealLI E).toLinearMap
  have hbadOp_apply : ∀ μ (v : E),
      badOp μ v = ((T - μ • 1) ^ ν) (P μ (Complexification.ofReal v)) := fun μ v ↦ by
    simp only [badOp, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearIsometry.coe_toLinearMap, Complexification.ofRealLI_apply]
  let W_bad : Submodule ℝ E := ⨅ μ ∈ S_top, LinearMap.ker (badOp μ)
  have hW_bad_ne_top : W_bad ≠ ⊤ := by
    intro htop
    have hdiff : (complexEndo V).genEigenspace μ₀ ν ≠ (complexEndo V).genEigenspace μ₀ ⊤ :=
      jordanHeight_min V μ₀ (by rw [← hm_eq]; omega)
    have hdiff' : T.genEigenspace μ₀ ν ≠ T.genEigenspace μ₀ ⊤ :=
      mt (genEigenspace_complexify_eq_top_iff V μ₀ ν).mp hdiff
    have hlt : T.genEigenspace μ₀ ν < T.genEigenspace μ₀ ⊤ :=
      lt_of_le_of_ne ((T.genEigenspace μ₀).monotone le_top) hdiff'
    obtain ⟨z₀, hz₀_mem, hz₀_not⟩ := IsConcreteLE.exists_of_lt hlt
    rw [Module.End.genEigenspace_nat, LinearMap.mem_ker] at hz₀_not
    have hz₀_eq : z₀ = Complexification.ofReal z₀.re +
        Complex.I • Complexification.ofReal z₀.im :=
      (Complexification.re_add_I_smul_im z₀).symm
    have hre_ker : z₀.re ∈ LinearMap.ker (badOp μ₀) := by
      have h1 : z₀.re ∈ W_bad := htop ▸ Submodule.mem_top
      exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h1 μ₀) hμ₀_top
    have him_ker : z₀.im ∈ LinearMap.ker (badOp μ₀) := by
      have h1 : z₀.im ∈ W_bad := htop ▸ Submodule.mem_top
      exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h1 μ₀) hμ₀_top
    rw [LinearMap.mem_ker, hbadOp_apply] at hre_ker him_ker
    have hP_z0 : P μ₀ z₀ = z₀ := hP_same μ₀ z₀ hz₀_mem
    have hzero : ((T - μ₀ • 1) ^ ν) z₀ = 0 := by
      rw [← hP_z0, hz₀_eq, map_add, map_add, map_smul, map_smul, hre_ker, him_ker, smul_zero,
        add_zero]
    exact hz₀_not hzero
  have hae : ∀ᵐ (x₀ : Metric.sphere (0 : E) 1)
      ∂TauCeti.Probability.uniformSphereMeasure E, (x₀ : E) ∉ W_bad := by
    rw [ae_iff]
    simpa [not_not] using uniformSphereMeasure_properSubmodule_eq_zero W_bad hW_bad_ne_top
  filter_upwards [hae] with x₀ hx₀_not
  by_contra h_all
  push Not at h_all
  apply hx₀_not
  refine (Submodule.mem_iInf _).mpr fun μ ↦ (Submodule.mem_iInf _).mpr fun hμ ↦ ?_
  rw [LinearMap.mem_ker, hbadOp_apply]
  exact h_all μ hμ

/-- Complex conjugation maps the spectral projection of a real vector at `μ` to its spectral
projection at `star μ`. -/
theorem singleToken_P_conj {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (hP_mem : ∀ μ z, P μ z ∈
      Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ)
    (hP_sum : ∀ z, ∑ μ ∈ complexEigenvalues V, P μ z = z)
    (hP_unique : ∀ g : ℂ → Complexification (EuclideanSpace ℝ (Fin d)),
      (∀ μ ∈ complexEigenvalues V,
        g μ ∈ Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ) →
      ∀ μ ∈ complexEigenvalues V, P μ (∑ ν ∈ complexEigenvalues V, g ν) = g μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ μ ∈ complexEigenvalues V,
      Complexification.conj (EuclideanSpace ℝ (Fin d)) (P μ (Complexification.ofReal x)) =
        P (star μ) (Complexification.ofReal x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A := matrixToCLM V
  let v₀ := Complexification.ofReal x
  have hv₀_conj : Complexification.conj E v₀ = v₀ := Complexification.conj_ofReal _
  have hsum_conj :
      ∑ μ ∈ complexEigenvalues V, Complexification.conj E (P (star μ) v₀) = v₀ := by
    have hbij : ∑ μ ∈ complexEigenvalues V, P (star μ) v₀ =
        ∑ μ ∈ complexEigenvalues V, P μ v₀ :=
      Finset.sum_bij (fun μ _ ↦ star μ) (fun _ hμ ↦ mem_complexEigenvalues_conj hμ)
        (fun _ _ _ _ h ↦ star_injective h)
        (fun μ hμ ↦ ⟨star μ, mem_complexEigenvalues_conj hμ, star_star μ⟩)
        (fun _ _ ↦ rfl)
    rw [← map_sum, hbij, hP_sum v₀, hv₀_conj]
  have hmem_conj : ∀ μ ∈ complexEigenvalues V,
      Complexification.conj E (P (star μ) v₀) ∈
        Module.End.maxGenEigenspace A.complexify.toLinearMap μ := fun μ _ ↦ by
    simpa only [star_star] using conj_mem_genEigenspace A (hP_mem (star μ) v₀)
  intro μ hμ
  have hu := hP_unique (fun ν ↦ Complexification.conj E (P (star ν) v₀)) hmem_conj μ hμ
  rw [hsum_conj] at hu
  have hstar := congrArg (Complexification.conj E) hu
  rw [Complexification.conj_conj] at hstar
  exact hstar

/-- For every top-real-part eigenvalue `μ`, the `maxTopJordanBlockSize hd V`-th power of
`((matrixToCLM V).complexify - μ • 1)` annihilates `P μ z`. -/
theorem singleToken_top_pow_eq_zero {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (hP_mem : ∀ μ z, P μ z ∈
      Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ)
    {μ : ℂ} (hμ : μ ∈ (complexEigenvalues V).filter fun μ ↦ μ.re = topEigenRealPart hd V)
    (z : Complexification (EuclideanSpace ℝ (Fin d))) :
    ((((matrixToCLM V).complexify -
        μ • (1 : Complexification (EuclideanSpace ℝ (Fin d)) →L[ℂ]
          Complexification (EuclideanSpace ℝ (Fin d)))) ^
        maxTopJordanBlockSize hd V :
        Complexification (EuclideanSpace ℝ (Fin d)) →L[ℂ]
          Complexification (EuclideanSpace ℝ (Fin d))) (P μ z)) = 0 ∧
      (((matrixToCLM V).complexify.toLinearMap - μ • 1) ^ maxTopJordanBlockSize hd V)
        (P μ z) = 0 := by
  let m := maxTopJordanBlockSize hd V
  let T : Module.End ℂ (Complexification (EuclideanSpace ℝ (Fin d))) :=
    (matrixToCLM V).complexify.toLinearMap
  have hμ_top_eig : (complexEndo V).genEigenspace μ m = (complexEndo V).genEigenspace μ ⊤ := by
    refine le_antisymm ((complexEndo V).genEigenspace μ |>.monotone le_top) ?_
    rw [← jordanHeight_spec V μ]
    exact ((complexEndo V).genEigenspace μ).monotone
      (Nat.cast_le.mpr (by
        dsimp [m]
        rw [maxTopJordanBlockSize_def]
        exact Finset.le_sup' (jordanHeight V) hμ))
  have hμ_top_eig' : T.genEigenspace μ m = T.genEigenspace μ ⊤ :=
    (genEigenspace_complexify_eq_top_iff V μ m).mpr hμ_top_eig
  have hmem : P μ z ∈ T.genEigenspace μ ⊤ := hP_mem μ z
  rw [← hμ_top_eig', Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hmem
  exact ⟨(clm_sub_smul_pow_apply (matrixToCLM V).complexify μ m (P μ z)).trans hmem, hmem⟩

/-- Top-real-part spectral component of the complexified exponential flow at time `t`. -/
noncomputable def singleTokenZTop {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Complexification (EuclideanSpace ℝ (Fin d)) :=
  NormedSpace.exp ((t : ℂ) • (matrixToCLM V).complexify)
    (∑ μ ∈ (complexEigenvalues V).filter fun μ ↦ μ.re = topEigenRealPart hd V,
      P μ (Complexification.ofReal x₀))

/-- Definitional unfolding of `singleTokenZTop`. -/
theorem singleTokenZTop_def {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    singleTokenZTop hd V P x₀ t =
      NormedSpace.exp ((t : ℂ) • (matrixToCLM V).complexify)
        (∑ μ ∈ (complexEigenvalues V).filter fun μ ↦ μ.re = topEigenRealPart hd V,
          P μ (Complexification.ofReal x₀)) := by
  rw [singleTokenZTop]

/-- Strictly sub-leading spectral component of the complexified exponential flow at time `t`. -/
noncomputable def singleTokenZSub {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Complexification (EuclideanSpace ℝ (Fin d)) :=
  NormedSpace.exp ((t : ℂ) • (matrixToCLM V).complexify)
    (∑ μ ∈ (complexEigenvalues V).filter fun μ ↦ μ.re < topEigenRealPart hd V,
      P μ (Complexification.ofReal x₀))

/-- Definitional unfolding of `singleTokenZSub`. -/
theorem singleTokenZSub_def {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    singleTokenZSub hd V P x₀ t =
      NormedSpace.exp ((t : ℂ) • (matrixToCLM V).complexify)
        (∑ μ ∈ (complexEigenvalues V).filter fun μ ↦ μ.re < topEigenRealPart hd V,
          P μ (Complexification.ofReal x₀)) := by
  rw [singleTokenZSub]

/-- Oscillatory leading Jordan-block profile of the top-real-part spectral flow at time `t`. -/
noncomputable def singleTokenU {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Complexification (EuclideanSpace ℝ (Fin d)) :=
  ∑ μ ∈ (complexEigenvalues V).filter fun μ ↦ μ.re = topEigenRealPart hd V,
    Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) •
      ((((matrixToCLM V).complexify.toLinearMap - μ • 1) ^
        (maxTopJordanBlockSize hd V - 1)) (P μ (Complexification.ofReal x₀)))

/-- Definitional unfolding of `singleTokenU`. -/
theorem singleTokenU_def {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    singleTokenU hd V P x₀ t =
      ∑ μ ∈ (complexEigenvalues V).filter fun μ ↦ μ.re = topEigenRealPart hd V,
        Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) •
          ((((matrixToCLM V).complexify.toLinearMap - μ • 1) ^
            (maxTopJordanBlockSize hd V - 1)) (P μ (Complexification.ofReal x₀))) := by
  rw [singleTokenU]

/-- Lower-degree polynomial-exponential remainder of the top-real-part spectral flow at time `t`. -/
noncomputable def singleTokenZRem {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Complexification (EuclideanSpace ℝ (Fin d)) :=
  ∑ μ ∈ (complexEigenvalues V).filter fun μ ↦ μ.re = topEigenRealPart hd V,
    Complex.exp (μ * (t : ℂ)) •
      ∑ j ∈ Finset.range (maxTopJordanBlockSize hd V - 1),
        ((t : ℂ) ^ j / (j.factorial : ℂ)) •
          ((((matrixToCLM V).complexify.toLinearMap - μ • 1) ^ j)
            (P μ (Complexification.ofReal x₀)))

/-- Definitional unfolding of `singleTokenZRem`. -/
theorem singleTokenZRem_def {d : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    singleTokenZRem hd V P x₀ t =
      ∑ μ ∈ (complexEigenvalues V).filter fun μ ↦ μ.re = topEigenRealPart hd V,
        Complex.exp (μ * (t : ℂ)) •
          ∑ j ∈ Finset.range (maxTopJordanBlockSize hd V - 1),
            ((t : ℂ) ^ j / (j.factorial : ℂ)) •
              ((((matrixToCLM V).complexify.toLinearMap - μ • 1) ^ j)
                (P μ (Complexification.ofReal x₀))) := by
  rw [singleTokenZRem]

/-- `singleTokenZTop` is real-valued, its real part lies in `topRealPartSubspace hd V`, and it
splits into the leading `exp(λ_max t) * t^ν / ν! • singleTokenU` term plus `singleTokenZRem`. -/
theorem singleToken_z_top_mem_and_split {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (hP_mem : ∀ μ z, P μ z ∈
      Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ)
    (hP_conj : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ μ ∈ complexEigenvalues V,
      Complexification.conj (EuclideanSpace ℝ (Fin d)) (P μ (Complexification.ofReal x)) =
        P (star μ) (Complexification.ofReal x))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ t : ℝ, singleTokenZTop hd V P x₀ t =
      Complexification.ofReal (singleTokenZTop hd V P x₀ t).re) ∧
    (∀ t : ℝ, (singleTokenZTop hd V P x₀ t).re ∈ topRealPartSubspace hd V) ∧
    (∀ t : ℝ, singleTokenZTop hd V P x₀ t =
      (Real.exp (topEigenRealPart hd V * t) *
          (t ^ (maxTopJordanBlockSize hd V - 1) /
            ((maxTopJordanBlockSize hd V - 1).factorial : ℝ))) •
          singleTokenU hd V P x₀ t +
        singleTokenZRem hd V P x₀ t) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ℂE := Complexification E
  let Aℂ := (matrixToCLM V).complexify
  let T : Module.End ℂ ℂE := Aℂ.toLinearMap
  let lamMax := topEigenRealPart hd V
  let S_top := (complexEigenvalues V).filter fun μ ↦ μ.re = lamMax
  let ν := maxTopJordanBlockSize hd V - 1
  let v₀ := Complexification.ofReal x₀
  let v_top : ℂE := ∑ μ ∈ S_top, P μ v₀
  have hv_top_conj : Complexification.conj E v_top = v_top := by
    rw [map_sum]
    refine Finset.sum_bij (fun μ _ ↦ star μ)
      (fun μ hμ ↦ by
        rw [Finset.mem_filter] at hμ ⊢
        exact ⟨mem_complexEigenvalues_conj hμ.1, by simpa using hμ.2⟩)
      (fun _ _ _ _ h ↦ star_injective h)
      (fun μ hμ ↦ ⟨star μ, by
        rw [Finset.mem_filter] at hμ ⊢
        exact ⟨mem_complexEigenvalues_conj hμ.1, by simpa using hμ.2⟩, star_star μ⟩)
      (fun μ hμ ↦ hP_conj x₀ μ (Finset.mem_filter.mp hμ).1)
  have hv_top_real : v_top = Complexification.ofReal v_top.re := by
    apply Complexification.ext
    · simp
    · have him := congrArg Complexification.im hv_top_conj
      rw [Complexification.conj_im] at him
      have h2 : v_top.im = 0 := by
        have : v_top.im + v_top.im = 0 := by nth_rw 1 [← him]; abel
        rw [← two_smul ℝ] at this
        exact (smul_eq_zero.mp this).resolve_left two_ne_zero
      simp [h2]
  have hz_top_real : ∀ t : ℝ, singleTokenZTop hd V P x₀ t =
      Complexification.ofReal (singleTokenZTop hd V P x₀ t).re := fun t ↦ by
    have h := exp_complexify_ofReal (matrixToCLM V) v_top.re t
    rw [← hv_top_real] at h
    change NormedSpace.exp ((t : ℂ) • Aℂ) v_top =
      Complexification.ofReal (NormedSpace.exp ((t : ℂ) • Aℂ) v_top).re
    rw [h]
    simp
  have hz_top_mem : ∀ t : ℝ, (singleTokenZTop hd V P x₀ t).re ∈ topRealPartSubspace hd V :=
    fun t ↦ by
      refine mem_topRealPartSubspace_of_ofReal hd V ?_
      rw [← hz_top_real t]
      change NormedSpace.exp ((t : ℂ) • Aℂ) (∑ μ ∈ S_top, P μ v₀) ∈ _
      rw [map_sum]
      refine Submodule.sum_mem _ fun μ hμ ↦
        Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_)
      have hm_kill := (singleToken_top_pow_eq_zero hd V P hP_mem hμ v₀).1
      rw [exp_smul_apply_of_pow_eq_zero Aℂ hm_kill (t : ℂ)]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)
      rw [clm_sub_smul_pow_apply Aℂ μ j (P μ v₀)]
      have hcomm : Commute T ((T - μ • (1 : Module.End ℂ ℂE)) ^ j) :=
        ((Commute.refl T).sub_right ((Commute.one_right T).smul_right μ)).pow_right j
      exact T.mapsTo_genEigenspace_of_comm hcomm μ ⊤ (hP_mem μ v₀)
  have hz_top_split : ∀ t : ℝ, singleTokenZTop hd V P x₀ t =
      (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) • singleTokenU hd V P x₀ t +
        singleTokenZRem hd V P x₀ t := by
    intro t
    change NormedSpace.exp ((t : ℂ) • Aℂ) (∑ μ ∈ S_top, P μ v₀) =
      (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) •
        (∑ μ ∈ S_top,
          Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) • (((T - μ • 1) ^ ν) (P μ v₀))) +
        ∑ μ ∈ S_top, Complex.exp (μ * (t : ℂ)) •
          ∑ j ∈ Finset.range ν, ((t : ℂ) ^ j / (j.factorial : ℂ)) • (((T - μ • 1) ^ j) (P μ v₀))
    rw [map_sum]
    have hS_ne : S_top.Nonempty := by
      obtain ⟨μ, hμ, hμeq⟩ :=
        (complexEigenvalues V).exists_mem_eq_sup' (complexEigenvalues_nonempty hd V) Complex.re
      rw [← topEigenRealPart_def hd V] at hμeq
      exact ⟨μ, Finset.mem_filter.mpr ⟨hμ, hμeq.symm⟩⟩
    obtain ⟨μ₀, hμ₀_top⟩ := hS_ne
    have hm_pos : 1 ≤ maxTopJordanBlockSize hd V := by
      rw [maxTopJordanBlockSize_def]
      exact (one_le_jordanHeight_of_mem (Finset.mem_filter.mp hμ₀_top).1).trans
        (Finset.le_sup' (jordanHeight V) hμ₀_top)
    have hm_succ : ν + 1 = maxTopJordanBlockSize hd V := Nat.sub_add_cancel hm_pos
    have hterm : ∀ μ ∈ S_top,
        NormedSpace.exp ((t : ℂ) • Aℂ) (P μ v₀) =
          (Real.exp (lamMax * t) * (t ^ ν / (ν.factorial : ℝ))) •
            (Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) •
              (((T - μ • 1) ^ ν) (P μ v₀))) +
          Complex.exp (μ * (t : ℂ)) •
            ∑ j ∈ Finset.range ν,
              ((t : ℂ) ^ j / (j.factorial : ℂ)) • (((T - μ • 1) ^ j) (P μ v₀)) := by
      intro μ hμ
      have hμ_re : μ.re = lamMax := (Finset.mem_filter.mp hμ).2
      have hm_kill := (singleToken_top_pow_eq_zero hd V P hP_mem hμ v₀).1
      rw [exp_smul_apply_of_pow_eq_zero Aℂ hm_kill (t : ℂ), ← hm_succ, Finset.sum_range_succ,
        smul_add, add_comm]
      congr 1
      · have hμeq :
            μ * (t : ℂ) = ((lamMax * t : ℝ) : ℂ) + Complex.I * (μ.im : ℂ) * (t : ℂ) := by
          conv_lhs => rw [← Complex.re_add_im μ, hμ_re]
          push_cast
          ring
        rw [hμeq, Complex.exp_add, ← Complex.ofReal_exp, smul_smul,
          clm_sub_smul_pow_apply Aℂ μ ν (P μ v₀), ← Complex.coe_smul, smul_smul]
        congr 1
        push_cast
        ring
      · congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [clm_sub_smul_pow_apply Aℂ μ j (P μ v₀)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact ⟨hz_top_real, hz_top_mem, hz_top_split⟩

/-- When the leading Jordan-block component at a top-real-part eigenvalue `μ₁` is nonzero,
`singleTokenU` is real-valued, its real part lies in `topJordanBlockSubspace hd V`, its norm is
uniformly bounded below by a positive constant `m₀`, and both top-spectral subspaces are
nontrivial. -/
theorem singleToken_u_jordan_and_lb {d : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (P : ℂ → Complexification (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      Complexification (EuclideanSpace ℝ (Fin d)))
    (hP_mem : ∀ μ z, P μ z ∈
      Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ)
    (hP_same : ∀ μ, ∀ z ∈ Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap μ,
      P μ z = z)
    (hP_ne : ∀ μ ν, ν ≠ μ →
      ∀ z ∈ Module.End.maxGenEigenspace (matrixToCLM V).complexify.toLinearMap ν,
        P μ z = 0)
    (hP_conj : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ μ ∈ complexEigenvalues V,
      Complexification.conj (EuclideanSpace ℝ (Fin d)) (P μ (Complexification.ofReal x)) =
        P (star μ) (Complexification.ofReal x))
    (x₀ : EuclideanSpace ℝ (Fin d))
    {μ₁ : ℂ} (hμ₁_top : μ₁ ∈ (complexEigenvalues V).filter fun μ ↦ μ.re = topEigenRealPart hd V)
    (hw₁_ne : (((matrixToCLM V).complexify.toLinearMap - μ₁ • 1) ^
      (maxTopJordanBlockSize hd V - 1)) (P μ₁ (Complexification.ofReal x₀)) ≠ 0) :
    (∀ t : ℝ, singleTokenU hd V P x₀ t =
      Complexification.ofReal (singleTokenU hd V P x₀ t).re) ∧
    (∀ t : ℝ, (singleTokenU hd V P x₀ t).re ∈ topJordanBlockSubspace hd V) ∧
    (∃ m₀ > 0, ∀ t : ℝ, m₀ ≤ ‖(singleTokenU hd V P x₀ t).re‖) ∧
    topJordanBlockSubspace hd V ≠ ⊥ ∧
    topRealPartSubspace hd V ≠ ⊥ := by
  let E := EuclideanSpace ℝ (Fin d)
  let ℂE := Complexification E
  let T : Module.End ℂ ℂE := (matrixToCLM V).complexify.toLinearMap
  let S_top := (complexEigenvalues V).filter fun μ ↦ μ.re = topEigenRealPart hd V
  let ν := maxTopJordanBlockSize hd V - 1
  let v₀ := Complexification.ofReal x₀
  let w : ℂ → ℂE := fun μ ↦ ((T - μ • 1) ^ ν) (P μ v₀)
  have hu_conj : ∀ t : ℝ, Complexification.conj E (singleTokenU hd V P x₀ t) =
      singleTokenU hd V P x₀ t := fun t ↦ by
    change Complexification.conj E
        (∑ μ ∈ S_top, Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) • w μ) =
      ∑ μ ∈ S_top, Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) • w μ
    rw [map_sum]
    refine Finset.sum_bij (fun μ _ ↦ star μ)
      (fun μ hμ ↦ by
        rw [Finset.mem_filter] at hμ ⊢
        exact ⟨mem_complexEigenvalues_conj hμ.1, by simpa using hμ.2⟩)
      (fun _ _ _ _ h ↦ star_injective h)
      (fun μ hμ ↦ ⟨star μ, by
        rw [Finset.mem_filter] at hμ ⊢
        exact ⟨mem_complexEigenvalues_conj hμ.1, by simpa using hμ.2⟩, star_star μ⟩)
      (fun μ hμ ↦ ?_)
    have hμ_mem : μ ∈ complexEigenvalues V := (Finset.mem_filter.mp hμ).1
    rw [map_smulₛₗ]
    congr 1
    · rw [← starRingEnd_apply, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I]
    · rw [conj_sub_smul_pow, hP_conj x₀ μ hμ_mem]
  have hu_real : ∀ t : ℝ, singleTokenU hd V P x₀ t =
      Complexification.ofReal (singleTokenU hd V P x₀ t).re := fun t ↦ by
    apply Complexification.ext
    · simp
    · have him := congrArg Complexification.im (hu_conj t)
      rw [Complexification.conj_im] at him
      have h2 : (singleTokenU hd V P x₀ t).im = 0 := by
        have : (singleTokenU hd V P x₀ t).im + (singleTokenU hd V P x₀ t).im = 0 := by
          nth_rw 1 [← him]; abel
        rw [← two_smul ℝ] at this
        exact (smul_eq_zero.mp this).resolve_left two_ne_zero
      simp [h2]
  have hm_pos : 1 ≤ maxTopJordanBlockSize hd V := by
    rw [maxTopJordanBlockSize_def]
    exact (one_le_jordanHeight_of_mem (Finset.mem_filter.mp hμ₁_top).1).trans
      (Finset.le_sup' (jordanHeight V) hμ₁_top)
  have hm_succ : ν + 1 = maxTopJordanBlockSize hd V := Nat.sub_add_cancel hm_pos
  have hu_mem_jordan : ∀ t : ℝ, (singleTokenU hd V P x₀ t).re ∈ topJordanBlockSubspace hd V :=
    fun t ↦ by
      refine mem_topJordanBlockSubspace_of_ofReal hd V ?_
      rw [← hu_real t]
      change (∑ μ ∈ S_top, Complex.exp (Complex.I * (μ.im : ℂ) * (t : ℂ)) • w μ) ∈ _
      refine Submodule.sum_mem _ fun μ hμ ↦
        Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ?_)
      refine Submodule.smul_mem _ _ (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
      · rw [LinearMap.mem_ker]
        have hm_kill := (singleToken_top_pow_eq_zero hd V P hP_mem hμ v₀).2
        change (T - μ • 1) (((T - μ • 1) ^ ν) (P μ v₀)) = 0
        rw [← mul_apply_eq_comp, ← pow_succ', hm_succ]
        exact hm_kill
      · refine ⟨⟨P μ v₀, hP_mem μ v₀⟩, rfl⟩
  have hw_mem : ∀ μ ∈ S_top, w μ ∈ T.maxGenEigenspace μ := fun μ _ ↦ by
    change ((T - μ • (1 : Module.End ℂ ℂE)) ^ ν) (P μ v₀) ∈ T.genEigenspace μ ⊤
    have hcomm : Commute T ((T - μ • (1 : Module.End ℂ ℂE)) ^ ν) :=
      ((Commute.refl T).sub_right ((Commute.one_right T).smul_right μ)).pow_right ν
    exact T.mapsTo_genEigenspace_of_comm hcomm μ ⊤ (hP_mem μ v₀)
  obtain ⟨m₀, hm₀_pos, hm₀_bound⟩ :=
    torus_min_norm_pos T P hP_same hP_ne S_top w hw_mem hμ₁_top hw₁_ne
  have hm₀_re : ∀ t : ℝ, m₀ ≤ ‖(singleTokenU hd V P x₀ t).re‖ := fun t ↦ by
    have h := hm₀_bound t
    change m₀ ≤ ‖singleTokenU hd V P x₀ t‖ at h
    rwa [hu_real t, Complexification.norm_ofReal] at h
  have hL_jordan_ne_bot : topJordanBlockSubspace hd V ≠ ⊥ := by
    intro hbot
    have h0 := hu_mem_jordan 0
    rw [hbot, Submodule.mem_bot] at h0
    have hle := hm₀_re 0
    rw [h0, norm_zero] at hle
    linarith
  have hL_real_ne_bot : topRealPartSubspace hd V ≠ ⊥ := fun hbot ↦
    hL_jordan_ne_bot (le_bot_iff.mp (hbot ▸ topJordanBlockSubspace_le_topRealPartSubspace hd V))
  exact ⟨hu_real, hu_mem_jordan, ⟨m₀, hm₀_pos, hm₀_re⟩, hL_jordan_ne_bot, hL_real_ne_bot⟩

end SingleTokenSpectral

end Papers.arxiv_2411_04990
