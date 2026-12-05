module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import Mathlib.Analysis.BoundedVariation
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
import TauCeti.Analysis.Distribution.Constancy.Line
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# One-Dimensional BV Densities, Coordinate Cubes, 2-Skeletons, and Grid Refinements

This module establishes four foundational components for extended divergence-measure fields and
Cauchy fluxes in Euclidean space:
1. **One-dimensional BV density criterion**: finite signed Borel measures $\tau, \sigma$ supported
   on $(0, \infty)$ with $\tau' = \sigma$ in $\mathcal{D}'((0, \infty))$ satisfy
   $|\tau| \ll \mathcal{L}^1 \mathbin{\llcorner} (0, \infty)$ and
   $\tau = T \, \mathcal{L}^1 \mathbin{\llcorner} (0, \infty)$ for $T \in \mathrm{BV}((0, \infty))$.
2. **Coordinate cubes, $2$-skeletons, and half-spaces**: `openCube`, `closedCube`,
   `cubeTwoSkeleton`, `coordHalfSpacePos`, `coordHalfSpaceNeg`, `coordHyperplane`, face partitions,
   local collar identities, and countability of hyperplane atoms for finite measures.
3. **Transversal $2$-skeleton sweeps and generic null intersections**: unit directions `goodDirV`
   and `goodDirW`, Borel measurability of `skeletonSweep`, $M$-fold empty intersection
   ($M = 2n(n-1) + 1$), and countability ($\mathcal{L}^1$-nullity) of positive-mass translates.
4. **Shifted rational cube bases and disjoint grid refinements**: open-set exhaustion by shifted
   rational cubes and refinement of finite cube families into pairwise disjoint grid subcubes.

## Main declarations

* `exists_bv_density_of_distributional_deriv_eq_smooth`,
  `exists_bv_density_of_distributional_deriv_eq`.
* `openCube`, `closedCube`,
  `cubeTwoSkeleton`,
  `coordHalfSpacePos`,
  `coordHalfSpaceNeg`,
  `coordHyperplane`.
* `frontier_openCube_eq_iUnion_faces`,
  `pairwise_disjoint_openFaces`,
  `collarPos_inter_openCube`,
  `collarNeg_inter_openCube`,
  `countable_coordHyperplane_measure_ne_zero`.
* `goodDirV`, `goodDirW`,
  `skeletonSweep`,
  `iInter_translate_skeletonSweep_eq_empty`,
  `countable_translate_skeletonSweep_measure_ne_zero`.
* `open_eq_iUnion_shifted_rat_openCube`,
  `exists_disjoint_openCube_refinement`.

## Source correspondence

* Source: `arXiv:2410.09214v1` (`main.tex`).
* Lemma 4.2 (`\label{lem:1d-bv}`, Eq. `\label{eq:weakform_taudiff}`):
  `exists_bv_density_of_distributional_deriv_eq`,
  `exists_bv_density_of_distributional_deriv_eq_smooth`.
* Section 7.2 (`\label{defn:good_hyperplanes}`) and Lemma 7.9 (`\label{lem:cube_localisation}`):
  `openCube`, `closedCube`, `cubeTwoSkeleton`, `coordHalfSpacePos`, `coordHalfSpaceNeg`,
  `coordHyperplane`, `frontier_openCube_eq_iUnion_faces`, `pairwise_disjoint_openFaces`,
  `collarPos_inter_*`, `collarNeg_inter_*`, `countable_coordHyperplane_measure_ne_zero`,
  `volume_coordHyperplane_measure_ne_zero`.
* Lemma 7.10 Steps 1.1–1.2 (`\label{lem:good_cubes}`, Eqs. `\label{eq:Mintersection_empty}`,
  `\label{eq:kint_mu_null}`): `goodDirV`, `goodDirW`, `skeletonSweep`,
  `measurableSet_skeletonSweep`, `iInter_translate_skeletonSweep_eq_empty`,
  `exists_countable_kInter_translate_skeletonSweep_measure_eq_zero`,
  `countable_translate_skeletonSweep_measure_ne_zero`,
  `volume_translate_skeletonSweep_measure_ne_zero`.
* Lemma 9.3 (`\label{lem:good_cube_collection}`) and Lemma 9.4 Step 1
  (`\label{lem:good_cube_union}`): `open_eq_iUnion_shifted_rat_openCube_closedCube_subset`,
  `open_eq_iUnion_shifted_rat_openCube`, `exists_disjoint_openCube_refinement`.

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter TopologicalSpace LineDeriv
open scoped ENNReal Topology Distributions ContDiff CompactlySupported

namespace Papers.arxiv_2410_09214

open MeasureTheory

/-! ### 1. One-dimensional distributional derivative criterion for BV densities -/

section OneDimBV

private lemma boundedVariationOn_apply_Iic {E : Type*} [NormedAddCommGroup E]
    (ν : VectorMeasure ℝ E) [IsFiniteMeasure ν.variation] :
    BoundedVariationOn (fun t : ℝ ↦ ν (Iic t)) univ := by
  have hle : eVariationOn (fun t : ℝ ↦ ν (Iic t)) univ ≤ ν.variation univ := by
    refine iSup_le ?_
    rintro ⟨m, u, hu, -⟩
    have hstep (k : ℕ) :
        edist (ν (Iic (u (k + 1)))) (ν (Iic (u k))) ≤ ν.variation (Ioc (u k) (u (k + 1))) := by
      have hunion : Iic (u k) ∪ Ioc (u k) (u (k + 1)) = Iic (u (k + 1)) :=
        Iic_union_Ioc_eq_Iic (hu (Nat.le_succ k))
      have hdisj_k : Disjoint (Iic (u k)) (Ioc (u k) (u (k + 1))) :=
        disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx hy.1
      have hadd : ν (Iic (u (k + 1))) = ν (Iic (u k)) + ν (Ioc (u k) (u (k + 1))) := by
        rw [← hunion]
        exact ν.of_union hdisj_k measurableSet_Iic measurableSet_Ioc
      rw [eDist_eq_eNorm_sub, hadd, add_sub_cancel_left]
      exact ν.eNorm_measure_le_variation _
    have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint (fun k ↦ Ioc (u k) (u (k + 1))) := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact disjoint_left.mpr fun _ hti htj ↦
          not_lt_of_ge (hti.2.trans (hu (Nat.succ_le_of_lt hlt))) htj.1
      · exact disjoint_left.mpr fun _ hti htj ↦
          not_lt_of_ge (htj.2.trans (hu (Nat.succ_le_of_lt hgt))) hti.1
    calc
      ∑ k ∈ Finset.range m, edist (ν (Iic (u (k + 1)))) (ν (Iic (u k)))
        ≤ ∑ k ∈ Finset.range m, ν.variation (Ioc (u k) (u (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ν.variation (⋃ k ∈ Finset.range m, Ioc (u k) (u (k + 1))) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc).symm
      _ ≤ ν.variation univ := measure_mono (subset_univ _)
  exact (hle.trans_lt (measure_lt_top ν.variation univ)).ne

private lemma eq_zero_of_variation_compl_Ioi_eq_zero_of_testFunction
    (μ : SignedMeasure ℝ) (hμ : μ.variation (Ioi (0 : ℝ))ᶜ = 0)
    (htest : ∀ φ : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ),
      ∫ᵛ t, φ t ∂[ContinuousLinearMap.mul ℝ ℝ; μ] = 0) :
    μ = 0 := by
  let Ω : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
  refine VectorMeasure.eq_zero_of_integral_eq_zero_on_compactlySupported μ fun f ↦ ?_
  let χ : ℕ → ℝ → ℝ := fun k t ↦ Real.smoothTransition (((k : ℝ) + 1) * t - 1)
  let g : ℕ → ℝ → ℝ := fun k t ↦ χ k t * f t
  have hg_cont (k : ℕ) : Continuous (g k) :=
    (Real.smoothTransition.continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).mul f.continuous
  have hg_bound (k : ℕ) (t : ℝ) : ‖g k t‖ ≤ ‖f t‖ := by
    simp only [g, χ, norm_mul]
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have hgk_zero (k : ℕ) : ∫ᵛ t, g k t ∂[ContinuousLinearMap.mul ℝ ℝ; μ] = 0 := by
    let K : Set ℝ := Ici (1 / ((k : ℝ) + 1)) ∩ tsupport f
    have hg_supp : Function.support (g k) ⊆ K := by
      intro t ht
      have hχ0 : χ k t ≠ 0 := fun h0 ↦ ht (by simp [g, h0])
      have hf0 : f t ≠ 0 := fun h0 ↦ ht (by simp [g, h0])
      refine ⟨?_, subset_tsupport f hf0⟩
      by_contra hlt
      rw [mem_Ici, not_le] at hlt
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hmul : ((k : ℝ) + 1) * t < 1 := (lt_div_iff₀' hkpos).mp hlt
      exact hχ0 (Real.smoothTransition.zero_of_nonpos (by linarith))
    have hK_closed : IsClosed K := isClosed_Ici.inter (isClosed_tsupport f)
    have hK_compact : IsCompact K :=
      f.hasCompactSupport.isCompact.of_isClosed_subset hK_closed inter_subset_right
    have hgK : tsupport (g k) ⊆ K := closure_minimal hg_supp hK_closed
    have hKΩ : K ⊆ (Ω : Set ℝ) := fun t ht ↦
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) ht.1
    obtain ⟨δ, hδ, hδΩ⟩ := hK_compact.exists_cthickening_subset_open Ω.isOpen hKΩ
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    let M : ℝ := (μ.variation univ).toReal + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨φ, -, hφ_dist⟩ :=
      (hg_cont k).exists_testFunction_dist_le hK_compact hgK hδ hδΩ (ε := ε / M)
        (div_pos hε hM_pos)
    have hg_int : μ.Integrable (g k) :=
      (hg_cont k).integrable_of_hasCompactSupport
        (hK_compact.of_isClosed_subset (isClosed_tsupport _) hgK)
    have hφ_int : μ.Integrable φ :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    rw [show ∫ᵛ t, g k t ∂[ContinuousLinearMap.mul ℝ ℝ; μ] =
        ∫ᵛ t, (g k t - φ t) ∂[ContinuousLinearMap.mul ℝ ℝ; μ] by
      rw [VectorMeasure.integral_fun_sub hg_int hφ_int, htest φ, sub_zero]]
    have henorm : ‖∫ᵛ t, (g k t - φ t) ∂[ContinuousLinearMap.mul ℝ ℝ; μ]‖ₑ ≤
        ENNReal.ofReal (ε / M) * μ.variation univ := by
      have hmul_norm : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by simp
      calc
        ‖∫ᵛ t, (g k t - φ t) ∂[ContinuousLinearMap.mul ℝ ℝ; μ]‖ₑ
          ≤ ENNReal.ofReal (ε / M) * ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * μ.variation univ := by
            refine VectorMeasure.eNorm_integral_le_of_eNorm_le_const (ae_of_all _ fun t ↦ ?_)
            rw [← ofReal_norm, Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
            exact ENNReal.ofReal_le_ofReal (hφ_dist t)
        _ ≤ ENNReal.ofReal (ε / M) * 1 * μ.variation univ := by gcongr
        _ = ENNReal.ofReal (ε / M) * μ.variation univ := by rw [mul_one]
    have hfin : ENNReal.ofReal (ε / M) * μ.variation univ ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hstep := ENNReal.toReal_mono hfin henorm
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos hε hM_pos).le] at hstep
    have hvar_le : (μ.variation univ).toReal ≤ M := by simp [M]
    calc
      ‖∫ᵛ t, (g k t - φ t) ∂[ContinuousLinearMap.mul ℝ ℝ; μ]‖
        ≤ ε / M * (μ.variation univ).toReal := hstep
      _ ≤ ε / M * M := by gcongr
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  set j := μ.toJordanDecomposition
  have hv : j.posPart + j.negPart = μ.variation := SignedMeasure.totalVariation_eq_variation μ
  have hpos_compl : j.posPart (Ioi (0 : ℝ))ᶜ = 0 :=
    nonpos_iff_eq_zero.mp (((hv ▸ Measure.le_add_right le_rfl) _).trans hμ.le)
  have hneg_compl : j.negPart (Ioi (0 : ℝ))ᶜ = 0 :=
    nonpos_iff_eq_zero.mp (((hv ▸ Measure.le_add_left le_rfl) _).trans hμ.le)
  have hlim_measure (ν : Measure ℝ) [IsFiniteMeasure ν] (hν0 : ν (Ioi (0 : ℝ))ᶜ = 0) :
      Tendsto (fun k ↦ ∫ t, g k t ∂ν) atTop (𝓝 (∫ t, f t ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
      (fun k ↦ (hg_cont k).aestronglyMeasurable)
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm
      (fun k ↦ ae_of_all _ (hg_bound k)) ?_
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hν0
    by_contra htpos
    rw [mem_compl_iff, not_not, mem_Ioi] at htpos
    apply ht
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / t)
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hk' : 2 / t < (k : ℝ) := hK₀.trans_le (Nat.cast_le.mpr hk)
    have h2t : 2 < ((k : ℝ) + 1) * t := by linarith [(div_lt_iff₀ htpos).mp hk']
    have hχ1 : χ k t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [g, hχ1]
  have hf_int : μ.Integrable f :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hgk_int (k : ℕ) : μ.Integrable (g k) :=
    hf_int.norm.mono' (hg_cont k).aestronglyMeasurable (ae_of_all _ (hg_bound k))
  have hlim : Tendsto (fun k ↦ ∫ᵛ t, g k t ∂[ContinuousLinearMap.mul ℝ ℝ; μ]) atTop
      (𝓝 (∫ᵛ t, f t ∂[ContinuousLinearMap.mul ℝ ℝ; μ])) := by
    simp_rw [fun k ↦ VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ
      (hgk_int k), VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ hf_int]
    exact (hlim_measure j.posPart hpos_compl).sub (hlim_measure j.negPart hneg_compl)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hgk_zero k).symm)

/-- If finite signed Borel measures `τ` and `σ` vanish outside `(0, ∞)` and satisfy `τ' = σ`
against smooth compactly supported test functions on `(0, ∞)`, then `|τ|` is absolutely continuous
with respect to Lebesgue measure on `(0, ∞)` and `τ` has a density `T ∈ BV((0, ∞))` of bounded
pointwise and distributional variation on `(0, ∞)`. -/
theorem exists_bv_density_of_distributional_deriv_eq_smooth
    (τ σ : SignedMeasure ℝ)
    (hτ : τ.variation (Ioi (0 : ℝ))ᶜ = 0)
    (hσ : σ.variation (Ioi (0 : ℝ))ᶜ = 0)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
      -∫ᵛ t, deriv ψ t ∂[ContinuousLinearMap.mul ℝ ℝ; τ] =
        ∫ᵛ t, ψ t ∂[ContinuousLinearMap.mul ℝ ℝ; σ]) :
    τ.variation ≪ (volume : Measure ℝ).restrict (Ioi 0) ∧
      ∃ T : ℝ → ℝ,
        TauCeti.MemBV volume ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ T ∧
        BoundedVariationOn T (Ioi 0) ∧
        τ = ((volume : Measure ℝ).restrict (Ioi 0)).withDensityᵥ T := by
  let Ω : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
  have hΩ_conn : IsConnected (Ω : Set ℝ) :=
    (convex_Ioi (0 : ℝ)).isConnected ⟨1, mem_Ioi.mpr zero_lt_one⟩
  let v : ℝ → ℝ := fun t ↦ σ (Iic t)
  have hσ_compl : σ (Ioi (0 : ℝ))ᶜ = 0 :=
    eNorm_eq_zero.mp (nonpos_iff_eq_zero.mp ((σ.eNorm_measure_le_variation _).trans hσ.le))
  have hv_Ioc {t : ℝ} (ht : 0 < t) : σ (Ioc 0 t) = v t := by
    have hunion : (Ioi (0 : ℝ))ᶜ ∪ Ioc 0 t = Iic t := by
      rw [compl_Ioi]
      exact Iic_union_Ioc_eq_Iic ht.le
    have hdisj : Disjoint (Ioi (0 : ℝ))ᶜ (Ioc 0 t) := by
      rw [compl_Ioi]
      exact disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx hy.1
    have hadd := σ.of_union hdisj measurableSet_Ioi.compl measurableSet_Ioc
    rw [hunion, hσ_compl, zero_add] at hadd
    exact hadd.symm
  have hv_bv : BoundedVariationOn v univ := boundedVariationOn_apply_Iic σ
  have hv_loc : LocallyIntegrableOn v Ω volume :=
    (hv_bv.memLp_top.locallyIntegrable le_top).locallyIntegrableOn _
  let Dτ : 𝓓'(Ω, ℝ) :=
    Distribution.ofFun Ω (fun _ ↦ (1 : ℝ)) τ.toJordanDecomposition.posPart ⊤ -
      Distribution.ofFun Ω (fun _ ↦ (1 : ℝ)) τ.toJordanDecomposition.negPart ⊤
  let D : 𝓓'(Ω, ℝ) := Dτ - Distribution.ofFun Ω v volume ⊤
  have hDτ_apply (φ : 𝓓(Ω, ℝ)) :
      Dτ φ = ∫ᵛ t, φ t ∂[ContinuousLinearMap.mul ℝ ℝ; τ] := by
    have hφ_int : τ.Integrable φ :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    change Distribution.ofFun Ω (fun _ ↦ (1 : ℝ)) τ.toJordanDecomposition.posPart ⊤ φ -
      Distribution.ofFun Ω (fun _ ↦ (1 : ℝ)) τ.toJordanDecomposition.negPart ⊤ φ = _
    rw [Distribution.ofFun_apply (locallyIntegrableOn_const 1),
      Distribution.ofFun_apply (locallyIntegrableOn_const 1),
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart τ hφ_int]
    simp
  have hmul_eq : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      ContinuousLinearMap.mul ℝ ℝ := by ext; simp
  have hD_deriv : ∂_{(1 : ℝ)} D = 0 := by
    ext φ
    rw [Distribution.lineDerivOp_apply_apply]
    change D (-∂_{(1 : ℝ)} φ) = 0
    rw [map_neg, neg_eq_zero]
    change Dτ (∂_{(1 : ℝ)} φ) - Distribution.ofFun Ω v volume ⊤ (∂_{(1 : ℝ)} φ) = 0
    rw [hDτ_apply (∂_{(1 : ℝ)} φ), Distribution.ofFun_apply hv_loc]
    have hdφ_eq : ((∂_{(1 : ℝ)} φ : 𝓓(Ω, ℝ)) : ℝ → ℝ) = deriv φ :=
      funext fun t ↦ TestFunction.lineDerivOp_one_apply_eq_deriv φ t
    have h1 := hweak φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
    have h2 := σ.integral_deriv_smul_apply_Iic_eq_neg_integral
      (φ := (φ : ℝ → ℝ)) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    rw [hdφ_eq]
    simp only [smul_eq_mul] at h2 ⊢
    rw [hmul_eq] at h2
    linarith
  obtain ⟨c, hc, -⟩ := D.existsUnique_eq_ofFun_const_of_lineDerivOp_eq_zero hΩ_conn hD_deriv
  let w : ℝ → ℝ := fun t ↦ v t + c
  let T : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun t ↦ σ (Ioc 0 t) + c
  have hTw {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) : T t = w t := by
    simp only [T, indicator_of_mem ht, w, hv_Ioc ht]
  have hw_bv : BoundedVariationOn w univ := by
    simp only [BoundedVariationOn, eVariationOn, w, edist_add_right]
    exact hv_bv
  have hT_bv : BoundedVariationOn T (Ioi 0) := by
    rw [BoundedVariationOn, eVariationOn.congr fun _ ht ↦ hTw ht]
    exact hw_bv.mono (subset_univ _)
  have hT_eq_ind : T = (Ioi (0 : ℝ)).indicator w := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, hTw ht]
    · simp [T, ht]
  have hT_meas : Measurable T := hT_eq_ind ▸ hw_bv.measurable.indicator measurableSet_Ioi
  have hpair (φ : 𝓓(Ω, ℝ)) :
      ∫ᵛ t, φ t ∂[ContinuousLinearMap.mul ℝ ℝ; τ] = ∫ t, φ t * T t := by
    have hDc : D φ = Distribution.ofFun Ω (fun _ ↦ c) volume ⊤ φ :=
      congrArg (fun S : 𝓓'(Ω, ℝ) ↦ S φ) hc
    change Dτ φ - Distribution.ofFun Ω v volume ⊤ φ = _ at hDc
    rw [hDτ_apply φ, Distribution.ofFun_apply hv_loc,
      Distribution.ofFun_apply (locallyIntegrableOn_const c)] at hDc
    have hint_v : Integrable (fun t ↦ φ t * v t) volume := by
      simpa [smul_eq_mul] using φ.integrable_smul hv_loc
    have hint_c : Integrable (fun t ↦ φ t * c) volume := by
      simpa [smul_eq_mul] using φ.integrable_smul (locallyIntegrableOn_const c)
    have hτ_eq : ∫ᵛ t, φ t ∂[ContinuousLinearMap.mul ℝ ℝ; τ] = ∫ t, (φ t * v t + φ t * c) := by
      rw [integral_add hint_v hint_c]
      simp only [smul_eq_mul] at hDc
      linarith
    rw [hτ_eq]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp [hTw ht, w, mul_add]
    · simp [φ.zero_on_compl ht]
  have hT_loc : LocallyIntegrableOn T Ω volume :=
    ((hw_bv.memLp_top.locallyIntegrable le_top).locallyIntegrableOn _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ (hTw ht).symm)
  let G : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ ContinuousLinearMap.mul ℝ ℝ (T t)
  have hG_loc : LocallyIntegrableOn G Ω volume :=
    (ContinuousLinearMap.mul ℝ ℝ).locallyIntegrableOn_comp hT_loc
  have hG_norm (t : ℝ) : ‖G t‖ = ‖T t‖ := by
    refine le_antisymm ?_ (by simp [G])
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by simp [G]
  have hT_lintegral : ∫⁻ t in Ioi (0 : ℝ), ‖T t‖ₑ ∂volume ≤ τ.variation univ := by
    have hdual := hG_loc.iSup_ofReal_integral_apply_eq_setLIntegral_enorm
    have hGn : ∫⁻ t in Ω, ‖G t‖ₑ ∂volume = ∫⁻ t in Ioi (0 : ℝ), ‖T t‖ₑ ∂volume :=
      lintegral_congr fun t ↦ by simp [← ofReal_norm, hG_norm]
    rw [← hGn, ← hdual]
    refine iSup₂_le fun φ hφ ↦ ?_
    have heq : ∫ t, G t (φ t) = ∫ᵛ t, φ t ∂[ContinuousLinearMap.mul ℝ ℝ; τ] := by
      rw [hpair φ]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [G, mul_comm])
    rw [heq]
    refine (Real.ofReal_le_eNorm _).trans ?_
    have hφ_enorm : ∀ᵐ t ∂τ.variation, ‖φ t‖ₑ ≤ 1 := ae_of_all _ fun t ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hφ t)
    have hmul_enorm : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by simp
    calc
      ‖∫ᵛ t, φ t ∂[ContinuousLinearMap.mul ℝ ℝ; τ]‖ₑ
        ≤ 1 * ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * τ.variation univ :=
          VectorMeasure.eNorm_integral_le_of_eNorm_le_const hφ_enorm
      _ ≤ 1 * 1 * τ.variation univ := by gcongr
      _ = τ.variation univ := by rw [one_mul, one_mul]
  have hT_int : IntegrableOn T (Ioi 0) volume :=
    ⟨hT_meas.aestronglyMeasurable, hT_lintegral.trans_lt (measure_lt_top τ.variation univ)⟩
  have hT_tv : TauCeti.totalVariationOn volume Ω T < (⊤ : ℝ≥0∞) := by
    have hae : T =ᵐ[volume.restrict (Ω : Set ℝ)] w :=
      ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun _ ht ↦ hTw ht
    rw [TauCeti.totalVariationOn_congr_ae hae]
    exact hw_bv.totalVariationOn_lt_top Ω
  let ν : SignedMeasure ℝ := ((volume : Measure ℝ).restrict (Ioi 0)).withDensityᵥ T
  have hν_compl : ν.variation (Ioi (0 : ℝ))ᶜ = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    have hdisj_compl : (Ioi (0 : ℝ))ᶜ ∩ Ioi 0 = ∅ := compl_inter_self (Ioi 0)
    calc
      ν.variation (Ioi (0 : ℝ))ᶜ
        ≤ (((volume : Measure ℝ).restrict (Ioi 0)).withDensity fun t ↦ ‖T t‖ₑ) (Ioi (0 : ℝ))ᶜ :=
          Measure.variation_withDensityᵥ_le _ _ _
      _ = ∫⁻ t in (Ioi (0 : ℝ))ᶜ, ‖T t‖ₑ ∂(volume : Measure ℝ).restrict (Ioi 0) :=
          withDensity_apply _ measurableSet_Ioi.compl
      _ = ∫⁻ t in (Ioi (0 : ℝ))ᶜ ∩ Ioi 0, ‖T t‖ₑ ∂volume := by
          rw [Measure.restrict_restrict measurableSet_Ioi.compl]
      _ = 0 := by rw [hdisj_compl, setLIntegral_empty]
  have hτ_eq_ν : τ = ν := by
    apply sub_eq_zero.mp
    refine eq_zero_of_variation_compl_Ioi_eq_zero_of_testFunction (τ - ν) ?_ fun φ ↦ ?_
    · refine nonpos_iff_eq_zero.mp ?_
      calc
        (τ - ν).variation (Ioi (0 : ℝ))ᶜ
          ≤ (τ.variation + ν.variation) (Ioi (0 : ℝ))ᶜ := VectorMeasure.variation_sub_le _
        _ = τ.variation (Ioi (0 : ℝ))ᶜ + ν.variation (Ioi (0 : ℝ))ᶜ := add_apply _ _ _
        _ = 0 := by rw [hτ, hν_compl, add_zero]
    · have hφ_τ : τ.Integrable φ :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      have hφ_ν : ν.Integrable φ :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      rw [VectorMeasure.integral_sub_vectorMeasure hφ_τ hφ_ν, hpair φ,
        VectorMeasure.integral_mul_withDensityᵥ hT_int,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by simp [φ.zero_on_compl ht],
        sub_self]
  exact ⟨hτ_eq_ν ▸ Measure.variation_withDensityᵥ_absolutelyContinuous _ _,
    T, TauCeti.memBV_iff.mpr ⟨hT_int, hT_tv⟩, hT_bv, hτ_eq_ν⟩

/-- If finite signed Borel measures `τ` and `σ` vanish outside `(0, ∞)` and satisfy
`-∫ (deriv ψ) dτ = ∫ ψ dσ` for every compactly supported `C¹` function `ψ` supported in `(0, ∞)`,
then `|τ|` is absolutely continuous with respect to Lebesgue measure on `(0, ∞)` and `τ` is
represented by a density `T ∈ BV((0, ∞))` of bounded pointwise and distributional variation on
`(0, ∞)`. -/
theorem exists_bv_density_of_distributional_deriv_eq
    (τ σ : SignedMeasure ℝ)
    (hτ : τ.variation (Ioi (0 : ℝ))ᶜ = 0)
    (hσ : σ.variation (Ioi (0 : ℝ))ᶜ = 0)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
      -∫ᵛ t, deriv ψ t ∂[ContinuousLinearMap.mul ℝ ℝ; τ] =
        ∫ᵛ t, ψ t ∂[ContinuousLinearMap.mul ℝ ℝ; σ]) :
    τ.variation ≪ (volume : Measure ℝ).restrict (Ioi 0) ∧
      ∃ T : ℝ → ℝ,
        TauCeti.MemBV volume ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ T ∧
        BoundedVariationOn T (Ioi 0) ∧
        τ = ((volume : Measure ℝ).restrict (Ioi 0)).withDensityᵥ T :=
  exists_bv_density_of_distributional_deriv_eq_smooth τ σ hτ hσ fun ψ hψ ↦
    hweak ψ (hψ.of_le (by simp))

end OneDimBV

/-! ### 2. Coordinate cubes, 2-skeletons, half-spaces, and hyperplanes -/

section CubesAndHalfSpaces

variable {n : ℕ}

/-- The open coordinate cube $Q(a, b) = \prod_{i=1}^n (a_i, b_i)$ in `EuclideanSpace ℝ (Fin n)`. -/
def openCube (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Ioo (a i) (b i)}

/-- Unfolding identity for `openCube`. -/
theorem openCube_def (a b : Fin n → ℝ) : openCube a b = {x | ∀ i, x i ∈ Ioo (a i) (b i)} := by rfl

@[simp, grind =] theorem mem_openCube {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openCube a b ↔ ∀ i : Fin n, x i ∈ Ioo (a i) (b i) := by rfl

/-- The closed coordinate cube $\prod_{i=1}^n [a_i, b_i]$ in `EuclideanSpace ℝ (Fin n)`. -/
def closedCube (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (a i) (b i)}

/-- Unfolding identity for `closedCube`. -/
theorem closedCube_def (a b : Fin n → ℝ) : closedCube a b = {x | ∀ i, x i ∈ Icc (a i) (b i)} := by
  rfl

@[simp, grind =] theorem mem_closedCube {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedCube a b ↔ ∀ i : Fin n, x i ∈ Icc (a i) (b i) := by rfl

/-- The codimension-$2$ boundary skeleton $\partial^2 Q(a, b)$ of a coordinate cube. -/
def cubeTwoSkeleton (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ closedCube a b | ∃ i j : Fin n, i ≠ j ∧ (x i = a i ∨ x i = b i) ∧ (x j = a j ∨ x j = b j)}

/-- Unfolding identity for `cubeTwoSkeleton`. -/
theorem cubeTwoSkeleton_def (a b : Fin n → ℝ) :
    cubeTwoSkeleton a b = {x ∈ closedCube a b |
      ∃ i j : Fin n, i ≠ j ∧ (x i = a i ∨ x i = b i) ∧ (x j = a j ∨ x j = b j)} := by rfl

@[grind =] theorem mem_cubeTwoSkeleton {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cubeTwoSkeleton a b ↔ x ∈ closedCube a b ∧
      ∃ i j : Fin n, i ≠ j ∧ (x i = a i ∨ x i = b i) ∧ (x j = a j ∨ x j = b j) := by rfl

/-- The upper open coordinate half-space $H_{i,+}^t = \{x \in \mathbb{R}^n : t < x_i\}$. -/
def coordHalfSpacePos (i : Fin n) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | t < x i}

/-- Unfolding identity for `coordHalfSpacePos`. -/
theorem coordHalfSpacePos_def (i : Fin n) (t : ℝ) : coordHalfSpacePos i t = {x | t < x i} := by rfl

@[simp, grind =] theorem mem_coordHalfSpacePos {i : Fin n} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordHalfSpacePos i t ↔ t < x i := by rfl

/-- The lower open coordinate half-space $H_{i,-}^t = \{x \in \mathbb{R}^n : x_i < t\}$. -/
def coordHalfSpaceNeg (i : Fin n) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | x i < t}

/-- Unfolding identity for `coordHalfSpaceNeg`. -/
theorem coordHalfSpaceNeg_def (i : Fin n) (t : ℝ) : coordHalfSpaceNeg i t = {x | x i < t} := by rfl

@[simp, grind =] theorem mem_coordHalfSpaceNeg {i : Fin n} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordHalfSpaceNeg i t ↔ x i < t := by rfl

/-- The coordinate hyperplane $\{x \in \mathbb{R}^n : x_i = t\}$. -/
def coordHyperplane (i : Fin n) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | x i = t}

/-- Unfolding identity for `coordHyperplane`. -/
theorem coordHyperplane_def (i : Fin n) (t : ℝ) : coordHyperplane i t = {x | x i = t} := by rfl

@[simp, grind =] theorem mem_coordHyperplane {i : Fin n} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordHyperplane i t ↔ x i = t := by rfl

private lemma openCube_eq_preimage_pi (a b : Fin n → ℝ) :
    openCube a b = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) ⁻¹'
      (univ.pi fun i ↦ Ioo (a i) (b i)) := by
  ext x; simp only [mem_openCube, mem_preimage, Set.mem_pi, mem_univ, forall_true_left]; rfl

private lemma closedCube_eq_preimage_pi (a b : Fin n → ℝ) :
    closedCube a b = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) ⁻¹'
      (univ.pi fun i ↦ Icc (a i) (b i)) := by
  ext x; simp only [mem_closedCube, mem_preimage, Set.mem_pi, mem_univ, forall_true_left]; rfl

/-- Every open coordinate cube is open. -/
theorem isOpen_openCube (a b : Fin n → ℝ) : IsOpen (openCube a b) := by
  rw [openCube_eq_preimage_pi]
  exact (isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioo).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).continuous

/-- Every open coordinate cube is Borel measurable. -/
theorem measurableSet_openCube (a b : Fin n → ℝ) : MeasurableSet (openCube a b) :=
  (isOpen_openCube a b).measurableSet

/-- Every closed coordinate cube is closed. -/
theorem isClosed_closedCube (a b : Fin n → ℝ) : IsClosed (closedCube a b) := by
  rw [closedCube_eq_preimage_pi]
  exact (isClosed_set_pi fun i _ ↦ isClosed_Icc).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).continuous

/-- Every closed coordinate cube is compact. -/
theorem isCompact_closedCube (a b : Fin n → ℝ) : IsCompact (closedCube a b) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph
  exact closedCube_eq_preimage_pi a b ▸ e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦
    isCompact_Icc)

/-- Every closed coordinate cube is Borel measurable. -/
theorem measurableSet_closedCube (a b : Fin n → ℝ) : MeasurableSet (closedCube a b) :=
  (isClosed_closedCube a b).measurableSet

/-- Every open coordinate cube is contained in the corresponding closed coordinate cube. -/
theorem openCube_subset_closedCube (a b : Fin n → ℝ) : openCube a b ⊆ closedCube a b :=
  fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

/-- Every upper coordinate half-space is open. -/
theorem isOpen_coordHalfSpacePos (i : Fin n) (t : ℝ) : IsOpen (coordHalfSpacePos i t) :=
  isOpen_lt continuous_const (EuclideanSpace.proj i).continuous

/-- Every upper coordinate half-space is Borel measurable. -/
theorem measurableSet_coordHalfSpacePos (i : Fin n) (t : ℝ) :
    MeasurableSet (coordHalfSpacePos i t) := (isOpen_coordHalfSpacePos i t).measurableSet

/-- Every lower coordinate half-space is open. -/
theorem isOpen_coordHalfSpaceNeg (i : Fin n) (t : ℝ) : IsOpen (coordHalfSpaceNeg i t) :=
  isOpen_lt (EuclideanSpace.proj i).continuous continuous_const

/-- Every lower coordinate half-space is Borel measurable. -/
theorem measurableSet_coordHalfSpaceNeg (i : Fin n) (t : ℝ) :
    MeasurableSet (coordHalfSpaceNeg i t) := (isOpen_coordHalfSpaceNeg i t).measurableSet

/-- Every coordinate hyperplane is closed. -/
theorem isClosed_coordHyperplane (i : Fin n) (t : ℝ) : IsClosed (coordHyperplane i t) :=
  isClosed_eq (EuclideanSpace.proj i).continuous continuous_const

/-- Every coordinate hyperplane is Borel measurable. -/
theorem measurableSet_coordHyperplane (i : Fin n) (t : ℝ) : MeasurableSet (coordHyperplane i t) :=
  (isClosed_coordHyperplane i t).measurableSet

/-- The $2$-skeleton of a cube is contained in the closed cube. -/
theorem cubeTwoSkeleton_subset_closedCube (a b : Fin n → ℝ) :
    cubeTwoSkeleton a b ⊆ closedCube a b := fun _ hx ↦ hx.1

/-- The $2$-skeleton of any coordinate cube is closed. -/
theorem isClosed_cubeTwoSkeleton (a b : Fin n → ℝ) : IsClosed (cubeTwoSkeleton a b) := by
  have heq : cubeTwoSkeleton a b = ⋃ (i : Fin n) (j : Fin n), if i ≠ j then
      closedCube a b ∩ (coordHyperplane i (a i) ∪ coordHyperplane i (b i)) ∩
        (coordHyperplane j (a j) ∪ coordHyperplane j (b j)) else ∅ := by
    ext x; simp only [mem_cubeTwoSkeleton, mem_iUnion]
    refine ⟨fun ⟨hx, i, j, hij, hi, hj⟩ ↦ ⟨i, j, by simp [hij, hx, hi, hj]⟩, fun ⟨i, j, hx⟩ ↦ ?_⟩
    by_cases hij : i = j
    · simp [hij] at hx
    · simp only [Ne, hij, not_false_eq_true, ↓reduceIte, mem_inter_iff, mem_union,
        mem_coordHyperplane] at hx
      exact ⟨hx.1.1, i, j, hij, hx.1.2, hx.2⟩
  rw [heq]
  refine isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦ ?_
  split_ifs
  · exact ((isClosed_closedCube a b).inter
      ((isClosed_coordHyperplane i (a i)).union (isClosed_coordHyperplane i (b i)))).inter
      ((isClosed_coordHyperplane j (a j)).union (isClosed_coordHyperplane j (b j)))
  · exact isClosed_empty

/-- The $2$-skeleton of any coordinate cube is compact. -/
theorem isCompact_cubeTwoSkeleton (a b : Fin n → ℝ) : IsCompact (cubeTwoSkeleton a b) :=
  (isCompact_closedCube a b).of_isClosed_subset (isClosed_cubeTwoSkeleton a b)
    (cubeTwoSkeleton_subset_closedCube a b)

/-- The $2$-skeleton of any coordinate cube is Borel measurable. -/
theorem measurableSet_cubeTwoSkeleton (a b : Fin n → ℝ) : MeasurableSet (cubeTwoSkeleton a b) :=
  (isClosed_cubeTwoSkeleton a b).measurableSet

/-- When $a_i < b_i$ in every coordinate, the closure of `openCube a b` is `closedCube a b`. -/
theorem closure_openCube {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    closure (openCube a b) = closedCube a b := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph
  rw [openCube_eq_preimage_pi, closedCube_eq_preimage_pi]
  change closure (e ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i))) = e ⁻¹' (univ.pi fun i ↦ Icc (a i) (b i))
  rw [← e.preimage_closure, closure_pi_set]; congr 1; ext y
  simp only [Set.mem_pi, mem_univ, forall_true_left]
  exact forall_congr' fun i ↦ by rw [closure_Ioo (hab i).ne]

/-- The interior of `closedCube a b` is `openCube a b`. -/
@[simp] theorem interior_closedCube (a b : Fin n → ℝ) :
    interior (closedCube a b) = openCube a b := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph
  rw [closedCube_eq_preimage_pi, openCube_eq_preimage_pi]
  change interior (e ⁻¹' (univ.pi fun i ↦ Icc (a i) (b i))) =
    e ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i))
  rw [← e.preimage_interior, interior_pi_set finite_univ]; congr 1; ext y
  simp [Set.mem_pi, interior_Icc]

/-- For $a_i < b_i$, `frontier (openCube a b) = closedCube a b \ openCube a b`. -/
theorem frontier_openCube {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    frontier (openCube a b) = closedCube a b \ openCube a b := by
  rw [(isOpen_openCube a b).frontier_eq, closure_openCube hab]

/-- For $a_i < b_i$, `cubeTwoSkeleton a b` lies in `frontier (openCube a b)`. -/
theorem cubeTwoSkeleton_subset_frontier_openCube {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    cubeTwoSkeleton a b ⊆ frontier (openCube a b) := by
  rw [frontier_openCube hab]; rintro x ⟨hx_closed, i, -, -, hxi, -⟩
  exact ⟨hx_closed, fun hx_open ↦ hxi.elim (hx_open i).1.ne' (hx_open i).2.ne⟩

/-- The complement of `closedCube a b` is the union of the outer coordinate half-spaces. -/
theorem compl_closedCube (a b : Fin n → ℝ) :
    (closedCube a b)ᶜ = ⋃ i : Fin n, coordHalfSpaceNeg i (a i) ∪ coordHalfSpacePos i (b i) := by
  ext x; simp only [mem_compl_iff, mem_closedCube, mem_Icc, not_forall, not_and_or, not_le,
    mem_iUnion, mem_union, mem_coordHalfSpaceNeg, mem_coordHalfSpacePos]

/-- When $a_i < b_i$ in every coordinate, `(closure (openCube a b))ᶜ` is the union of the outer
coordinate half-spaces. -/
theorem compl_closure_openCube {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    (closure (openCube a b))ᶜ =
      ⋃ i : Fin n, coordHalfSpaceNeg i (a i) ∪ coordHalfSpacePos i (b i) := by
  rw [closure_openCube hab, compl_closedCube]

/-- The closure of the upper coordinate half-space $\{x : t < x_i\}$ is $\{x : t \le x_i\}$. -/
theorem closure_coordHalfSpacePos (i : Fin n) (t : ℝ) :
    closure (coordHalfSpacePos i t) = {x | t ≤ x i} := by
  refine Subset.antisymm
    (closure_minimal (fun _ hx ↦ Set.mem_ofPred.mpr (le_of_lt (mem_coordHalfSpacePos.mp hx)))
      (isClosed_le continuous_const (EuclideanSpace.proj i).continuous)) fun x hx ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun k : ℕ ↦ x + ((1 : ℝ) / ((k : ℝ) + 1)) • u, fun k ↦ ?_, ?_⟩
  · have hxi : t ≤ x i := Set.mem_ofPred.mp hx
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hu : u i = 1 := rfl
    rw [mem_coordHalfSpacePos, PiLp.add_apply, PiLp.smul_apply, hu, smul_eq_mul, mul_one]; linarith
  · simpa [zero_smul, add_zero] using (tendsto_const_nhds (x := x)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const u)

private lemma preimage_neg_coordHalfSpacePos (i : Fin n) (t : ℝ) :
    (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ⁻¹' coordHalfSpacePos i (-t) =
      coordHalfSpaceNeg i t := by ext x; simp [Homeomorph.neg]

private lemma preimage_neg_coordHalfSpaceNeg (i : Fin n) (t : ℝ) :
    (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ⁻¹' coordHalfSpaceNeg i (-t) =
      coordHalfSpacePos i t := by ext x; simp [Homeomorph.neg]

private lemma preimage_neg_coordHyperplane (i : Fin n) (t : ℝ) :
    (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ⁻¹' coordHyperplane i (-t) =
      coordHyperplane i t := by ext x; simp [Homeomorph.neg, neg_eq_iff_eq_neg]

private lemma preimage_neg_openCube (a b : Fin n → ℝ) :
    (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ⁻¹' openCube (-b) (-a) = openCube a b := by
  ext x; change (-x) ∈ openCube (-b) (-a) ↔ x ∈ openCube a b
  simp only [mem_openCube, Pi.neg_apply, mem_Ioo, PiLp.neg_apply]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma preimage_neg_cubeTwoSkeleton (a b : Fin n → ℝ) :
    (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ⁻¹' cubeTwoSkeleton (-b) (-a) =
      cubeTwoSkeleton a b := by
  ext x; change (-x) ∈ cubeTwoSkeleton (-b) (-a) ↔ x ∈ cubeTwoSkeleton a b
  simp only [mem_cubeTwoSkeleton, mem_closedCube, Pi.neg_apply, mem_Icc, PiLp.neg_apply]
  refine and_congr (forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩) (exists_congr fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ and_congr ?_ ?_) <;>
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩

/-- The closure of the lower coordinate half-space $\{x : x_i < t\}$ is $\{x : x_i \le t\}$. -/
theorem closure_coordHalfSpaceNeg (i : Fin n) (t : ℝ) :
    closure (coordHalfSpaceNeg i t) = {x | x i ≤ t} := by
  rw [← preimage_neg_coordHalfSpacePos, ← (Homeomorph.neg _).preimage_closure,
    closure_coordHalfSpacePos]; ext x; simp [Homeomorph.neg]

/-- The frontier of `coordHalfSpacePos i t` is `coordHyperplane i t`. -/
@[simp, grind =] theorem frontier_coordHalfSpacePos (i : Fin n) (t : ℝ) :
    frontier (coordHalfSpacePos i t) = coordHyperplane i t := by
  rw [(isOpen_coordHalfSpacePos i t).frontier_eq, closure_coordHalfSpacePos]; ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_coordHalfSpacePos, not_lt, mem_coordHyperplane]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.symm.le, h.le⟩⟩

/-- The frontier of `coordHalfSpaceNeg i t` is `coordHyperplane i t`. -/
@[simp, grind =] theorem frontier_coordHalfSpaceNeg (i : Fin n) (t : ℝ) :
    frontier (coordHalfSpaceNeg i t) = coordHyperplane i t := by
  rw [← preimage_neg_coordHalfSpacePos, ← (Homeomorph.neg _).preimage_frontier,
    frontier_coordHalfSpacePos, preimage_neg_coordHyperplane]

/-- The complement of the closure of `coordHalfSpacePos i t` is `coordHalfSpaceNeg i t`. -/
@[simp, grind =] theorem compl_closure_coordHalfSpacePos (i : Fin n) (t : ℝ) :
    (closure (coordHalfSpacePos i t))ᶜ = coordHalfSpaceNeg i t := by
  rw [closure_coordHalfSpacePos]; ext x; simp [not_le]

/-- The complement of the closure of `coordHalfSpaceNeg i t` is `coordHalfSpacePos i t`. -/
@[simp, grind =] theorem compl_closure_coordHalfSpaceNeg (i : Fin n) (t : ℝ) :
    (closure (coordHalfSpaceNeg i t))ᶜ = coordHalfSpacePos i t := by
  rw [closure_coordHalfSpaceNeg]; ext x; simp [not_le]

/-- Translating an open coordinate cube by `x` shifts both endpoint vectors by `x`. -/
@[grind =] theorem image_add_left_openCube (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n → ℝ) :
    (x + ·) '' openCube a b = openCube (fun i ↦ x i + a i) (fun i ↦ x i + b i) := by
  ext y; refine ⟨?_, fun hy ↦ ⟨y - x, fun i ↦ ?_, add_sub_cancel x y⟩⟩
  · rintro ⟨z, hz, rfl⟩ i; exact ⟨by simp; linarith [(hz i).1], by simp; linarith [(hz i).2]⟩
  · obtain ⟨h1, h2⟩ := hy i; exact ⟨by simp at h1 ⊢; linarith, by simp at h2 ⊢; linarith⟩

/-- Translating a closed coordinate cube by `x` shifts both endpoint vectors by `x`. -/
@[grind =] theorem image_add_left_closedCube (x : EuclideanSpace ℝ (Fin n))
    (a b : Fin n → ℝ) :
    (x + ·) '' closedCube a b = closedCube (fun i ↦ x i + a i) (fun i ↦ x i + b i) := by
  ext y; refine ⟨?_, fun hy ↦ ⟨y - x, fun i ↦ ?_, add_sub_cancel x y⟩⟩
  · rintro ⟨z, hz, rfl⟩ i; exact ⟨by simp; linarith [(hz i).1], by simp; linarith [(hz i).2]⟩
  · obtain ⟨h1, h2⟩ := hy i; exact ⟨by simp at h1 ⊢; linarith, by simp at h2 ⊢; linarith⟩

/-- Translating the $2$-skeleton of a cube by `x` shifts both endpoint vectors by `x`. -/
@[grind =] theorem image_add_left_cubeTwoSkeleton (x : EuclideanSpace ℝ (Fin n))
    (a b : Fin n → ℝ) :
    (x + ·) '' cubeTwoSkeleton a b =
      cubeTwoSkeleton (fun i ↦ x i + a i) (fun i ↦ x i + b i) := by
  ext y; constructor
  · rintro ⟨z, ⟨hz_closed, i, j, hij, hzi, hzj⟩, rfl⟩
    refine ⟨image_add_left_closedCube x a b ▸ mem_image_of_mem _ hz_closed, i, j, hij, ?_, ?_⟩
    · rcases hzi with h | h <;> [left; right] <;> simp [h]
    · rcases hzj with h | h <;> [left; right] <;> simp [h]
  · rintro ⟨hy_closed, i, j, hij, hyi, hyj⟩
    rw [← image_add_left_closedCube] at hy_closed
    obtain ⟨z, hz_closed, rfl⟩ := hy_closed
    refine ⟨z, ⟨hz_closed, i, j, hij, ?_, ?_⟩, rfl⟩
    · rcases hyi with h | h <;> [left; right] <;> (simp at h; linarith)
    · rcases hyj with h | h <;> [left; right] <;> (simp at h; linarith)

/-- The intersection of two open coordinate cubes has coordinatewise `max`/`min` endpoints. -/
@[simp, grind =] theorem openCube_inter_openCube (a₁ b₁ a₂ b₂ : Fin n → ℝ) :
    openCube a₁ b₁ ∩ openCube a₂ b₂ =
      openCube (fun i ↦ max (a₁ i) (a₂ i)) (fun i ↦ min (b₁ i) (b₂ i)) := by
  ext x; simp only [mem_inter_iff, mem_openCube, ← forall_and]
  exact forall_congr' fun i ↦ by rw [← mem_inter_iff, Ioo_inter_Ioo]

/-- Parallel coordinate hyperplanes at distinct levels are disjoint. -/
theorem disjoint_coordHyperplane_of_ne (i : Fin n) {s t : ℝ} (hst : s ≠ t) :
    Disjoint (coordHyperplane i s) (coordHyperplane i t) :=
  disjoint_left.mpr fun _ hxs hxt ↦ hst (hxs.symm.trans hxt)

/-- When $a_i < b_i$ in every coordinate, the frontier of `openCube a b` is the union of its $2n$
closed coordinate faces. -/
theorem frontier_openCube_eq_iUnion_faces {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    frontier (openCube a b) =
      ⋃ i : Fin n,
        ((frontier (openCube a b) ∩ coordHyperplane i (a i)) ∪
          (frontier (openCube a b) ∩ coordHyperplane i (b i))) := by
  refine Subset.antisymm ?_ (iUnion_subset fun _ ↦ union_subset inter_subset_left inter_subset_left)
  intro x hx
  have hx' := hx
  rw [frontier_openCube hab, Set.mem_sdiff, mem_openCube, not_forall] at hx'
  obtain ⟨hx_closed, i, hxi⟩ := hx'
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hxi
  rw [mem_iUnion]
  rcases hxi with hle | hge
  · exact ⟨i, Or.inl ⟨hx, le_antisymm hle (hx_closed i).1⟩⟩
  · exact ⟨i, Or.inr ⟨hx, le_antisymm (hx_closed i).2 hge⟩⟩

/-- Outside `cubeTwoSkeleton a b`, the $2n$ open faces
`(frontier (openCube a b) \ cubeTwoSkeleton a b) ∩ coordHyperplane i (a i)` and
`(frontier (openCube a b) \ cubeTwoSkeleton a b) ∩ coordHyperplane i (b i)` are pairwise
disjoint. -/
theorem pairwise_disjoint_openFaces {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    Pairwise (Function.onFun Disjoint fun p : Fin n × Bool ↦
      (frontier (openCube a b) \ cubeTwoSkeleton a b) ∩
        coordHyperplane p.1 (if p.2 then b p.1 else a p.1)) := by
  rintro ⟨i, bi⟩ ⟨j, bj⟩ hpq
  refine disjoint_left.mpr ?_
  rintro x ⟨⟨hx_front, hx_not_skel⟩, hxi⟩ ⟨-, hxj⟩
  rw [frontier_openCube hab] at hx_front
  by_cases hij : i = j
  · subst hij
    have hbb : bi ≠ bj := fun h ↦ hpq (Prod.ext rfl h)
    cases bi <;> cases bj
    · exact hbb rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_coordHyperplane] at hxi hxj
      exact (hab i).ne (hxi.symm.trans hxj)
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_coordHyperplane] at hxi hxj
      exact (hab i).ne (hxj.symm.trans hxi)
    · exact hbb rfl
  · refine hx_not_skel ⟨hx_front.1, i, j, hij, ?_, ?_⟩
    · cases bi <;> [left; right] <;> simpa using hxi
    · cases bj <;> [left; right] <;> simpa using hxj

/-- Local collar localization at the lower face $x_i = a_i$ for `openCube a b`: intersecting with
the collar `openCube (Function.update a i (a i - δ)) (Function.update b i (a i + δ))`
(`δ ≤ b i - a i`) identifies `openCube a b` with `coordHalfSpacePos i (a i)`. -/
theorem collarPos_inter_openCube {a b : Fin n → ℝ} (i : Fin n) {δ : ℝ} (hδ : δ ≤ b i - a i) :
    openCube (Function.update a i (a i - δ)) (Function.update b i (a i + δ)) ∩ openCube a b =
      openCube (Function.update a i (a i - δ)) (Function.update b i (a i + δ)) ∩
        coordHalfSpacePos i (a i) := by
  ext x
  simp only [mem_inter_iff, mem_openCube, mem_coordHalfSpacePos]
  refine ⟨fun ⟨hc, hq⟩ ↦ ⟨hc, (hq i).1⟩, fun ⟨hc, hxi⟩ ↦ ⟨hc, fun j ↦ ?_⟩⟩
  by_cases hji : j = i
  · subst hji
    have hci := hc j
    simp only [Function.update_self, mem_Ioo] at hci
    exact ⟨hxi, by linarith⟩
  · simpa [Function.update_of_ne hji] using hc j

/-- Local collar localization at the lower face $x_i = a_i$ for `(closure (openCube a b))ᶜ`. -/
theorem collarPos_inter_compl_closure_openCube {a b : Fin n → ℝ}
    (hab : ∀ j : Fin n, a j < b j) (i : Fin n) {δ : ℝ} (hδ : δ ≤ b i - a i) :
    openCube (Function.update a i (a i - δ)) (Function.update b i (a i + δ)) ∩
        (closure (openCube a b))ᶜ =
      openCube (Function.update a i (a i - δ)) (Function.update b i (a i + δ)) ∩
        coordHalfSpaceNeg i (a i) := by
  rw [closure_openCube hab]
  ext x
  simp only [mem_inter_iff, mem_openCube, mem_compl_iff, mem_closedCube, mem_coordHalfSpaceNeg]
  refine ⟨fun ⟨hc, hnot⟩ ↦ ⟨hc, ?_⟩,
    fun ⟨hc, hlt⟩ ↦ ⟨hc, fun hclosed ↦ not_lt_of_ge (hclosed i).1 hlt⟩⟩
  by_contra hge
  rw [not_lt] at hge
  refine hnot fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    have hci := hc j
    simp only [Function.update_self, mem_Ioo] at hci
    exact ⟨hge, by linarith⟩
  · have hcj := hc j
    simp only [Function.update_of_ne hji] at hcj
    exact Ioo_subset_Icc_self hcj

private lemma neg_collar_eq (a b : Fin n → ℝ) (i : Fin n) (δ : ℝ) :
    (Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ⁻¹'
        openCube (Function.update (-b) i (-b i - δ)) (Function.update (-a) i (-b i + δ)) =
      openCube (Function.update a i (b i - δ)) (Function.update b i (b i + δ)) := by
  have h1 : -(Function.update b i (b i + δ)) = Function.update (-b) i (-b i - δ) := by
    ext j; by_cases h : j = i <;> simp [h]; ring
  have h2 : -(Function.update a i (b i - δ)) = Function.update (-a) i (-b i + δ) := by
    ext j; by_cases h : j = i <;> simp [h]; ring
  rw [← h1, ← h2, preimage_neg_openCube]

/-- Local collar localization at the upper face $x_i = b_i$ for `openCube a b`. -/
theorem collarNeg_inter_openCube {a b : Fin n → ℝ} (i : Fin n) {δ : ℝ} (hδ : δ ≤ b i - a i) :
    openCube (Function.update a i (b i - δ)) (Function.update b i (b i + δ)) ∩ openCube a b =
      openCube (Function.update a i (b i - δ)) (Function.update b i (b i + δ)) ∩
        coordHalfSpaceNeg i (b i) := by
  have h := congrArg ((Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ⁻¹' ·)
    (collarPos_inter_openCube (a := -b) (b := -a) i (δ := δ) (by simp; linarith))
  simp only [Pi.neg_apply, preimage_inter, neg_collar_eq, preimage_neg_openCube,
    preimage_neg_coordHalfSpacePos] at h
  exact h

/-- Local collar localization at the upper face $x_i = b_i$ for `(closure (openCube a b))ᶜ`. -/
theorem collarNeg_inter_compl_closure_openCube {a b : Fin n → ℝ}
    (hab : ∀ j : Fin n, a j < b j) (i : Fin n) {δ : ℝ} (hδ : δ ≤ b i - a i) :
    openCube (Function.update a i (b i - δ)) (Function.update b i (b i + δ)) ∩
        (closure (openCube a b))ᶜ =
      openCube (Function.update a i (b i - δ)) (Function.update b i (b i + δ)) ∩
        coordHalfSpacePos i (b i) := by
  have hab' : ∀ j : Fin n, (-b) j < (-a) j := fun j ↦ neg_lt_neg (hab j)
  have h := congrArg ((Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ⁻¹' ·)
    (collarPos_inter_compl_closure_openCube hab' i (δ := δ) (by simp; linarith))
  simp only [Pi.neg_apply, preimage_inter, neg_collar_eq, preimage_compl,
    (Homeomorph.neg _).preimage_closure, preimage_neg_openCube,
    preimage_neg_coordHalfSpaceNeg] at h
  exact h

/-- Inside the lower collar (`0 < δ ≤ b i - a i`), the frontier of `openCube a b` coincides with
the lower open face outside `cubeTwoSkeleton a b`. -/
theorem collarPos_inter_frontier_openCube {a b : Fin n → ℝ}
    (hab : ∀ j : Fin n, a j < b j) (i : Fin n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ b i - a i) :
    openCube (Function.update a i (a i - δ)) (Function.update b i (a i + δ)) ∩
        frontier (openCube a b) =
      (frontier (openCube a b) \ cubeTwoSkeleton a b) ∩ coordHyperplane i (a i) := by
  rw [frontier_openCube hab]
  ext x
  simp only [mem_inter_iff, mem_openCube, Set.mem_sdiff, mem_closedCube, mem_cubeTwoSkeleton,
    mem_coordHyperplane]
  constructor
  · rintro ⟨hc, hx_closed, hx_not_open⟩
    have hxi : x i = a i := by
      by_contra hne
      refine hx_not_open fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        have hci := hc j
        simp only [Function.update_self, mem_Ioo] at hci
        exact ⟨lt_of_le_of_ne (hx_closed j).1 (Ne.symm hne), by linarith⟩
      · simpa [Function.update_of_ne hji] using hc j
    refine ⟨⟨⟨hx_closed, hx_not_open⟩, fun ⟨_, j, k, hjk, hj, hk⟩ ↦ hjk ?_⟩, hxi⟩
    have hcoord {m : Fin n} (hm : x m = a m ∨ x m = b m) : m = i := by
      by_contra hmi
      have hcm := hc m
      simp only [Function.update_of_ne hmi, mem_Ioo] at hcm
      rcases hm with h | h <;> linarith
    exact (hcoord hj).trans (hcoord hk).symm
  · rintro ⟨⟨⟨hx_closed, hx_not_open⟩, hx_not_skel⟩, hxi⟩
    refine ⟨fun j ↦ ?_, hx_closed, hx_not_open⟩
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, hxi, mem_Ioo]
      exact ⟨by linarith, by linarith⟩
    · simp only [Function.update_of_ne hji, mem_Ioo]
      have hja : a j ≠ x j := fun h ↦
        hx_not_skel ⟨hx_closed, i, j, Ne.symm hji, Or.inl hxi, Or.inl h.symm⟩
      have hjb : x j ≠ b j := fun h ↦
        hx_not_skel ⟨hx_closed, i, j, Ne.symm hji, Or.inl hxi, Or.inr h⟩
      exact ⟨lt_of_le_of_ne (hx_closed j).1 hja, lt_of_le_of_ne (hx_closed j).2 hjb⟩

/-- Inside the upper collar (`0 < δ ≤ b i - a i`), the frontier of `openCube a b` coincides with
the upper open face outside `cubeTwoSkeleton a b`. -/
theorem collarNeg_inter_frontier_openCube {a b : Fin n → ℝ}
    (hab : ∀ j : Fin n, a j < b j) (i : Fin n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ b i - a i) :
    openCube (Function.update a i (b i - δ)) (Function.update b i (b i + δ)) ∩
        frontier (openCube a b) =
      (frontier (openCube a b) \ cubeTwoSkeleton a b) ∩ coordHyperplane i (b i) := by
  have hab' : ∀ j : Fin n, (-b) j < (-a) j := fun j ↦ neg_lt_neg (hab j)
  have h := congrArg ((Homeomorph.neg (EuclideanSpace ℝ (Fin n))) ⁻¹' ·)
    (collarPos_inter_frontier_openCube hab' i hδ₀ (by simp; linarith))
  simp only [Pi.neg_apply, preimage_inter, neg_collar_eq, preimage_sdiff,
    (Homeomorph.neg _).preimage_frontier, preimage_neg_openCube, preimage_neg_cubeTwoSkeleton,
    preimage_neg_coordHyperplane] at h
  exact h

/-- For any finite measure `μ` on `EuclideanSpace ℝ (Fin n)` and coordinate `i`, at most countably
many parallel coordinate hyperplanes `coordHyperplane i t` carry nonzero `μ`-mass. -/
theorem countable_coordHyperplane_measure_ne_zero
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] (i : Fin n) :
    {t : ℝ | μ (coordHyperplane i t) ≠ 0}.Countable := by
  have heq : {t : ℝ | μ (coordHyperplane i t) ≠ 0} =
      {t : ℝ | 0 < μ {x : EuclideanSpace ℝ (Fin n) | EuclideanSpace.proj i x = t}} := by
    ext t
    simp only [Set.mem_ofPred_eq, pos_iff_ne_zero]
    rfl
  rw [heq]
  exact Measure.countable_meas_level_set_pos (EuclideanSpace.proj i).continuous.measurable

/-- For any finite measure `μ` on `EuclideanSpace ℝ (Fin n)` and coordinate `i`, the set of levels
`t` for which `μ (coordHyperplane i t) ≠ 0` has Lebesgue measure zero. -/
theorem volume_coordHyperplane_measure_ne_zero
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] (i : Fin n) :
    volume {t : ℝ | μ (coordHyperplane i t) ≠ 0} = 0 :=
  (countable_coordHyperplane_measure_ne_zero μ i).measure_zero volume

end CubesAndHalfSpaces

/-! ### 3. Transversal 2-skeleton sweeps and generic null intersections -/

section SkeletonSweep

/-- The normalized vector $v \in \mathbb{R}^n$ proportional to $(1, 2, \dots, n)$. -/
noncomputable def goodDirV (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ ((j : ℕ) + 1 : ℝ))
  ‖v₀‖⁻¹ • v₀

/-- Unfolding identity for `goodDirV`. -/
theorem goodDirV_def (n : ℕ) : goodDirV n =
    ‖(WithLp.toLp 2 (fun j : Fin n ↦ ((j : ℕ) + 1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖⁻¹ •
      WithLp.toLp 2 (fun j : Fin n ↦ ((j : ℕ) + 1 : ℝ)) := by rfl

/-- The normalized vector $w \in \mathbb{R}^n$ proportional to $(1^2, 2^2, \dots, n^2)$. -/
noncomputable def goodDirW (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  let w₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ)) ^ 2)
  ‖w₀‖⁻¹ • w₀

/-- Unfolding identity for `goodDirW`. -/
theorem goodDirW_def (n : ℕ) : goodDirW n =
    ‖(WithLp.toLp 2 (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ)) ^ 2) : EuclideanSpace ℝ (Fin n))‖⁻¹ •
      WithLp.toLp 2 (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ)) ^ 2) := by rfl

private lemma rawGoodDirV_ne_zero {n : ℕ} (hn : 0 < n) :
    (WithLp.toLp 2 (fun j : Fin n ↦ ((j : ℕ) + 1 : ℝ)) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h; simp at h0

private lemma rawGoodDirW_ne_zero {n : ℕ} (hn : 0 < n) :
    (WithLp.toLp 2 (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ)) ^ 2) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h; simp at h0

/-- For $n \ge 2$, `goodDirV n` is a unit vector. -/
@[simp] theorem norm_goodDirV (n : ℕ) [Fact (2 ≤ n)] : ‖goodDirV n‖ = 1 := by
  have hn : 0 < n := by have := Fact.out (p := 2 ≤ n); omega
  rw [goodDirV_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (rawGoodDirV_ne_zero hn))

/-- For $n \ge 2$, `goodDirW n` is a unit vector. -/
@[simp] theorem norm_goodDirW (n : ℕ) [Fact (2 ≤ n)] : ‖goodDirW n‖ = 1 := by
  have hn : 0 < n := by have := Fact.out (p := 2 ≤ n); omega
  rw [goodDirW_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (rawGoodDirW_ne_zero hn))

/-- Every coordinate of `goodDirV n` is strictly positive, hence nonzero. -/
theorem goodDirV_ne_zero (n : ℕ) (i : Fin n) : goodDirV n i ≠ 0 := by
  have hnorm : 0 < ‖(WithLp.toLp 2 (fun j : Fin n ↦ ((j : ℕ) + 1 : ℝ)) :
      EuclideanSpace ℝ (Fin n))‖ :=
    norm_pos_iff.mpr (rawGoodDirV_ne_zero (Nat.pos_of_ne_zero (Fin.pos i).ne'))
  rw [goodDirV_def, PiLp.smul_apply, smul_eq_mul]
  change ‖(WithLp.toLp 2 (fun j : Fin n ↦ ((j : ℕ) + 1 : ℝ)) :
    EuclideanSpace ℝ (Fin n))‖⁻¹ * ((i : ℝ) + 1) ≠ 0
  positivity

/-- Every coordinate of `goodDirW n` is strictly positive, hence nonzero. -/
theorem goodDirW_ne_zero (n : ℕ) (i : Fin n) : goodDirW n i ≠ 0 := by
  have hnorm : 0 < ‖(WithLp.toLp 2 (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ)) ^ 2) :
      EuclideanSpace ℝ (Fin n))‖ :=
    norm_pos_iff.mpr (rawGoodDirW_ne_zero (Nat.pos_of_ne_zero (Fin.pos i).ne'))
  rw [goodDirW_def, PiLp.smul_apply, smul_eq_mul]
  change ‖(WithLp.toLp 2 (fun j : Fin n ↦ (((j : ℕ) + 1 : ℝ)) ^ 2) :
    EuclideanSpace ℝ (Fin n))‖⁻¹ * ((i : ℝ) + 1) ^ 2 ≠ 0
  positivity

/-- Distinct coordinate projections of `goodDirV n` and `goodDirW n` have nonzero $2 \times 2$
determinant. -/
theorem goodDirV_mul_goodDirW_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    goodDirV n i * goodDirW n j ≠ goodDirV n j * goodDirW n i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  set nv := ‖(WithLp.toLp 2 (fun k : Fin n ↦ ((k : ℕ) + 1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖
  set nw := ‖(WithLp.toLp 2 (fun k : Fin n ↦ (((k : ℕ) + 1 : ℝ)) ^ 2) : EuclideanSpace ℝ (Fin n))‖
  have hnv : 0 < nv := norm_pos_iff.mpr (rawGoodDirV_ne_zero hn)
  have hnw : 0 < nw := norm_pos_iff.mpr (rawGoodDirW_ne_zero hn)
  intro heq
  rw [goodDirV_def, goodDirW_def] at heq
  simp only [PiLp.smul_apply, smul_eq_mul] at heq
  change (nv⁻¹ * ((i : ℝ) + 1)) * (nw⁻¹ * ((j : ℝ) + 1) ^ 2) =
    (nv⁻¹ * ((j : ℝ) + 1)) * (nw⁻¹ * ((i : ℝ) + 1) ^ 2) at heq
  have hdiff : nv⁻¹ * nw⁻¹ * (((i : ℝ) + 1) * ((j : ℝ) + 1) * ((j : ℝ) - (i : ℝ))) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hdiff with hscale | hpoly
  · exact (by positivity : 0 < nv⁻¹ * nw⁻¹).ne' hscale
  · rcases mul_eq_zero.mp hpoly with hij_pos | hsub
    · exact (by positivity : 0 < ((i : ℝ) + 1) * ((j : ℝ) + 1)).ne' hij_pos
    · exact hij (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hsub).symm))

/-- For $n \ge 2$, the pair `![goodDirV n, goodDirW n]` is linearly independent over `ℝ`. -/
theorem linearIndependent_goodDir (n : ℕ) [Fact (2 ≤ n)] :
    LinearIndependent ℝ ![goodDirV n, goodDirW n] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hn2 : 2 ≤ n := Fact.out
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hsum : g 0 • goodDirV n + g 1 • goodDirW n = 0 := by simpa [Fin.sum_univ_two] using hg
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) hsum
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₁) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
  have hdet : goodDirV n i₀ * goodDirW n i₁ - goodDirV n i₁ * goodDirW n i₀ ≠ 0 :=
    sub_ne_zero.mpr (goodDirV_mul_goodDirW_ne n (by simp [i₀, i₁]))
  have hg0 : g 0 * (goodDirV n i₀ * goodDirW n i₁ - goodDirV n i₁ * goodDirW n i₀) = 0 := by
    linear_combination goodDirW n i₁ * h0 - goodDirW n i₀ * h1
  have hg1 : g 1 * (goodDirV n i₀ * goodDirW n i₁ - goodDirV n i₁ * goodDirW n i₀) = 0 := by
    linear_combination goodDirV n i₀ * h1 - goodDirV n i₁ * h0
  intro k; fin_cases k
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet

/-- The $1$-parameter sweep $\mathrm{C} = \bigcup_{\beta \in \mathbb{R}} (\beta w + \partial^2 Q)$
of the cube $2$-skeleton along direction `w`. -/
def skeletonSweep {n : ℕ} (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := ⋃ β : ℝ, (fun y ↦ β • w + y) '' cubeTwoSkeleton a b

/-- Unfolding identity for `skeletonSweep`. -/
theorem skeletonSweep_def {n : ℕ} (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    skeletonSweep a b w = ⋃ β : ℝ, (fun y ↦ β • w + y) '' cubeTwoSkeleton a b := by rfl

@[grind =] theorem mem_skeletonSweep {n : ℕ} {a b : Fin n → ℝ}
    {w x : EuclideanSpace ℝ (Fin n)} :
    x ∈ skeletonSweep a b w ↔ ∃ β : ℝ, ∃ y ∈ cubeTwoSkeleton a b, β • w + y = x := by
  simp only [skeletonSweep_def, mem_iUnion, mem_image]

/-- The $2$-skeleton sweep `skeletonSweep a b w` is an $F_\sigma$ set, hence Borel measurable. -/
theorem measurableSet_skeletonSweep {n : ℕ} (a b : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet (skeletonSweep a b w) := by
  have heq : skeletonSweep a b w =
      ⋃ K : ℕ,
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.1 • w + p.2) ''
          (Icc (-(K : ℝ)) (K : ℝ) ×ˢ cubeTwoSkeleton a b) := by
    ext x
    simp only [mem_skeletonSweep, mem_iUnion, mem_image, Prod.exists, mem_prod, mem_Icc]
    refine ⟨?_, fun ⟨_, β, y, ⟨_, hy⟩, hxy⟩ ↦ ⟨β, y, hy, hxy⟩⟩
    rintro ⟨β, y, hy, rfl⟩
    obtain ⟨K, hK⟩ := exists_nat_ge |β|
    exact ⟨K, β, y, ⟨⟨by linarith [neg_abs_le β], (le_abs_self β).trans hK⟩, hy⟩, rfl⟩
  rw [heq]
  refine MeasurableSet.iUnion fun K ↦ ?_
  exact ((isCompact_Icc.prod (isCompact_cubeTwoSkeleton a b)).image
    ((continuous_fst.smul continuous_const).add continuous_snd)).isClosed.measurableSet

private lemma card_orderedCorners (n : ℕ) :
    Fintype.card ({p : Fin n × Fin n // p.1 < p.2} × Bool × Bool) = 2 * n * (n - 1) := by
  let e : {p : Fin n × Fin n // p.1 < p.2} × Bool ≃ {p : Fin n × Fin n // p.1 ≠ p.2} :=
    { toFun := fun ⟨⟨⟨i, j⟩, hij⟩, b⟩ ↦ if b then ⟨(j, i), hij.ne'⟩ else ⟨(i, j), hij.ne⟩
      invFun := fun ⟨⟨i, j⟩, hij⟩ ↦
        if h : i < j then ⟨⟨(i, j), h⟩, false⟩
        else ⟨⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩, true⟩
      left_inv := fun ⟨⟨⟨i, j⟩, hij⟩, b⟩ ↦ by cases b <;> simp [hij, not_lt_of_gt hij]
      right_inv := fun ⟨⟨i, j⟩, _⟩ ↦ by by_cases h : i < j <;> simp [h] }
  have hoff : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
    have hcard_ne (i : Fin n) : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
      rw [Fintype.card_subtype]
      have heq : Finset.univ.filter (fun j : Fin n ↦ j ≠ i) = Finset.univ.erase i := by ext; simp
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    let e₂ : {p : Fin n × Fin n // p.1 ≠ p.2} ≃ Σ i : Fin n, {j : Fin n // j ≠ i} :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨i, ⟨j, hij.symm⟩⟩
        invFun := fun ⟨i, ⟨j, hji⟩⟩ ↦ ⟨(i, j), hji.symm⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr e₂, Fintype.card_sigma]
    simp [hcard_ne]
  calc
    Fintype.card ({p : Fin n × Fin n // p.1 < p.2} × Bool × Bool)
      = Fintype.card (({p : Fin n × Fin n // p.1 < p.2} × Bool) × Bool) :=
        Fintype.card_congr (Equiv.prodAssoc _ _ _).symm
    _ = Fintype.card ({p : Fin n × Fin n // p.1 < p.2} × Bool) * 2 := by
        rw [Fintype.card_prod, Fintype.card_bool]
    _ = Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} * 2 := by rw [Fintype.card_congr e]
    _ = 2 * n * (n - 1) := by rw [hoff]; ring

/-- For any pair of directions `v, w` with pairwise linearly independent coordinate projections
(`v i * w j ≠ v j * w i` for `i ≠ j`), any `2 * n * (n - 1) + 1` distinct translates of
`skeletonSweep a b w` along `v` have empty intersection. -/
theorem iInter_translate_skeletonSweep_eq_empty_of_mul_ne {n : ℕ} (a b : Fin n → ℝ)
    {v w : EuclideanSpace ℝ (Fin n)}
    (hvw : ∀ i j : Fin n, i ≠ j → v i * w j ≠ v j * w i)
    {α : Fin (2 * n * (n - 1) + 1) → ℝ} (hα : Function.Injective α) :
    (⋂ k : Fin (2 * n * (n - 1) + 1), (fun z ↦ α k • v + z) '' skeletonSweep a b w) = ∅ := by
  classical
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rw [mem_iInter] at hx
  have hdecomp (k : Fin (2 * n * (n - 1) + 1)) :
      ∃ (β : ℝ) (c : {p : Fin n × Fin n // p.1 < p.2} × Bool × Bool),
        (x - α k • v - β • w) c.1.1.1 = (if c.2.1 then b c.1.1.1 else a c.1.1.1) ∧
        (x - α k • v - β • w) c.1.1.2 = (if c.2.2 then b c.1.1.2 else a c.1.1.2) := by
    obtain ⟨z, hz, hzx⟩ := hx k
    obtain ⟨β, y, ⟨-, i, j, hij, hyi, hyj⟩, hyz⟩ := mem_skeletonSweep.mp hz
    have hy_eq : y = x - α k • v - β • w := by rw [← hzx, ← hyz]; module
    rw [hy_eq] at hyi hyj
    have hsel {u p q : ℝ} (h : u = p ∨ u = q) : u = if decide (u = q) then q else p := by
      rcases h with h1 | h2
      · by_cases hq : u = q <;> simp [hq, h1]
      · simp [h2]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨β, ⟨⟨(i, j), hlt⟩, decide ((x - α k • v - β • w) i = b i),
        decide ((x - α k • v - β • w) j = b j)⟩, hsel hyi, hsel hyj⟩
    · exact ⟨β, ⟨⟨(j, i), hgt⟩, decide ((x - α k • v - β • w) j = b j),
        decide ((x - α k • v - β • w) i = b i)⟩, hsel hyj, hsel hyi⟩
  choose β corner hci hcj using hdecomp
  have hcard : Fintype.card ({p : Fin n × Fin n // p.1 < p.2} × Bool × Bool) <
      Fintype.card (Fin (2 * n * (n - 1) + 1)) := by
    rw [card_orderedCorners, Fintype.card_fin]; omega
  obtain ⟨k₁, k₂, hk_ne, hcorner⟩ := Fintype.exists_ne_map_eq_of_card_lt corner hcard
  set i : Fin n := (corner k₁).1.1.1
  set j : Fin n := (corner k₁).1.1.2
  have heqi : (x - α k₁ • v - β k₁ • w) i = (x - α k₂ • v - β k₂ • w) i := by
    have h2 := hci k₂; rw [← hcorner] at h2; exact (hci k₁).trans h2.symm
  have heqj : (x - α k₁ • v - β k₁ • w) j = (x - α k₂ • v - β k₂ • w) j := by
    have h2 := hcj k₂; rw [← hcorner] at h2; exact (hcj k₁).trans h2.symm
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at heqi heqj
  have hlin : (α k₁ - α k₂) * (v i * w j - v j * w i) = 0 := by
    linear_combination w i * heqj - w j * heqi
  have hdet : v i * w j - v j * w i ≠ 0 := sub_ne_zero.mpr (hvw i j (corner k₁).1.2.ne)
  exact hk_ne (hα (sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right hdet)))

/-- Any `2 * n * (n - 1) + 1` distinct translates of `skeletonSweep a b (goodDirW n)` along
`goodDirV n` have empty intersection. -/
theorem iInter_translate_skeletonSweep_eq_empty {n : ℕ} (a b : Fin n → ℝ)
    {α : Fin (2 * n * (n - 1) + 1) → ℝ} (hα : Function.Injective α) :
    (⋂ k : Fin (2 * n * (n - 1) + 1),
      (fun z ↦ α k • goodDirV n + z) '' skeletonSweep a b (goodDirW n)) = ∅ :=
  iInter_translate_skeletonSweep_eq_empty_of_mul_ne a b
    (fun _ _ hij ↦ goodDirV_mul_goodDirW_ne n hij) hα

/-- Descending-induction nullity on finite intersections of translates of `skeletonSweep`: for every
finite measure `μ` and every $1 \le k \le 2 n (n - 1) + 1$, there exists a countable exceptional set
$N_k \subset \mathbb{R}$ outside which every $k$-element set of distinct shifts has $\mu$-null
intersection. -/
theorem exists_countable_kInter_translate_skeletonSweep_measure_eq_zero {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    (a b : Fin n → ℝ) (k : ℕ) (hk₁ : 1 ≤ k) (hkM : k ≤ 2 * n * (n - 1) + 1) :
    ∃ N : Set ℝ, N.Countable ∧
      ∀ Λ : Finset ℝ, (Λ : Set ℝ) ⊆ Nᶜ → Λ.card = k →
        μ (⋂ α ∈ Λ, (fun z ↦ α • goodDirV n + z) '' skeletonSweep a b (goodDirW n)) = 0 := by
  classical
  set M := 2 * n * (n - 1) + 1
  let T : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun α ↦
    (fun z ↦ α • goodDirV n + z) '' skeletonSweep a b (goodDirW n)
  have hT_meas (α : ℝ) : MeasurableSet (T α) := by
    have heq : T α = (fun z ↦ -(α • goodDirV n) + z) ⁻¹' skeletonSweep a b (goodDirW n) := by
      ext x; simp [T]
    rw [heq]
    exact (measurableSet_skeletonSweep a b (goodDirW n)).preimage
      (continuous_const.add continuous_id).measurable
  suffices hind : ∀ d : ℕ, d < M →
      ∃ N : Set ℝ, N.Countable ∧
        ∀ Λ : Finset ℝ, (Λ : Set ℝ) ⊆ Nᶜ → Λ.card = M - d → μ (⋂ α ∈ Λ, T α) = 0 by
    obtain ⟨N, hN_count, hN⟩ := hind (M - k) (by omega)
    have hMk : M - (M - k) = k := by omega
    rw [hMk] at hN
    exact ⟨N, hN_count, hN⟩
  intro d hd
  induction d with
  | zero =>
    refine ⟨∅, countable_empty, fun Λ _ hcard ↦ ?_⟩
    rw [Nat.sub_zero] at hcard
    let e : Fin M ≃ Λ := (Finset.equivFinOfCardEq hcard).symm
    have hinj : Function.Injective (fun idx : Fin M ↦ (e idx : ℝ)) :=
      Subtype.val_injective.comp e.injective
    have heq : (⋂ α ∈ Λ, T α) = ⋂ idx : Fin M, T (e idx : ℝ) := by
      ext x
      simp only [mem_iInter]
      exact ⟨fun h idx ↦ h (e idx) (e idx).2, fun h α hα ↦ by simpa using h (e.symm ⟨α, hα⟩)⟩
    rw [heq, iInter_translate_skeletonSweep_eq_empty a b hinj, measure_empty]
  | succ d ih =>
    obtain ⟨N', hN'_count, hN'⟩ := ih (Nat.lt_of_succ_lt hd)
    have hk_pos : 1 ≤ M - (d + 1) := by omega
    have hsucc_eq : M - d = M - (d + 1) + 1 := by omega
    let ι := {Λ : Finset ℝ // (Λ : Set ℝ) ⊆ N'ᶜ ∧ Λ.card = M - (d + 1)}
    let As : ι → Set (EuclideanSpace ℝ (Fin n)) := fun L ↦ ⋂ α ∈ L.1, T α
    have hAs_meas (L : ι) : MeasurableSet (As L) := L.1.measurableSet_biInter fun α _ ↦ hT_meas α
    have hAs_disj : Pairwise (Function.onFun (AEDisjoint μ) As) := by
      intro L₁ L₂ hne
      have hcard_lt : M - (d + 1) + 1 ≤ (L₁.1 ∪ L₂.1).card := by
        by_contra hle
        have hle' : (L₁.1 ∪ L₂.1).card ≤ M - (d + 1) := by omega
        have heq₁ : L₁.1 = L₁.1 ∪ L₂.1 :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (hle'.trans_eq L₁.2.2.symm)
        have heq₂ : L₂.1 = L₁.1 :=
          Finset.eq_of_subset_of_card_le (heq₁ ▸ Finset.subset_union_right)
            (L₁.2.2.trans L₂.2.2.symm).le
        exact hne (Subtype.ext heq₂.symm)
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard_lt
      have hS_compl : (S : Set ℝ) ⊆ N'ᶜ := by
        refine (Finset.coe_subset.mpr hS_sub).trans ?_
        rw [Finset.coe_union]
        exact union_subset L₁.2.1 L₂.2.1
      change μ (As L₁ ∩ As L₂) = 0
      refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
        (hN' S hS_compl (hsucc_eq.trans hS_card.symm).symm)
      simp only [As, mem_iInter] at hx₁ hx₂ ⊢
      exact fun α hα ↦ (Finset.mem_union.mp (hS_sub hα)).elim (hx₁ α) (hx₂ α)
    let P : Set ι := {L : ι | 0 < μ (As L)}
    have hP_count : P.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion₀
        (fun L ↦ (hAs_meas L).nullMeasurableSet) hAs_disj
    let N : Set ℝ := N' ∪ ⋃ L ∈ P, (L.1 : Set ℝ)
    refine ⟨N, hN'_count.union (hP_count.biUnion fun L _ ↦ L.1.countable_toSet),
      fun Λ hΛ_sub hΛ_card ↦ ?_⟩
    let L : ι := ⟨Λ, hΛ_sub.trans (compl_subset_compl.mpr subset_union_left), hΛ_card⟩
    by_contra hpos
    obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (hk_pos.trans_eq hΛ_card.symm)
    have hα₀' : α₀ ∈ (L.1 : Set ℝ) := Finset.mem_coe.mpr hα₀
    exact hΛ_sub hα₀' (Or.inr (mem_biUnion (pos_iff_ne_zero.mpr hpos) hα₀'))

/-- For any finite measure `μ` on `EuclideanSpace ℝ (Fin n)`, at most countably many translates of
`skeletonSweep a b (goodDirW n)` along `goodDirV n` have nonzero `μ`-measure. -/
theorem countable_translate_skeletonSweep_measure_ne_zero {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] (a b : Fin n → ℝ) :
    {α : ℝ |
      μ ((fun z ↦ α • goodDirV n + z) '' skeletonSweep a b (goodDirW n)) ≠ 0}.Countable := by
  obtain ⟨N, hN_count, hN⟩ :=
    exists_countable_kInter_translate_skeletonSweep_measure_eq_zero μ a b 1 le_rfl (by omega)
  refine hN_count.mono fun α hα ↦ ?_
  by_contra hnotN
  exact hα (by simpa using hN {α} (by simpa using hnotN) (Finset.card_singleton α))

/-- For any finite measure `μ` on `EuclideanSpace ℝ (Fin n)`, the set of shifts `α : ℝ` for which
`μ ((fun z ↦ α • goodDirV n + z) '' skeletonSweep a b (goodDirW n)) ≠ 0` has Lebesgue measure
zero. -/
theorem volume_translate_skeletonSweep_measure_ne_zero {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] (a b : Fin n → ℝ) :
    volume {α : ℝ |
      μ ((fun z ↦ α • goodDirV n + z) '' skeletonSweep a b (goodDirW n)) ≠ 0} = 0 :=
  (countable_translate_skeletonSweep_measure_ne_zero μ a b).measure_zero volume

end SkeletonSweep

/-! ### 4. Shifted rational cube bases and disjoint grid refinements -/

section CubeBasisAndRefinement

/-- Every open subset `U` of `EuclideanSpace ℝ (Fin n)` is the union of shifted rational open cubes
`openCube (fun i ↦ x₀ i + q₁ i) (fun i ↦ x₀ i + q₂ i)` (`q₁ i < q₂ i`) whose closures are
contained in `U`. -/
theorem open_eq_iUnion_shifted_rat_openCube_closedCube_subset {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    U = ⋃ (q₁ : Fin n → ℚ) (q₂ : Fin n → ℚ) (_ : ∀ i, q₁ i < q₂ i)
      (_ : closedCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ)) ⊆ U),
      openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ)) := by
  refine Subset.antisymm ?_
    (iUnion_subset fun _ ↦ iUnion_subset fun _ ↦ iUnion_subset fun _ ↦ iUnion_subset fun hsub ↦
      (openCube_subset_closedCube _ _).trans hsub)
  intro y hy
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU y hy
  let δ : ℝ := r / (2 * ((n : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hex (i : Fin n) :
      ∃ p : ℚ × ℚ, p.1 < p.2 ∧
        y i - δ < x₀ i + (p.1 : ℝ) ∧ x₀ i + (p.1 : ℝ) < y i ∧
        y i < x₀ i + (p.2 : ℝ) ∧ x₀ i + (p.2 : ℝ) < y i + δ := by
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (by linarith : y i - δ - x₀ i < y i - x₀ i)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (by linarith : y i - x₀ i < y i + δ - x₀ i)
    exact ⟨(q₁, q₂), Rat.cast_lt (K := ℝ).mp (hq₁_hi.trans hq₂_lo),
      by linarith, by linarith, by linarith, by linarith⟩
  choose p hp using hex
  let q₁ : Fin n → ℚ := fun i ↦ (p i).1
  let q₂ : Fin n → ℚ := fun i ↦ (p i).2
  have hclosed_sub :
      closedCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ)) ⊆ U := by
    intro z hz
    refine hrU (Metric.mem_ball.mpr ?_)
    rw [EuclideanSpace.dist_eq]
    have hcoord (i : Fin n) : dist (z i) (y i) ^ 2 ≤ δ ^ 2 := by
      obtain ⟨-, h1, -, -, h4⟩ := hp i
      have habs : |z i - y i| ≤ δ := abs_le.mpr ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩
      rw [Real.dist_eq]
      exact sq_le_sq.mpr (by simpa [abs_of_pos hδ] using habs)
    have hsum_le : √(∑ i : Fin n, dist (z i) (y i) ^ 2) ≤ r / 2 := by
      calc
        √(∑ i : Fin n, dist (z i) (y i) ^ 2)
          ≤ √(∑ _i : Fin n, δ ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
        _ = √((n : ℝ) * δ ^ 2) := by simp
        _ ≤ √(((n : ℝ) + 1) ^ 2 * δ ^ 2) := Real.sqrt_le_sqrt
            (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg δ))
        _ = r / 2 := by
            have heq : ((n : ℝ) + 1) ^ 2 * δ ^ 2 = (r / 2) ^ 2 := by simp only [δ]; field_simp
            rw [heq, Real.sqrt_sq (by positivity)]
    exact hsum_le.trans_lt (half_lt_self hr)
  exact mem_iUnion.mpr ⟨q₁, mem_iUnion.mpr ⟨q₂, mem_iUnion.mpr ⟨fun i ↦ (hp i).1,
    mem_iUnion.mpr ⟨hclosed_sub, fun i ↦ ⟨(hp i).2.2.1, (hp i).2.2.2.1⟩⟩⟩⟩⟩

/-- Every open subset `U` of `EuclideanSpace ℝ (Fin n)` is the union of shifted rational open cubes
`openCube (fun i ↦ x₀ i + q₁ i) (fun i ↦ x₀ i + q₂ i)` (`q₁ i < q₂ i`) contained in `U`. -/
theorem open_eq_iUnion_shifted_rat_openCube {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    U = ⋃ (q₁ : Fin n → ℚ) (q₂ : Fin n → ℚ) (_ : ∀ i, q₁ i < q₂ i)
      (_ : openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ)) ⊆ U),
      openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ)) := by
  refine Subset.antisymm ?_
    (iUnion_subset fun _ ↦ iUnion_subset fun _ ↦ iUnion_subset fun _ ↦ iUnion_subset fun h ↦ h)
  conv_lhs => rw [open_eq_iUnion_shifted_rat_openCube_closedCube_subset x₀ hU]
  refine iUnion_mono fun _ ↦ iUnion_mono fun _ ↦ iUnion_mono fun _ ↦ ?_
  exact iUnion_subset fun hsub ↦ subset_iUnion_of_subset
    ((openCube_subset_closedCube _ _).trans hsub) subset_rfl

private lemma eq_of_nonempty_Ioo_inter_of_no_grid_between {G : Set ℝ} {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : u₁ ∈ G) (hv₁ : v₁ ∈ G) (hmin₁ : ∀ g ∈ G, ¬ (u₁ < g ∧ g < v₁))
    (hu₂ : u₂ ∈ G) (hv₂ : v₂ ∈ G) (hmin₂ : ∀ g ∈ G, ¬ (u₂ < g ∧ g < v₂))
    (hne : (Ioo u₁ v₁ ∩ Ioo u₂ v₂).Nonempty) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨t, ⟨ht₁, ht₁'⟩, ⟨ht₂, ht₂'⟩⟩ := hne
  have hu : u₁ = u₂ := by
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact False.elim (hmin₁ u₂ hu₂ ⟨hlt, ht₂.trans ht₁'⟩)
    · rfl
    · exact False.elim (hmin₂ u₁ hu₁ ⟨hgt, ht₁.trans ht₂'⟩)
  subst hu
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · exact False.elim (hmin₂ v₁ hv₁ ⟨ht₁.trans ht₁', hlt⟩)
  · rfl
  · exact False.elim (hmin₁ v₂ hv₂ ⟨ht₂.trans ht₂', hgt⟩)

private lemma exists_elementary_grid_Icc_mem (G : Finset ℝ) {α β t : ℝ}
    (hα : α ∈ G) (hβ : β ∈ G) (hαβ : α < β) (ht : t ∈ Icc α β) :
    ∃ u ∈ G, ∃ v ∈ G, u < v ∧ (∀ g ∈ G, ¬ (u < g ∧ g < v)) ∧
      Ioo u v ⊆ Ioo α β ∧ t ∈ Icc u v := by
  classical
  let S := G.filter (fun g ↦ α ≤ g ∧ g ≤ β)
  have hαS : α ∈ S := Finset.mem_filter.mpr ⟨hα, le_rfl, hαβ.le⟩
  have hβS : β ∈ S := Finset.mem_filter.mpr ⟨hβ, hαβ.le, le_rfl⟩
  rcases eq_or_lt_of_le ht.2 with rfl | htβ
  · let L := S.filter (fun g ↦ g < t)
    have hL_ne : L.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨hαS, hαβ⟩⟩
    let u := L.max' hL_ne
    obtain ⟨huS, hut⟩ := Finset.mem_filter.mp (Finset.max'_mem L hL_ne)
    obtain ⟨huG, hαu, -⟩ := Finset.mem_filter.mp huS
    refine ⟨u, huG, t, hβ, hut, fun g hg ⟨hug, hgt⟩ ↦ ?_,
      fun s hs ↦ ⟨hαu.trans_lt hs.1, hs.2⟩, ⟨hut.le, le_rfl⟩⟩
    exact not_lt_of_ge (Finset.le_max' L g (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hg, (hαu.trans_lt hug).le, hgt.le⟩, hgt⟩)) hug
  · let L := S.filter (fun g ↦ g ≤ t); let R := S.filter (fun g ↦ t < g)
    have hL_ne : L.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨hαS, ht.1⟩⟩
    have hR_ne : R.Nonempty := ⟨β, Finset.mem_filter.mpr ⟨hβS, htβ⟩⟩
    obtain ⟨huS, hut⟩ := Finset.mem_filter.mp (Finset.max'_mem L hL_ne)
    obtain ⟨hvS, htv⟩ := Finset.mem_filter.mp (Finset.min'_mem R hR_ne)
    obtain ⟨huG, hαu, -⟩ := Finset.mem_filter.mp huS
    obtain ⟨hvG, -, hvβ⟩ := Finset.mem_filter.mp hvS
    refine ⟨L.max' hL_ne, huG, R.min' hR_ne, hvG, hut.trans_lt htv, fun g hg ⟨hug, hgv⟩ ↦ ?_,
      fun s hs ↦ ⟨hαu.trans_lt hs.1, hs.2.trans_le hvβ⟩, ⟨hut, htv.le⟩⟩
    have hgS : g ∈ S := Finset.mem_filter.mpr ⟨hg, (hαu.trans_lt hug).le, (hgv.trans_le hvβ).le⟩
    rcases le_or_gt g t with hgt | htg
    · exact not_lt_of_ge (Finset.le_max' L g (Finset.mem_filter.mpr ⟨hgS, hgt⟩)) hug
    · exact not_lt_of_ge (Finset.min'_le R g (Finset.mem_filter.mpr ⟨hgS, htg⟩)) hgv

/-- **Disjoint grid-cube refinement**: given any finite family `ℐ` of open cubes
`openCube (a r) (b r)` (`a r i < b r i`), there exists a finite family `refined` of pairwise
disjoint open subcubes with endpoints taken from those of `ℐ` such that every `openCube c d` in
`refined` is contained in `openCube (a r) (b r)` for some `r ∈ ℐ` and the union of closures (hence
also its interior) is preserved. -/
theorem exists_disjoint_openCube_refinement {n : ℕ} {ι : Type*} (ℐ : Finset ι)
    (a b : ι → Fin n → ℝ) (hab : ∀ r ∈ ℐ, ∀ i : Fin n, a r i < b r i) :
    ∃ refined : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
      (∀ p ∈ refined, ∀ i : Fin n, p.1 i < p.2 i) ∧
      (∀ p ∈ refined, ∀ i : Fin n,
        (∃ r ∈ ℐ, p.1 i = a r i ∨ p.1 i = b r i) ∧
        (∃ r ∈ ℐ, p.2 i = a r i ∨ p.2 i = b r i)) ∧
      (∀ p ∈ refined, ∃ r ∈ ℐ, openCube p.1 p.2 ⊆ openCube (a r) (b r)) ∧
      (refined : Set ((Fin n → ℝ) × (Fin n → ℝ))).PairwiseDisjoint (fun p ↦ openCube p.1 p.2) ∧
      (⋃ p ∈ refined, closure (openCube p.1 p.2)) = (⋃ r ∈ ℐ, closure (openCube (a r) (b r))) ∧
      interior (⋃ p ∈ refined, closure (openCube p.1 p.2)) =
        interior (⋃ r ∈ ℐ, closure (openCube (a r) (b r))) := by
  classical
  let G : Fin n → Finset ℝ := fun i ↦ ℐ.image (fun r ↦ a r i) ∪ ℐ.image (fun r ↦ b r i)
  have hmemG (i : Fin n) (x : ℝ) : x ∈ G i ↔ ∃ r ∈ ℐ, x = a r i ∨ x = b r i := by
    simp only [G, Finset.mem_union, Finset.mem_image]
    exact ⟨fun h ↦ h.elim (fun ⟨r, hr, hx⟩ ↦ ⟨r, hr, Or.inl hx.symm⟩)
        (fun ⟨r, hr, hx⟩ ↦ ⟨r, hr, Or.inr hx.symm⟩),
      fun ⟨r, hr, hx⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨r, hr, h.symm⟩)
        (fun h ↦ Or.inr ⟨r, hr, h.symm⟩)⟩
  let elemI : Fin n → Finset (ℝ × ℝ) := fun i ↦
    (G i ×ˢ G i).filter (fun q ↦ q.1 < q.2 ∧ ∀ g ∈ G i, ¬ (q.1 < g ∧ g < q.2))
  let splitPair : (Fin n → ℝ × ℝ) ↪ (Fin n → ℝ) × (Fin n → ℝ) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      inj' := fun _ _ h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h; ext i <;> [exact congrFun h1 i; exact congrFun h2 i] }
  let refined : Finset ((Fin n → ℝ) × (Fin n → ℝ)) :=
    ((Fintype.piFinset elemI).map splitPair).filter
      (fun p ↦ ∃ r ∈ ℐ, openCube p.1 p.2 ⊆ openCube (a r) (b r))
  have href_elem {p : (Fin n → ℝ) × (Fin n → ℝ)} (hp : p ∈ refined) (i : Fin n) :
      p.1 i ∈ G i ∧ p.2 i ∈ G i ∧ p.1 i < p.2 i ∧ ∀ g ∈ G i, ¬ (p.1 i < g ∧ g < p.2 i) := by
    obtain ⟨hp_cand, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hp_cand
    obtain ⟨hprod, hlt, hmin⟩ := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)
    exact ⟨(Finset.mem_product.mp hprod).1, (Finset.mem_product.mp hprod).2, hlt, hmin⟩
  have hcov : (⋃ p ∈ refined, closure (openCube p.1 p.2)) =
      (⋃ r ∈ ℐ, closure (openCube (a r) (b r))) := by
    refine Subset.antisymm (iUnion₂_subset fun p hp ↦ ?_) (iUnion₂_subset fun r hr x hx ↦ ?_)
    · obtain ⟨_, r, hr, hsub⟩ := Finset.mem_filter.mp hp
      exact fun x hx ↦ mem_biUnion hr (closure_mono hsub hx)
    · rw [closure_openCube (hab r hr)] at hx
      have hcell (i : Fin n) : ∃ q : ℝ × ℝ, q ∈ elemI i ∧
          Ioo q.1 q.2 ⊆ Ioo (a r i) (b r i) ∧ x i ∈ Icc q.1 q.2 := by
        obtain ⟨u, huG, v, hvG, huv, hmin, hsub, hx_uv⟩ :=
          exists_elementary_grid_Icc_mem (G i) ((hmemG i _).mpr ⟨r, hr, Or.inl rfl⟩)
            ((hmemG i _).mpr ⟨r, hr, Or.inr rfl⟩) (hab r hr i) (hx i)
        exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huG, hvG⟩, huv, hmin⟩,
          hsub, hx_uv⟩
      choose f hf using hcell
      have hp_ref : splitPair f ∈ refined := Finset.mem_filter.mpr
        ⟨Finset.mem_map.mpr ⟨f, Fintype.mem_piFinset.mpr fun i ↦ (hf i).1, rfl⟩,
          r, hr, fun z hz i ↦ (hf i).2.1 (hz i)⟩
      refine mem_biUnion hp_ref ?_
      rw [closure_openCube fun i ↦ (href_elem hp_ref i).2.2.1]; exact fun i ↦ (hf i).2.2
  refine ⟨refined, fun p hp i ↦ (href_elem hp i).2.2.1,
    fun p hp i ↦ ⟨(hmemG i _).mp (href_elem hp i).1, (hmemG i _).mp (href_elem hp i).2.1⟩,
    fun p hp ↦ (Finset.mem_filter.mp hp).2, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_,
    hcov, congrArg interior hcov⟩
  rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
  by_contra hne_inter
  obtain ⟨z, hz₁, hz₂⟩ := Set.nonempty_iff_ne_empty.mpr hne_inter
  have heq_coord (i : Fin n) : p₁.1 i = p₂.1 i ∧ p₁.2 i = p₂.2 i := by
    obtain ⟨hu₁, hv₁, -, hmin₁⟩ := href_elem hp₁ i
    obtain ⟨hu₂, hv₂, -, hmin₂⟩ := href_elem hp₂ i
    exact eq_of_nonempty_Ioo_inter_of_no_grid_between
      (G := (G i : Set ℝ)) hu₁ hv₁ hmin₁ hu₂ hv₂ hmin₂ ⟨z i, hz₁ i, hz₂ i⟩
  exact hne (Prod.ext (funext fun i ↦ (heq_coord i).1) (funext fun i ↦ (heq_coord i).2))

end CubeBasisAndRefinement

end Papers.arxiv_2410_09214
