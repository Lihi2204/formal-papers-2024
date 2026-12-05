module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05040.DGForms
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty

/-!
# Section 4: SIP Coercivity, Upwind Identity, and Discrete Coercivity

Formalizes the coercivity theory of Section 4 (`sec:dg-disc`) of Barrenechea, Pryer, and Trenam
(`arXiv:2410.05040`):

* `formAh_eq_sum_inner`, `formAh_coercive`, and `exists_sip_coerc` (`lem:sip-coerc`).
* `formBh_self_eq` and `formBh_dg_self_eq` (the upwind self-identity `\eqref{eq:upwind-coerc}`).
* `laplacianLinfNorm`, `cAh_coercive_of_laplacian_nonpos`, and `cAh_coercive_of_timestep`
  (`lem:dg-coerc`, both `\eqref{eq:dg-coerc-one}` and `\eqref{eq:dg-coerc-two}`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

/-! ### 0. Cellwise `L^∞` Bounds for `∇ψ` and `Δψ` -/

section PotentialBounds

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}

/-- Pointwise a.e. bound `‖∇ψ(x)‖ ≤ ‖∇ψ‖_{L^∞(Ω)}` on `Ω`. -/
theorem ae_norm_gradWkp_le (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖gradWkp ψ x‖ ≤ ‖gradWkp ψ‖ := by
  filter_upwards [clampedGradWkp_ae_eq ψ] with x hx
  have h1 := norm_clampedGradWkp_le ψ x
  rwa [hx] at h1

/-- Pointwise a.e. bound `‖∇ψ(x)‖ ≤ ‖∇ψ‖_{L^∞(Ω)}` on each cell `K`. -/
theorem gradWkp_ae_le_on_cell (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) :
    ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
      ‖gradWkp ψ x‖ ≤ ‖gradWkp ψ‖ :=
  ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K))
    (ae_norm_gradWkp_le ψ)

/-- Pointwise a.e. bound `|Δψ(x)| ≤ ‖Δψ‖_{L^∞(Ω)}` on `Ω`. -/
theorem laplacianWkp_ae_le_on_dom (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |laplacianWkp ψ x| ≤ ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖ := by
  filter_upwards [clampedNegLaplacianWkp_ae_eq ψ] with x hx
  have h1 := norm_clampedNegLaplacianWkp_le ψ x
  rwa [hx, Real.norm_eq_abs, abs_neg] at h1

/-- Pointwise a.e. bound `|Δψ(x)| ≤ ‖Δψ‖_{L^∞(Ω)}` on each cell `K`. -/
theorem laplacianWkp_ae_le_on_cell (T : PolyhedralMesh Ω Cell Face)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (K : Cell) :
    ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
      |laplacianWkp ψ x| ≤ ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖ :=
  ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K))
    (laplacianWkp_ae_le_on_dom ψ)

end PotentialBounds

/-! ### 1. SIP Coercivity (`lem:sip-coerc`) and Upwind Identity (`\eqref{eq:upwind-coerc}`) -/

section SIPAndUpwind

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- Inner-product representation of `formAh T σ w v` via cell and facet `L²` inner products. -/
theorem formAh_eq_sum_inner (σ : ℝ) (w v : BrokenH2 T) :
    formAh T σ w v =
      (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          ⟪BrokenH1.grad T (BrokenH2.toBrokenH1 T w) K,
            BrokenH1.grad T (BrokenH2.toBrokenH1 T v) K⟫_ℝ) -
        ∑ e : ↥T.mesh.interiorFaces,
          (⟪jumpVec T (BrokenH2.toBrokenH1 T w) e, avgGrad T v e⟫_ℝ +
            ⟪jumpVec T (BrokenH2.toBrokenH1 T v) e, avgGrad T w e⟫_ℝ -
            (σ / T.facetMeshSize e) *
              ⟪jumpVec T (BrokenH2.toBrokenH1 T w) e,
                jumpVec T (BrokenH2.toBrokenH1 T v) e⟫_ℝ) := by
  rw [formAh_def]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun K _ ↦ (L2.inner_def _ _).symm
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [L2.inner_def, L2.inner_def, L2.inner_def]

/-- Discrete Cauchy–Schwarz inequality for finite sums of products of nonnegative terms. -/
theorem sum_sqrt_mul_le_sqrt_sum_mul {ι : Type*} (s : Finset ι)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hsum_nn : 0 ≤ ∑ i ∈ s, a i * b i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (hb i hi)
  rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

/-- Cauchy–Schwarz bound on the interior-facet flux sum `∑_e ⟨⟦v⟧, {{∇u}}⟩_e`. -/
theorem abs_sum_inner_jumpVec_avgGrad_le
    (u v : BrokenH2 T) {σ : ℝ} (hσ : 0 < σ) :
    |∑ e : ↥T.mesh.interiorFaces,
        ⟪jumpVec T (BrokenH2.toBrokenH1 T v) e, avgGrad T u e⟫_ℝ| ≤
      Real.sqrt ((∑ e : ↥T.mesh.interiorFaces, T.facetMeshSize e * ‖avgGrad T u e‖ ^ 2) / σ) *
        Real.sqrt (σ * ∑ e : ↥T.mesh.interiorFaces,
          (1 / T.facetMeshSize e) * ‖jumpVec T (BrokenH2.toBrokenH1 T v) e‖ ^ 2) := by
  set C_u : ℝ := ∑ e : ↥T.mesh.interiorFaces, T.facetMeshSize e * ‖avgGrad T u e‖ ^ 2
  have hC_nn : 0 ≤ C_u :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (T.facetMeshSize_pos e).le (sq_nonneg _)
  have h1 : |∑ e : ↥T.mesh.interiorFaces,
        ⟪jumpVec T (BrokenH2.toBrokenH1 T v) e, avgGrad T u e⟫_ℝ| ≤
      ∑ e : ↥T.mesh.interiorFaces,
        Real.sqrt (T.facetMeshSize e) * ‖avgGrad T u e‖ *
          (Real.sqrt (1 / T.facetMeshSize e) * ‖jumpVec T (BrokenH2.toBrokenH1 T v) e‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
    have hcs := abs_real_inner_le_norm (jumpVec T (BrokenH2.toBrokenH1 T v) e) (avgGrad T u e)
    have hfac : Real.sqrt (T.facetMeshSize e) * Real.sqrt (1 / T.facetMeshSize e) = 1 := by
      have hh : 0 < T.facetMeshSize e := T.facetMeshSize_pos e
      rw [← Real.sqrt_mul hh.le, mul_one_div_cancel hh.ne', Real.sqrt_one]
    calc |⟪jumpVec T (BrokenH2.toBrokenH1 T v) e, avgGrad T u e⟫_ℝ|
        ≤ ‖jumpVec T (BrokenH2.toBrokenH1 T v) e‖ * ‖avgGrad T u e‖ := hcs
      _ = (Real.sqrt (T.facetMeshSize e) * Real.sqrt (1 / T.facetMeshSize e)) *
            ‖jumpVec T (BrokenH2.toBrokenH1 T v) e‖ * ‖avgGrad T u e‖ := by
          rw [hfac, one_mul]
      _ = _ := by ring
  have h2 := h1.trans (sum_sqrt_mul_le_sqrt_sum_mul Finset.univ
    (fun e _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (fun e _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  have hA : ∑ e : ↥T.mesh.interiorFaces,
        (Real.sqrt (T.facetMeshSize e) * ‖avgGrad T u e‖) ^ 2 = C_u := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (T.facetMeshSize_pos e).le]
  have hB : ∑ e : ↥T.mesh.interiorFaces,
        (Real.sqrt (1 / T.facetMeshSize e) * ‖jumpVec T (BrokenH2.toBrokenH1 T v) e‖) ^ 2 =
      (σ * ∑ e : ↥T.mesh.interiorFaces,
        (1 / T.facetMeshSize e) * ‖jumpVec T (BrokenH2.toBrokenH1 T v) e‖ ^ 2) / σ := by
    have he : ∀ e : ↥T.mesh.interiorFaces,
        (Real.sqrt (1 / T.facetMeshSize e) * ‖jumpVec T (BrokenH2.toBrokenH1 T v) e‖) ^ 2 =
          (1 / T.facetMeshSize e) * ‖jumpVec T (BrokenH2.toBrokenH1 T v) e‖ ^ 2 := fun e ↦ by
      rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_one (T.facetMeshSize_pos e).le)]
    simp_rw [he]
    field_simp [hσ.ne']
  rw [hA, hB] at h2
  refine h2.trans_eq ?_
  rw [Real.sqrt_div hC_nn, Real.sqrt_div (mul_nonneg hσ.le
    (Finset.sum_nonneg fun e _ ↦
      mul_nonneg (div_nonneg zero_le_one (T.facetMeshSize_pos e).le) (sq_nonneg _)))]
  field_simp [(Real.sqrt_pos.mpr hσ).ne']

/-- Explicit SIP coercivity (`lem:sip-coerc`) via `HarmonicPenalty.sipgBilinear_coercive`
and `exists_dg_avgGrad_bound`: for any `C_inv ≥ 0` satisfying `exists_dg_avgGrad_bound` and
`σ ≥ max 1 (4 * C_inv)`, `(1 / 2) * ‖w‖_{sip}² ≤ a_h(w, w)`. -/
theorem formAh_coercive {p : ℕ} {C_inv : ℝ} (hC_nn : 0 ≤ C_inv)
    (hinv : ∀ w : DGSpace T p,
      ∑ e : ↥T.mesh.interiorFaces,
          T.facetMeshSize e * ‖avgGrad T (DGSpace.toBrokenH2 T p w) e‖ ^ 2 ≤
        C_inv * brokenH1GradNormSq T w.toBrokenH1)
    {σ : ℝ} (hσ : max 1 (4 * C_inv) ≤ σ) (w : DGSpace T p) :
    (1 / 2 : ℝ) * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w) := by
  let gradSq : DGSpace T p → ℝ := fun u ↦ brokenH1GradNormSq T u.toBrokenH1
  let jumpSq : DGSpace T p → ℝ := fun u ↦
    σ * ∑ e : ↥T.mesh.interiorFaces, (1 / T.facetMeshSize e) * ‖jumpVec T u.toBrokenH1 e‖ ^ 2
  let aHat : DGSpace T p → DGSpace T p → ℝ := fun u v ↦
    ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
      ⟪BrokenH1.grad T u.toBrokenH1 K, BrokenH1.grad T v.toBrokenH1 K⟫_ℝ
  let flux : DGSpace T p → DGSpace T p → ℝ := fun u v ↦
    ∑ e : ↥T.mesh.interiorFaces,
      ⟪jumpVec T v.toBrokenH1 e, avgGrad T (DGSpace.toBrokenH2 T p u) e⟫_ℝ
  let jump : DGSpace T p → DGSpace T p → ℝ := fun u v ↦
    σ * ∑ e : ↥T.mesh.interiorFaces,
      (1 / T.facetMeshSize e) * ⟪jumpVec T u.toBrokenH1 e, jumpVec T v.toBrokenH1 e⟫_ℝ
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hσ)
  have h4C : 4 * C_inv ≤ σ := (le_max_right 1 _).trans hσ
  have hgrad_nn : ∀ u, 0 ≤ gradSq u := fun u ↦ by
    dsimp only [gradSq]; rw [brokenH1GradNormSq_def]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hjump_nn : ∀ u, 0 ≤ jumpSq u := fun u ↦ mul_nonneg hσ_pos.le
    (Finset.sum_nonneg fun e _ ↦
      mul_nonneg (div_nonneg zero_le_one (T.facetMeshSize_pos e).le) (sq_nonneg _))
  have haHat : ∀ u, 1 * gradSq u ≤ aHat u u := fun u ↦ by
    rw [one_mul]; dsimp only [gradSq, aHat]; rw [brokenH1GradNormSq_def]
    refine le_of_eq (Finset.sum_congr rfl fun K _ ↦ ?_)
    rw [real_inner_self_eq_norm_sq, BrokenH1.grad_def]
  have hjump : ∀ u, jump u u = jumpSq u := fun u ↦ by
    dsimp only [jump, jumpSq]
    refine congrArg (σ * ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
    rw [real_inner_self_eq_norm_sq]
  have hflux : ∀ u v, |flux u v| ≤
      Real.sqrt (C_inv / σ) * Real.sqrt (gradSq u) * Real.sqrt (jumpSq v) := fun u v ↦ by
    have hC := abs_sum_inner_jumpVec_avgGrad_le T
      (DGSpace.toBrokenH2 T p u) (DGSpace.toBrokenH2 T p v) hσ_pos
    have hle := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hinv u) hσ_pos.le)
    have hC' := hC.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
    simp only [DGSpace.toBrokenH1_toBrokenH2] at hC'
    refine hC'.trans_eq ?_
    rw [show C_inv * gradSq u / σ = (C_inv / σ) * gradSq u by ring,
      Real.sqrt_mul (div_nonneg hC_nn hσ_pos.le)]
  have hγ : 2 * Real.sqrt (C_inv / σ) ^ 2 / 1 + 1 / 2 ≤ 1 := by
    rw [Real.sq_sqrt (div_nonneg hC_nn hσ_pos.le), div_one]
    have hle : C_inv / σ ≤ 1 / 4 := (div_le_iff₀ hσ_pos).mpr (by linarith)
    linarith
  have hco := NumericalAnalysis.DiscontinuousGalerkin.sipgBilinear_coercive
    one_pos hgrad_nn hjump_nn haHat hjump hflux hγ w
  have hsip : sipNormSq T σ w.toBrokenH1 =
      NumericalAnalysis.DiscontinuousGalerkin.sipgEnergySq gradSq jumpSq w := by
    rw [sipNormSq_def, NumericalAnalysis.DiscontinuousGalerkin.sipgEnergySq_def]
  have heq : formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w) =
      NumericalAnalysis.DiscontinuousGalerkin.sipgBilinear aHat flux jump 1 w w := by
    rw [formAh_eq_sum_inner, NumericalAnalysis.DiscontinuousGalerkin.sipgBilinear_def,
      DGSpace.toBrokenH1_toBrokenH2, one_mul]
    dsimp only [aHat, flux, jump]
    have hpen : (∑ e : ↥T.mesh.interiorFaces, (σ / T.facetMeshSize e) *
          ⟪jumpVec T w.toBrokenH1 e, jumpVec T w.toBrokenH1 e⟫_ℝ) =
        σ * ∑ e : ↥T.mesh.interiorFaces, (1 / T.facetMeshSize e) *
          ⟪jumpVec T w.toBrokenH1 e, jumpVec T w.toBrokenH1 e⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpen]
    ring
  rw [hsip, heq]
  simpa only [one_div] using hco

/-- **Lemma `lem:sip-coerc` (SIP coercivity)**: for any `p : ℕ`, there exist `σ_hat > 0` and
`c_a > 0` (`c_a ≤ 1`) such that `c_a * ‖w_h‖_{sip}² ≤ a_h(w_h, w_h)` for all `σ ≥ σ_hat` and
`w_h ∈ DGSpace T p`. -/
theorem exists_sip_coerc (p : ℕ) :
    ∃ σHat > 0, ∃ c_a > 0, c_a ≤ 1 ∧ ∀ {σ : ℝ}, σHat ≤ σ → ∀ w : DGSpace T p,
      c_a * sipNormSq T σ w.toBrokenH1 ≤
        formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w) := by
  obtain ⟨C_inv, hC_nn, hinv⟩ := exists_dg_avgGrad_bound T p
  exact ⟨max 1 (4 * C_inv), lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    1 / 2, by norm_num, by norm_num, fun hσ w ↦ formAh_coercive T hC_nn hinv hσ w⟩

/-- **Upwind self-identity `\eqref{eq:upwind-coerc}`**: for `w ∈ BrokenH10 T`,
`b_h(w, w) = ∑_K (- (1/2) ∫_K w² Δψ) + (μ/2) ∑_e ∫_e |∇ψ · n_e| ⌊w⌋²`. -/
theorem formBh_self_eq (ψ : TauCeti.Wkp volume Ω ⊤ 2) (μ : ℝ) (w : BrokenH10 T) :
    formBh T ψ μ w.1 w.1 =
      (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value (w.1 K) x) ^ 2 * laplacianWkp ψ x) +
      (μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
  rw [formBh_def]
  have h1 := setIntegral_broken_advection_self_eq T ψ w
  have h2 : ∑ e : ↥T.mesh.interiorFaces,
      (∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * avg T w.1 e x * uJump T w.1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
        (μ / 2) * ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * uJump T w.1 e x * uJump T w.1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
      (∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * avg T w.1 e x * uJump T w.1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) -
        (μ / 2) * ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (uJump T w.1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    refine congrArg ((μ / 2) * ·) (Finset.sum_congr rfl fun e _ ↦ integral_congr_ae ?_)
    exact Eventually.of_forall fun _ ↦ by ring
  rw [h2]
  linarith

/-- Specialization of `\eqref{eq:upwind-coerc}` to `w ∈ DGSpace T p`. -/
theorem formBh_dg_self_eq {p : ℕ} (ψ : TauCeti.Wkp volume Ω ⊤ 2) (μ : ℝ) (w : DGSpace T p) :
    formBh T ψ μ w.toBrokenH1 w.toBrokenH1 =
      (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value (w.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x) +
      (μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
  by simpa only [DGSpace.toBrokenH10_coe] using formBh_self_eq T ψ μ (DGSpace.toBrokenH10 T w)

end SIPAndUpwind

/-! ### 2. Discrete Coercivity (`lem:dg-coerc`) -/

section DiscreteCoercivity

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- Canonical `L^∞(Ω)` norm `‖Δψ‖_{L^∞(Ω)}` of `Δψ` for `ψ ∈ W^{2,∞}(Ω)`. -/
def laplacianLinfNorm (ψ : TauCeti.Wkp volume Ω ⊤ 2) : ℝ :=
  ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖

theorem laplacianLinfNorm_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    laplacianLinfNorm ψ = ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖ := by rfl

theorem laplacianLinfNorm_nonneg (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    0 ≤ laplacianLinfNorm ψ := norm_nonneg _

/-- **Lemma `lem:dg-coerc`, Part 1 (`\eqref{eq:dg-coerc-one}`)**: when `Δψ ≤ 0` a.e. on `Ω`,
`0 ≤ τ`, `0 ≤ σ`, `0 ≤ μ`, and `a_h` is `c_a`-coercive on `DGSpace T p`, we have
`min 1 c_a * |||w_h|||² ≤ 𝒜_h(w_h, w_h)`. -/
theorem cAh_coercive_of_laplacian_nonpos {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ σ μ c_a : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (w : DGSpace T p) :
    min 1 c_a * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
      cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w) := by
  rw [cAh_def, DGSpace.toBrokenH1_toBrokenH2, real_inner_self_eq_norm_sq, norm_globalL2_sq,
    formBh_dg_self_eq T ψ μ w]
  have hadv_nn : 0 ≤ ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
      -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value (w.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x := by
    refine Finset.sum_nonneg fun K _ ↦ ?_
    have hΔK : ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        laplacianWkp ψ x ≤ 0 :=
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)) hΔ
    have hint_le : ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value (w.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x ≤ 0 :=
      integral_nonpos_of_ae (hΔK.mono fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx)
    linarith
  have hadv_tau : 0 ≤ τ * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
      -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value (w.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x :=
    mul_nonneg hτ hadv_nn
  have hm1 : min 1 c_a ≤ 1 := min_le_left 1 c_a
  have hmc : min 1 c_a ≤ c_a := min_le_right 1 c_a
  have hL2_nn : 0 ≤ brokenL2NormSq T w.toBrokenH1 := by
    rw [brokenL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfac_nn : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hsip_nn : 0 ≤ sipNormSq T σ w.toBrokenH1 := sipNormSq_nonneg T hσ w.toBrokenH1
  have hah := mul_le_mul_of_nonneg_left (h_ah w) hτ
  have ht1 : min 1 c_a * brokenL2NormSq T w.toBrokenH1 ≤ brokenL2NormSq T w.toBrokenH1 :=
    mul_le_of_le_one_left hL2_nn hm1
  have ht2 : min 1 c_a * (τ * sipNormSq T σ w.toBrokenH1) ≤
      τ * (c_a * sipNormSq T σ w.toBrokenH1) := by
    calc min 1 c_a * (τ * sipNormSq T σ w.toBrokenH1)
        = τ * (min 1 c_a * sipNormSq T σ w.toBrokenH1) := by ring
      _ ≤ τ * (c_a * sipNormSq T σ w.toBrokenH1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmc hsip_nn) hτ
  have ht3 : min 1 c_a * ((τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) ≤
      (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
    mul_le_of_le_one_left hfac_nn hm1
  rw [dgEnergyNormSq_def]
  simp only [mul_add]
  have hassoc : τ * ((μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
      (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by ring
  rw [hassoc]
  linarith

private lemma sum_cell_integral_sq_mul_laplacian_le (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w : BrokenH1 T) :
    (∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value (w K) x) ^ 2 * laplacianWkp ψ x) ≤
      laplacianLinfNorm ψ * brokenL2NormSq T w := by
  rw [brokenL2NormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ ↦ ?_
  let μK := volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))
  have h1 : Integrable (fun x ↦ (TauCeti.W1p.value (w K) x) ^ 2 * laplacianWkp ψ x) μK := by
    have hm : MemLp (fun x ↦ laplacianWkp ψ x * TauCeti.W1p.value (w K) x) 2 μK := by
      have hsub := SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)
      refine (Lp.memLp (TauCeti.W1p.value (w K))).of_le_mul (c := laplacianLinfNorm ψ)
        (((memLp_laplacianWkp ψ).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hsub le_rfl)).mul
          (Lp.aestronglyMeasurable (TauCeti.W1p.value (w K)))) ?_
      filter_upwards [laplacianWkp_ae_le_on_cell T ψ K] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, laplacianLinfNorm_def]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    exact (hm.integrable_mul (Lp.memLp (TauCeti.W1p.value (w K)))).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have h2 : Integrable (fun x ↦ laplacianLinfNorm ψ * (TauCeti.W1p.value (w K) x) ^ 2) μK :=
    ((Lp.memLp (TauCeti.W1p.value (w K))).integrable_sq.congr
      (Eventually.of_forall fun _ ↦ by simp [sq])).const_mul _
  have hle := integral_mono_ae h1 h2 ?_
  · refine hle.trans_eq ?_
    rw [integral_const_mul, TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  · filter_upwards [laplacianWkp_ae_le_on_cell T ψ K] with x hx
    rw [← laplacianLinfNorm_def] at hx
    calc (TauCeti.W1p.value (w K) x) ^ 2 * laplacianWkp ψ x
        ≤ (TauCeti.W1p.value (w K) x) ^ 2 * |laplacianWkp ψ x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ (TauCeti.W1p.value (w K) x) ^ 2 * laplacianLinfNorm ψ :=
          mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = laplacianLinfNorm ψ * (TauCeti.W1p.value (w K) x) ^ 2 := by ring

/-- **Lemma `lem:dg-coerc`, Part 2 (`\eqref{eq:dg-coerc-two}`)**: without `Δψ ≤ 0`, if
`0 ≤ τ`, `0 ≤ σ`, `0 ≤ μ`, `τ * ‖Δψ‖_{L^∞(Ω)} < 2`, and `0 < c_a` with `a_h` `c_a`-coercive on
`DGSpace T p`, then `c_A := min (1 - (τ / 2) * ‖Δψ‖_{L^∞(Ω)}) c_a > 0` satisfies
`c_A * |||w_h|||² ≤ 𝒜_h(w_h, w_h)`. -/
theorem cAh_coercive_of_timestep {p : ℕ} (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    {τ σ μ c_a : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hc_a : 0 < c_a)
    (hstep : τ * laplacianLinfNorm ψ < 2)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (w : DGSpace T p) :
    0 < min (1 - (τ / 2) * laplacianLinfNorm ψ) c_a ∧
      min (1 - (τ / 2) * laplacianLinfNorm ψ) c_a * dgEnergyNormSq T ψ τ σ μ w.toBrokenH1 ≤
        cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w) := by
  set θ : ℝ := 1 - (τ / 2) * laplacianLinfNorm ψ
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_le : θ ≤ 1 := by
    have : 0 ≤ (τ / 2) * laplacianLinfNorm ψ := mul_nonneg (by positivity)
      (laplacianLinfNorm_nonneg ψ)
    dsimp only [θ]; linarith
  have hcA_pos : 0 < min θ c_a := lt_min hθ_pos hc_a
  refine ⟨hcA_pos, ?_⟩
  rw [cAh_def, DGSpace.toBrokenH1_toBrokenH2, real_inner_self_eq_norm_sq, norm_globalL2_sq,
    formBh_dg_self_eq T ψ μ w]
  have hbd := sum_cell_integral_sq_mul_laplacian_le T ψ w.toBrokenH1
  have hadv_lo : -(τ / 2) * (laplacianLinfNorm ψ * brokenL2NormSq T w.toBrokenH1) ≤
      τ * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value (w.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x := by
    have hsum : ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value (w.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x =
        -(1 / 2 : ℝ) * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.W1p.value (w.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x := by
      rw [← Finset.mul_sum]
    rw [hsum]
    have hneg : -(1 / 2 : ℝ) * (laplacianLinfNorm ψ * brokenL2NormSq T w.toBrokenH1) ≤
        -(1 / 2 : ℝ) * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.W1p.value (w.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x := by linarith
    have hmul := mul_le_mul_of_nonneg_left hneg hτ
    linarith
  have hmθ : min θ c_a ≤ θ := min_le_left θ c_a
  have hmc : min θ c_a ≤ c_a := min_le_right θ c_a
  have hm1 : min θ c_a ≤ 1 := hmθ.trans hθ_le
  have hL2_nn : 0 ≤ brokenL2NormSq T w.toBrokenH1 := by
    rw [brokenL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsip_nn : 0 ≤ sipNormSq T σ w.toBrokenH1 := sipNormSq_nonneg T hσ w.toBrokenH1
  have hfac_nn : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hah := mul_le_mul_of_nonneg_left (h_ah w) hτ
  have ht1 : min θ c_a * brokenL2NormSq T w.toBrokenH1 ≤
      brokenL2NormSq T w.toBrokenH1 -
        (τ / 2) * (laplacianLinfNorm ψ * brokenL2NormSq T w.toBrokenH1) := by
    calc min θ c_a * brokenL2NormSq T w.toBrokenH1
        ≤ θ * brokenL2NormSq T w.toBrokenH1 := mul_le_mul_of_nonneg_right hmθ hL2_nn
      _ = _ := by dsimp only [θ]; ring
  have ht2 : min θ c_a * (τ * sipNormSq T σ w.toBrokenH1) ≤
      τ * (c_a * sipNormSq T σ w.toBrokenH1) := by
    calc min θ c_a * (τ * sipNormSq T σ w.toBrokenH1)
        = τ * (min θ c_a * sipNormSq T σ w.toBrokenH1) := by ring
      _ ≤ τ * (c_a * sipNormSq T σ w.toBrokenH1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmc hsip_nn) hτ
  have ht3 : min θ c_a * ((τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) ≤
      (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
    mul_le_of_le_one_left hfac_nn hm1
  rw [dgEnergyNormSq_def]
  simp only [mul_add]
  have hassoc : τ * ((μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) =
      (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w.toBrokenH1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by ring
  rw [hassoc]
  linarith

end DiscreteCoercivity

end Papers.arxiv_2410_05040

end
