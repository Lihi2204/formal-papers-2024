module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Sadr, Peyman Mohajerin Esfahani,
   Hossein Gorji, "Optimal Transportation by Orthogonal Coupling Dynamics", arXiv:2410.08060,
   https://arxiv.org/abs/2410.08060, DOI: https://doi.org/10.1137/25m1734555. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08060.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conditional Expectation, Projection Geometry, and Quadratic Gradients

This module formalizes the Hilbert-space and conditional-expectation machinery from
Sections 2–3 of Mohsen Sadr, Peyman Mohajerin Esfahani, and Hossein Gorji,
*Optimal Transportation by Orthogonal Coupling Dynamics* (`arXiv:2410.08060`):

* Section 3.1: `L²`-contraction, self-adjointness, and orthogonality identities for conditional
  expectation (`condExp_l2_contraction`, `condExp_self_adjoint`, `integral_inner_condExp_self`,
  `integral_inner_sub_condExp_eq_norm_sq`, `integral_inner_condExp_of_stronglyMeasurable`).
* Law-space / probability-space bridge identifying `projX` and `projY` on joint laws with
  conditional expectations given `sigmaGen X` and `sigmaGen Y`, and verifying that OCD velocity
  fields lie in `Tan_{p_t,2} Π(μ, ν)` (`inTanSpace2_of_ocd`, `IsOCDSolution.toIsGenODESolution`).
* Stability of the orthogonal complement operators `orthXL2`, `orthYL2` (`norm_orthXL2_le`,
  `orthX_lipschitz_of_condExp_lipschitz`) and closedness of the marginal-preserving tangent space
  (`isClosed_kerProjX`, `isClosed_kerProjY`, `isClosed_tanSpace2`).
* Lemma 3.1 (`lemma_pos_def`, `lemma_pos_def_of_rv`): positive semidefiniteness of the
  conditional covariance residual `E[A ⊗ A - A ⊗ E[A | m]]`.
* Lemma 3.2 (`lemma_opt_marg_pres_X`, `lemma_opt_marg_pres_Y`): orthogonal projection
  characterization of `S_{p,x}[Y]` and `S_{p,y}[X]` in `L²(p; ℝ^n)`.
* Remark 2.8 (`remark_gen_cost_steepest_descent`) and the explicit `L²`-cost calculus
  (`contDiff_l2Cost`, `gradX_l2Cost`, `gradY_l2Cost`, `l2Cost_ocd_vel₁_ae_eq`,
  `l2Cost_ocd_vel₂_ae_eq`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08060

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix

/-! ### Section 3.1: Conditional Expectation Properties in `L²` -/

private lemma memLp_condExp_aux {Ω F : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : Ω → F} (hA : MemLp A 2 P) :
    MemLp (P[A | m]) 2 P :=
  (Lp.memLp (condExpL2 F ℝ hm (hA.toLp A) : Lp F 2 P)).ae_eq
    (hA.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm)

private lemma l2_norm_sq_eq_integral {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : Lp F 2 P) :
    ‖f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  ext ω
  exact real_inner_self_eq_norm_sq (f ω)

private lemma integrable_inner_of_memLp {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : Ω → F} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => ⟪f ω, g ω⟫_ℝ) P := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f ω) (g ω)

private lemma condExp_l2_contraction_aux {Ω F : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : Ω → F} (hA : MemLp A 2 P) :
    ∫ ω, ‖P[A | m] ω‖ ^ 2 ∂P ≤ ∫ ω, ‖A ω‖ ^ 2 ∂P := by
  have h1 : (fun ω => ‖P[A | m] ω‖ ^ 2) =ᵐ[P]
      fun ω => ‖((condExpL2 F ℝ hm (hA.toLp A) : Lp F 2 P) : Ω → F) ω‖ ^ 2 := by
    filter_upwards [hA.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm] with ω hω
    rw [hω]
  have h2 : (fun ω => ‖A ω‖ ^ 2) =ᵐ[P] fun ω => ‖(hA.toLp A : Ω → F) ω‖ ^ 2 := by
    filter_upwards [hA.coeFn_toLp] with ω hω
    rw [hω]
  rw [integral_congr_ae h1, integral_congr_ae h2, ← l2_norm_sq_eq_integral,
    ← l2_norm_sq_eq_integral]
  have hle := norm_condExpL2_coe_le (E := F) (𝕜 := ℝ) hm (hA.toLp A)
  nlinarith [norm_nonneg (condExpL2 F ℝ hm (hA.toLp A) : Lp F 2 P), norm_nonneg (hA.toLp A)]

private lemma integral_inner_condExp_of_stronglyMeasurable_aux {Ω F : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m₀) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A G : Ω → F} (hGm : StronglyMeasurable[m] G) (hG : MemLp G 2 P) (hA : MemLp A 2 P) :
    ∫ ω, ⟪G ω, A ω⟫_ℝ ∂P = ∫ ω, ⟪G ω, P[A | m] ω⟫_ℝ ∂P := by
  have hG_ae : AEStronglyMeasurable[m] (hG.toLp G : Ω → F) P :=
    hGm.aestronglyMeasurable.congr hG.coeFn_toLp.symm
  have hinner := inner_condExpL2_eq_inner_fun (E := F) (𝕜 := ℝ) hm (hA.toLp A) (hG.toLp G) hG_ae
  rw [real_inner_comm (hG.toLp G) (condExpL2 F ℝ hm (hA.toLp A) : Lp F 2 P),
    real_inner_comm (hG.toLp G) (hA.toLp A), L2.inner_def, L2.inner_def] at hinner
  have hL : (fun ω => ⟪G ω, A ω⟫_ℝ) =ᵐ[P]
      fun ω => ⟪(hG.toLp G : Ω → F) ω, (hA.toLp A : Ω → F) ω⟫_ℝ := by
    filter_upwards [hG.coeFn_toLp, hA.coeFn_toLp] with ω hωG hωA
    rw [hωG, hωA]
  have hR : (fun ω => ⟪G ω, P[A | m] ω⟫_ℝ) =ᵐ[P]
      fun ω => ⟪(hG.toLp G : Ω → F) ω,
        ((condExpL2 F ℝ hm (hA.toLp A) : Lp F 2 P) : Ω → F) ω⟫_ℝ := by
    filter_upwards [hG.coeFn_toLp, hA.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm] with ω hωG hωA
    rw [hωG, hωA]
  rw [integral_congr_ae hL, integral_congr_ae hR]
  exact hinner.symm

private lemma condExp_self_adjoint_aux {Ω F : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A B : Ω → F} (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    ∫ ω, ⟪A ω, P[B | m] ω⟫_ℝ ∂P = ∫ ω, ⟪B ω, P[A | m] ω⟫_ℝ ∂P := by
  have hAm : MemLp (P[A | m]) 2 P := memLp_condExp_aux hm hA
  have hBm : MemLp (P[B | m]) 2 P := memLp_condExp_aux hm hB
  calc
    ∫ ω, ⟪A ω, P[B | m] ω⟫_ℝ ∂P
        = ∫ ω, ⟪P[B | m] ω, A ω⟫_ℝ ∂P := by
          congr 1; ext ω; exact real_inner_comm _ _
    _ = ∫ ω, ⟪P[B | m] ω, P[A | m] ω⟫_ℝ ∂P :=
          integral_inner_condExp_of_stronglyMeasurable_aux hm stronglyMeasurable_condExp hBm hA
    _ = ∫ ω, ⟪P[A | m] ω, P[B | m] ω⟫_ℝ ∂P := by
          congr 1; ext ω; exact real_inner_comm _ _
    _ = ∫ ω, ⟪P[A | m] ω, B ω⟫_ℝ ∂P :=
          (integral_inner_condExp_of_stronglyMeasurable_aux hm
            stronglyMeasurable_condExp hAm hB).symm
    _ = ∫ ω, ⟪B ω, P[A | m] ω⟫_ℝ ∂P := by
          congr 1; ext ω; exact real_inner_comm _ _

/-- Conditional expectation preserves `L²(P; ℝ^n)`. -/
lemma memLp_condExp {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {n : ℕ} {A : Ω → E n}
    (hA : MemLp A 2 P) :
    MemLp (P[A | m]) 2 P :=
  memLp_condExp_aux hm hA

/-- `L²`-contraction property of conditional expectation (Section 3.1, property 1). -/
theorem condExp_l2_contraction {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {n : ℕ} {A : Ω → E n}
    (hA : MemLp A 2 P) :
    ∫ ω, ‖P[A | m] ω‖ ^ 2 ∂P ≤ ∫ ω, ‖A ω‖ ^ 2 ∂P :=
  condExp_l2_contraction_aux hm hA

/-- Orthogonality of the conditional expectation residual `A - P[A | m]` to every `m`-measurable
`L²` random vector `G`. -/
theorem integral_inner_condExp_of_stronglyMeasurable {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {n : ℕ} {A G : Ω → E n} (hGm : StronglyMeasurable[m] G) (hG : MemLp G 2 P)
    (hA : MemLp A 2 P) :
    ∫ ω, ⟪G ω, A ω⟫_ℝ ∂P = ∫ ω, ⟪G ω, P[A | m] ω⟫_ℝ ∂P :=
  integral_inner_condExp_of_stronglyMeasurable_aux hm hGm hG hA

/-- Self-adjointness of conditional expectation in `L²(P; ℝ^n)` (Section 3.1, property 2). -/
theorem condExp_self_adjoint {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {n : ℕ} {A B : Ω → E n}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    ∫ ω, ⟪A ω, P[B | m] ω⟫_ℝ ∂P = ∫ ω, ⟪B ω, P[A | m] ω⟫_ℝ ∂P :=
  condExp_self_adjoint_aux hm hA hB

/-- `E[⟪A, E[A | m]⟫] = E[‖E[A | m]‖²]` for `A ∈ L²(P; ℝ^n)`. -/
theorem integral_inner_condExp_self {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {n : ℕ} {A : Ω → E n}
    (hA : MemLp A 2 P) :
    ∫ ω, ⟪A ω, P[A | m] ω⟫_ℝ ∂P = ∫ ω, ‖P[A | m] ω‖ ^ 2 ∂P := by
  have hAm : MemLp (P[A | m]) 2 P := memLp_condExp hm hA
  calc
    ∫ ω, ⟪A ω, P[A | m] ω⟫_ℝ ∂P
        = ∫ ω, ⟪P[A | m] ω, A ω⟫_ℝ ∂P := by
          congr 1; ext ω; exact real_inner_comm _ _
    _ = ∫ ω, ⟪P[A | m] ω, P[A | m] ω⟫_ℝ ∂P :=
          integral_inner_condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp hAm hA
    _ = ∫ ω, ‖P[A | m] ω‖ ^ 2 ∂P := by
          congr 1; ext ω; exact real_inner_self_eq_norm_sq _

/-- `E[⟪A, A - E[A | m]⟫] = E[‖A - E[A | m]‖²]` for `A ∈ L²(P; ℝ^n)`. -/
theorem integral_inner_sub_condExp_eq_norm_sq {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {n : ℕ} {A : Ω → E n} (hA : MemLp A 2 P) :
    ∫ ω, ⟪A ω, A ω - P[A | m] ω⟫_ℝ ∂P = ∫ ω, ‖A ω - P[A | m] ω‖ ^ 2 ∂P := by
  have hAm : MemLp (P[A | m]) 2 P := memLp_condExp hm hA
  have h1 : Integrable (fun ω => ⟪A ω, A ω - P[A | m] ω⟫_ℝ) P :=
    integrable_inner_of_memLp hA (hA.sub hAm)
  have h2 : Integrable (fun ω => ⟪P[A | m] ω, A ω - P[A | m] ω⟫_ℝ) P :=
    integrable_inner_of_memLp hAm (hA.sub hAm)
  have hzero : ∫ ω, ⟪P[A | m] ω, A ω - P[A | m] ω⟫_ℝ ∂P = 0 := by
    have hsub : (fun ω => ⟪P[A | m] ω, A ω - P[A | m] ω⟫_ℝ) =
        fun ω => ⟪P[A | m] ω, A ω⟫_ℝ - ⟪P[A | m] ω, P[A | m] ω⟫_ℝ := by
      ext ω; exact inner_sub_right _ _ _
    rw [hsub, integral_sub (integrable_inner_of_memLp hAm hA) (integrable_inner_of_memLp hAm hAm),
      integral_inner_condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp hAm hA, sub_self]
  have hnorm : (fun ω => ‖A ω - P[A | m] ω‖ ^ 2) =
      fun ω => ⟪A ω, A ω - P[A | m] ω⟫_ℝ - ⟪P[A | m] ω, A ω - P[A | m] ω⟫_ℝ := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
  rw [hnorm, integral_sub h1 h2, hzero, sub_zero]

/-! ### Law-Space / Probability-Space Bridge -/

/-- Pullback of `projX p f` along `(X, Y)` agrees `P`-a.e. with `P[f(X, Y) | σ(X)]`. -/
theorem condExp_comp_prodMk_ae_eq_projX {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X Y : Ω → E n} (hX : Measurable X) (hY : Measurable Y)
    {f : E n × E n → E n} (hf : Integrable f (P.map fun ω => (X ω, Y ω))) :
    (fun ω => projX (P.map fun ω => (X ω, Y ω)) f (X ω, Y ω)) =ᵐ[P]
      P[fun ω => f (X ω, Y ω) | sigmaGen X] := by
  let Z : Ω → E n × E n := fun ω => (X ω, Y ω)
  have hZ : Measurable Z := hX.prodMk hY
  let p : Measure (E n × E n) := P.map Z
  have : IsProbabilityMeasure p :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hfZ : Integrable (fun ω => f (Z ω)) P :=
    (integrable_map_measure hf.aestronglyMeasurable hZ.aemeasurable).mp hf
  have hproj_int : Integrable (projX p f) p := by
    rw [projX_def]; exact integrable_condExp
  have hprojZ_int : Integrable (fun ω => projX p f (Z ω)) P :=
    (integrable_map_measure hproj_int.aestronglyMeasurable hZ.aemeasurable).mp hproj_int
  have hZ_mFst : @Measurable Ω (E n × E n) (sigmaGen X) (mFst n) Z := by
    intro u hu
    rcases hu with ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  have hsm : StronglyMeasurable[sigmaGen X] (fun ω => projX p f (Z ω)) := by
    have hsm_p : StronglyMeasurable[mFst n] (projX p f) := by
      rw [projX_def]; exact stronglyMeasurable_condExp
    exact hsm_p.comp_measurable hZ_mFst
  refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hfZ
    (fun s _ _ => hprojZ_int.integrableOn) ?_ hsm.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨t, ht, rfl⟩
  have hu_mFst : MeasurableSet[mFst n] (Prod.fst ⁻¹' t) := ⟨t, ht, rfl⟩
  have hu : MeasurableSet (Prod.fst ⁻¹' t : Set (E n × E n)) := mFst_le n _ hu_mFst
  calc
    ∫ ω in X ⁻¹' t, projX p f (Z ω) ∂P
        = ∫ ω in Z ⁻¹' (Prod.fst ⁻¹' t), projX p f (Z ω) ∂P := rfl
    _ = ∫ z in Prod.fst ⁻¹' t, projX p f z ∂p :=
          (setIntegral_map hu hproj_int.aestronglyMeasurable hZ.aemeasurable).symm
    _ = ∫ z in Prod.fst ⁻¹' t, f z ∂p := by
          rw [projX_def]; exact setIntegral_condExp (mFst_le n) hf hu_mFst
    _ = ∫ ω in Z ⁻¹' (Prod.fst ⁻¹' t), f (Z ω) ∂P :=
          setIntegral_map hu hf.aestronglyMeasurable hZ.aemeasurable
    _ = ∫ ω in X ⁻¹' t, f (Z ω) ∂P := rfl

/-- Pullback of `projY p f` along `(X, Y)` agrees `P`-a.e. with `P[f(X, Y) | σ(Y)]`. -/
theorem condExp_comp_prodMk_ae_eq_projY {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X Y : Ω → E n} (hX : Measurable X) (hY : Measurable Y)
    {f : E n × E n → E n} (hf : Integrable f (P.map fun ω => (X ω, Y ω))) :
    (fun ω => projY (P.map fun ω => (X ω, Y ω)) f (X ω, Y ω)) =ᵐ[P]
      P[fun ω => f (X ω, Y ω) | sigmaGen Y] := by
  let Z : Ω → E n × E n := fun ω => (X ω, Y ω)
  have hZ : Measurable Z := hX.prodMk hY
  let p : Measure (E n × E n) := P.map Z
  have : IsProbabilityMeasure p :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hfZ : Integrable (fun ω => f (Z ω)) P :=
    (integrable_map_measure hf.aestronglyMeasurable hZ.aemeasurable).mp hf
  have hproj_int : Integrable (projY p f) p := by
    rw [projY_def]; exact integrable_condExp
  have hprojZ_int : Integrable (fun ω => projY p f (Z ω)) P :=
    (integrable_map_measure hproj_int.aestronglyMeasurable hZ.aemeasurable).mp hproj_int
  have hZ_mSnd : @Measurable Ω (E n × E n) (sigmaGen Y) (mSnd n) Z := by
    intro u hu
    rcases hu with ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  have hsm : StronglyMeasurable[sigmaGen Y] (fun ω => projY p f (Z ω)) := by
    have hsm_p : StronglyMeasurable[mSnd n] (projY p f) := by
      rw [projY_def]; exact stronglyMeasurable_condExp
    exact hsm_p.comp_measurable hZ_mSnd
  refine ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hfZ
    (fun s _ _ => hprojZ_int.integrableOn) ?_ hsm.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨t, ht, rfl⟩
  have hu_mSnd : MeasurableSet[mSnd n] (Prod.snd ⁻¹' t) := ⟨t, ht, rfl⟩
  have hu : MeasurableSet (Prod.snd ⁻¹' t : Set (E n × E n)) := mSnd_le n _ hu_mSnd
  calc
    ∫ ω in Y ⁻¹' t, projY p f (Z ω) ∂P
        = ∫ ω in Z ⁻¹' (Prod.snd ⁻¹' t), projY p f (Z ω) ∂P := rfl
    _ = ∫ z in Prod.snd ⁻¹' t, projY p f z ∂p :=
          (setIntegral_map hu hproj_int.aestronglyMeasurable hZ.aemeasurable).symm
    _ = ∫ z in Prod.snd ⁻¹' t, f z ∂p := by
          rw [projY_def]; exact setIntegral_condExp (mSnd_le n) hf hu_mSnd
    _ = ∫ ω in Z ⁻¹' (Prod.snd ⁻¹' t), f (Z ω) ∂P :=
          setIntegral_map hu hf.aestronglyMeasurable hZ.aemeasurable
    _ = ∫ ω in Y ⁻¹' t, f (Z ω) ∂P := rfl

/-- `P_{p,X}[S_{p,x}[f]] = 0` `p`-a.e. for every `f ∈ L¹(p; ℝ^n)`. -/
theorem projX_orthX_ae_zero {n : ℕ} {p : Measure (E n × E n)} [IsProbabilityMeasure p]
    {f : E n × E n → E n} (hf : Integrable f p) :
    projX p (orthX p f) =ᵐ[p] 0 := by
  have hdef : orthX p f = f - p[f | mFst n] := by
    ext z; simp [orthX_apply, projX_def]
  rw [projX_def, hdef]
  have hsub := condExp_sub hf (integrable_condExp (μ := p) (m := mFst n) (f := f)) (mFst n)
  have hidem := condExp_condExp_of_le (le_refl (mFst n)) (mFst_le n) (μ := p) (f := f)
  filter_upwards [hsub, hidem] with z hz1 hz2
  simp [hz1, hz2]

/-- `P_{p,Y}[S_{p,y}[f]] = 0` `p`-a.e. for every `f ∈ L¹(p; ℝ^n)`. -/
theorem projY_orthY_ae_zero {n : ℕ} {p : Measure (E n × E n)} [IsProbabilityMeasure p]
    {f : E n × E n → E n} (hf : Integrable f p) :
    projY p (orthY p f) =ᵐ[p] 0 := by
  have hdef : orthY p f = f - p[f | mSnd n] := by
    ext z; simp [orthY_apply, projY_def]
  rw [projY_def, hdef]
  have hsub := condExp_sub hf (integrable_condExp (μ := p) (m := mSnd n) (f := f)) (mSnd n)
  have hidem := condExp_condExp_of_le (le_refl (mSnd n)) (mSnd_le n) (μ := p) (f := f)
  filter_upwards [hsub, hidem] with z hz1 hz2
  simp [hz1, hz2]

private lemma continuous_gradX_of_contDiff {n : ℕ} {c : E n × E n → ℝ} (hc : ContDiff ℝ 1 c) :
    Continuous (gradX c) := by
  have hfd : Continuous (fderiv ℝ c) := hc.continuous_fderiv (by simp)
  have heq : gradX c = fun z =>
      (InnerProductSpace.toDual ℝ (E n)).symm
        ((fderiv ℝ c z).comp (ContinuousLinearMap.inl ℝ (E n) (E n))) := by
    funext z
    apply ext_inner_right ℝ
    intro h
    rw [inner_gradX, InnerProductSpace.toDual_symm_apply]
    have hdiff : DifferentiableAt ℝ c z := hc.differentiable (by simp) z
    have hcomp : HasFDerivAt (fun x => c (x, z.2))
        ((fderiv ℝ c z).comp (ContinuousLinearMap.inl ℝ (E n) (E n))) z.1 := by
      have h1 : HasFDerivAt c (fderiv ℝ c z) z := hdiff.hasFDerivAt
      have h2 : HasFDerivAt (fun x : E n => (x, z.2))
          (ContinuousLinearMap.inl ℝ (E n) (E n)) z.1 :=
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
      exact h1.comp z.1 h2
    rw [hcomp.fderiv]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
    ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ (E n) (E n))).continuous.comp hfd)

private lemma continuous_gradY_of_contDiff {n : ℕ} {c : E n × E n → ℝ} (hc : ContDiff ℝ 1 c) :
    Continuous (gradY c) := by
  have hfd : Continuous (fderiv ℝ c) := hc.continuous_fderiv (by simp)
  have heq : gradY c = fun z =>
      (InnerProductSpace.toDual ℝ (E n)).symm
        ((fderiv ℝ c z).comp (ContinuousLinearMap.inr ℝ (E n) (E n))) := by
    funext z
    apply ext_inner_right ℝ
    intro h
    rw [inner_gradY, InnerProductSpace.toDual_symm_apply]
    have hdiff : DifferentiableAt ℝ c z := hc.differentiable (by simp) z
    have hcomp : HasFDerivAt (fun y => c (z.1, y))
        ((fderiv ℝ c z).comp (ContinuousLinearMap.inr ℝ (E n) (E n))) z.2 := by
      have h1 : HasFDerivAt c (fderiv ℝ c z) z := hdiff.hasFDerivAt
      have h2 : HasFDerivAt (fun y : E n => (z.1, y))
          (ContinuousLinearMap.inr ℝ (E n) (E n)) z.2 :=
        (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
      exact h1.comp z.2 h2
    rw [hcomp.fderiv]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
    ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ (E n) (E n))).continuous.comp hfd)

private lemma memLp_gradX_of_reg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (gradX c) 2 (jointLaw P X Y t) := by
  let Z : Ω → E n × E n := fun ω => (X t ω, Y t ω)
  have hZ : Measurable Z := (hreg.measurable_X t ht).prodMk (hreg.measurable_Y t ht)
  have : IsProbabilityMeasure (jointLaw P X Y t) := by
    rw [jointLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hfst : MemLp (Prod.fst : E n × E n → E n) 2 (jointLaw P X Y t) := by
    rw [jointLaw_def]
    exact (memLp_map_measure_iff continuous_fst.aestronglyMeasurable hZ.aemeasurable).mpr
      (hreg.memLp_X t ht)
  have hsnd : MemLp (Prod.snd : E n × E n → E n) 2 (jointLaw P X Y t) := by
    rw [jointLaw_def]
    exact (memLp_map_measure_iff continuous_snd.aestronglyMeasurable hZ.aemeasurable).mpr
      (hreg.memLp_Y t ht)
  rcases hreg.grad_linear_growth with ⟨C, _, hgrowth⟩
  have hdom : MemLp (fun z : E n × E n => C * (1 + ‖z.1‖ + ‖z.2‖)) 2 (jointLaw P X Y t) :=
    (((memLp_const (1 : ℝ)).add hfst.norm).add hsnd.norm).const_mul C
  refine hdom.mono' (continuous_gradX_of_contDiff hreg.contDiff_c).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hz := hgrowth z
  linarith [norm_nonneg (gradY c z)]

private lemma memLp_gradY_of_reg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (gradY c) 2 (jointLaw P X Y t) := by
  let Z : Ω → E n × E n := fun ω => (X t ω, Y t ω)
  have hZ : Measurable Z := (hreg.measurable_X t ht).prodMk (hreg.measurable_Y t ht)
  have : IsProbabilityMeasure (jointLaw P X Y t) := by
    rw [jointLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hfst : MemLp (Prod.fst : E n × E n → E n) 2 (jointLaw P X Y t) := by
    rw [jointLaw_def]
    exact (memLp_map_measure_iff continuous_fst.aestronglyMeasurable hZ.aemeasurable).mpr
      (hreg.memLp_X t ht)
  have hsnd : MemLp (Prod.snd : E n × E n → E n) 2 (jointLaw P X Y t) := by
    rw [jointLaw_def]
    exact (memLp_map_measure_iff continuous_snd.aestronglyMeasurable hZ.aemeasurable).mpr
      (hreg.memLp_Y t ht)
  rcases hreg.grad_linear_growth with ⟨C, _, hgrowth⟩
  have hdom : MemLp (fun z : E n × E n => C * (1 + ‖z.1‖ + ‖z.2‖)) 2 (jointLaw P X Y t) :=
    (((memLp_const (1 : ℝ)).add hfst.norm).add hsnd.norm).const_mul C
  refine hdom.mono' (continuous_gradY_of_contDiff hreg.contDiff_c).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hz := hgrowth z
  linarith [norm_nonneg (gradX c z)]

/-- Every OCD solution has velocity field `(v₁ t, v₂ t)` in `Tan_{p_t,2} Π(μ, ν)` for all
`t ≥ 0`. -/
theorem inTanSpace2_of_ocd {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (h : IsOCDSolution P μ ν X Y v₁ v₂ c) :
    ∀ t ≥ 0, InTanSpace2 (jointLaw P X Y t) (v₁ t) (v₂ t) := by
  intro t ht
  have hZ : Measurable fun ω => (X t ω, Y t ω) :=
    (h.reg.measurable_X t ht).prodMk (h.reg.measurable_Y t ht)
  have : IsProbabilityMeasure (jointLaw P X Y t) := by
    rw [jointLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hgX : Integrable (gradX c) (jointLaw P X Y t) :=
    (memLp_gradX_of_reg h.reg ht).integrable one_le_two
  have hgY : Integrable (gradY c) (jointLaw P X Y t) :=
    (memLp_gradY_of_reg h.reg ht).integrable one_le_two
  rw [inTanSpace2_iff]
  refine ⟨h.reg.memLp_v₁ t ht, h.reg.memLp_v₂ t ht, ?_, ?_⟩
  · have h1 : projX (jointLaw P X Y t) (v₁ t) =ᵐ[jointLaw P X Y t]
        projX (jointLaw P X Y t) (-orthX (jointLaw P X Y t) (gradX c)) := by
      rw [projX_def, projX_def]
      exact condExp_congr_ae (h.vel₁_eq t ht)
    have h2 : projX (jointLaw P X Y t) (-orthX (jointLaw P X Y t) (gradX c)) =ᵐ[jointLaw P X Y t]
        -projX (jointLaw P X Y t) (orthX (jointLaw P X Y t) (gradX c)) := by
      rw [projX_def, projX_def]
      exact condExp_neg (orthX (jointLaw P X Y t) (gradX c)) (mFst n)
    have h3 : projX (jointLaw P X Y t) (orthX (jointLaw P X Y t) (gradX c)) =ᵐ[jointLaw P X Y t]
        0 :=
      projX_orthX_ae_zero hgX
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    rw [hz1, hz2, Pi.neg_apply, hz3, Pi.zero_apply, neg_zero]
  · have h1 : projY (jointLaw P X Y t) (v₂ t) =ᵐ[jointLaw P X Y t]
        projY (jointLaw P X Y t) (-orthY (jointLaw P X Y t) (gradY c)) := by
      rw [projY_def, projY_def]
      exact condExp_congr_ae (h.vel₂_eq t ht)
    have h2 : projY (jointLaw P X Y t) (-orthY (jointLaw P X Y t) (gradY c)) =ᵐ[jointLaw P X Y t]
        -projY (jointLaw P X Y t) (orthY (jointLaw P X Y t) (gradY c)) := by
      rw [projY_def, projY_def]
      exact condExp_neg (orthY (jointLaw P X Y t) (gradY c)) (mSnd n)
    have h3 : projY (jointLaw P X Y t) (orthY (jointLaw P X Y t) (gradY c)) =ᵐ[jointLaw P X Y t]
        0 :=
      projY_orthY_ae_zero hgY
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    rw [hz1, hz2, Pi.neg_apply, hz3, Pi.zero_apply, neg_zero]

/-- Every OCD solution is a solution of the general marginal-preserving ODE system. -/
theorem IsOCDSolution.toIsGenODESolution {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (h : IsOCDSolution P μ ν X Y v₁ v₂ c) :
    IsGenODESolution P μ ν X Y v₁ v₂ c :=
  ⟨h.reg, h.init_coupling, inTanSpace2_of_ocd h⟩

/-! ### Stability of `S_p` and Closedness of `Tan_{p,2} Π(μ, ν)` -/

private lemma inner_projXL2_orthXL2 {n : ℕ} (p : Measure (E n × E n)) (f : Lp (E n) 2 p) :
    ⟪projXL2 p f, orthXL2 p f⟫_ℝ = 0 := by
  have h1 : ⟪projXL2 p f, f⟫_ℝ = ⟪projXL2 p f, projXL2 p f⟫_ℝ := by
    have h := inner_condExpL2_eq_inner_fun (E := E n) (𝕜 := ℝ) (mFst_le n) f
      (condExpL2 (E n) ℝ (mFst_le n) f : Lp (E n) 2 p)
      (aestronglyMeasurable_condExpL2 (mFst_le n) f)
    rw [← projXL2_apply] at h
    rw [real_inner_comm, h]
  rw [orthXL2_apply, inner_sub_right, h1, sub_self]

private lemma inner_projYL2_orthYL2 {n : ℕ} (p : Measure (E n × E n)) (f : Lp (E n) 2 p) :
    ⟪projYL2 p f, orthYL2 p f⟫_ℝ = 0 := by
  have h1 : ⟪projYL2 p f, f⟫_ℝ = ⟪projYL2 p f, projYL2 p f⟫_ℝ := by
    have h := inner_condExpL2_eq_inner_fun (E := E n) (𝕜 := ℝ) (mSnd_le n) f
      (condExpL2 (E n) ℝ (mSnd_le n) f : Lp (E n) 2 p)
      (aestronglyMeasurable_condExpL2 (mSnd_le n) f)
    rw [← projYL2_apply] at h
    rw [real_inner_comm, h]
  rw [orthYL2_apply, inner_sub_right, h1, sub_self]

/-- `S_{p,x}` is a linear `L²`-contraction: `‖S_{p,x} f‖₂ ≤ ‖f‖₂`. -/
theorem norm_orthXL2_le {n : ℕ} (p : Measure (E n × E n)) (f : Lp (E n) 2 p) :
    ‖orthXL2 p f‖ ≤ ‖f‖ := by
  have hsplit : f = projXL2 p f + orthXL2 p f := by
    simp [orthXL2_apply]
  have hpyth : ‖f‖ ^ 2 = ‖projXL2 p f‖ ^ 2 + ‖orthXL2 p f‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, inner_projXL2_orthXL2]
    ring
  have hsq : ‖orthXL2 p f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    nlinarith [sq_nonneg ‖projXL2 p f‖]
  nlinarith [norm_nonneg (orthXL2 p f), norm_nonneg f]

/-- `S_{p,y}` is a linear `L²`-contraction: `‖S_{p,y} f‖₂ ≤ ‖f‖₂`. -/
theorem norm_orthYL2_le {n : ℕ} (p : Measure (E n × E n)) (f : Lp (E n) 2 p) :
    ‖orthYL2 p f‖ ≤ ‖f‖ := by
  have hsplit : f = projYL2 p f + orthYL2 p f := by
    simp [orthYL2_apply]
  have hpyth : ‖f‖ ^ 2 = ‖projYL2 p f‖ ^ 2 + ‖orthYL2 p f‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, inner_projYL2_orthYL2]
    ring
  have hsq : ‖orthYL2 p f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    nlinarith [sq_nonneg ‖projYL2 p f‖]
  nlinarith [norm_nonneg (orthYL2 p f), norm_nonneg f]

/-- Operator norm bound `‖S_{p,x}‖ ≤ 1`. -/
theorem opNorm_orthXL2_le_one {n : ℕ} (p : Measure (E n × E n)) :
    ‖orthXL2 p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa using norm_orthXL2_le p f

/-- Operator norm bound `‖S_{p,y}‖ ≤ 1`. -/
theorem opNorm_orthYL2_le_one {n : ℕ} (p : Measure (E n × E n)) :
    ‖orthYL2 p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa using norm_orthYL2_le p f

/-- Pointwise identity `S_{p,x}[f] - S_{q,x}[f] = P_{q,X}[f] - P_{p,X}[f]`. -/
lemma orthX_sub_orthX {n : ℕ} (p q : Measure (E n × E n)) (f : E n × E n → E n)
    (z : E n × E n) :
    orthX p f z - orthX q f z = projX q f z - projX p f z := by
  simp only [orthX_apply]
  abel

/-- Pointwise identity `S_{p,y}[f] - S_{q,y}[f] = P_{q,Y}[f] - P_{p,Y}[f]`. -/
lemma orthY_sub_orthY {n : ℕ} (p q : Measure (E n × E n)) (f : E n × E n → E n)
    (z : E n × E n) :
    orthY p f z - orthY q f z = projY q f z - projY p f z := by
  simp only [orthY_apply]
  abel

/-- Stability of `S_{p,x}` with respect to the law `p` under Lipschitz continuity of
`p ↦ P_{p,X}[f]` in `W_2` (Remark on stability of `S_p`). -/
theorem orthX_lipschitz_of_condExp_lipschitz {n : ℕ} {μ ν : Measure (E n)}
    {f : E n × E n → E n} {L : ℝ}
    (hLip : ∀ p q : Measure (E n × E n), TauCeti.IsCoupling p μ ν → TauCeti.IsCoupling q μ ν →
      eLpNorm (fun z => projX p f z - projX q f z) 2 p ≤
        ENNReal.ofReal L * TauCeti.wassersteinEDist 2 p q)
    {p q : Measure (E n × E n)} (hp : TauCeti.IsCoupling p μ ν) (hq : TauCeti.IsCoupling q μ ν) :
    eLpNorm (fun z => orthX p f z - orthX q f z) 2 p ≤
      ENNReal.ofReal L * TauCeti.wassersteinEDist 2 p q := by
  have heq : (fun z => orthX p f z - orthX q f z) = -(fun z => projX p f z - projX q f z) := by
    ext z; simp only [Pi.neg_apply]; rw [orthX_sub_orthX, neg_sub]
  rw [heq, eLpNorm_neg]
  exact hLip p q hp hq

/-- Stability of `S_{p,y}` with respect to the law `p` under Lipschitz continuity of
`p ↦ P_{p,Y}[f]` in `W_2`. -/
theorem orthY_lipschitz_of_condExp_lipschitz {n : ℕ} {μ ν : Measure (E n)}
    {f : E n × E n → E n} {L : ℝ}
    (hLip : ∀ p q : Measure (E n × E n), TauCeti.IsCoupling p μ ν → TauCeti.IsCoupling q μ ν →
      eLpNorm (fun z => projY p f z - projY q f z) 2 p ≤
        ENNReal.ofReal L * TauCeti.wassersteinEDist 2 p q)
    {p q : Measure (E n × E n)} (hp : TauCeti.IsCoupling p μ ν) (hq : TauCeti.IsCoupling q μ ν) :
    eLpNorm (fun z => orthY p f z - orthY q f z) 2 p ≤
      ENNReal.ofReal L * TauCeti.wassersteinEDist 2 p q := by
  have heq : (fun z => orthY p f z - orthY q f z) = -(fun z => projY p f z - projY q f z) := by
    ext z; simp only [Pi.neg_apply]; rw [orthY_sub_orthY, neg_sub]
  rw [heq, eLpNorm_neg]
  exact hLip p q hp hq

/-- `ker(P_{p,X})` is a closed linear subspace of `L²(p; ℝ^n)`. -/
theorem isClosed_kerProjX {n : ℕ} (p : Measure (E n × E n)) :
    IsClosed (kerProjX p : Set (Lp (E n) 2 p)) := by
  have hset : (kerProjX p : Set (Lp (E n) 2 p)) = (projXL2 p) ⁻¹' {0} := by
    ext f; simp [mem_kerProjX_iff]
  rw [hset]
  exact isClosed_singleton.preimage (projXL2 p).continuous

/-- `ker(P_{p,Y})` is a closed linear subspace of `L²(p; ℝ^n)`. -/
theorem isClosed_kerProjY {n : ℕ} (p : Measure (E n × E n)) :
    IsClosed (kerProjY p : Set (Lp (E n) 2 p)) := by
  have hset : (kerProjY p : Set (Lp (E n) 2 p)) = (projYL2 p) ⁻¹' {0} := by
    ext f; simp [mem_kerProjY_iff]
  rw [hset]
  exact isClosed_singleton.preimage (projYL2 p).continuous

/-- `Tan_{p,2} Π(μ, ν) = ker(P_{p,X}) × ker(P_{p,Y})` is a closed linear subspace of
`L²(p; ℝ^n) × L²(p; ℝ^n)` (Remark on the tangent space). -/
theorem isClosed_tanSpace2 {n : ℕ} (p : Measure (E n × E n)) :
    IsClosed (tanSpace2 p : Set (Lp (E n) 2 p × Lp (E n) 2 p)) := by
  have hset : (tanSpace2 p : Set (Lp (E n) 2 p × Lp (E n) 2 p)) =
      (kerProjX p : Set (Lp (E n) 2 p)) ×ˢ (kerProjY p : Set (Lp (E n) 2 p)) := by
    ext v; simp [mem_tanSpace2_iff]
  rw [hset]
  exact (isClosed_kerProjX p).prod (isClosed_kerProjY p)

/-! ### Lemma 3.1: Positive Semidefiniteness of Conditional Covariance Residual -/

/-- The conditional covariance residual matrix `R = E[A ⊗ A - A ⊗ E[A | m]]`. -/
noncomputable def condCovResidual {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure[m₀] Ω) (A : Ω → E n) (m : MeasurableSpace Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, A ω i * A ω j - A ω i * P[A | m] ω j ∂P

@[simp]
lemma condCovResidual_apply {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    (P : Measure[m₀] Ω) (A : Ω → E n) (m : MeasurableSpace Ω) (i j : Fin n) :
    condCovResidual P A m i j = ∫ ω, A ω i * A ω j - A ω i * P[A | m] ω j ∂P := by
  rfl

private lemma memLp_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {A : Ω → E n} (hA : MemLp A 2 P) (i : Fin n) :
    MemLp (fun ω => A ω i) 2 P :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hA

private lemma condExp_coord_ae {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {A : Ω → E n}
    (hA : MemLp A 2 P) (i : Fin n) :
    (fun ω => P[A | m] ω i) =ᵐ[P] P[fun ω => A ω i | m] :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (hA.integrable one_le_two)

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, Integrable (f i) P := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = f a + fun ω => ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact ha'.add (ih hs')

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, Integrable (f i) P := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
      integrable_sum_finset s hs'
    simp only [Finset.sum_insert ha]
    rw [integral_add ha' hsum_int, ih hs']

/-- Positive semidefiniteness of `R = E[A ⊗ A - A ⊗ E[A | m]]` for any `A ∈ L²(P; ℝ^n)` and
sub-σ-algebra `m` (Lemma 3.1). -/
theorem lemma_pos_def {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {n : ℕ} {A : Ω → E n}
    (hA : MemLp A 2 P) :
    (condCovResidual P A m).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hAm : MemLp (P[A | m]) 2 P := memLp_condExp hm hA
  have hcoordA : ∀ i : Fin n, MemLp (fun ω => A ω i) 2 P := memLp_coord hA
  have hcoordAm : ∀ i : Fin n, MemLp (fun ω => P[A | m] ω i) 2 P := memLp_coord hAm
  have hsymm : (condCovResidual P A m).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, condCovResidual_apply]
    have h1 : Integrable (fun ω => A ω j * A ω i) P := (hcoordA j).integrable_mul (hcoordA i)
    have h2 : Integrable (fun ω => A ω j * P[A | m] ω i) P :=
      (hcoordA j).integrable_mul (hcoordAm i)
    have h3 : Integrable (fun ω => A ω i * A ω j) P := (hcoordA i).integrable_mul (hcoordA j)
    have h4 : Integrable (fun ω => A ω i * P[A | m] ω j) P :=
      (hcoordA i).integrable_mul (hcoordAm j)
    rw [integral_sub h1 h2, integral_sub h3 h4]
    have hmul : ∫ ω, A ω j * A ω i ∂P = ∫ ω, A ω i * A ω j ∂P := by
      congr 1; ext ω; ring
    have hcross : ∫ ω, A ω j * P[A | m] ω i ∂P = ∫ ω, A ω i * P[A | m] ω j ∂P := by
      have hae1 : (fun ω => A ω j * P[A | m] ω i) =ᵐ[P]
          fun ω => ⟪A ω j, P[fun ω' => A ω' i | m] ω⟫_ℝ := by
        filter_upwards [condExp_coord_ae (m := m) hA i] with ω hω
        simp [hω, mul_comm]
      have hae2 : (fun ω => A ω i * P[A | m] ω j) =ᵐ[P]
          fun ω => ⟪A ω i, P[fun ω' => A ω' j | m] ω⟫_ℝ := by
        filter_upwards [condExp_coord_ae (m := m) hA j] with ω hω
        simp [hω, mul_comm]
      rw [integral_congr_ae hae1, integral_congr_ae hae2]
      exact condExp_self_adjoint_aux hm (hcoordA j) (hcoordA i)
    rw [hmul, hcross]
  refine ⟨hsymm, fun v => ?_⟩
  let vE : E n := WithLp.toLp 2 v
  let L : Ω → ℝ := fun ω => ⟪vE, A ω⟫_ℝ
  have hL : MemLp L 2 P := hA.const_inner vE
  have hLm : (fun ω => ⟪vE, P[A | m] ω⟫_ℝ) =ᵐ[P] P[L | m] :=
    (innerSL ℝ vE).comp_condExp_comm (hA.integrable one_le_two)
  have hquad : star v ⬝ᵥ (condCovResidual P A m).mulVec v =
      ∫ ω, (L ω) ^ 2 - L ω * P[L | m] ω ∂P := by
    have hsum_int : ∀ i j : Fin n,
        Integrable (fun ω => v i * (A ω i * A ω j - A ω i * P[A | m] ω j) * v j) P := by
      intro i j
      exact (((hcoordA i).integrable_mul (hcoordA j)).sub
        ((hcoordA i).integrable_mul (hcoordAm j))).const_mul (v i) |>.mul_const (v j)
    calc
      star v ⬝ᵥ (condCovResidual P A m).mulVec v
          = ∑ i : Fin n, ∑ j : Fin n, v i * condCovResidual P A m i j * v j := by
            simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
            congr 1; ext i; congr 1; ext j; ring
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ∫ ω, v i * (A ω i * A ω j - A ω i * P[A | m] ω j) * v j ∂P := by
            congr 1; ext i; congr 1; ext j
            rw [condCovResidual_apply, integral_mul_const, integral_const_mul]
      _ = ∑ i : Fin n,
            ∫ ω, ∑ j : Fin n, v i * (A ω i * A ω j - A ω i * P[A | m] ω j) * v j ∂P := by
            congr 1; ext i
            exact (integral_sum_finset Finset.univ fun j _ => hsum_int i j).symm
      _ = ∫ ω, ∑ i : Fin n, ∑ j : Fin n,
            v i * (A ω i * A ω j - A ω i * P[A | m] ω j) * v j ∂P :=
            (integral_sum_finset Finset.univ fun i _ =>
              integrable_sum_finset Finset.univ fun j _ => hsum_int i j).symm
      _ = ∫ ω, (L ω) ^ 2 - L ω * ⟪vE, P[A | m] ω⟫_ℝ ∂P := by
            congr 1; ext ω
            have hLω : L ω = ∑ i : Fin n, v i * A ω i := by
              simp [L, vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
            have hLmω : ⟪vE, P[A | m] ω⟫_ℝ = ∑ j : Fin n, v j * P[A | m] ω j := by
              simp [vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
            rw [hLω, hLmω, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
            simp only [← Finset.sum_sub_distrib]
            congr 1; ext i; congr 1; ext j; ring
      _ = ∫ ω, (L ω) ^ 2 - L ω * P[L | m] ω ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [hLm] with ω hω
            rw [hω]
  rw [hquad]
  have hL_cond : MemLp (P[L | m]) 2 P := memLp_condExp_aux hm hL
  have h1 : Integrable (fun ω => (L ω) ^ 2) P := by
    have : (fun ω => (L ω) ^ 2) = L * L := by ext ω; simp [sq]
    rw [this]; exact hL.integrable_mul hL
  have h2 : Integrable (fun ω => L ω * P[L | m] ω) P := hL.integrable_mul hL_cond
  have h3 : Integrable (fun ω => (P[L | m] ω) ^ 2) P := by
    have : (fun ω => (P[L | m] ω) ^ 2) = P[L | m] * P[L | m] := by ext ω; simp [sq]
    rw [this]; exact hL_cond.integrable_mul hL_cond
  rw [integral_sub h1 h2]
  have hcs : ∫ ω, L ω * P[L | m] ω ∂P ≤
      (1 / 2 : ℝ) * (∫ ω, (L ω) ^ 2 ∂P + ∫ ω, (P[L | m] ω) ^ 2 ∂P) := by
    rw [← integral_add h1 h3, ← integral_const_mul]
    refine integral_mono h2 ((h1.add h3).const_mul (1 / 2 : ℝ)) fun ω => ?_
    nlinarith [sq_nonneg (L ω - P[L | m] ω)]
  have hcont : ∫ ω, (P[L | m] ω) ^ 2 ∂P ≤ ∫ ω, (L ω) ^ 2 ∂P := by
    simpa [Real.norm_eq_abs, sq_abs] using condExp_l2_contraction_aux hm hL
  linarith

/-- Specialization of Lemma 3.1 to conditioning on a measurable random vector `B : Ω → E n`. -/
theorem lemma_pos_def_of_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {A B : Ω → E n} (hA : MemLp A 2 P) (hB : Measurable B) :
    (condCovResidual P A (sigmaGen B)).PosSemidef :=
  lemma_pos_def hB.comap_le hA

/-! ### Lemma 3.2: Orthogonal Projections onto Marginal-Preserving Subspaces -/

/-- `S_{p,x} f` lies in `ker(P_{p,X})` for every `f ∈ L²(p; ℝ^n)`. -/
theorem orthXL2_mem_kerProjX {n : ℕ} (p : Measure (E n × E n)) (f : Lp (E n) 2 p) :
    orthXL2 p f ∈ kerProjX p := by
  rw [mem_kerProjX_iff, orthXL2_apply, map_sub]
  have hidem : projXL2 p (projXL2 p f) = projXL2 p f := by
    let u : Lp (E n) 2 p := projXL2 p f
    have hu : AEStronglyMeasurable[mFst n] (u : E n × E n → E n) p := by
      change AEStronglyMeasurable[mFst n] ((projXL2 p f : Lp (E n) 2 p) : E n × E n → E n) p
      rw [projXL2_apply]
      exact aestronglyMeasurable_condExpL2 (mFst_le n) f
    have h1 : ⟪projXL2 p u, u⟫_ℝ = ⟪u, u⟫_ℝ := by
      simpa [projXL2_apply] using
        inner_condExpL2_eq_inner_fun (E := E n) (𝕜 := ℝ) (mFst_le n) u u hu
    have h2 : ⟪projXL2 p u, projXL2 p u⟫_ℝ = ⟪u, projXL2 p u⟫_ℝ := by
      have hpu : AEStronglyMeasurable[mFst n]
          ((projXL2 p u : Lp (E n) 2 p) : E n × E n → E n) p := by
        rw [projXL2_apply]
        exact aestronglyMeasurable_condExpL2 (mFst_le n) u
      simpa [projXL2_apply] using
        inner_condExpL2_eq_inner_fun (E := E n) (𝕜 := ℝ) (mFst_le n) u (projXL2 p u) hpu
    have hsq : ‖projXL2 p u - u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real]
      have h3 : ⟪u, projXL2 p u⟫_ℝ = ⟪u, u⟫_ℝ := by
        rw [real_inner_comm, h1]
      rw [← real_inner_self_eq_norm_sq (projXL2 p u), ← real_inner_self_eq_norm_sq u, h2, h3, h1]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rw [hidem, sub_self]

/-- `S_{p,y} f` lies in `ker(P_{p,Y})` for every `f ∈ L²(p; ℝ^n)`. -/
theorem orthYL2_mem_kerProjY {n : ℕ} (p : Measure (E n × E n)) (f : Lp (E n) 2 p) :
    orthYL2 p f ∈ kerProjY p := by
  rw [mem_kerProjY_iff, orthYL2_apply, map_sub]
  have hidem : projYL2 p (projYL2 p f) = projYL2 p f := by
    let u : Lp (E n) 2 p := projYL2 p f
    have hu : AEStronglyMeasurable[mSnd n] (u : E n × E n → E n) p := by
      change AEStronglyMeasurable[mSnd n] ((projYL2 p f : Lp (E n) 2 p) : E n × E n → E n) p
      rw [projYL2_apply]
      exact aestronglyMeasurable_condExpL2 (mSnd_le n) f
    have h1 : ⟪projYL2 p u, u⟫_ℝ = ⟪u, u⟫_ℝ := by
      simpa [projYL2_apply] using
        inner_condExpL2_eq_inner_fun (E := E n) (𝕜 := ℝ) (mSnd_le n) u u hu
    have h2 : ⟪projYL2 p u, projYL2 p u⟫_ℝ = ⟪u, projYL2 p u⟫_ℝ := by
      have hpu : AEStronglyMeasurable[mSnd n]
          ((projYL2 p u : Lp (E n) 2 p) : E n × E n → E n) p := by
        rw [projYL2_apply]
        exact aestronglyMeasurable_condExpL2 (mSnd_le n) u
      simpa [projYL2_apply] using
        inner_condExpL2_eq_inner_fun (E := E n) (𝕜 := ℝ) (mSnd_le n) u (projYL2 p u) hpu
    have hsq : ‖projYL2 p u - u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real]
      have h3 : ⟪u, projYL2 p u⟫_ℝ = ⟪u, u⟫_ℝ := by
        rw [real_inner_comm, h1]
      rw [← real_inner_self_eq_norm_sq (projYL2 p u), ← real_inner_self_eq_norm_sq u, h2, h3, h1]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rw [hidem, sub_self]

private lemma inner_projXL2_eq_zero_of_mem_kerProjX {n : ℕ} (p : Measure (E n × E n))
    (f : Lp (E n) 2 p) {φ : Lp (E n) 2 p} (hφ : φ ∈ kerProjX p) :
    ⟪projXL2 p f, φ⟫_ℝ = 0 := by
  have h := inner_condExpL2_left_eq_right (E := E n) (𝕜 := ℝ) (mFst_le n) (f := f) (g := φ)
  rw [← projXL2_apply, ← projXL2_apply, mem_kerProjX_iff.mp hφ, inner_zero_right] at h
  exact h

private lemma inner_projYL2_eq_zero_of_mem_kerProjY {n : ℕ} (p : Measure (E n × E n))
    (f : Lp (E n) 2 p) {ψ : Lp (E n) 2 p} (hψ : ψ ∈ kerProjY p) :
    ⟪projYL2 p f, ψ⟫_ℝ = 0 := by
  have h := inner_condExpL2_left_eq_right (E := E n) (𝕜 := ℝ) (mSnd_le n) (f := f) (g := ψ)
  rw [← projYL2_apply, ← projYL2_apply, mem_kerProjY_iff.mp hψ, inner_zero_right] at h
  exact h

/-- Pythagorean decomposition `‖f - φ‖² = ‖f - S_{p,x} f‖² + ‖S_{p,x} f - φ‖²` for
`φ ∈ ker(P_{p,X})`. -/
theorem norm_sq_sub_eq_add_of_mem_kerProjX {n : ℕ} (p : Measure (E n × E n))
    (f : Lp (E n) 2 p) {φ : Lp (E n) 2 p} (hφ : φ ∈ kerProjX p) :
    ‖f - φ‖ ^ 2 = ‖f - orthXL2 p f‖ ^ 2 + ‖orthXL2 p f - φ‖ ^ 2 := by
  have h1 : f - orthXL2 p f = projXL2 p f := by
    simp [orthXL2_apply]
  have h2 : orthXL2 p f - φ ∈ kerProjX p :=
    (kerProjX p).sub_mem (orthXL2_mem_kerProjX p f) hφ
  have horth : ⟪f - orthXL2 p f, orthXL2 p f - φ⟫_ℝ = 0 := by
    rw [h1]
    exact inner_projXL2_eq_zero_of_mem_kerProjX p f h2
  have hsplit : f - φ = (f - orthXL2 p f) + (orthXL2 p f - φ) := by abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth]
  ring

/-- Pythagorean decomposition `‖f - ψ‖² = ‖f - S_{p,y} f‖² + ‖S_{p,y} f - ψ‖²` for
`ψ ∈ ker(P_{p,Y})`. -/
theorem norm_sq_sub_eq_add_of_mem_kerProjY {n : ℕ} (p : Measure (E n × E n))
    (f : Lp (E n) 2 p) {ψ : Lp (E n) 2 p} (hψ : ψ ∈ kerProjY p) :
    ‖f - ψ‖ ^ 2 = ‖f - orthYL2 p f‖ ^ 2 + ‖orthYL2 p f - ψ‖ ^ 2 := by
  have h1 : f - orthYL2 p f = projYL2 p f := by
    simp [orthYL2_apply]
  have h2 : orthYL2 p f - ψ ∈ kerProjY p :=
    (kerProjY p).sub_mem (orthYL2_mem_kerProjY p f) hψ
  have horth : ⟪f - orthYL2 p f, orthYL2 p f - ψ⟫_ℝ = 0 := by
    rw [h1]
    exact inner_projYL2_eq_zero_of_mem_kerProjY p f h2
  have hsplit : f - ψ = (f - orthYL2 p f) + (orthYL2 p f - ψ) := by abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth]
  ring

/-- Lemma 3.2 (first marginal): `S_{p,x}[Y] = Y - E_p[Y | X]` is the unique minimizer of
`φ ↦ ‖Y - φ‖²_{L²(p)}` over `ker(P_{p,X})`. -/
theorem lemma_opt_marg_pres_X {n : ℕ} {p : Measure (E n × E n)} [IsProbabilityMeasure p]
    (hY : MemLp (Prod.snd : E n × E n → E n) 2 p) :
    orthXL2 p (hY.toLp _) ∈ kerProjX p ∧
      (∀ φ ∈ kerProjX p,
        ‖hY.toLp _ - orthXL2 p (hY.toLp _)‖ ^ 2 ≤ ‖hY.toLp _ - φ‖ ^ 2 ∧
        (‖hY.toLp _ - φ‖ ^ 2 = ‖hY.toLp _ - orthXL2 p (hY.toLp _)‖ ^ 2 ↔
          φ = orthXL2 p (hY.toLp _))) ∧
      ((orthXL2 p (hY.toLp _) : Lp (E n) 2 p) : E n × E n → E n) =ᵐ[p] orthX p Prod.snd := by
  refine ⟨orthXL2_mem_kerProjX p _, ?_, ?_⟩
  · intro φ hφ
    have hpyth := norm_sq_sub_eq_add_of_mem_kerProjX p (hY.toLp _) hφ
    refine ⟨by nlinarith [sq_nonneg ‖orthXL2 p (hY.toLp _) - φ‖], ?_⟩
    constructor
    · intro heq
      have hsq : ‖orthXL2 p (hY.toLp _) - φ‖ ^ 2 = 0 := by linarith
      have h0 : ‖orthXL2 p (hY.toLp _) - φ‖ = 0 := sq_eq_zero_iff.mp hsq
      exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    · intro hφeq
      rw [hφeq]
  · rw [orthXL2_apply]
    have hsub := Lp.coeFn_sub (hY.toLp _) (projXL2 p (hY.toLp _))
    have hcond : ((projXL2 p (hY.toLp _) : Lp (E n) 2 p) : E n × E n → E n) =ᵐ[p]
        projX p Prod.snd := by
      rw [projXL2_apply, projX_def]
      exact hY.condExpL2_ae_eq_condExp (mFst_le n)
    filter_upwards [hsub, hY.coeFn_toLp, hcond] with z hz1 hz2 hz3
    simp only [Pi.sub_apply, orthX_apply] at hz1 ⊢
    rw [hz1, hz2, hz3]

/-- Lemma 3.2 (second marginal): `S_{p,y}[X] = X - E_p[X | Y]` is the unique minimizer of
`ψ ↦ ‖X - ψ‖²_{L²(p)}` over `ker(P_{p,Y})`. -/
theorem lemma_opt_marg_pres_Y {n : ℕ} {p : Measure (E n × E n)} [IsProbabilityMeasure p]
    (hX : MemLp (Prod.fst : E n × E n → E n) 2 p) :
    orthYL2 p (hX.toLp _) ∈ kerProjY p ∧
      (∀ ψ ∈ kerProjY p,
        ‖hX.toLp _ - orthYL2 p (hX.toLp _)‖ ^ 2 ≤ ‖hX.toLp _ - ψ‖ ^ 2 ∧
        (‖hX.toLp _ - ψ‖ ^ 2 = ‖hX.toLp _ - orthYL2 p (hX.toLp _)‖ ^ 2 ↔
          ψ = orthYL2 p (hX.toLp _))) ∧
      ((orthYL2 p (hX.toLp _) : Lp (E n) 2 p) : E n × E n → E n) =ᵐ[p] orthY p Prod.fst := by
  refine ⟨orthYL2_mem_kerProjY p _, ?_, ?_⟩
  · intro ψ hψ
    have hpyth := norm_sq_sub_eq_add_of_mem_kerProjY p (hX.toLp _) hψ
    refine ⟨by nlinarith [sq_nonneg ‖orthYL2 p (hX.toLp _) - ψ‖], ?_⟩
    constructor
    · intro heq
      have hsq : ‖orthYL2 p (hX.toLp _) - ψ‖ ^ 2 = 0 := by linarith
      have h0 : ‖orthYL2 p (hX.toLp _) - ψ‖ = 0 := sq_eq_zero_iff.mp hsq
      exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    · intro hψeq
      rw [hψeq]
  · rw [orthYL2_apply]
    have hsub := Lp.coeFn_sub (hX.toLp _) (projYL2 p (hX.toLp _))
    have hcond : ((projYL2 p (hX.toLp _) : Lp (E n) 2 p) : E n × E n → E n) =ᵐ[p]
        projY p Prod.fst := by
      rw [projYL2_apply, projY_def]
      exact hX.condExpL2_ae_eq_condExp (mSnd_le n)
    filter_upwards [hsub, hX.coeFn_toLp, hcond] with z hz1 hz2 hz3
    simp only [Pi.sub_apply, orthY_apply] at hz1 ⊢
    rw [hz1, hz2, hz3]

/-! ### Remark 2.8: Steepest Descent for General Cost & `L²`-Cost Gradients -/

/-- Steepest descent characterization on `Tan_{p,2} Π(μ, ν)` for a general `C¹` cost
(Remark 2.8): `v ↦ ⟪g₁, v₁⟫ + ⟪g₂, v₂⟫ + (1/2) (‖v₁‖² + ‖v₂‖²)` attains its unique minimum
on `tanSpace2 p` at `(-S_{p,x} g₁, -S_{p,y} g₂)`. -/
theorem remark_gen_cost_steepest_descent {n : ℕ} (p : Measure (E n × E n))
    (g₁ g₂ : Lp (E n) 2 p) :
    let vStar : Lp (E n) 2 p × Lp (E n) 2 p := (-orthXL2 p g₁, -orthYL2 p g₂)
    vStar ∈ tanSpace2 p ∧
      ∀ v ∈ tanSpace2 p,
        ⟪g₁, vStar.1⟫_ℝ + ⟪g₂, vStar.2⟫_ℝ + (1 / 2 : ℝ) * (‖vStar.1‖ ^ 2 + ‖vStar.2‖ ^ 2) ≤
          ⟪g₁, v.1⟫_ℝ + ⟪g₂, v.2⟫_ℝ + (1 / 2 : ℝ) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) ∧
        (⟪g₁, v.1⟫_ℝ + ⟪g₂, v.2⟫_ℝ + (1 / 2 : ℝ) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) =
          ⟪g₁, vStar.1⟫_ℝ + ⟪g₂, vStar.2⟫_ℝ + (1 / 2 : ℝ) * (‖vStar.1‖ ^ 2 + ‖vStar.2‖ ^ 2) ↔
          v = vStar) := by
  intro vStar
  have hvStar : vStar ∈ tanSpace2 p := by
    rw [mem_tanSpace2_iff]
    exact ⟨(kerProjX p).neg_mem (orthXL2_mem_kerProjX p g₁),
      (kerProjY p).neg_mem (orthYL2_mem_kerProjY p g₂)⟩
  have hcomp₁ : ∀ u ∈ kerProjX p,
      ⟪g₁, u⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2 =
        (1 / 2 : ℝ) * ‖u - vStar.1‖ ^ 2 - (1 / 2 : ℝ) * ‖orthXL2 p g₁‖ ^ 2 := by
    intro u hu
    have hsplit : g₁ = projXL2 p g₁ + orthXL2 p g₁ := by simp [orthXL2_apply]
    have hinner : ⟪g₁, u⟫_ℝ = ⟪orthXL2 p g₁, u⟫_ℝ := by
      conv_lhs => rw [hsplit]
      rw [inner_add_left, inner_projXL2_eq_zero_of_mem_kerProjX p g₁ hu, zero_add]
    have hnorm : ‖u - vStar.1‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪orthXL2 p g₁, u⟫_ℝ + ‖orthXL2 p g₁‖ ^ 2 := by
      have : u - vStar.1 = u + orthXL2 p g₁ := by simp only [vStar, sub_neg_eq_add]
      rw [this, norm_add_sq_real, real_inner_comm u (orthXL2 p g₁)]
    rw [hinner, hnorm]
    ring
  have hcomp₂ : ∀ u ∈ kerProjY p,
      ⟪g₂, u⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2 =
        (1 / 2 : ℝ) * ‖u - vStar.2‖ ^ 2 - (1 / 2 : ℝ) * ‖orthYL2 p g₂‖ ^ 2 := by
    intro u hu
    have hsplit : g₂ = projYL2 p g₂ + orthYL2 p g₂ := by simp [orthYL2_apply]
    have hinner : ⟪g₂, u⟫_ℝ = ⟪orthYL2 p g₂, u⟫_ℝ := by
      conv_lhs => rw [hsplit]
      rw [inner_add_left, inner_projYL2_eq_zero_of_mem_kerProjY p g₂ hu, zero_add]
    have hnorm : ‖u - vStar.2‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪orthYL2 p g₂, u⟫_ℝ + ‖orthYL2 p g₂‖ ^ 2 := by
      have : u - vStar.2 = u + orthYL2 p g₂ := by simp only [vStar, sub_neg_eq_add]
      rw [this, norm_add_sq_real, real_inner_comm u (orthYL2 p g₂)]
    rw [hinner, hnorm]
    ring
  have hvalStar : ⟪g₁, vStar.1⟫_ℝ + ⟪g₂, vStar.2⟫_ℝ +
      (1 / 2 : ℝ) * (‖vStar.1‖ ^ 2 + ‖vStar.2‖ ^ 2) =
      -((1 / 2 : ℝ) * ‖orthXL2 p g₁‖ ^ 2 + (1 / 2 : ℝ) * ‖orthYL2 p g₂‖ ^ 2) := by
    have h1 := hcomp₁ vStar.1 (mem_tanSpace2_iff.mp hvStar).1
    have h2 := hcomp₂ vStar.2 (mem_tanSpace2_iff.mp hvStar).2
    simp only [sub_self, norm_zero, sq, mul_zero, zero_sub] at h1 h2
    linarith
  refine ⟨hvStar, fun v hv => ?_⟩
  rcases mem_tanSpace2_iff.mp hv with ⟨hv1, hv2⟩
  have hval : ⟪g₁, v.1⟫_ℝ + ⟪g₂, v.2⟫_ℝ + (1 / 2 : ℝ) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) =
      (⟪g₁, vStar.1⟫_ℝ + ⟪g₂, vStar.2⟫_ℝ + (1 / 2 : ℝ) * (‖vStar.1‖ ^ 2 + ‖vStar.2‖ ^ 2)) +
      (1 / 2 : ℝ) * (‖v.1 - vStar.1‖ ^ 2 + ‖v.2 - vStar.2‖ ^ 2) := by
    have h1 := hcomp₁ v.1 hv1
    have h2 := hcomp₂ v.2 hv2
    linarith
  refine ⟨by nlinarith [sq_nonneg ‖v.1 - vStar.1‖, sq_nonneg ‖v.2 - vStar.2‖], ?_⟩
  constructor
  · intro heq
    have hsum : ‖v.1 - vStar.1‖ ^ 2 + ‖v.2 - vStar.2‖ ^ 2 = 0 := by linarith
    have h1 : ‖v.1 - vStar.1‖ = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v.1 - vStar.1‖, sq_nonneg ‖v.2 - vStar.2‖])
    have h2 : ‖v.2 - vStar.2‖ = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v.1 - vStar.1‖, sq_nonneg ‖v.2 - vStar.2‖])
    exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp h1)) (sub_eq_zero.mp (norm_eq_zero.mp h2))
  · intro hveq
    rw [hveq]

/-- The quadratic cost `l2Cost (x, y) = (1/2) ‖x - y‖²` is `C¹`. -/
theorem contDiff_l2Cost {n : ℕ} : ContDiff ℝ 1 (l2Cost (n := n)) := by
  have hsub : ContDiff ℝ 1 (fun z : E n × E n => z.1 - z.2) :=
    contDiff_fst.sub contDiff_snd
  have hsq : ContDiff ℝ 1 (fun z : E n × E n => ‖z.1 - z.2‖ ^ 2) := by
    have h : (fun z : E n × E n => ‖z.1 - z.2‖ ^ 2) = fun z => ⟪z.1 - z.2, z.1 - z.2⟫_ℝ := by
      ext z; exact (real_inner_self_eq_norm_sq _).symm
    rw [h]
    exact hsub.inner ℝ hsub
  have hl2 : (l2Cost (n := n)) = fun z => (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 := by
    ext ⟨x, y⟩; rw [l2Cost_apply]
  rw [hl2]
  exact contDiff_const.mul hsq

/-- `∇_x l2Cost (x, y) = x - y`. -/
@[simp]
theorem gradX_l2Cost {n : ℕ} (z : E n × E n) :
    gradX l2Cost z = z.1 - z.2 := by
  apply ext_inner_right ℝ
  intro h
  rw [inner_gradX]
  have hsub : HasFDerivAt (fun x : E n => x - z.2) (ContinuousLinearMap.id ℝ (E n)) z.1 :=
    (hasFDerivAt_id z.1).sub_const z.2
  have hsq := hsub.inner ℝ hsub
  have hcost := hsq.const_mul (1 / 2 : ℝ)
  have heq : (fun x : E n => l2Cost (x, z.2)) =
      fun x => (1 / 2 : ℝ) * ⟪x - z.2, x - z.2⟫_ℝ := by
    ext x; rw [l2Cost_apply, real_inner_self_eq_norm_sq]
  rw [heq, hcost.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    smul_eq_mul, real_inner_comm h (z.1 - z.2)]
  ring

/-- `∇_y l2Cost (x, y) = y - x`. -/
@[simp]
theorem gradY_l2Cost {n : ℕ} (z : E n × E n) :
    gradY l2Cost z = z.2 - z.1 := by
  apply ext_inner_right ℝ
  intro h
  rw [inner_gradY]
  have hsub : HasFDerivAt (fun y : E n => y - z.1) (ContinuousLinearMap.id ℝ (E n)) z.2 :=
    (hasFDerivAt_id z.2).sub_const z.1
  have hsq := hsub.inner ℝ hsub
  have hcost := hsq.const_mul (1 / 2 : ℝ)
  have heq : (fun y : E n => l2Cost (z.1, y)) =
      fun y => (1 / 2 : ℝ) * ⟪y - z.1, y - z.1⟫_ℝ := by
    ext y; rw [l2Cost_apply, norm_sub_rev, real_inner_self_eq_norm_sq]
  rw [heq, hcost.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    smul_eq_mul, real_inner_comm h (z.2 - z.1)]
  ring

/-- Linear growth bound for the partial gradients of `l2Cost`. -/
theorem l2Cost_grad_linear_growth {n : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E n × E n,
      ‖gradX l2Cost z‖ + ‖gradY l2Cost z‖ ≤ C * (1 + ‖z.1‖ + ‖z.2‖) := by
  refine ⟨2, by norm_num, fun z => ?_⟩
  rw [gradX_l2Cost, gradY_l2Cost, norm_sub_rev z.2 z.1]
  have htri : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
  linarith

/-- For the quadratic cost, `-S_{p,x}[∇_x l2Cost] = S_{p,x}[Y]` `p`-a.e. -/
theorem l2Cost_ocd_vel₁_ae_eq {n : ℕ} {p : Measure (E n × E n)} [IsProbabilityMeasure p]
    (hX : MemLp (Prod.fst : E n × E n → E n) 2 p)
    (hY : MemLp (Prod.snd : E n × E n → E n) 2 p) :
    (fun z => -orthX p (gradX l2Cost) z) =ᵐ[p] orthX p Prod.snd := by
  have hXint : Integrable (Prod.fst : E n × E n → E n) p := hX.integrable one_le_two
  have hYint : Integrable (Prod.snd : E n × E n → E n) p := hY.integrable one_le_two
  have hgrad : gradX (l2Cost (n := n)) = Prod.fst - Prod.snd := by
    ext z; simp [gradX_l2Cost]
  have hproj_sub : projX p (gradX l2Cost) =ᵐ[p] projX p Prod.fst - projX p Prod.snd := by
    rw [hgrad, projX_def, projX_def, projX_def]
    exact condExp_sub hXint hYint (mFst n)
  have hfst_sm : StronglyMeasurable[mFst n] (Prod.fst : E n × E n → E n) :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hproj_fst : projX p Prod.fst = Prod.fst := by
    rw [projX_def]
    exact condExp_of_stronglyMeasurable (mFst_le n) hfst_sm hXint
  filter_upwards [hproj_sub] with z hz
  simp only [orthX_apply, gradX_l2Cost, Pi.sub_apply, hproj_fst] at hz ⊢
  rw [hz]
  abel

/-- For the quadratic cost, `-S_{p,y}[∇_y l2Cost] = S_{p,y}[X]` `p`-a.e. -/
theorem l2Cost_ocd_vel₂_ae_eq {n : ℕ} {p : Measure (E n × E n)} [IsProbabilityMeasure p]
    (hX : MemLp (Prod.fst : E n × E n → E n) 2 p)
    (hY : MemLp (Prod.snd : E n × E n → E n) 2 p) :
    (fun z => -orthY p (gradY l2Cost) z) =ᵐ[p] orthY p Prod.fst := by
  have hXint : Integrable (Prod.fst : E n × E n → E n) p := hX.integrable one_le_two
  have hYint : Integrable (Prod.snd : E n × E n → E n) p := hY.integrable one_le_two
  have hgrad : gradY (l2Cost (n := n)) = Prod.snd - Prod.fst := by
    ext z; simp [gradY_l2Cost]
  have hproj_sub : projY p (gradY l2Cost) =ᵐ[p] projY p Prod.snd - projY p Prod.fst := by
    rw [hgrad, projY_def, projY_def, projY_def]
    exact condExp_sub hYint hXint (mSnd n)
  have hsnd_sm : StronglyMeasurable[mSnd n] (Prod.snd : E n × E n → E n) :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hproj_snd : projY p Prod.snd = Prod.snd := by
    rw [projY_def]
    exact condExp_of_stronglyMeasurable (mSnd_le n) hsnd_sm hYint
  filter_upwards [hproj_sub] with z hz
  simp only [orthY_apply, gradY_l2Cost, Pi.sub_apply, hproj_snd] at hz ⊢
  rw [hz]
  abel

end Papers.arxiv_2410_08060
