module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
public import PaperLib.Dynamics.Ergodic.PoissonChaos
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import Papers.arxiv_2410_11787.GordinHomoclinic
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.UnitarySpectrum

/-!
# Strong Mixing of Poisson Suspensions Over Mixing Base Transformations

Proves that the Poisson suspension `poissonAut T_base hT_base` over any mixing measure-preserving
automorphism of `(PhaseSpace, phaseVol)` is strongly mixing on
`(Measure PhaseSpace, phaseVol.poissonLaw)`, and provides product and iterate helper equivalences
used in Section 4 of `arXiv:2410.11787`.

## Main declarations

- `Papers.«arxiv-2410.11787».isStronglyMixing_poissonAut_of_mixing`: strong mixing of the Poisson
  suspension over a base mixing transformation on `(PhaseSpace, phaseVol)`.
- `Papers.«arxiv-2410.11787».isStronglyMixing_iterate`: positive powers of a strongly mixing
  finite-measure-preserving map remain strongly mixing.
- `Papers.«arxiv-2410.11787».measurableEquivProd`,
  `Papers.«arxiv-2410.11787».measurableEquivIterate`,
  `Papers.«arxiv-2410.11787».prod_map_iterate`: product and iterate measurable equivalence helpers.

## Source correspondence

Supports the mixing and product-power steps in Section 4 (`Linear non-recurrence`, `main.tex`
lines 184–210) of `arXiv:2410.11787`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2410_11787

/-! ### Strong Mixing of Poisson Suspensions and Product/Iterate Helpers -/

section PoissonMixing

private lemma koopman_pow_wick_eq {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] (T_base : L ≃ᵐ L) (hT_base : MeasurePreserving T_base ℓ ℓ)
    (n : ℕ) (P : PoissonPartition L ℓ) :
    (koopmanL2CLM (poissonAut T_base hT_base) (measurePreserving_poissonAut T_base hT_base) ^ n)
        P.wick = (P.preimage (hT_base.iterate n)).wick := by
  let T := poissonAut T_base hT_base
  let hT := measurePreserving_poissonAut T_base hT_base
  apply Lp.ext
  filter_upwards [coeFn_koopmanL2CLM_pow T hT n P.wick,
    (hT.iterate n).quasiMeasurePreserving.ae_eq_comp P.wick_coeFn_ae,
    (P.preimage (hT_base.iterate n)).wick_coeFn_ae] with θ h1 h2 h3
  rw [h1, h2, Function.comp_apply, poissonAut_iterate_apply, h3]
  exact compMeasurePreserving_poissonWickFun (hT_base.iterate n) P θ

private lemma koopman_pow_step_eq {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    (T_base : L ≃ᵐ L) (hT_base : MeasurePreserving T_base ℓ ℓ)
    (n : ℕ) (P : PoissonPartition L ℓ) :
    (koopmanL2CLM T_base hT_base ^ n) P.step = (P.preimage (hT_base.iterate n)).step := by
  have hcomp : (T_base : L → L)^[n] ∘ (T_base.symm : L → L)^[n] =ᵐ[ℓ] id :=
    Eventually.of_forall (iterate_left_inv T_base.apply_symm_apply n)
  have h := comp_poissonPartition_step (hT_base.iterate n)
    ((hT_base.symm T_base).iterate n) hcomp P
  rw [Lp.compMeasurePreservingₗᵢEquiv_apply] at h
  rw [← h]
  apply Lp.ext
  filter_upwards [coeFn_koopmanL2CLM_pow T_base hT_base n P.step,
    coeFn_koopmanL2 ((T_base : L → L)^[n]) (hT_base.iterate n) P.step] with x hx1 hx2
  rw [hx1, ← hx2]
  rfl

private lemma inner_constOne_wick {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] (P : PoissonPartition L ℓ) :
    ⟪constOneLp ℓ.poissonLaw, P.wick⟫_ℂ = 1 := by
  have hemp : (PoissonPartition.empty L ℓ).wick = constOneLp ℓ.poissonLaw := by
    apply Lp.ext
    filter_upwards [(PoissonPartition.empty L ℓ).wick_coeFn_ae,
      constOneLp_coeFn ℓ.poissonLaw] with θ h1 h2
    rw [h1, h2, poissonWickFun_empty, Function.const_apply]
  rw [← hemp, inner_poissonPartition_wick, PoissonPartition.step_empty, inner_zero_left,
    Complex.exp_zero]

/-- If `T_base` is a measure-preserving automorphism of `(PhaseSpace, phaseVol)` whose
finite-measure correlations decay to `0`, then its Poisson suspension `poissonAut T_base hT_base`
is strongly mixing on `(Measure PhaseSpace, phaseVol.poissonLaw)`. -/
theorem isStronglyMixing_poissonAut_of_mixing
    (T_base : PhaseSpace ≃ᵐ PhaseSpace) (hT_base : MeasurePreserving T_base phaseVol phaseVol)
    (hmix : ∀ A B, MeasurableSet A → phaseVol A < ⊤ → MeasurableSet B → phaseVol B < ⊤ →
      Tendsto (fun n : ℕ ↦ phaseVol (T_base^[n] '' A ∩ B)) atTop (𝓝 0)) :
    IsStronglyMixing (poissonAut T_base hT_base) phaseVol.poissonLaw := by
  let U_base := koopmanL2CLM T_base hT_base
  have hU_base_norm : ∀ n : ℕ, ‖U_base ^ n‖ ≤ 1 := fun n ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      induction n generalizing x with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, norm_koopmanL2CLM_apply]
        exact ih x
  have hweak_base : ∀ f g : Lp ℂ 2 phaseVol,
      Tendsto (fun n : ℕ ↦ ⟪(U_base ^ n) f, g⟫_ℂ) atTop (𝓝 0) := by
    let S0 : Set (Lp ℂ 2 phaseVol) := { f : Lp ℂ 2 phaseVol |
      ∃ (A : Set PhaseSpace) (hAm : MeasurableSet A) (hAfin : phaseVol A ≠ ⊤),
        f = indicatorConstLp 2 hAm hAfin (1 : ℂ) }
    have hS0_dense : (Submodule.span ℂ S0).topologicalClosure = ⊤ := by
      rw [← Submodule.dense_iff_topologicalClosure_eq_top]
      refine (Lp.simpleFunc.dense (E := ℂ) (p := 2) (μ := phaseVol) ENNReal.ofNat_ne_top).mono ?_
      intro f hf
      refine Lp.simpleFunc.induction (by norm_num) ENNReal.ofNat_ne_top
        (P := fun s : Lp.simpleFunc ℂ 2 phaseVol ↦ (s : Lp ℂ 2 phaseVol) ∈ Submodule.span ℂ S0)
        ?_ ?_ ⟨f, hf⟩
      · intro c A hAm hAfin
        have hsmul : indicatorConstLp 2 hAm hAfin.ne c =
            c • indicatorConstLp 2 hAm hAfin.ne (1 : ℂ) := by
          ext1
          filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hAm) (hμs := hAfin.ne)
              (c := c),
            Lp.coeFn_smul c (indicatorConstLp 2 hAm hAfin.ne (1 : ℂ)),
            indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hAm) (hμs := hAfin.ne)
              (c := (1 : ℂ))] with x h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3]
          by_cases hx : x ∈ A <;> simp [hx]
        change indicatorConstLp 2 hAm hAfin.ne c ∈ Submodule.span ℂ S0
        rw [hsmul]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨A, hAm, hAfin.ne, rfl⟩)
      · intro f₁ f₂ _ _ _ ih₁ ih₂
        exact Submodule.add_mem _ ih₁ ih₂
    have hS0_ind : ∀ {A B : Set PhaseSpace} (hAm : MeasurableSet A) (hAfin : phaseVol A ≠ ⊤)
        (hBm : MeasurableSet B) (hBfin : phaseVol B ≠ ⊤),
        Tendsto (fun n : ℕ ↦ ⟪(U_base ^ n) (indicatorConstLp 2 hAm hAfin (1 : ℂ)),
          indicatorConstLp 2 hBm hBfin (1 : ℂ)⟫_ℂ) atTop (𝓝 0) := by
      intro A B hAm hAfin hBm hBfin
      have hinner_eq : ∀ n : ℕ, ⟪(U_base ^ n) (indicatorConstLp 2 hAm hAfin (1 : ℂ)),
          indicatorConstLp 2 hBm hBfin (1 : ℂ)⟫_ℂ =
          ((phaseVol (T_base^[n] '' B ∩ A)).toReal : ℂ) := by
        intro n
        let An := (T_base^[n]) ⁻¹' A
        have hAnm : MeasurableSet An := (T_base.measurable.iterate n) hAm
        have hAnfin : phaseVol An ≠ ⊤ := by
          rw [(hT_base.iterate n).measure_preimage hAm.nullMeasurableSet]
          exact hAfin
        have hpow_ind : (U_base ^ n) (indicatorConstLp 2 hAm hAfin (1 : ℂ)) =
            indicatorConstLp 2 hAnm hAnfin (1 : ℂ) := by
          apply Lp.ext
          filter_upwards [coeFn_koopmanL2CLM_pow T_base hT_base n
              (indicatorConstLp 2 hAm hAfin (1 : ℂ)),
            (hT_base.iterate n).quasiMeasurePreserving.ae_eq_comp
              (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hAm) (hμs := hAfin) (c := (1 : ℂ))),
            indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hAnm) (hμs := hAnfin)
              (c := (1 : ℂ))] with x h1 h2 h3
          rw [h1, h2, h3]
          by_cases hx : T_base^[n] x ∈ A <;> simp [An, hx]
        rw [hpow_ind, L2.inner_def]
        have hae_int : (fun x : PhaseSpace ↦
            ⟪indicatorConstLp 2 hAnm hAnfin (1 : ℂ) x,
              indicatorConstLp 2 hBm hBfin (1 : ℂ) x⟫_ℂ) =ᵐ[phaseVol]
            (An ∩ B).indicator (fun _ ↦ (1 : ℂ)) := by
          filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hAnm) (hμs := hAnfin)
              (c := (1 : ℂ)),
            indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hBm) (hμs := hBfin) (c := (1 : ℂ))]
            with x hx1 hx2
          rw [hx1, hx2]
          by_cases h1 : x ∈ An <;> by_cases h2 : x ∈ B <;> simp [h1, h2]
        rw [integral_congr_ae hae_int, integral_indicator (hAnm.inter hBm), integral_const,
          Measure.real_def, Measure.restrict_apply_univ, real_smul, mul_one]
        congr 1
        have himg_meas : MeasurableSet (T_base^[n] '' B) := by
          rw [iterate_image_eq_preimage T_base.symm_apply_apply T_base.apply_symm_apply n B]
          exact (T_base.symm.measurable.iterate n) hBm
        have hpre : (T_base^[n]) ⁻¹' (T_base^[n] '' B ∩ A) = An ∩ B := by
          rw [Set.preimage_inter, (T_base.bijective.iterate n).injective.preimage_image,
            Set.inter_comm]
        rw [← (hT_base.iterate n).measure_preimage (himg_meas.inter hAm).nullMeasurableSet, hpre]
      simp_rw [hinner_eq]
      have ht := (ENNReal.tendsto_toReal (by simp)).comp
        (hmix B A hBm hBfin.lt_top hAm hAfin.lt_top)
      exact ((Complex.continuous_ofReal.tendsto 0).comp ht).congr fun _ ↦ rfl
    refine fun f g ↦ by
      simpa using tendsto_inner_of_dense_bounded (fun n ↦ U_base ^ n) 1 hU_base_norm
        (0 : Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol) (Submodule.span ℂ S0) hS0_dense
        (fun u hu v hv ↦ by
          induction hu using Submodule.span_induction with
          | mem u hu0 =>
            obtain ⟨A, hAm, hAfin, rfl⟩ := hu0
            induction hv using Submodule.span_induction with
            | mem v hv0 =>
              obtain ⟨B, hBm, hBfin, rfl⟩ := hv0
              simpa using hS0_ind hAm hAfin hBm hBfin
            | zero => simp
            | add x y _ _ ihx ihy =>
              simp only [inner_add_right, zero_apply, inner_zero_left] at ihx ihy ⊢
              simpa using ihx.add ihy
            | smul c x _ ihx =>
              simp only [inner_smul_right, zero_apply, inner_zero_left] at ihx ⊢
              simpa using tendsto_const_nhds.mul ihx
          | zero => simp
          | add x y _ _ ihx ihy =>
            simp only [map_add, inner_add_left, zero_apply, inner_zero_left] at ihx ihy ⊢
            simpa using ihx.add ihy
          | smul c x _ ihx =>
            simp only [map_smul, inner_smul_left, zero_apply, inner_zero_left] at ihx ⊢
            simpa using tendsto_const_nhds.mul ihx)
        f g
  let μ₀ := phaseVol.poissonLaw
  let T := poissonAut T_base hT_base
  let hT := measurePreserving_poissonAut T_base hT_base
  let U_susp := koopmanL2CLM T hT
  have hU_susp_norm : ∀ n : ℕ, ‖U_susp ^ n‖ ≤ 1 := fun n ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      induction n generalizing x with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, norm_koopmanL2CLM_apply]
        exact ih x
  let Proj : Lp ℂ 2 μ₀ →L[ℂ] Lp ℂ 2 μ₀ :=
    (innerSL ℂ (constOneLp μ₀)).smulRight (constOneLp μ₀)
  have hProj_apply : ∀ f : Lp ℂ 2 μ₀, Proj f = ⟪constOneLp μ₀, f⟫_ℂ • constOneLp μ₀ :=
    fun _ ↦ rfl
  let Swick : Submodule ℂ (Lp ℂ 2 μ₀) :=
    Submodule.span ℂ (Set.range (fun P : PoissonPartition PhaseSpace phaseVol ↦ P.wick))
  have hSwick_dense : Swick.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_span_poissonPartition_wick phaseVol)
  have hwick_lim : ∀ P Q : PoissonPartition PhaseSpace phaseVol,
      Tendsto (fun n : ℕ ↦ ⟪(U_susp ^ n) P.wick, Q.wick⟫_ℂ) atTop
        (𝓝 ⟪Proj P.wick, Q.wick⟫_ℂ) := by
    intro P Q
    have hproj_val : ⟪Proj P.wick, Q.wick⟫_ℂ = 1 := by
      rw [hProj_apply, inner_smul_left, inner_constOne_wick phaseVol P,
        inner_constOne_wick phaseVol Q, map_one, one_mul]
    rw [hproj_val]
    have heq : ∀ n : ℕ, ⟪(U_susp ^ n) P.wick, Q.wick⟫_ℂ =
        Complex.exp ⟪(U_base ^ n) P.step, Q.step⟫_ℂ := fun n ↦ by
      rw [koopman_pow_wick_eq T_base hT_base n P, inner_poissonPartition_wick,
        koopman_pow_step_eq T_base hT_base n P]
    simp_rw [heq]
    have hexp := (Complex.continuous_exp.tendsto 0).comp (hweak_base P.step Q.step)
    rw [Complex.exp_zero] at hexp
    exact hexp.congr fun _ ↦ rfl
  have hweak_susp : ∀ f g : Lp ℂ 2 μ₀,
      Tendsto (fun n : ℕ ↦ ⟪(U_susp ^ n) f, g⟫_ℂ) atTop (𝓝 ⟪Proj f, g⟫_ℂ) :=
    tendsto_inner_of_dense_bounded (fun n ↦ U_susp ^ n) 1 hU_susp_norm Proj Swick hSwick_dense
      (fun u hu v hv ↦ by
        induction hu using Submodule.span_induction with
        | mem u hu0 =>
          obtain ⟨P, rfl⟩ := hu0
          induction hv using Submodule.span_induction with
          | mem v hv0 =>
            obtain ⟨Q, rfl⟩ := hv0
            exact hwick_lim P Q
          | zero => simp
          | add x y _ _ ihx ihy =>
            simp only [inner_add_right] at ihx ihy ⊢
            exact ihx.add ihy
          | smul c x _ ihx =>
            simp only [inner_smul_right] at ihx ⊢
            exact tendsto_const_nhds.mul ihx
        | zero => simp
        | add x y _ _ ihx ihy =>
          simp only [map_add, inner_add_left] at ihx ihy ⊢
          exact ihx.add ihy
        | smul c x _ ihx =>
          simp only [map_smul, inner_smul_left] at ihx ⊢
          exact tendsto_const_nhds.mul ihx)
  rw [isStronglyMixing_prob_iff]
  refine ⟨hT, fun A B hAm hBm ↦ ?_⟩
  let fA := indicatorConstLp 2 hAm (measure_ne_top μ₀ A) (1 : ℂ)
  let fB := indicatorConstLp 2 hBm (measure_ne_top μ₀ B) (1 : ℂ)
  have hconst_ind : ∀ {S : Set (Measure PhaseSpace)} (hSm : MeasurableSet S),
      ⟪constOneLp μ₀, indicatorConstLp 2 hSm (measure_ne_top μ₀ S) (1 : ℂ)⟫_ℂ =
        (μ₀.real S : ℂ) := by
    intro S hSm
    rw [L2.inner_def]
    have hae : (fun θ : Measure PhaseSpace ↦
        ⟪constOneLp μ₀ θ, indicatorConstLp 2 hSm (measure_ne_top μ₀ S) (1 : ℂ) θ⟫_ℂ) =ᵐ[μ₀]
        S.indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [constOneLp_coeFn μ₀,
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hSm) (hμs := measure_ne_top μ₀ S)
          (c := (1 : ℂ))] with θ h1 h2
      rw [h1, h2, Function.const_apply]
      by_cases hθ : θ ∈ S <;> simp [hθ]
    rw [integral_congr_ae hae, integral_indicator hSm, integral_const,
      Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def, real_smul, mul_one]
  have hproj_AB : ⟪Proj fA, fB⟫_ℂ = ((μ₀.real A * μ₀.real B : ℝ) : ℂ) := by
    rw [hProj_apply, inner_smul_left, hconst_ind hAm, hconst_ind hBm]
    simp [Complex.conj_ofReal]
  have hterm_AB : ∀ n : ℕ, ⟪(U_susp ^ n) fA, fB⟫_ℂ = (μ₀.real (T^[n] ⁻¹' A ∩ B) : ℂ) := by
    intro n
    let An := T^[n] ⁻¹' A
    have hAnm : MeasurableSet An := (T.measurable.iterate n) hAm
    have hpow_A : (U_susp ^ n) fA = indicatorConstLp 2 hAnm (measure_ne_top μ₀ An) (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [coeFn_koopmanL2CLM_pow T hT n fA,
        (hT.iterate n).quasiMeasurePreserving.ae_eq_comp
          (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hAm) (hμs := measure_ne_top μ₀ A)
            (c := (1 : ℂ))),
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hAnm) (hμs := measure_ne_top μ₀ An)
          (c := (1 : ℂ))] with θ h1 h2 h3
      rw [h1, h2, h3]
      change (A.indicator (fun _ ↦ (1 : ℂ))) (T^[n] θ) = An.indicator (fun _ ↦ (1 : ℂ)) θ
      by_cases hθ : T^[n] θ ∈ A <;> simp [An, hθ]
    rw [hpow_A, L2.inner_def]
    have hae : (fun θ : Measure PhaseSpace ↦
        ⟪indicatorConstLp 2 hAnm (measure_ne_top μ₀ An) (1 : ℂ) θ, fB θ⟫_ℂ) =ᵐ[μ₀]
        (An ∩ B).indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hAnm)
          (hμs := measure_ne_top μ₀ An) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hBm)
          (hμs := measure_ne_top μ₀ B) (c := (1 : ℂ))] with θ h1 h2
      rw [h1, h2]
      by_cases hθ1 : θ ∈ An <;> by_cases hθ2 : θ ∈ B <;> simp [hθ1, hθ2]
    rw [integral_congr_ae hae, integral_indicator (hAnm.inter hBm), integral_const,
      Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def, real_smul, mul_one]
  have hc := hweak_susp fA fB
  rw [hproj_AB] at hc
  simp_rw [hterm_AB] at hc
  have hre := (Complex.continuous_re.tendsto ((μ₀.real A * μ₀.real B : ℝ) : ℂ)).comp hc
  rw [Complex.ofReal_re] at hre
  exact hre.congr fun n ↦ Complex.ofReal_re _

/-- Any positive power of a strongly mixing finite-measure transformation is strongly mixing. -/
theorem isStronglyMixing_iterate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : IsStronglyMixing T μ) {p : ℕ} (hp : 1 ≤ p) :
    IsStronglyMixing (T^[p]) μ := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  rw [isStronglyMixing_iff_of_isFiniteMeasure]
  refine ⟨hT.measurePreserving.iterate p, fun A B hA hB ↦ ?_⟩
  have hsub : StrictMono (fun n : ℕ ↦ p * n) :=
    strictMono_nat_of_lt_succ fun n ↦ by nlinarith
  have ht := (hT.tendsto_measureReal_inter hA hB).comp hsub.tendsto_atTop
  refine ht.congr fun n ↦ ?_
  simp only [Function.comp_apply, Function.iterate_mul]

/-- Product of two measurable automorphisms. -/
def measurableEquivProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e₁ : X ≃ᵐ X) (e₂ : Y ≃ᵐ Y) : (X × Y) ≃ᵐ (X × Y) where
  toFun := Prod.map e₁ e₂
  invFun := Prod.map e₁.symm e₂.symm
  left_inv q := Prod.ext (e₁.symm_apply_apply q.1) (e₂.symm_apply_apply q.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  measurable_toFun := e₁.measurable.prodMap e₂.measurable
  measurable_invFun := e₁.symm.measurable.prodMap e₂.symm.measurable

@[simp]
lemma measurableEquivProd_coe {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e₁ : X ≃ᵐ X) (e₂ : Y ≃ᵐ Y) :
    (measurableEquivProd e₁ e₂ : X × Y → X × Y) = Prod.map e₁ e₂ := by
  rfl

@[simp]
lemma measurableEquivProd_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e₁ : X ≃ᵐ X) (e₂ : Y ≃ᵐ Y) (q : X × Y) :
    measurableEquivProd e₁ e₂ q = (e₁ q.1, e₂ q.2) := by
  rfl

@[simp]
lemma measurableEquivProd_symm_coe {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e₁ : X ≃ᵐ X) (e₂ : Y ≃ᵐ Y) :
    ((measurableEquivProd e₁ e₂).symm : X × Y → X × Y) = Prod.map e₁.symm e₂.symm := by
  rfl

/-- `p`-th iterate of a measurable automorphism. -/
def measurableEquivIterate {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω ≃ᵐ Ω) (p : ℕ) : Ω ≃ᵐ Ω where
  toFun := (e : Ω → Ω)^[p]
  invFun := (e.symm : Ω → Ω)^[p]
  left_inv := iterate_left_inv e.symm_apply_apply p
  right_inv := iterate_left_inv e.apply_symm_apply p
  measurable_toFun := e.measurable.iterate p
  measurable_invFun := e.symm.measurable.iterate p

@[simp]
lemma measurableEquivIterate_coe {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω ≃ᵐ Ω) (p : ℕ) :
    (measurableEquivIterate e p : Ω → Ω) = (e : Ω → Ω)^[p] := by
  rfl

@[simp]
lemma measurableEquivIterate_apply {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω ≃ᵐ Ω) (p : ℕ) (x : Ω) :
    measurableEquivIterate e p x = (e : Ω → Ω)^[p] x := by
  rfl

@[simp]
lemma measurableEquivIterate_symm_coe {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω ≃ᵐ Ω) (p : ℕ) :
    ((measurableEquivIterate e p).symm : Ω → Ω) = (e.symm : Ω → Ω)^[p] := by
  rfl

lemma measurePreserving_measurableEquivProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ : Measure X} {μ₂ : Measure Y} [SFinite μ₁] [SFinite μ₂]
    {e₁ : X ≃ᵐ X} {e₂ : Y ≃ᵐ Y}
    (h₁ : MeasurePreserving e₁ μ₁ μ₁) (h₂ : MeasurePreserving e₂ μ₂ μ₂) :
    MeasurePreserving (measurableEquivProd e₁ e₂) (μ₁.prod μ₂) (μ₁.prod μ₂) := by
  rw [measurableEquivProd_coe]
  exact h₁.prod h₂

lemma isStronglyMixing_measurableEquivProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ : Measure X} {μ₂ : Measure Y}
    {e₁ : X ≃ᵐ X} {e₂ : Y ≃ᵐ Y}
    (h₁ : IsStronglyMixing e₁ μ₁) (h₂ : IsStronglyMixing e₂ μ₂) :
    IsStronglyMixing (measurableEquivProd e₁ e₂) (μ₁.prod μ₂) := by
  rw [measurableEquivProd_coe]
  exact h₁.prod h₂

lemma measurePreserving_measurableEquivIterate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {e : Ω ≃ᵐ Ω} (h : MeasurePreserving e μ μ) (p : ℕ) :
    MeasurePreserving (measurableEquivIterate e p) μ μ := by
  rw [measurableEquivIterate_coe]
  exact h.iterate p

lemma isStronglyMixing_measurableEquivIterate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {e : Ω ≃ᵐ Ω} (h : IsStronglyMixing e μ) {p : ℕ} (hp : 1 ≤ p) :
    IsStronglyMixing (measurableEquivIterate e p) μ := by
  rw [measurableEquivIterate_coe]
  exact isStronglyMixing_iterate h hp

/-- Iteration commutes with `Prod.map`. -/
lemma prod_map_iterate {A B : Type*} (f : A → A) (g : B → B) (n : ℕ) :
    (Prod.map f g)^[n] = Prod.map (f^[n]) (g^[n]) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ', ih, Function.iterate_succ', Function.iterate_succ']
    rfl

end PoissonMixing

end Papers.arxiv_2410_11787
