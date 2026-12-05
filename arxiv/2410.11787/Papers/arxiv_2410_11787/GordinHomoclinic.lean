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

public import PaperLib.Dynamics.Ergodic.PoissonChaos
public import PaperLib.Dynamics.Ergodic.PoissonSuspension
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Gordin Homoclinic Group and Poisson Suspensions

Defines `poissonAut` and the Gordin homoclinic group `GordinHomoclinic` via strong operator
convergence $U_T^{-n} U_R U_T^n f \to f$ in $L^2(\mu)$, proves that finite-support
measure-preserving automorphisms of `(PhaseSpace, phaseVol)` lie in the Gordin homoclinic group of
any mixing automorphism, and lifts homoclinic membership and symmetric-difference convergence to
Poisson suspensions.

## Main declarations

- `Papers.«arxiv-2410.11787».poissonAut`,
  `Papers.«arxiv-2410.11787».measurePreserving_poissonAut`: Poisson suspension automorphism.
- `Papers.«arxiv-2410.11787».GordinHomoclinic`,
  `Papers.«arxiv-2410.11787».gordinHomoclinic_def`,
  `Papers.«arxiv-2410.11787».gordinHomoclinic_iff`: Gordin homoclinic group.
- `Papers.«arxiv-2410.11787».mem_gordinHomoclinic_of_mixing`,
  `Papers.«arxiv-2410.11787».poissonAut_mem_gordinHomoclinic`,
  `Papers.«arxiv-2410.11787».tendsto_symmDiff_preimage_of_mem_gordinHomoclinic`,
  `Papers.«arxiv-2410.11787».tendsto_poissonLaw_symmDiff_of_mixing`: homoclinic membership for
  finite-support perturbations and lifting to Poisson suspensions.

## Source correspondence

Corresponds to the Gordin homoclinic group lemmas in Section 4 of `arXiv:2410.11787`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal symmDiff Topology

namespace Papers.arxiv_2410_11787

/-! ### Poisson Suspension Automorphisms and Gordin Homoclinic Group -/

section GordinHomoclinicGroup

/-- Poisson suspension measurable automorphism induced by a measure-preserving measurable
equivalence `T : L ≃ᵐ L`. -/
@[expose] def poissonAut {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    (T : L ≃ᵐ L) (_hT : MeasurePreserving T ℓ ℓ) : Measure L ≃ᵐ Measure L where
  toFun := Measure.map T
  invFun := Measure.map T.symm
  left_inv θ := by rw [Measure.map_map T.symm.measurable T.measurable]; simp
  right_inv θ := by rw [Measure.map_map T.measurable T.symm.measurable]; simp
  measurable_toFun := Measure.measurable_map T T.measurable
  measurable_invFun := Measure.measurable_map T.symm T.symm.measurable

@[simp]
lemma poissonAut_apply {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    (T : L ≃ᵐ L) (hT : MeasurePreserving T ℓ ℓ) (θ : Measure L) :
    poissonAut T hT θ = θ.map T :=
  rfl

@[simp]
lemma poissonAut_symm_apply {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    (T : L ≃ᵐ L) (hT : MeasurePreserving T ℓ ℓ) (θ : Measure L) :
    (poissonAut T hT).symm θ = θ.map T.symm :=
  rfl

/-- The Poisson suspension `poissonAut T hT` preserves `ℓ.poissonLaw`. -/
theorem measurePreserving_poissonAut {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] (T : L ≃ᵐ L) (hT : MeasurePreserving T ℓ ℓ) :
    MeasurePreserving (poissonAut T hT) ℓ.poissonLaw ℓ.poissonLaw :=
  measurePreserving_map_poissonLaw hT

/-- Iterates of `poissonAut T hT` act by pushforward under `T^[n]`. -/
lemma poissonAut_iterate_apply {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    (T : L ≃ᵐ L) (hT : MeasurePreserving T ℓ ℓ) (n : ℕ) (θ : Measure L) :
    (poissonAut T hT)^[n] θ = θ.map (T^[n]) := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, poissonAut_apply, ih,
      Measure.map_map T.measurable (T.measurable.iterate n), ← Function.iterate_succ']

/-- Iterates of `(poissonAut T hT).symm` act by pushforward under `T.symm^[n]`. -/
lemma poissonAut_symm_iterate_apply {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    (T : L ≃ᵐ L) (hT : MeasurePreserving T ℓ ℓ) (n : ℕ) (θ : Measure L) :
    ((poissonAut T hT).symm)^[n] θ = θ.map (T.symm^[n]) := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, poissonAut_symm_apply, ih,
      Measure.map_map T.symm.measurable (T.symm.measurable.iterate n), ← Function.iterate_succ']

private lemma comp_symm_ae_eq_id {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω ≃ᵐ Ω) :
    (T : Ω → Ω) ∘ T.symm =ᵐ[μ] id :=
  Eventually.of_forall T.apply_symm_apply

/-- The **Gordin homoclinic group** `H(T)` of a measure-preserving automorphism `(T, hT)` on
`(Ω, μ)`: the set of measurable automorphisms `R : Ω ≃ᵐ Ω` preserving `μ` such that
`U_T^{-n} U_R U_T^n f → f` in `Lp ℂ 2 μ` as `n → ∞` for every `f : Lp ℂ 2 μ`. -/
@[expose] def GordinHomoclinic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ) : Set (Ω ≃ᵐ Ω) :=
  { R : Ω ≃ᵐ Ω | ∃ hR : MeasurePreserving R μ μ, ∀ f : Lp ℂ 2 μ,
    Tendsto (fun n : ℕ ↦
      (koopmanL2ZPow hT (hT.symm T) (Eventually.of_forall T.apply_symm_apply)
        (-(n : ℤ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
        (koopmanL2CLM R hR ((koopmanL2CLM T hT ^ n) f)))
      atTop (𝓝 f) }

/-- Definitional unfolding of `GordinHomoclinic`. -/
lemma gordinHomoclinic_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ) :
    GordinHomoclinic μ T hT =
      { R : Ω ≃ᵐ Ω | ∃ hR : MeasurePreserving R μ μ, ∀ f : Lp ℂ 2 μ,
        Tendsto (fun n : ℕ ↦
          (koopmanL2ZPow hT (hT.symm T) (Eventually.of_forall T.apply_symm_apply)
            (-(n : ℤ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
            (koopmanL2CLM R hR ((koopmanL2CLM T hT ^ n) f)))
          atTop (𝓝 f) } :=
  rfl

/-- Logical characterization of membership in `GordinHomoclinic`. -/
@[simp, grind =]
lemma gordinHomoclinic_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T R : Ω ≃ᵐ Ω} {hT : MeasurePreserving T μ μ} :
    R ∈ GordinHomoclinic μ T hT ↔
      ∃ hR : MeasurePreserving R μ μ, ∀ f : Lp ℂ 2 μ,
        Tendsto (fun n : ℕ ↦
          (koopmanL2ZPow hT (hT.symm T) (Eventually.of_forall T.apply_symm_apply)
            (-(n : ℤ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
            (koopmanL2CLM R hR ((koopmanL2CLM T hT ^ n) f)))
          atTop (𝓝 f) :=
  Iff.rfl

/-- Iterates of left-inverse maps satisfy `(g^[n]) ((f^[n]) x) = x`. -/
lemma iterate_left_inv {Ω : Type*} {f g : Ω → Ω}
    (h : ∀ x, g (f x) = x) (n : ℕ) (x : Ω) :
    (g^[n]) ((f^[n]) x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', h, ih]

/-- For mutually inverse functions `f, g`, `f^[n] '' A = (g^[n]) ⁻¹' A`. -/
lemma iterate_image_eq_preimage {Ω : Type*} {f g : Ω → Ω}
    (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) (n : ℕ) (A : Set Ω) :
    f^[n] '' A = (g^[n]) ⁻¹' A := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (iterate_left_inv h1 n x).symm ▸ hx,
    fun hy ↦ ⟨(g^[n]) y, hy, iterate_left_inv h2 n y⟩⟩

private def conjEquiv {Ω : Type*} [MeasurableSpace Ω] (T R : Ω ≃ᵐ Ω) (n : ℕ) : Ω ≃ᵐ Ω where
  toFun := T^[n] ∘ R ∘ T.symm^[n]
  invFun := T^[n] ∘ R.symm ∘ T.symm^[n]
  left_inv x := by
    simp only [Function.comp_apply]
    rw [iterate_left_inv T.symm_apply_apply, R.symm_apply_apply,
      iterate_left_inv T.apply_symm_apply]
  right_inv x := by
    simp only [Function.comp_apply]
    rw [iterate_left_inv T.symm_apply_apply, R.apply_symm_apply,
      iterate_left_inv T.apply_symm_apply]
  measurable_toFun :=
    (T.measurable.iterate n).comp (R.measurable.comp (T.symm.measurable.iterate n))
  measurable_invFun :=
    (T.measurable.iterate n).comp (R.symm.measurable.comp (T.symm.measurable.iterate n))

private lemma measurePreserving_conjEquiv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T R : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ) (n : ℕ) :
    MeasurePreserving (conjEquiv T R n) μ μ :=
  (hT.iterate n).comp (hR.comp ((hT.symm T).iterate n))

private lemma koopmanL2CLM_conjEquiv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T R : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (n : ℕ) (f : Lp ℂ 2 μ) :
    koopmanL2CLM (conjEquiv T R n) (measurePreserving_conjEquiv hT hR n) f =
      (koopmanL2ZPow hT (hT.symm T) (comp_symm_ae_eq_id μ T)
        (-(n : ℤ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
        (koopmanL2CLM R hR ((koopmanL2CLM T hT ^ n) f)) := by
  rw [coe_koopmanL2ZPow_neg_ofNat]
  apply Lp.ext
  have h1 := coeFn_koopmanL2 (conjEquiv T R n) (measurePreserving_conjEquiv hT hR n) f
  have h2 := coeFn_koopmanL2CLM_pow T.symm (hT.symm T) n
    (koopmanL2CLM R hR ((koopmanL2CLM T hT ^ n) f))
  have h3 := ((hT.symm T).iterate n).quasiMeasurePreserving.ae_eq_comp
    (coeFn_koopmanL2 R hR ((koopmanL2CLM T hT ^ n) f))
  have h4 := (hR.quasiMeasurePreserving.comp
    ((hT.symm T).iterate n).quasiMeasurePreserving).ae_eq_comp
    (coeFn_koopmanL2CLM_pow T hT n f)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [koopmanL2CLM_apply, hx1, hx2, Function.comp_apply, koopmanL2CLM_apply, hx3]
  exact hx4.symm

private lemma norm_koopmanL2CLM_pow_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → Ω) (hf : MeasurePreserving f μ μ) (n : ℕ) (x : Lp ℂ 2 μ) :
    ‖(koopmanL2CLM f hf ^ n) x‖ = ‖x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change ‖koopmanL2CLM f hf ((koopmanL2CLM f hf ^ n) x)‖ = ‖x‖
    rw [norm_koopmanL2CLM_apply, ih]

private lemma tendsto_of_dense_span_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : ℕ → E →L[ℂ] E) (hU : ∀ n, ‖U n‖ ≤ 1) (S : Set E)
    (hdense : Dense (Submodule.span ℂ S : Set E))
    (hS : ∀ g ∈ S, Tendsto (fun n ↦ U n g) atTop (𝓝 g)) (f : E) :
    Tendsto (fun n ↦ U n f) atTop (𝓝 f) := by
  have hspan : ∀ g ∈ Submodule.span ℂ S, Tendsto (fun n ↦ U n g) atTop (𝓝 g) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hS x hx
    | zero => simp
    | add x y _ _ ihx ihy =>
      simpa only [map_add] using ihx.add ihy
    | smul c x _ ihx =>
      simpa only [map_smul] using tendsto_const_nhds.smul ihx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp (hdense f) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan g hg_mem) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖U n (f - g)‖ ≤ ‖f - g‖ := by
    simpa using (U n).le_of_opNorm_le (hU n) (f - g)
  have h2 : ‖f - g‖ < ε / 3 := by rwa [← dist_eq_norm]
  have h3 : ‖U n g - g‖ < ε / 3 := by simpa [dist_eq_norm] using hN n hn
  calc ‖U n f - f‖
      = ‖(U n (f - g) + (U n g - g)) + (g - f)‖ := by
        rw [map_sub]
        abel_nf
    _ ≤ ‖U n (f - g) + (U n g - g)‖ + ‖g - f‖ := norm_add_le _ _
    _ ≤ (‖U n (f - g)‖ + ‖U n g - g‖) + ‖g - f‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < (ε / 3 + ε / 3) + ε / 3 := by
        rw [norm_sub_rev g f]
        linarith
    _ = ε := by ring

private lemma measurableSet_ne_self (R_base : PhaseSpace ≃ᵐ PhaseSpace) :
    MeasurableSet {x : PhaseSpace | R_base x ≠ x} := by
  have heq : {x : PhaseSpace | R_base x ≠ x} =
      ((fun x : PhaseSpace ↦ ((R_base x : ℝ), (x : ℝ))) ⁻¹' {p : ℝ × ℝ | p.1 = p.2})ᶜ := by
    ext x
    simp [Subtype.ext_iff]
  rw [heq]
  exact ((measurable_subtype_coe.comp R_base.measurable).prodMk
    measurable_subtype_coe (isClosed_diagonal.measurableSet)).compl

private lemma norm_sq_koopman_indicator_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Ω ≃ᵐ Ω) (hR : MeasurePreserving R μ μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hAfin : μ A < ⊤) (hB : MeasurableSet B) (hBfin : μ B < ⊤)
    (hfix : ∀ x, x ∉ A → R x = x) :
    ‖koopmanL2CLM R hR (indicatorConstLp 2 hB hBfin.ne (1 : ℂ)) -
        indicatorConstLp 2 hB hBfin.ne (1 : ℂ)‖ ^ 2 ≤
      2 * (μ (A ∩ B)).toReal := by
  let fB := indicatorConstLp 2 hB hBfin.ne (1 : ℂ)
  let U : Set Ω := (A ∩ B) ∪ (A ∩ R ⁻¹' B)
  have hUm : MeasurableSet U := (hA.inter hB).union (hA.inter (R.measurable hB))
  have hU_meas : μ U ≤ 2 * μ (A ∩ B) := by
    have hpre_eq : A ∩ R ⁻¹' B = R ⁻¹' (A ∩ B) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      refine and_congr_left fun _ ↦ ?_
      have h1 : x ∉ A → R x ∉ A := fun hxA ↦ (hfix x hxA).symm ▸ hxA
      have h2 : R x ∉ A → x ∉ A := fun hRxA ↦ (R.injective (hfix (R x) hRxA)).symm ▸ hRxA
      exact not_iff_not.mp ⟨h1, h2⟩
    calc μ U
        ≤ μ (A ∩ B) + μ (A ∩ R ⁻¹' B) := measure_union_le _ _
      _ = μ (A ∩ B) + μ (R ⁻¹' (A ∩ B)) := by rw [hpre_eq]
      _ = μ (A ∩ B) + μ (A ∩ B) := by rw [hR.measure_preimage (hA.inter hB).nullMeasurableSet]
      _ = 2 * μ (A ∩ B) := (two_mul _).symm
  have hUfin : μ U < ⊤ := lt_of_le_of_lt hU_meas
    (ENNReal.mul_lt_top (by norm_num) (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hAfin))
  have hae_norm : ∀ᵐ x ∂μ,
      ‖((koopmanL2CLM R hR fB - fB : Lp ℂ 2 μ) : Ω → ℂ) x‖ ≤
        ‖((indicatorConstLp 2 hUm hUfin.ne (1 : ℂ) : Lp ℂ 2 μ) : Ω → ℂ) x‖ := by
    filter_upwards [Lp.coeFn_sub (koopmanL2CLM R hR fB) fB,
      coeFn_koopmanL2 R hR fB,
      hR.quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hB) (hμs := hBfin.ne) (c := (1 : ℂ))),
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hB) (hμs := hBfin.ne) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hUm) (hμs := hUfin.ne) (c := (1 : ℂ))]
      with x hsub hkoop hRB hxB hUind
    rw [hsub, Pi.sub_apply, koopmanL2CLM_apply, hkoop, hRB, hxB, hUind]
    by_cases hxA : x ∈ A
    · by_cases hxB1 : R x ∈ B <;> by_cases hxB2 : x ∈ B
      · simp [hxB1, hxB2]
      · have hxU : x ∈ U := Or.inr ⟨hxA, hxB1⟩
        simp [hxB1, hxB2, hxU]
      · have hxU : x ∈ U := Or.inl ⟨hxA, hxB2⟩
        simp [hxB1, hxB2, hxU]
      · simp [hxB1, hxB2]
    · simp only [Function.comp_apply, hfix x hxA, sub_self, norm_zero, norm_nonneg]
  have hnorm_le : ‖koopmanL2CLM R hR fB - fB‖ ≤
      ‖indicatorConstLp 2 hUm hUfin.ne (1 : ℂ)‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_norm)
  have hsq1 : ‖koopmanL2CLM R hR fB - fB‖ ^ 2 ≤
      ‖indicatorConstLp 2 hUm hUfin.ne (1 : ℂ)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq2 : ‖indicatorConstLp 2 hUm hUfin.ne (1 : ℂ)‖ ^ 2 = (μ U).toReal := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, measureReal_def,
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have htoReal : (μ U).toReal ≤ 2 * (μ (A ∩ B)).toReal := by
    calc (μ U).toReal
        ≤ (2 * μ (A ∩ B)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
            (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hAfin).ne) hU_meas
      _ = 2 * (μ (A ∩ B)).toReal := by simp
  linarith

/-- Any finite-support measure-preserving automorphism `R_base` of `(PhaseSpace, phaseVol)` lies
in the Gordin homoclinic group of any mixing automorphism `T_base`. -/
theorem mem_gordinHomoclinic_of_mixing
    (T_base : PhaseSpace ≃ᵐ PhaseSpace) (hT_base : MeasurePreserving T_base phaseVol phaseVol)
    (hmix : ∀ A B, MeasurableSet A → phaseVol A < ⊤ → MeasurableSet B → phaseVol B < ⊤ →
      Tendsto (fun n : ℕ ↦ phaseVol (T_base^[n] '' A ∩ B)) atTop (𝓝 0))
    (R_base : PhaseSpace ≃ᵐ PhaseSpace) (hR_base : MeasurePreserving R_base phaseVol phaseVol)
    (hsupp : phaseVol {x | R_base x ≠ x} < ⊤) :
    R_base ∈ GordinHomoclinic phaseVol T_base hT_base := by
  refine ⟨hR_base, ?_⟩
  let U : ℕ → Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol :=
    fun n ↦ koopmanL2CLM (conjEquiv T_base R_base n)
      (measurePreserving_conjEquiv hT_base hR_base n)
  have hU_eq : ∀ (n : ℕ) (f : Lp ℂ 2 phaseVol),
      (koopmanL2ZPow hT_base (hT_base.symm T_base)
        (comp_symm_ae_eq_id phaseVol T_base) (-(n : ℤ)) :
          Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol)
        (koopmanL2CLM R_base hR_base ((koopmanL2CLM T_base hT_base ^ n) f)) = U n f :=
    fun n f ↦ (koopmanL2CLM_conjEquiv hT_base hR_base n f).symm
  simp_rw [hU_eq]
  let S : Set (Lp ℂ 2 phaseVol) := { f : Lp ℂ 2 phaseVol |
    ∃ (B : Set PhaseSpace) (hBm : MeasurableSet B) (hBfin : phaseVol B ≠ ⊤),
      f = indicatorConstLp 2 hBm hBfin (1 : ℂ) }
  have hdense : Dense (Submodule.span ℂ S : Set (Lp ℂ 2 phaseVol)) := by
    refine (Lp.simpleFunc.dense (E := ℂ) (p := 2) (μ := phaseVol) ENNReal.ofNat_ne_top).mono ?_
    intro f hf
    refine Lp.simpleFunc.induction (by norm_num) ENNReal.ofNat_ne_top
      (P := fun s : Lp.simpleFunc ℂ 2 phaseVol ↦ (s : Lp ℂ 2 phaseVol) ∈ Submodule.span ℂ S)
      ?_ ?_ ⟨f, hf⟩
    · intro c B hBm hBfin
      change indicatorConstLp 2 hBm hBfin.ne c ∈ Submodule.span ℂ S
      have hsmul : indicatorConstLp 2 hBm hBfin.ne c =
          c • indicatorConstLp 2 hBm hBfin.ne (1 : ℂ) := by
        ext1
        filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hBm) (hμs := hBfin.ne)
            (c := c),
          Lp.coeFn_smul c (indicatorConstLp 2 hBm hBfin.ne (1 : ℂ)),
          indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hBm) (hμs := hBfin.ne)
            (c := (1 : ℂ))] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ B <;> simp [hx]
      rw [hsmul]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨B, hBm, hBfin.ne, rfl⟩)
    · intro f g hf hg _ ihf ihg
      exact Submodule.add_mem _ ihf ihg
  refine tendsto_of_dense_span_contraction U (fun n ↦ norm_koopmanL2CLM_le _ _) S hdense ?_
  rintro _ ⟨B, hBm, hBfin, rfl⟩
  let A : Set PhaseSpace := {x | R_base x ≠ x}
  have hAm : MeasurableSet A := measurableSet_ne_self R_base
  have hAfin : phaseVol A < ⊤ := hsupp
  have hfix : ∀ x, x ∉ A → R_base x = x := fun x hx ↦ not_not.mp hx
  have hbound : ∀ n : ℕ,
      ‖U n (indicatorConstLp 2 hBm hBfin (1 : ℂ)) -
        indicatorConstLp 2 hBm hBfin (1 : ℂ)‖ ^ 2 ≤
      2 * (phaseVol (T_base^[n] '' A ∩ B)).toReal := by
    intro n
    let Cn : Set PhaseSpace := (T_base^[n]) ⁻¹' B
    have hCnm : MeasurableSet Cn := (T_base.measurable.iterate n) hBm
    have hCnfin : phaseVol Cn ≠ ⊤ := by
      rw [(hT_base.iterate n).measure_preimage hBm.nullMeasurableSet]
      exact hBfin
    have hTn_ind : (koopmanL2CLM T_base hT_base ^ n)
        (indicatorConstLp 2 hBm hBfin (1 : ℂ)) =
        indicatorConstLp 2 hCnm hCnfin (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [coeFn_koopmanL2CLM_pow T_base hT_base n
          (indicatorConstLp 2 hBm hBfin (1 : ℂ)),
        (hT_base.iterate n).quasiMeasurePreserving.ae_eq_comp
          (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hBm) (hμs := hBfin) (c := (1 : ℂ))),
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hCnm) (hμs := hCnfin) (c := (1 : ℂ))]
        with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      by_cases hx : T_base^[n] x ∈ B <;> simp [Cn, hx]
    have hinv_n :
        (koopmanL2CLM T_base.symm (hT_base.symm T_base) ^ n)
          (indicatorConstLp 2 hCnm hCnfin (1 : ℂ)) =
        indicatorConstLp 2 hBm hBfin (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [coeFn_koopmanL2CLM_pow T_base.symm (hT_base.symm T_base) n
          (indicatorConstLp 2 hCnm hCnfin (1 : ℂ)),
        ((hT_base.symm T_base).iterate n).quasiMeasurePreserving.ae_eq_comp
          (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hCnm) (hμs := hCnfin) (c := (1 : ℂ))),
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hBm) (hμs := hBfin) (c := (1 : ℂ))]
        with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      have hmem : (T_base.symm^[n]) x ∈ Cn ↔ x ∈ B := by
        simp [Cn, iterate_left_inv T_base.apply_symm_apply]
      by_cases hxB : x ∈ B <;> simp [hxB, hmem]
    have hUn_eq : U n (indicatorConstLp 2 hBm hBfin (1 : ℂ)) -
        indicatorConstLp 2 hBm hBfin (1 : ℂ) =
        (koopmanL2CLM T_base.symm (hT_base.symm T_base) ^ n)
          (koopmanL2CLM R_base hR_base (indicatorConstLp 2 hCnm hCnfin (1 : ℂ)) -
            indicatorConstLp 2 hCnm hCnfin (1 : ℂ)) := by
      rw [← hU_eq, coe_koopmanL2ZPow_neg_ofNat, hTn_ind, map_sub, hinv_n]
    have hnorm_eq : ‖U n (indicatorConstLp 2 hBm hBfin (1 : ℂ)) -
        indicatorConstLp 2 hBm hBfin (1 : ℂ)‖ =
        ‖koopmanL2CLM R_base hR_base (indicatorConstLp 2 hCnm hCnfin (1 : ℂ)) -
          indicatorConstLp 2 hCnm hCnfin (1 : ℂ)‖ := by
      rw [hUn_eq, norm_koopmanL2CLM_pow_apply]
    have hinter_eq : phaseVol (A ∩ Cn) = phaseVol (T_base^[n] '' A ∩ B) := by
      have hpre : (T_base^[n]) ⁻¹' (T_base^[n] '' A ∩ B) = A ∩ Cn := by
        rw [Set.preimage_inter, (T_base.bijective.iterate n).injective.preimage_image]
      have himg_meas : MeasurableSet (T_base^[n] '' A) := by
        rw [iterate_image_eq_preimage T_base.symm_apply_apply T_base.apply_symm_apply n A]
        exact (T_base.symm.measurable.iterate n) hAm
      rw [← hpre, (hT_base.iterate n).measure_preimage (himg_meas.inter hBm).nullMeasurableSet]
    rw [hnorm_eq, ← hinter_eq]
    exact norm_sq_koopman_indicator_sub_le R_base hR_base hAm hAfin hCnm hCnfin.lt_top hfix
  have hmix_real : Tendsto (fun n : ℕ ↦ 2 * (phaseVol (T_base^[n] '' A ∩ B)).toReal)
      atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal (by simp)).comp (hmix A B hAm hAfin hBm hBfin.lt_top)
    simpa [Function.comp_def] using tendsto_const_nhds.mul ht
  have hsq_tend : Tendsto (fun n : ℕ ↦
      ‖U n (indicatorConstLp 2 hBm hBfin (1 : ℂ)) -
        indicatorConstLp 2 hBm hBfin (1 : ℂ)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmix_real
      (fun n ↦ sq_nonneg _) hbound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt
      (‖U n (indicatorConstLp 2 hBm hBfin (1 : ℂ)) -
        indicatorConstLp 2 hBm hBfin (1 : ℂ)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma koopmanL2CLM_poissonAut_wick {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] (g : L ≃ᵐ L) (hg : MeasurePreserving g ℓ ℓ) (P : PoissonPartition L ℓ) :
    koopmanL2CLM (poissonAut g hg) (measurePreserving_poissonAut g hg) P.wick =
      (P.preimage hg).wick := by
  apply Lp.ext
  have hmp := measurePreserving_poissonAut g hg
  filter_upwards [coeFn_koopmanL2 (poissonAut g hg) hmp P.wick,
    hmp.quasiMeasurePreserving.ae_eq_comp P.wick_coeFn_ae,
    (P.preimage hg).wick_coeFn_ae] with θ h1 h2 h3
  rw [koopmanL2CLM_apply, h1, h2, Function.comp_apply, poissonAut_apply, h3]
  exact compMeasurePreserving_poissonWickFun hg P θ

private lemma koopmanL2CLM_step_eq {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    (g : L ≃ᵐ L) (hg : MeasurePreserving g ℓ ℓ) (P : PoissonPartition L ℓ) :
    koopmanL2CLM g hg P.step = (P.preimage hg).step := by
  have h := comp_poissonPartition_step hg (hg.symm g) (comp_symm_ae_eq_id ℓ g) P
  rwa [Lp.compMeasurePreservingₗᵢEquiv_apply] at h

private lemma poissonAut_conjEquiv_eq {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    (T R : L ≃ᵐ L) (hT : MeasurePreserving T ℓ ℓ) (hR : MeasurePreserving R ℓ ℓ) (n : ℕ) :
    (conjEquiv (poissonAut T hT) (poissonAut R hR) n : Measure L → Measure L) =
      poissonAut (conjEquiv T R n) (measurePreserving_conjEquiv hT hR n) := by
  ext1 θ
  change (poissonAut T hT)^[n] (poissonAut R hR (((poissonAut T hT).symm)^[n] θ)) =
    θ.map (T^[n] ∘ R ∘ T.symm^[n])
  rw [poissonAut_symm_iterate_apply, poissonAut_apply, poissonAut_iterate_apply,
    Measure.map_map R.measurable (T.symm.measurable.iterate n),
    Measure.map_map (T.measurable.iterate n) (R.measurable.comp (T.symm.measurable.iterate n))]

/-- Lifting homoclinic membership from the base space `(L, ℓ)` to its Poisson suspension
`(Measure L, ℓ.poissonLaw)`. -/
theorem poissonAut_mem_gordinHomoclinic {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] {T_base R_base : L ≃ᵐ L}
    (hT_base : MeasurePreserving T_base ℓ ℓ) (hR_base : MeasurePreserving R_base ℓ ℓ)
    (h_hom : R_base ∈ GordinHomoclinic ℓ T_base hT_base) :
    poissonAut R_base hR_base ∈
      GordinHomoclinic ℓ.poissonLaw (poissonAut T_base hT_base)
        (measurePreserving_poissonAut T_base hT_base) := by
  rcases h_hom with ⟨hR', hconv⟩
  have hR_eq : hR' = hR_base := Subsingleton.elim _ _
  rw [hR_eq] at hconv
  let T := poissonAut T_base hT_base
  let R := poissonAut R_base hR_base
  let hT := measurePreserving_poissonAut T_base hT_base
  let hR := measurePreserving_poissonAut R_base hR_base
  refine ⟨hR, ?_⟩
  let U : ℕ → Lp ℂ 2 ℓ.poissonLaw →L[ℂ] Lp ℂ 2 ℓ.poissonLaw :=
    fun n ↦ koopmanL2CLM (conjEquiv T R n) (measurePreserving_conjEquiv hT hR n)
  have hU_eq : ∀ (n : ℕ) (f : Lp ℂ 2 ℓ.poissonLaw),
      (koopmanL2ZPow hT (hT.symm T) (comp_symm_ae_eq_id ℓ.poissonLaw T)
        (-(n : ℤ)) : Lp ℂ 2 ℓ.poissonLaw →L[ℂ] Lp ℂ 2 ℓ.poissonLaw)
        (koopmanL2CLM R hR ((koopmanL2CLM T hT ^ n) f)) = U n f :=
    fun n f ↦ (koopmanL2CLM_conjEquiv hT hR n f).symm
  change ∀ f : Lp ℂ 2 ℓ.poissonLaw, Tendsto (fun n : ℕ ↦
    (koopmanL2ZPow hT (hT.symm T) (comp_symm_ae_eq_id ℓ.poissonLaw T)
      (-(n : ℤ)) : Lp ℂ 2 ℓ.poissonLaw →L[ℂ] Lp ℂ 2 ℓ.poissonLaw)
      (koopmanL2CLM R hR ((koopmanL2CLM T hT ^ n) f))) atTop (𝓝 f)
  simp_rw [hU_eq]
  refine tendsto_of_dense_span_contraction U (fun n ↦ norm_koopmanL2CLM_le _ _)
    (Set.range (fun P : PoissonPartition L ℓ ↦ P.wick))
    (dense_span_poissonPartition_wick ℓ) ?_
  rintro _ ⟨P, rfl⟩
  let g : ℕ → L ≃ᵐ L := fun n ↦ conjEquiv T_base R_base n
  have hg_mp : ∀ n, MeasurePreserving (g n) ℓ ℓ :=
    fun n ↦ measurePreserving_conjEquiv hT_base hR_base n
  have hU_wick : ∀ n, U n P.wick = (P.preimage (hg_mp n)).wick := by
    intro n
    have hU_eq_n : U n P.wick = koopmanL2CLM (poissonAut (g n) (hg_mp n))
        (measurePreserving_poissonAut (g n) (hg_mp n)) P.wick := by
      apply Lp.ext
      filter_upwards
        [coeFn_koopmanL2 (conjEquiv T R n) (measurePreserving_conjEquiv hT hR n) P.wick,
          coeFn_koopmanL2 (poissonAut (g n) (hg_mp n))
            (measurePreserving_poissonAut (g n) (hg_mp n)) P.wick] with θ h1 h2
      rw [koopmanL2CLM_apply, koopmanL2CLM_apply, h1, h2, Function.comp_apply,
        Function.comp_apply, poissonAut_conjEquiv_eq]
    rw [hU_eq_n, koopmanL2CLM_poissonAut_wick]
  have hstep_tend : Tendsto (fun n ↦ (P.preimage (hg_mp n)).step) atTop (𝓝 P.step) := by
    have hstep_eq : ∀ n, (P.preimage (hg_mp n)).step =
        (koopmanL2ZPow hT_base (hT_base.symm T_base)
          (comp_symm_ae_eq_id ℓ T_base) (-(n : ℤ)) :
            Lp ℂ 2 ℓ →L[ℂ] Lp ℂ 2 ℓ)
          (koopmanL2CLM R_base hR_base ((koopmanL2CLM T_base hT_base ^ n) P.step)) := by
      intro n
      rw [← koopmanL2CLM_conjEquiv hT_base hR_base n P.step]
      exact (koopmanL2CLM_step_eq (g n) (hg_mp n) P).symm
    simp_rw [hstep_eq]
    exact hconv P.step
  have hinner_self : Tendsto
      (fun n ↦ ⟪(P.preimage (hg_mp n)).wick, (P.preimage (hg_mp n)).wick⟫_ℂ)
      atTop (𝓝 ⟪P.wick, P.wick⟫_ℂ) := by
    simp_rw [inner_poissonPartition_wick]
    exact (Complex.continuous_exp.tendsto _).comp (hstep_tend.inner hstep_tend)
  have hinner_cross : Tendsto
      (fun n ↦ ⟪(P.preimage (hg_mp n)).wick, P.wick⟫_ℂ)
      atTop (𝓝 ⟪P.wick, P.wick⟫_ℂ) := by
    simp_rw [inner_poissonPartition_wick]
    exact (Complex.continuous_exp.tendsto _).comp (hstep_tend.inner tendsto_const_nhds)
  have hnorm_sq : Tendsto (fun n ↦ ‖U n P.wick - P.wick‖ ^ 2) atTop (𝓝 0) := by
    have hrew : ∀ n, (‖U n P.wick - P.wick‖ ^ 2 : ℂ) =
        ⟪(P.preimage (hg_mp n)).wick, (P.preimage (hg_mp n)).wick⟫_ℂ -
        ⟪(P.preimage (hg_mp n)).wick, P.wick⟫_ℂ -
        starRingEnd ℂ ⟪(P.preimage (hg_mp n)).wick, P.wick⟫_ℂ +
        ⟪P.wick, P.wick⟫_ℂ := by
      intro n
      rw [hU_wick n]
      have hself : ⟪(P.preimage (hg_mp n)).wick - P.wick,
          (P.preimage (hg_mp n)).wick - P.wick⟫_ℂ =
          (‖(P.preimage (hg_mp n)).wick - P.wick‖ ^ 2 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        simp
      rw [← hself, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_conj_symm P.wick ((P.preimage (hg_mp n)).wick)]
      ring
    have hzero : ⟪P.wick, P.wick⟫_ℂ - ⟪P.wick, P.wick⟫_ℂ -
        starRingEnd ℂ ⟪P.wick, P.wick⟫_ℂ + ⟪P.wick, P.wick⟫_ℂ = 0 := by
      have hconj_self : starRingEnd ℂ ⟪P.wick, P.wick⟫_ℂ = ⟪P.wick, P.wick⟫_ℂ :=
        inner_conj_symm P.wick P.wick
      rw [hconj_self]
      ring
    have hc : Tendsto (fun n ↦ (‖U n P.wick - P.wick‖ ^ 2 : ℂ)) atTop (𝓝 0) := by
      simp_rw [hrew]
      rw [← hzero]
      exact ((hinner_self.sub hinner_cross).sub
        ((Complex.continuous_conj.tendsto _).comp hinner_cross)).add tendsto_const_nhds
    have hre : Tendsto (fun n ↦ (‖U n P.wick - P.wick‖ ^ 2 : ℂ).re) atTop (𝓝 (0 : ℂ).re) :=
      (Complex.continuous_re.tendsto 0).comp hc
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] using hre
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖U n P.wick - P.wick‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Strong operator convergence in the Gordin homoclinic group implies convergence to `0` of
`μ ((T^[n] ∘ R ∘ T.symm^[n]) ⁻¹' D ∆ D)` for every measurable set `D` on a probability space. -/
theorem tendsto_symmDiff_preimage_of_mem_gordinHomoclinic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T R : Ω ≃ᵐ Ω}
    (hT : MeasurePreserving T μ μ) (hR_hom : R ∈ GordinHomoclinic μ T hT)
    {D : Set Ω} (hD : MeasurableSet D) :
    Tendsto (fun n : ℕ ↦ μ (symmDiff ((T^[n] ∘ R ∘ T.symm^[n]) ⁻¹' D) D)) atTop (𝓝 0) := by
  obtain ⟨hR, hconv⟩ := hR_hom
  have hDfin : μ D ≠ ⊤ := measure_ne_top μ D
  let fD := indicatorConstLp 2 hD hDfin (1 : ℂ)
  have hconvD := hconv fD
  have hnorm_eq : ∀ n : ℕ,
      ‖(koopmanL2ZPow hT (hT.symm T) (comp_symm_ae_eq_id μ T)
        (-(n : ℤ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
          (koopmanL2CLM R hR ((koopmanL2CLM T hT ^ n) fD)) - fD‖ ^ 2 =
        (μ (symmDiff ((T^[n] ∘ R ∘ T.symm^[n]) ⁻¹' D) D)).toReal := by
    intro n
    rw [← koopmanL2CLM_conjEquiv hT hR n fD]
    let gn := conjEquiv T R n
    have hgn := measurePreserving_conjEquiv hT hR n
    have hpre_meas : MeasurableSet (gn ⁻¹' D) := gn.measurable hD
    have hsymm_meas : MeasurableSet (symmDiff (gn ⁻¹' D) D) := hpre_meas.symmDiff hD
    have hsymm_fin : μ (symmDiff (gn ⁻¹' D) D) ≠ ⊤ := measure_ne_top μ _
    have hae : ∀ᵐ x ∂μ,
        ‖((koopmanL2CLM gn hgn fD - fD : Lp ℂ 2 μ) : Ω → ℂ) x‖ =
          ‖((indicatorConstLp 2 hsymm_meas hsymm_fin (1 : ℂ) : Lp ℂ 2 μ) : Ω → ℂ) x‖ := by
      filter_upwards [Lp.coeFn_sub (koopmanL2CLM gn hgn fD) fD,
        coeFn_koopmanL2 gn hgn fD,
        hgn.quasiMeasurePreserving.ae_eq_comp
          (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hD) (hμs := hDfin) (c := (1 : ℂ))),
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hD) (hμs := hDfin) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hsymm_meas) (hμs := hsymm_fin)
          (c := (1 : ℂ))] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, koopmanL2CLM_apply, h2, h3, h4, h5]
      change ‖D.indicator (fun _ ↦ (1 : ℂ)) (gn x) - D.indicator (fun _ ↦ (1 : ℂ)) x‖ =
        ‖(symmDiff (gn ⁻¹' D) D).indicator (fun _ ↦ (1 : ℂ)) x‖
      by_cases hx1 : gn x ∈ D <;> by_cases hx2 : x ∈ D <;> simp [hx1, hx2, Set.mem_symmDiff]
    have hnorm : ‖koopmanL2CLM gn hgn fD - fD‖ =
        ‖indicatorConstLp 2 hsymm_meas hsymm_fin (1 : ℂ)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      exact le_antisymm
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hae.mono fun x hx ↦ hx.le))
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hae.mono fun x hx ↦ hx.symm.le))
    rw [hnorm, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      measureReal_def, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt ENNReal.toReal_nonneg]
    rfl
  rw [tendsto_iff_norm_sub_tendsto_zero] at hconvD
  have hsq : Tendsto (fun n : ℕ ↦ (μ (symmDiff ((T^[n] ∘ R ∘ T.symm^[n]) ⁻¹' D) D)).toReal)
      atTop (𝓝 0) := by
    simp_rw [← hnorm_eq]
    simpa using hconvD.pow 2
  have henn := ENNReal.tendsto_ofReal hsq
  simpa [ENNReal.ofReal_toReal (measure_ne_top μ _)] using henn

/-- Specialization of Poisson suspension homoclinic convergence to `(PhaseSpace, phaseVol)`. -/
theorem tendsto_poissonLaw_symmDiff_of_mixing
    (T_base : PhaseSpace ≃ᵐ PhaseSpace) (hT_base : MeasurePreserving T_base phaseVol phaseVol)
    (hmix : ∀ A B, MeasurableSet A → phaseVol A < ⊤ → MeasurableSet B → phaseVol B < ⊤ →
      Tendsto (fun n : ℕ ↦ phaseVol (T_base^[n] '' A ∩ B)) atTop (𝓝 0))
    (R_base : PhaseSpace ≃ᵐ PhaseSpace) (hR_base : MeasurePreserving R_base phaseVol phaseVol)
    (hsupp : phaseVol {x | R_base x ≠ x} < ⊤)
    {D : Set (Measure PhaseSpace)} (hD : MeasurableSet D) :
    let T := poissonAut T_base hT_base
    let R := poissonAut R_base hR_base
    Tendsto (fun n : ℕ ↦ phaseVol.poissonLaw (symmDiff ((T^[n] ∘ R ∘ T.symm^[n]) ⁻¹' D) D))
      atTop (𝓝 0) := by
  intro T R
  exact tendsto_symmDiff_preimage_of_mem_gordinHomoclinic
    (measurePreserving_poissonAut T_base hT_base)
    (poissonAut_mem_gordinHomoclinic hT_base hR_base
      (mem_gordinHomoclinic_of_mixing T_base hT_base hmix R_base hR_base hsupp))
    hD

end GordinHomoclinicGroup

end Papers.arxiv_2410_11787
