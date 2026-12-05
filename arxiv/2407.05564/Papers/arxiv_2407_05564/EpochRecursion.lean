module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2407_05564.ResolveExecution
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Epoch State Recursions and Martingale Toolkit for Algorithm 3

Constructs the trajectory-level epoch state accessors, discrete `Filtration.piLE` conditional
expectation toolkit, Lemma 6, exact martingales `martS` and
`martGamma`, nonnegative drift `driftGamma`, tracking inequalities (`tildeS`, `tildeGamma`), and a
general one-step `L²` martingale constructor (`sum_oneStep_martingale_sq`) for `arXiv:2407.05564`.

## Source correspondence

- Lemma 6 and tracking recursions: `arxiv.tex`.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Preorder MeasureTheory ProbabilityTheory

section DiscreteFiltrationAndOneStep

lemma measurableSet_iic_epochOutcome {N k : ℕ}
    (S : Set (Π _ : Iic k, EpochOutcome N)) : MeasurableSet S :=
  (Set.to_countable S).measurableSet

lemma measurable_frestrictLe_piLE {N : ℕ} (k : ℕ) :
    @Measurable (EpochTraj N) (Π _ : Iic k, EpochOutcome N)
      (Filtration.piLE k) inferInstance (frestrictLe k) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact comap_measurable _

lemma stronglyMeasurable_comp_frestrictLe {N : ℕ} {E : Type*} [TopologicalSpace E]
    (k : ℕ) (g : (Π _ : Iic k, EpochOutcome N) → E) :
    StronglyMeasurable[Filtration.piLE k]
      (g ∘ frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) k) :=
  (StronglyMeasurable.of_discrete (f := g)).comp_measurable (measurable_frestrictLe_piLE k)

private def trajPair {N : ℕ} (k : ℕ) (ω : EpochTraj N) :
    (Π _ : Iic k, EpochOutcome N) × EpochOutcome N :=
  (frestrictLe k ω, ω (k + 1))

private lemma measurable_trajPair {N : ℕ} (k : ℕ) :
    Measurable (trajPair (N := N) k) :=
  (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))

private lemma map_trajPair_eq_compProd {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ) :
    (resolveMeasure model K T C₀ τ₀).map (trajPair k) =
      (resolveMeasure model K T C₀ τ₀).map (frestrictLe k) ⊗ₘ
        resolveKernel model K T C₀ τ₀ k := by
  rw [resolveMeasure_def]
  exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure).symm

lemma cond_oneStep_integrable {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ)
    (F : (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ)
    (hF_int : ∀ h, Integrable (F h) (resolveKernel model K T C₀ τ₀ k h))
    (hF_norm : Integrable
      (fun h ↦ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h))
      ((resolveMeasure model K T C₀ τ₀).map (frestrictLe k))) :
    Integrable (fun ω ↦ F (frestrictLe k ω) (ω (k + 1)))
      (resolveMeasure model K T C₀ τ₀) := by
  let G : (Π _ : Iic k, EpochOutcome N) × EpochOutcome N → ℝ := fun z ↦ F z.1 z.2
  have hG : Integrable G ((resolveMeasure model K T C₀ τ₀).map (trajPair k)) := by
    rw [map_trajPair_eq_compProd,
      Measure.integrable_compProd_iff StronglyMeasurable.of_discrete.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall hF_int, hF_norm⟩
  exact (integrable_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable
    (measurable_trajPair k).aemeasurable).mp hG

lemma cond_oneStep_integrable_of_bound {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ)
    (F : (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ)
    (hF_int : ∀ h, Integrable (F h) (resolveKernel model K T C₀ τ₀ k h))
    (C : ℝ) (hC : ∀ h, ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) ≤ C) :
    Integrable (fun ω ↦ F (frestrictLe k ω) (ω (k + 1)))
      (resolveMeasure model K T C₀ τ₀) := by
  refine cond_oneStep_integrable model K T C₀ τ₀ k F hF_int ?_
  refine (integrable_const C).mono' StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards with h
  have hnn : 0 ≤ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  exact hC h

lemma cond_oneStep_setIntegral {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ)
    (F : (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ)
    (hF_int : ∀ h, Integrable (F h) (resolveKernel model K T C₀ τ₀ k h))
    (hF_norm : Integrable
      (fun h ↦ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h))
      ((resolveMeasure model K T C₀ τ₀).map (frestrictLe k)))
    (S : Set (Π _ : Iic k, EpochOutcome N)) :
    ∫ ω in frestrictLe k ⁻¹' S, F (frestrictLe k ω) (ω (k + 1))
        ∂(resolveMeasure model K T C₀ τ₀) =
      ∫ h in S, (∫ e, F h e ∂(resolveKernel model K T C₀ τ₀ k h))
        ∂((resolveMeasure model K T C₀ τ₀).map (frestrictLe k)) := by
  let G : (Π _ : Iic k, EpochOutcome N) × EpochOutcome N → ℝ := fun z ↦ F z.1 z.2
  have hpre : frestrictLe k ⁻¹' S = trajPair k ⁻¹' (S ×ˢ Set.univ) := by
    ext ω; simp [trajPair]
  have hPair_int : Integrable G
      ((resolveMeasure model K T C₀ τ₀).map (frestrictLe k) ⊗ₘ
        resolveKernel model K T C₀ τ₀ k) :=
    (Measure.integrable_compProd_iff
      StronglyMeasurable.of_discrete.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hF_int, hF_norm⟩
  have hmap := setIntegral_map (μ := resolveMeasure model K T C₀ τ₀)
    ((measurableSet_iic_epochOutcome S).prod MeasurableSet.univ)
    StronglyMeasurable.of_discrete.aestronglyMeasurable
    (measurable_trajPair k).aemeasurable (f := G)
  rw [hpre]
  change ∫ ω in trajPair k ⁻¹' (S ×ˢ Set.univ), G (trajPair k ω)
      ∂(resolveMeasure model K T C₀ τ₀) = _
  rw [← hmap, map_trajPair_eq_compProd,
    Measure.setIntegral_compProd (measurableSet_iic_epochOutcome S) MeasurableSet.univ
      hPair_int.integrableOn]
  simp only [G, Measure.restrict_univ]

lemma cond_oneStep_integral {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ)
    (F : (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ)
    (hF_int : ∀ h, Integrable (F h) (resolveKernel model K T C₀ τ₀ k h))
    (hF_norm : Integrable
      (fun h ↦ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h))
      ((resolveMeasure model K T C₀ τ₀).map (frestrictLe k))) :
    ∫ ω, F (frestrictLe k ω) (ω (k + 1)) ∂(resolveMeasure model K T C₀ τ₀) =
      ∫ h, (∫ e, F h e ∂(resolveKernel model K T C₀ τ₀ k h))
        ∂((resolveMeasure model K T C₀ τ₀).map (frestrictLe k)) := by
  have h := cond_oneStep_setIntegral model K T C₀ τ₀ k F hF_int hF_norm Set.univ
  simpa only [Set.preimage_univ, Measure.restrict_univ] using h

lemma condExp_oneStep {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ)
    (F : (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ)
    (hF_int : ∀ h, Integrable (F h) (resolveKernel model K T C₀ τ₀ k h))
    (hF_norm : Integrable
      (fun h ↦ ∫ e, ‖F h e‖ ∂(resolveKernel model K T C₀ τ₀ k h))
      ((resolveMeasure model K T C₀ τ₀).map (frestrictLe k))) :
    (resolveMeasure model K T C₀ τ₀)[
      fun ω ↦ F (frestrictLe k ω) (ω (k + 1)) | Filtration.piLE k] =ᵐ[
        resolveMeasure model K T C₀ τ₀]
      fun ω ↦ ∫ e, F (frestrictLe k ω) e
        ∂(resolveKernel model K T C₀ τ₀ k (frestrictLe k ω)) := by
  set P := resolveMeasure model K T C₀ τ₀
  set g : (Π _ : Iic k, EpochOutcome N) → ℝ :=
    fun h ↦ ∫ e, F h e ∂(resolveKernel model K T C₀ τ₀ k h)
  have hg_int_map : Integrable g (P.map (frestrictLe k)) := by
    refine hF_norm.mono' StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with h
    rw [Real.norm_eq_abs]
    exact (abs_integral_le_integral_abs).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun e ↦ (Real.norm_eq_abs _).symm))
  have hg_int : Integrable (g ∘ frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) k) P :=
    (integrable_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable
      (measurable_frestrictLe k).aemeasurable).mp hg_int_map
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le k)
    (cond_oneStep_integrable model K T C₀ τ₀ k F hF_int hF_norm)
    (fun _ _ _ ↦ hg_int.integrableOn) ?_
    (stronglyMeasurable_comp_frestrictLe k g).aestronglyMeasurable).symm
  intro s hs _
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  obtain ⟨S, _, rfl⟩ := hs
  change ∫ ω in frestrictLe k ⁻¹' S, g (frestrictLe k ω) ∂P = _
  rw [← setIntegral_map (measurableSet_iic_epochOutcome S)
      StronglyMeasurable.of_discrete.aestronglyMeasurable (measurable_frestrictLe k).aemeasurable,
    cond_oneStep_setIntegral model K T C₀ τ₀ k F hF_int hF_norm S]

lemma resolveKernel_integral_eq_tsum {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) {τ₀ k : ℕ} (hk : k < τ₀)
    (h : Π _ : Iic k, EpochOutcome N) (f : EpochOutcome N → ℝ)
    (hsum : Summable fun SL : Finset (Fin N) × List (Fin N) ↦
      ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
        (epochXHist_bounds model K T C₀ τ₀ k h)
        (epochXHist_sum_le model K T C₀ τ₀ k h)) SL).toReal * |f ⟨SL.1, SL.2⟩|) :
    Integrable f (resolveKernel model K T C₀ τ₀ k h) ∧
      ∫ e, f e ∂(resolveKernel model K T C₀ τ₀ k h) =
        ∑' SL : Finset (Fin N) × List (Fin N),
          ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
            (epochXHist_bounds model K T C₀ τ₀ k h)
            (epochXHist_sum_le model K T C₀ τ₀ k h)) SL).toReal * f ⟨SL.1, SL.2⟩ := by
  let eqv : EpochOutcome N ≃ Finset (Fin N) × List (Fin N) :=
    { toFun := fun e ↦ (e.assortment, e.purchases)
      invFun := fun SL ↦ ⟨SL.1, SL.2⟩
      left_inv := fun e ↦ by cases e; rfl
      right_inv := fun SL ↦ by cases SL; rfl }
  set p := resolveStepPMF model K T C₀ τ₀ k h
  have hsum_e : Summable fun e : EpochOutcome N ↦ (p e).toReal * ‖f e‖ := by
    rw [← eqv.symm.summable_iff]
    refine hsum.congr fun SL ↦ ?_
    change ((sampleEpochPMF model K (epochXHist model K T C₀ τ₀ k h)
        (epochXHist_bounds model K T C₀ τ₀ k h)
        (epochXHist_sum_le model K T C₀ τ₀ k h)) SL).toReal * |f ⟨SL.1, SL.2⟩| =
      (p ⟨SL.1, SL.2⟩).toReal * ‖f ⟨SL.1, SL.2⟩‖
    rw [resolveStepPMF_toReal_lt model K T C₀ τ₀ hk h ⟨SL.1, SL.2⟩, Real.norm_eq_abs]
  have hp_meas : p.toMeasure = Measure.sum fun e : EpochOutcome N ↦ p e • Measure.dirac e := by
    have hsm := (Measure.sum_smul_dirac p.toMeasure).symm
    refine hsm.trans ?_
    congr 1; funext e
    rw [PMF.toMeasure_apply_singleton p e (MeasurableSet.singleton e)]
  have hInt : Integrable f (resolveKernel model K T C₀ τ₀ k h) := by
    rw [resolveKernel_apply]
    change Integrable f p.toMeasure
    rw [hp_meas]
    exact integrable_sum_dirac (fun e ↦ p.apply_ne_top e) hsum_e
  refine ⟨hInt, ?_⟩
  rw [resolveKernel_apply]
  change ∫ e, f e ∂p.toMeasure = _
  rw [PMF.integral_eq_tsum p f (by rwa [← resolveKernel_apply])]
  simp_rw [smul_eq_mul]
  rw [← eqv.symm.tsum_eq]
  refine tsum_congr fun SL ↦ ?_
  simp only [eqv, Equiv.coe_fn_symm_mk, p, resolveStepPMF_toReal_lt model K T C₀ τ₀ hk h]

end DiscreteFiltrationAndOneStep

section EpochStateAndLemma6

/-- Trajectory-level remaining time horizon `t_k` at the start of step `k`. -/
def tRem {N : ℕ} (T k : ℕ) (ω : EpochTraj N) : ℤ := tRemHist T k (frestrictLe k ω)

lemma tRem_def {N : ℕ} (T k : ℕ) (ω : EpochTraj N) :
    tRem T k ω = tRemHist T k (frestrictLe k ω) := by rfl

@[simp]
lemma tRem_zero {N : ℕ} (T : ℕ) (ω : EpochTraj N) : tRem T 0 ω = (T : ℤ) := by
  rw [tRem_def, tRemHist_zero]

lemma tRem_succ {N : ℕ} (T k : ℕ) (ω : EpochTraj N) :
    tRem T (k + 1) ω = tRem T k ω - (epochLength (ω (k + 1)).purchases : ℤ) := by
  rw [tRem_def, tRemHist_succ]
  have hsub : frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ
      (frestrictLe (k + 1) ω) = frestrictLe k ω := rfl
  rw [hsub, ← tRem_def]; rfl

/-- Trajectory-level remaining resource inventory `C_{k, j}` at the start of step `k`. -/
def cRem {N M : ℕ} (model : MNLAssortmentModel N M) (C₀ : Fin M → ℝ)
    (k : ℕ) (ω : EpochTraj N) (j : Fin M) : ℝ :=
  cRemHist model C₀ k (frestrictLe k ω) j

lemma cRem_def {N M : ℕ} (model : MNLAssortmentModel N M) (C₀ : Fin M → ℝ)
    (k : ℕ) (ω : EpochTraj N) (j : Fin M) :
    cRem model C₀ k ω j = cRemHist model C₀ k (frestrictLe k ω) j := by rfl

@[simp]
lemma cRem_zero {N M : ℕ} (model : MNLAssortmentModel N M) (C₀ : Fin M → ℝ)
    (ω : EpochTraj N) (j : Fin M) : cRem model C₀ 0 ω j = C₀ j := by
  rw [cRem_def, cRemHist_zero]

lemma cRem_succ {N M : ℕ} (model : MNLAssortmentModel N M) (C₀ : Fin M → ℝ)
    (k : ℕ) (ω : EpochTraj N) (j : Fin M) :
    cRem model C₀ (k + 1) ω j =
      cRem model C₀ k ω j -
        ∑ i : Fin N, model.A i j * (epochItemCount (ω (k + 1)).purchases i : ℝ) := by
  rw [cRem_def, cRemHist_succ]
  have hsub : frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.le_succ
      (frestrictLe (k + 1) ω) = frestrictLe k ω := rfl
  rw [hsub, ← cRem_def]; rfl

/-- Trajectory-level normalized inventory `γ^{τ₀ - k}` at the start of step `k`. -/
noncomputable def epochGamma {N M : ℕ} (model : MNLAssortmentModel N M)
    (T : ℕ) (C₀ : Fin M → ℝ) (k : ℕ) (ω : EpochTraj N) (j : Fin M) : ℝ :=
  epochGammaHist model T C₀ k (frestrictLe k ω) j

lemma epochGamma_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (T : ℕ) (C₀ : Fin M → ℝ) (k : ℕ) (ω : EpochTraj N) (j : Fin M) :
    epochGamma model T C₀ k ω j = epochGammaHist model T C₀ k (frestrictLe k ω) j := by rfl

/-- Trajectory-level normalized remaining epoch budget `s^{τ₀ - k}` at the start of step `k`. -/
noncomputable def epochS {N : ℕ} (T τ₀ k : ℕ) (ω : EpochTraj N) : ℝ :=
  epochSHist T τ₀ k (frestrictLe k ω)

lemma epochS_def {N : ℕ} (T τ₀ k : ℕ) (ω : EpochTraj N) :
    epochS T τ₀ k ω = epochSHist T τ₀ k (frestrictLe k ω) := by rfl

/-- Trajectory-level re-solved LP solution `x^{τ₀ - k}` at the start of step `k`. -/
noncomputable def epochX {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ) (ω : EpochTraj N) : Fin N → ℝ :=
  epochXHist model K T C₀ τ₀ k (frestrictLe k ω)

lemma epochX_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ) (ω : EpochTraj N) :
    epochX model K T C₀ τ₀ k ω = epochXHist model K T C₀ τ₀ k (frestrictLe k ω) := by rfl

/-- Pair `(S, L)` realized during epoch step `k` (`ω (k + 1)`). -/
def epochOutcomeSL {N : ℕ} (k : ℕ) (ω : EpochTraj N) : Finset (Fin N) × List (Fin N) :=
  ((ω (k + 1)).assortment, (ω (k + 1)).purchases)

lemma epochOutcomeSL_def {N : ℕ} (k : ℕ) (ω : EpochTraj N) :
    epochOutcomeSL k ω = ((ω (k + 1)).assortment, (ω (k + 1)).purchases) := by rfl

/-- Centered numerator `∑_i A_{ij} Δ(i) - min(γ_j, A₀ B₀ K) Δ` for `γ`-recursion. -/
def epochResNum {N M : ℕ} (model : MNLAssortmentModel N M) (A₀ B₀ : ℝ) (K : ℕ)
    (γ : Fin M → ℝ) (x : Fin N → ℝ) (SL : Finset (Fin N) × List (Fin N)) (j : Fin M) : ℝ :=
  (∑ i : Fin N, model.A i j * epochDelta model x SL i) -
    min (γ j) (A₀ * B₀ * (K : ℝ)) * epochDeltaSum model x SL

lemma epochResNum_def {N M : ℕ} (model : MNLAssortmentModel N M) (A₀ B₀ : ℝ) (K : ℕ)
    (γ : Fin M → ℝ) (x : Fin N → ℝ) (SL : Finset (Fin N) × List (Fin N)) (j : Fin M) :
    epochResNum model A₀ B₀ K γ x SL j =
      (∑ i : Fin N, model.A i j * epochDelta model x SL i) -
        min (γ j) (A₀ * B₀ * (K : ℝ)) * epochDeltaSum model x SL := by rfl

/-- Lemma 6: single-epoch lower-bound recursions for
`s^{τ₀ - (k + 1)}` and `γ^{τ₀ - (k + 1)}_j`. -/
theorem lem_recursion_gamma_s {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) {A₀ B₀ : ℝ}
    (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀)
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (hB₀ : ∀ i, model.v i ≤ B₀)
    {k : ℕ} {ω : EpochTraj N} (hk : k + 1 < τ₀)
    (htk : 0 < tRemHist T k (frestrictLe k ω))
    (hck : ∀ j, 0 ≤ cRemHist model C₀ k (frestrictLe k ω) j)
    (hs_ge : 1 ≤ epochSHist T τ₀ k (frestrictLe k ω))
    (htk1 : 0 < tRemHist T (k + 1) (frestrictLe (k + 1) ω)) :
    epochS T τ₀ (k + 1) ω ≥
      epochS T τ₀ k ω -
        epochDeltaSum model (epochX model K T C₀ τ₀ k ω) (epochOutcomeSL k ω) /
          ((τ₀ - k - 1 : ℕ) : ℝ) ∧
    ∀ j : Fin M,
      epochGamma model T C₀ (k + 1) ω j ≥
        epochGamma model T C₀ k ω j -
          epochResNum model A₀ B₀ K (epochGamma model T C₀ k ω)
            (epochX model K T C₀ τ₀ k ω) (epochOutcomeSL k ω) j /
            (tRemHist T (k + 1) (frestrictLe (k + 1) ω) : ℝ) := by
  have hk_lt : k < τ₀ := Nat.lt_of_succ_lt hk
  set h := frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) k ω
  set h1 := frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) (k + 1) ω
  set γk := epochGamma model T C₀ k ω
  set sk := epochS T τ₀ k ω
  set xk := epochX model K T C₀ τ₀ k ω
  set SL := epochOutcomeSL k ω
  have hγk_nn : ∀ j, 0 ≤ γk j := fun j ↦ by
    change 0 ≤ epochGammaHist model T C₀ k h j
    rw [epochGammaHist_def, ite_eq_left_iff.mpr (fun hn ↦ absurd htk hn)]
    exact div_nonneg (hck j) (by exact_mod_cast htk.le)
  have hopt : IsPsiOptimal model K γk sk xk := by
    change IsPsiOptimal model K (epochGammaHist model T C₀ k h)
      (epochSHist T τ₀ k h) (epochXHist model K T C₀ τ₀ k h)
    rw [epochXHist_def]
    exact solvePsiLP_isPsiOptimal model K hγk_nn hs_ge
  have hfeas : PsiFeasible model K γk sk xk := (isPsiOptimal_iff _ _ _ _ _).mp hopt |>.1
  have hfl : FluidFeasible model K γk xk := (psiFeasible_iff _ _ _ _ _).mp hfeas |>.1
  have hden_le : mnlDenom model xk ≤ sk := (psiFeasible_iff _ _ _ _ _).mp hfeas |>.2
  have hx01 : ∀ i, 0 ≤ xk i ∧ xk i ≤ 1 := ((fluidFeasible_iff _ _ _ _).mp hfl).1
  have hxK : ∑ i : Fin N, xk i ≤ (K : ℝ) := ((fluidFeasible_iff _ _ _ _).mp hfl).2.1
  have hres_le : ∀ j, fluidResourceUse model xk j ≤ γk j :=
    ((fluidFeasible_iff _ _ _ _).mp hfl).2.2
  have ht_eq : (tRem T k ω : ℝ) =
      (tRem T (k + 1) ω : ℝ) + (epochLength SL.2 : ℝ) := by
    have hsucc := tRem_succ T k ω
    have hsl : SL.2 = (ω (k + 1)).purchases := rfl
    rw [hsl]
    exact_mod_cast (by linarith : (tRem T k ω : ℤ) =
      tRem T (k + 1) ω + (epochLength (ω (k + 1)).purchases : ℤ))
  have hΔ_eq : epochDeltaSum model xk SL = (epochLength SL.2 : ℝ) - mnlDenom model xk :=
    epochDeltaSum_eq_epochLength_sub_mnlDenom model xk SL
  refine ⟨?_, fun j ↦ ?_⟩
  · have hd' : 0 < ((τ₀ - k - 1 : ℕ) : ℝ) := by
      have : 0 < τ₀ - k - 1 := by omega
      exact_mod_cast this
    have hd_sub : τ₀ - (k + 1) = τ₀ - k - 1 := by omega
    have hd_succ : ((τ₀ - k : ℕ) : ℝ) = ((τ₀ - k - 1 : ℕ) : ℝ) + 1 := by
      have : τ₀ - k = (τ₀ - k - 1) + 1 := by omega
      rw [this]; push_cast; ring
    have hsk_eq : sk = (tRem T k ω : ℝ) / ((τ₀ - k : ℕ) : ℝ) := by
      change epochSHist T τ₀ k h = _
      rw [epochSHist_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hk_lt hn), tRem_def]
    have hsk1_eq : epochS T τ₀ (k + 1) ω =
        (tRem T (k + 1) ω : ℝ) / ((τ₀ - k - 1 : ℕ) : ℝ) := by
      change epochSHist T τ₀ (k + 1) h1 = _
      rw [epochSHist_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hk hn), hd_sub, tRem_def]
    have htk_eq : (tRem T k ω : ℝ) = sk * ((τ₀ - k : ℕ) : ℝ) := by
      rw [hsk_eq, div_mul_cancel₀ _ (by linarith)]
    rw [hd_succ] at htk_eq
    rw [hsk1_eq, ge_iff_le, sub_le_iff_le_add, ← add_div, le_div_iff₀ hd']
    linarith [ht_eq, hΔ_eq, htk_eq, hden_le]
  · have htk_pos : (0 : ℝ) < (tRem T k ω : ℝ) := by exact_mod_cast htk
    have htk1_pos : (0 : ℝ) < (tRem T (k + 1) ω : ℝ) := by exact_mod_cast htk1
    have hγk_eq : γk j = cRem model C₀ k ω j / (tRem T k ω : ℝ) := by
      change epochGammaHist model T C₀ k h j = _
      rw [epochGammaHist_def, ite_eq_left_iff.mpr (fun hn ↦ absurd htk hn), cRem_def, tRem_def]
    have hγk1_eq : epochGamma model T C₀ (k + 1) ω j =
        cRem model C₀ (k + 1) ω j / (tRem T (k + 1) ω : ℝ) := by
      change epochGammaHist model T C₀ (k + 1) h1 j = _
      rw [epochGammaHist_def, ite_eq_left_iff.mpr (fun hn ↦ absurd htk1 hn), cRem_def, tRem_def]
    have hck_eq : cRem model C₀ k ω j = γk j * (tRem T k ω : ℝ) := by
      rw [hγk_eq, div_mul_cancel₀ _ htk_pos.ne']
    have hck1_eq : cRem model C₀ (k + 1) ω j =
        cRem model C₀ k ω j -
          ∑ i : Fin N, model.A i j * (epochItemCount SL.2 i : ℝ) :=
      cRem_succ model C₀ k ω j
    have hitem_sum : ∑ i : Fin N, model.A i j * (epochItemCount SL.2 i : ℝ) =
        (∑ i : Fin N, model.A i j * (model.v i * xk i)) +
          ∑ i : Fin N, model.A i j * epochDelta model xk SL i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [epochDelta_def]; ring
    change epochGamma model T C₀ (k + 1) ω j ≥
      γk j - epochResNum model A₀ B₀ K γk xk SL j / (tRem T (k + 1) ω : ℝ)
    rw [hγk1_eq, ge_iff_le, sub_le_iff_le_add, ← add_div, le_div_iff₀ htk1_pos]
    rw [hck1_eq, hck_eq, ht_eq]
    by_cases hcmp : γk j ≤ A₀ * B₀ * (K : ℝ)
    · have hmin : min (γk j) (A₀ * B₀ * (K : ℝ)) = γk j := min_eq_left hcmp
      rw [epochResNum_def, hmin]
      have hden_pos : 0 < mnlDenom model xk := mnlDenom_pos model fun i ↦ (hx01 i).1
      have hfl_lin : ∑ i : Fin N, model.A i j * (model.v i * xk i) ≤
          γk j * mnlDenom model xk := by
        have hr := hres_le j
        rw [fluidResourceUse_apply] at hr
        simp only [fluidPurchaseProb_apply, mul_div_assoc', ← Finset.sum_div] at hr
        rw [div_le_iff₀ hden_pos] at hr
        simpa only [mul_assoc] using hr
      rw [hitem_sum, hΔ_eq]
      linarith
    · have hge : A₀ * B₀ * (K : ℝ) ≤ γk j := le_of_not_ge hcmp
      have hmin : min (γk j) (A₀ * B₀ * (K : ℝ)) = A₀ * B₀ * (K : ℝ) := min_eq_right hge
      rw [epochResNum_def, hmin]
      have hm_nn : (0 : ℝ) ≤ (epochLength SL.2 : ℝ) := Nat.cast_nonneg _
      have hm_ge : (A₀ * B₀ * (K : ℝ)) * (epochLength SL.2 : ℝ) ≤
          γk j * (epochLength SL.2 : ℝ) :=
        mul_le_mul_of_nonneg_right hge hm_nn
      have hlen_sum : (epochLength SL.2 : ℝ) =
          1 + (∑ i : Fin N, model.v i * xk i) + epochDeltaSum model xk SL := by
        rw [hΔ_eq, mnlDenom_def]; ring
      have hABK_nn : 0 ≤ A₀ * B₀ * (K : ℝ) := by positivity
      have hvx_nn : 0 ≤ ∑ i : Fin N, model.v i * xk i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (model.v_pos i).le (hx01 i).1
      have hAB_sum : ∑ i : Fin N, model.A i j * (model.v i * xk i) ≤ A₀ * B₀ * (K : ℝ) := by
        calc ∑ i : Fin N, model.A i j * (model.v i * xk i)
            ≤ ∑ i : Fin N, (A₀ * B₀) * xk i := Finset.sum_le_sum fun i _ ↦ by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hA₀ i j) (hB₀ i) (model.v_pos i).le hA₀_nn) (hx01 i).1
          _ = A₀ * B₀ * ∑ i : Fin N, xk i := by rw [← Finset.mul_sum]
          _ ≤ A₀ * B₀ * (K : ℝ) := mul_le_mul_of_nonneg_left hxK (mul_nonneg hA₀_nn hB₀_nn)
      have hprod_nn : 0 ≤ (A₀ * B₀ * (K : ℝ)) * ∑ i : Fin N, model.v i * xk i :=
        mul_nonneg hABK_nn hvx_nn
      rw [hlen_sum] at hm_ge
      rw [hitem_sum]
      nlinarith

end EpochStateAndLemma6

section ActivePrefixMartingalesAndTracking

/-- Prefix condition ensuring step `k` lies strictly before `τ₀` with positive remaining horizon,
nonnegative remaining inventory, and normalized epoch budget `s_k ≥ 1`. -/
def ActivePrefix {N M : ℕ} (model : MNLAssortmentModel N M) (_K T : ℕ) (C₀ : Fin M → ℝ)
    (τ₀ k : ℕ) (h : Π _ : Iic k, EpochOutcome N) : Prop :=
  k + 1 < τ₀ ∧ 0 < tRemHist T k h ∧ (∀ j, 0 ≤ cRemHist model C₀ k h j) ∧
    1 ≤ epochSHist T τ₀ k h

lemma activePrefix_iff {N M : ℕ} (model : MNLAssortmentModel N M) (K T : ℕ)
    (C₀ : Fin M → ℝ) (τ₀ k : ℕ) (h : Π _ : Iic k, EpochOutcome N) :
    ActivePrefix model K T C₀ τ₀ k h ↔
      k + 1 < τ₀ ∧ 0 < tRemHist T k h ∧ (∀ j, 0 ≤ cRemHist model C₀ k h j) ∧
        1 ≤ epochSHist T τ₀ k h := by rfl

noncomputable instance instDecidablePredActivePrefix {N M : ℕ}
    (model : MNLAssortmentModel N M) (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ) :
    DecidablePred (ActivePrefix model K T C₀ τ₀ k) :=
  Classical.decPred _

lemma ActivePrefix.lt_tau0 {N M : ℕ} {model : MNLAssortmentModel N M}
    {K T : ℕ} {C₀ : Fin M → ℝ} {τ₀ k : ℕ} {h : Π _ : Iic k, EpochOutcome N}
    (ha : ActivePrefix model K T C₀ τ₀ k h) : k + 1 < τ₀ := ha.1

lemma ActivePrefix.k_lt_tau0 {N M : ℕ} {model : MNLAssortmentModel N M}
    {K T : ℕ} {C₀ : Fin M → ℝ} {τ₀ k : ℕ} {h : Π _ : Iic k, EpochOutcome N}
    (ha : ActivePrefix model K T C₀ τ₀ k h) : k < τ₀ := Nat.lt_of_succ_lt ha.1

lemma ActivePrefix.tRemHist_ge_real {N M : ℕ} {model : MNLAssortmentModel N M}
    {K T : ℕ} {C₀ : Fin M → ℝ} {τ₀ k : ℕ} {h : Π _ : Iic k, EpochOutcome N}
    (ha : ActivePrefix model K T C₀ τ₀ k h) :
    ((τ₀ - k : ℕ) : ℝ) ≤ (tRemHist T k h : ℝ) := by
  have hs := ha.2.2.2
  rw [epochSHist_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ha.k_lt_tau0 hn)] at hs
  have hd : (0 : ℝ) < ((τ₀ - k : ℕ) : ℝ) := by
    have : 0 < τ₀ - k := by have := ha.1; omega
    exact_mod_cast this
  exact (one_le_div hd).mp hs

lemma ActivePrefix.tRemHist_ge {N M : ℕ} {model : MNLAssortmentModel N M}
    {K T : ℕ} {C₀ : Fin M → ℝ} {τ₀ k : ℕ} {h : Π _ : Iic k, EpochOutcome N}
    (ha : ActivePrefix model K T C₀ τ₀ k h) :
    ((τ₀ - k : ℕ) : ℤ) ≤ tRemHist T k h := by
  exact_mod_cast ha.tRemHist_ge_real

lemma ActivePrefix.epochGammaHist_nonneg {N M : ℕ} {model : MNLAssortmentModel N M}
    {K T : ℕ} {C₀ : Fin M → ℝ} {τ₀ k : ℕ} {h : Π _ : Iic k, EpochOutcome N}
    (ha : ActivePrefix model K T C₀ τ₀ k h) (j : Fin M) :
    0 ≤ epochGammaHist model T C₀ k h j := by
  rw [epochGammaHist_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ha.2.1 hn)]
  exact div_nonneg (ha.2.2.1 j) (by exact_mod_cast ha.2.1.le)

lemma ActivePrefix.isPsiOptimal {N M : ℕ} {model : MNLAssortmentModel N M}
    {K T : ℕ} {C₀ : Fin M → ℝ} {τ₀ k : ℕ} {h : Π _ : Iic k, EpochOutcome N}
    (ha : ActivePrefix model K T C₀ τ₀ k h) :
    IsPsiOptimal model K (epochGammaHist model T C₀ k h) (epochSHist T τ₀ k h)
      (epochXHist model K T C₀ τ₀ k h) := by
  rw [epochXHist_def]
  exact solvePsiLP_isPsiOptimal model K ha.epochGammaHist_nonneg ha.2.2.2

/-- Martingale difference increment for `s` at step `k`. -/
noncomputable def martDeltaS {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ) (ω : EpochTraj N) : ℝ :=
  let h := frestrictLe k ω
  if ActivePrefix model K T C₀ τ₀ k h then
    epochDeltaSum model (epochXHist model K T C₀ τ₀ k h) (epochOutcomeSL k ω) /
      ((τ₀ - k - 1 : ℕ) : ℝ)
  else 0

lemma martDeltaS_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ k : ℕ) (ω : EpochTraj N) :
    martDeltaS model K T C₀ τ₀ k ω =
      let h := frestrictLe k ω
      if ActivePrefix model K T C₀ τ₀ k h then
        epochDeltaSum model (epochXHist model K T C₀ τ₀ k h) (epochOutcomeSL k ω) /
          ((τ₀ - k - 1 : ℕ) : ℝ)
      else 0 := by rfl

/-- Cumulative centered `s`-deviation martingale `∑_{k < m} martDeltaS k`. -/
noncomputable def martS {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ m : ℕ) (ω : EpochTraj N) : ℝ :=
  ∑ k ∈ Finset.range m, martDeltaS model K T C₀ τ₀ k ω

lemma martS_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ m : ℕ) (ω : EpochTraj N) :
    martS model K T C₀ τ₀ m ω = ∑ k ∈ Finset.range m, martDeltaS model K T C₀ τ₀ k ω := by rfl

@[simp]
lemma martS_zero {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (ω : EpochTraj N) :
    martS model K T C₀ τ₀ 0 ω = 0 := by simp [martS_def]

lemma martS_succ {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ m : ℕ) (ω : EpochTraj N) :
    martS model K T C₀ τ₀ (m + 1) ω =
      martS model K T C₀ τ₀ m ω + martDeltaS model K T C₀ τ₀ m ω := by
  simp [martS_def, Finset.sum_range_succ]

/-- Lower-bounding martingale surrogate `s̃` for `epochS`. -/
noncomputable def tildeS {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (xF : Fin N → ℝ) (m : ℕ) (ω : EpochTraj N) : ℝ :=
  mnlDenom model xF - martS model K T C₀ τ₀ m ω

lemma tildeS_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (xF : Fin N → ℝ) (m : ℕ) (ω : EpochTraj N) :
    tildeS model K T C₀ τ₀ xF m ω = mnlDenom model xF - martS model K T C₀ τ₀ m ω := by rfl

/-- Martingale difference increment for `γ_j` at step `k` (normalized by `t_k`). -/
noncomputable def martDeltaGamma {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (k : ℕ) (j : Fin M)
    (ω : EpochTraj N) : ℝ :=
  let h := frestrictLe k ω
  if ActivePrefix model K T C₀ τ₀ k h then
    epochResNum model A₀ B₀ K (epochGammaHist model T C₀ k h)
      (epochXHist model K T C₀ τ₀ k h) (epochOutcomeSL k ω) j / (tRemHist T k h : ℝ)
  else 0

lemma martDeltaGamma_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (k : ℕ) (j : Fin M)
    (ω : EpochTraj N) :
    martDeltaGamma model K T C₀ τ₀ A₀ B₀ k j ω =
      let h := frestrictLe k ω
      if ActivePrefix model K T C₀ τ₀ k h then
        epochResNum model A₀ B₀ K (epochGammaHist model T C₀ k h)
          (epochXHist model K T C₀ τ₀ k h) (epochOutcomeSL k ω) j / (tRemHist T k h : ℝ)
      else 0 := by rfl

/-- Cumulative centered `γ_j`-deviation martingale `∑_{k < m} martDeltaGamma k j`. -/
noncomputable def martGamma {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (m : ℕ) (j : Fin M)
    (ω : EpochTraj N) : ℝ :=
  ∑ k ∈ Finset.range m, martDeltaGamma model K T C₀ τ₀ A₀ B₀ k j ω

lemma martGamma_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (m : ℕ) (j : Fin M)
    (ω : EpochTraj N) :
    martGamma model K T C₀ τ₀ A₀ B₀ m j ω =
      ∑ k ∈ Finset.range m, martDeltaGamma model K T C₀ τ₀ A₀ B₀ k j ω := by rfl

@[simp]
lemma martGamma_zero {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (j : Fin M)
    (ω : EpochTraj N) :
    martGamma model K T C₀ τ₀ A₀ B₀ 0 j ω = 0 := by simp [martGamma_def]

lemma martGamma_succ {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (m : ℕ) (j : Fin M)
    (ω : EpochTraj N) :
    martGamma model K T C₀ τ₀ A₀ B₀ (m + 1) j ω =
      martGamma model K T C₀ τ₀ A₀ B₀ m j ω +
        martDeltaGamma model K T C₀ τ₀ A₀ B₀ m j ω := by
  simp [martGamma_def, Finset.sum_range_succ]

/-- Nonnegative step-`k` drift accounting for `1 / t_{k+1} - 1 / t_k` in the `γ_j` recursion. -/
noncomputable def driftStepGamma {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (k : ℕ) (j : Fin M)
    (ω : EpochTraj N) : ℝ :=
  let h := frestrictLe k ω
  if ActivePrefix model K T C₀ τ₀ k h then
    2 * |epochResNum model A₀ B₀ K (epochGammaHist model T C₀ k h)
      (epochXHist model K T C₀ τ₀ k h) (epochOutcomeSL k ω) j| *
      (epochLength (ω (k + 1)).purchases : ℝ) / (((τ₀ - k : ℕ) : ℝ) ^ 2)
  else 0

lemma driftStepGamma_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (k : ℕ) (j : Fin M)
    (ω : EpochTraj N) :
    driftStepGamma model K T C₀ τ₀ A₀ B₀ k j ω =
      let h := frestrictLe k ω
      if ActivePrefix model K T C₀ τ₀ k h then
        2 * |epochResNum model A₀ B₀ K (epochGammaHist model T C₀ k h)
          (epochXHist model K T C₀ τ₀ k h) (epochOutcomeSL k ω) j| *
          (epochLength (ω (k + 1)).purchases : ℝ) / (((τ₀ - k : ℕ) : ℝ) ^ 2)
      else 0 := by rfl

/-- Cumulative nonnegative drift `∑_{k < m} driftStepGamma k j` for `γ_j`. -/
noncomputable def driftGamma {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (m : ℕ) (j : Fin M)
    (ω : EpochTraj N) : ℝ :=
  ∑ k ∈ Finset.range m, driftStepGamma model K T C₀ τ₀ A₀ B₀ k j ω

lemma driftGamma_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (m : ℕ) (j : Fin M)
    (ω : EpochTraj N) :
    driftGamma model K T C₀ τ₀ A₀ B₀ m j ω =
      ∑ k ∈ Finset.range m, driftStepGamma model K T C₀ τ₀ A₀ B₀ k j ω := by rfl

@[simp]
lemma driftGamma_zero {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (j : Fin M)
    (ω : EpochTraj N) :
    driftGamma model K T C₀ τ₀ A₀ B₀ 0 j ω = 0 := by simp [driftGamma_def]

lemma driftGamma_succ {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (m : ℕ) (j : Fin M)
    (ω : EpochTraj N) :
    driftGamma model K T C₀ τ₀ A₀ B₀ (m + 1) j ω =
      driftGamma model K T C₀ τ₀ A₀ B₀ m j ω +
        driftStepGamma model K T C₀ τ₀ A₀ B₀ m j ω := by
  simp [driftGamma_def, Finset.sum_range_succ]

/-- Lower-bounding martingale-plus-drift surrogate `γ̃_j` for `epochGamma`. -/
noncomputable def tildeGamma {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (γ₀ : Fin M → ℝ)
    (m : ℕ) (j : Fin M) (ω : EpochTraj N) : ℝ :=
  γ₀ j - martGamma model K T C₀ τ₀ A₀ B₀ m j ω - driftGamma model K T C₀ τ₀ A₀ B₀ m j ω

lemma tildeGamma_def {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (γ₀ : Fin M → ℝ)
    (m : ℕ) (j : Fin M) (ω : EpochTraj N) :
    tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω =
      γ₀ j - martGamma model K T C₀ τ₀ A₀ B₀ m j ω -
        driftGamma model K T C₀ τ₀ A₀ B₀ m j ω := by rfl

lemma driftStepGamma_nonneg {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (k : ℕ) (j : Fin M)
    (ω : EpochTraj N) :
    0 ≤ driftStepGamma model K T C₀ τ₀ A₀ B₀ k j ω := by
  rw [driftStepGamma_def]
  dsimp only
  split_ifs
  · positivity
  · exact le_rfl

lemma driftGamma_nonneg {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (m : ℕ) (j : Fin M)
    (ω : EpochTraj N) :
    0 ≤ driftGamma model K T C₀ τ₀ A₀ B₀ m j ω :=
  Finset.sum_nonneg fun k _ ↦ driftStepGamma_nonneg model K T C₀ τ₀ A₀ B₀ k j ω

lemma driftGamma_mono {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (j : Fin M) (ω : EpochTraj N) :
    driftGamma model K T C₀ τ₀ A₀ B₀ m₁ j ω ≤
      driftGamma model K T C₀ τ₀ A₀ B₀ m₂ j ω :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
    fun k _ _ ↦ driftStepGamma_nonneg model K T C₀ τ₀ A₀ B₀ k j ω

lemma tracking_tildeS_le {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (xF : Fin N → ℝ)
    (hτ₀ : 1 ≤ τ₀) (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀)
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (hB₀ : ∀ i, model.v i ≤ B₀)
    (hd : mnlDenom model xF ≤ (T : ℝ) / (τ₀ : ℝ))
    {m : ℕ} {ω : EpochTraj N}
    (hact : ∀ r < m, ActivePrefix model K T C₀ τ₀ r (frestrictLe r ω))
    (htpos : ∀ r < m, 0 < tRemHist T (r + 1) (frestrictLe (r + 1) ω)) :
    tildeS model K T C₀ τ₀ xF m ω ≤ epochS T τ₀ m ω := by
  induction m with
  | zero =>
      rw [tildeS_def, martS_zero, sub_zero, epochS_def, epochSHist_def,
        ite_eq_left_iff.mpr (fun hn ↦ absurd (Nat.pos_of_ne_zero (by omega)) hn),
        Nat.sub_zero, tRemHist_zero]
      simpa only [Int.cast_natCast] using hd
  | succ m ih =>
      have hact_m := hact m (Nat.lt_succ_self m)
      have hrec := (lem_recursion_gamma_s model K T C₀ τ₀ hA₀_nn hB₀_nn hA₀ hB₀
        hact_m.1 hact_m.2.1 hact_m.2.2.1 hact_m.2.2.2 (htpos m (Nat.lt_succ_self m))).1
      have ihm := ih (fun r hr ↦ hact r (Nat.lt_succ_of_lt hr))
        (fun r hr ↦ htpos r (Nat.lt_succ_of_lt hr))
      have hmart : martDeltaS model K T C₀ τ₀ m ω =
          epochDeltaSum model (epochX model K T C₀ τ₀ m ω) (epochOutcomeSL m ω) /
            ((τ₀ - m - 1 : ℕ) : ℝ) := by
        rw [martDeltaS_def]; exact ite_eq_left_iff.mpr (fun hn ↦ absurd hact_m hn)
      rw [tildeS_def, martS_succ, hmart]
      rw [tildeS_def] at ihm
      linarith

lemma tracking_tildeGamma_le {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ) (A₀ B₀ : ℝ) (γ₀ : Fin M → ℝ)
    (hT : 0 < T) (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀)
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (hB₀ : ∀ i, model.v i ≤ B₀)
    (hC₀ : ∀ j, C₀ j = (T : ℝ) * γ₀ j)
    {m : ℕ} {ω : EpochTraj N}
    (hact : ∀ r < m, ActivePrefix model K T C₀ τ₀ r (frestrictLe r ω))
    (htpos : ∀ r < m, 0 < tRemHist T (r + 1) (frestrictLe (r + 1) ω))
    (hlen : ∀ r < m,
      (epochLength (ω (r + 1)).purchases : ℝ) ≤
        (tRemHist T r (frestrictLe r ω) : ℝ) / 2) :
    ∀ j : Fin M,
      tildeGamma model K T C₀ τ₀ A₀ B₀ γ₀ m j ω ≤ epochGamma model T C₀ m ω j := by
  induction m with
  | zero =>
      intro j
      rw [tildeGamma_def, martGamma_zero, driftGamma_zero, sub_zero, sub_zero,
        epochGamma_def, epochGammaHist_def, tRemHist_zero,
        ite_eq_left_iff.mpr (fun hn ↦ absurd (by exact_mod_cast hT) hn),
        cRemHist_zero, hC₀ j]
      simp only [Int.cast_natCast]
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast hT.ne')]
  | succ m ih =>
      intro j
      have hact_m := hact m (Nat.lt_succ_self m)
      have htk1 := htpos m (Nat.lt_succ_self m)
      have hrec := (lem_recursion_gamma_s model K T C₀ τ₀ hA₀_nn hB₀_nn hA₀ hB₀
        hact_m.1 hact_m.2.1 hact_m.2.2.1 hact_m.2.2.2 htk1).2 j
      have ihm := ih (fun r hr ↦ hact r (Nat.lt_succ_of_lt hr))
        (fun r hr ↦ htpos r (Nat.lt_succ_of_lt hr))
        (fun r hr ↦ hlen r (Nat.lt_succ_of_lt hr)) j
      set R := epochResNum model A₀ B₀ K (epochGamma model T C₀ m ω)
        (epochX model K T C₀ τ₀ m ω) (epochOutcomeSL m ω) j
      set tr : ℝ := (tRemHist T m (frestrictLe m ω) : ℝ)
      set tr1 : ℝ := (tRemHist T (m + 1) (frestrictLe (m + 1) ω) : ℝ)
      set mr : ℝ := (epochLength (ω (m + 1)).purchases : ℝ)
      set dr : ℝ := ((τ₀ - m : ℕ) : ℝ)
      have htr_pos : 0 < tr := Int.cast_pos.mpr hact_m.2.1
      have htr1_pos : 0 < tr1 := Int.cast_pos.mpr htk1
      have hdr_pos : 0 < dr := by
        have : 0 < τ₀ - m := by have := hact_m.1; omega
        exact Nat.cast_pos.mpr this
      have htr_ge_dr : dr ≤ tr := hact_m.tRemHist_ge_real
      have htr_diff : tr - tr1 = mr := by
        have hsucc := tRem_succ T m ω
        rw [tRem_def, tRem_def] at hsucc
        have hz : tRemHist T m (frestrictLe m ω) -
            tRemHist T (m + 1) (frestrictLe (m + 1) ω) =
              (epochLength (ω (m + 1)).purchases : ℤ) := by linarith
        have hr := congrArg (Int.cast (R := ℝ)) hz
        simpa [tr, tr1, mr] using hr
      have htr1_ge : tr / 2 ≤ tr1 := by linarith [hlen m (Nat.lt_succ_self m)]
      have hprod_ge : dr ^ 2 / 2 ≤ tr * tr1 := by
        have h1 : dr * (dr / 2) ≤ tr * (tr / 2) :=
          mul_le_mul htr_ge_dr (by linarith) (by positivity) htr_pos.le
        have h2 : tr * (tr / 2) ≤ tr * tr1 :=
          mul_le_mul_of_nonneg_left htr1_ge htr_pos.le
        linarith
      have herr : R / tr1 - R / tr ≤ 2 * |R| * mr / dr ^ 2 := by
        have hfrac : R / tr1 - R / tr = R * mr / (tr * tr1) := by
          rw [← htr_diff]
          field_simp [htr_pos.ne', htr1_pos.ne']
        have hmr_nn : 0 ≤ mr := Nat.cast_nonneg _
        have hnum_le : R * mr ≤ |R| * mr :=
          mul_le_mul_of_nonneg_right (le_abs_self R) hmr_nn
        have hden_le : (|R| * mr) / (tr * tr1) ≤ (|R| * mr) / (dr ^ 2 / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg R) hmr_nn) (by positivity) hprod_ge
        have hrw : (|R| * mr) / (dr ^ 2 / 2) = 2 * |R| * mr / dr ^ 2 := by ring
        rw [hfrac]
        exact (div_le_div_of_nonneg_right hnum_le (mul_pos htr_pos htr1_pos).le).trans
          (hden_le.trans_eq hrw)
      have hmart : martDeltaGamma model K T C₀ τ₀ A₀ B₀ m j ω = R / tr := by
        rw [martDeltaGamma_def]; exact ite_eq_left_iff.mpr (fun hn ↦ absurd hact_m hn)
      have hdrift : driftStepGamma model K T C₀ τ₀ A₀ B₀ m j ω = 2 * |R| * mr / dr ^ 2 := by
        rw [driftStepGamma_def]; exact ite_eq_left_iff.mpr (fun hn ↦ absurd hact_m hn)
      rw [tildeGamma_def, martGamma_succ, driftGamma_succ, hmart, hdrift]
      rw [tildeGamma_def] at ihm
      linarith

end ActivePrefixMartingalesAndTracking

section MartingalesAndMomentBounds

lemma integral_cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, (g x) ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * f x + g x) ^ 2) =
        (fun x ↦ t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x) + (g x) ^ 2) := by
      ext x; ring
    have hint1 : Integrable (fun x ↦ t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) μ :=
      (hf2.const_mul _).add (hfg.const_mul _)
    rw [hexp, integral_add hint1 hg2, integral_add (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have hbad := hquad (-((C + 1) / (2 * B)))
      rw [hA0] at hbad
      have : 2 * (-((C + 1) / (2 * B))) * B = -(C + 1) := by field_simp [hne]
      linarith
    simp [hA0, hB0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hval := hquad (-B / A)
    have hid : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hid] at hval
    have hmul := mul_nonneg hval hA_pos.le
    rw [div_mul_cancel₀ _ hA_pos.ne'] at hmul
    linarith

lemma integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hcs := integral_cauchy_schwarz hf2 hg2 hfg
  have hA : 0 ≤ ∫ x, (f x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le hcs

lemma sum_inv_sq_sub_le_two_div {τ₀ m : ℕ} (hm : m < τ₀) :
    ∑ k ∈ Finset.range m, 1 / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2) ≤ 2 / ((τ₀ - m : ℕ) : ℝ) := by
  have hterm : ∀ k ∈ Finset.range m,
      1 / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2) ≤
        2 / ((τ₀ - k - 1 : ℕ) : ℝ) - 2 / ((τ₀ - k : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk1 : 1 ≤ τ₀ - k - 1 := by omega
    have hj_pos : (0 : ℝ) < ((τ₀ - k - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
    have hj1 : ((τ₀ - k : ℕ) : ℝ) = ((τ₀ - k - 1 : ℕ) : ℝ) + 1 := by
      have : τ₀ - k = (τ₀ - k - 1) + 1 := by omega
      rw [this]; push_cast; ring
    rw [hj1]
    have hj_ge1 : (1 : ℝ) ≤ ((τ₀ - k - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
    have hdiff : 2 / ((τ₀ - k - 1 : ℕ) : ℝ) - 2 / (((τ₀ - k - 1 : ℕ) : ℝ) + 1) -
        1 / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2) =
        (((τ₀ - k - 1 : ℕ) : ℝ) - 1) /
          (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2 * (((τ₀ - k - 1 : ℕ) : ℝ) + 1)) := by
      field_simp [hj_pos.ne', (by linarith : ((τ₀ - k - 1 : ℕ) : ℝ) + 1 ≠ 0)]
      ring
    have hnn : 0 ≤ (((τ₀ - k - 1 : ℕ) : ℝ) - 1) /
        (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2 * (((τ₀ - k - 1 : ℕ) : ℝ) + 1)) :=
      div_nonneg (sub_nonneg.mpr hj_ge1) (by positivity)
    linarith
  calc ∑ k ∈ Finset.range m, 1 / (((τ₀ - k - 1 : ℕ) : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.range m, (2 / ((τ₀ - k - 1 : ℕ) : ℝ) - 2 / ((τ₀ - k : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 / ((τ₀ - m : ℕ) : ℝ) - 2 / ((τ₀ : ℕ) : ℝ) := by
        have hcongr : ∑ k ∈ Finset.range m,
            (2 / ((τ₀ - k - 1 : ℕ) : ℝ) - 2 / ((τ₀ - k : ℕ) : ℝ)) =
            ∑ k ∈ Finset.range m,
              (2 / ((τ₀ - (k + 1) : ℕ) : ℝ) - 2 / ((τ₀ - k : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun k _ ↦ by simp [Nat.sub_sub]
        rw [hcongr, Finset.sum_range_sub (fun k ↦ 2 / ((τ₀ - k : ℕ) : ℝ)) m, Nat.sub_zero]
    _ ≤ 2 / ((τ₀ - m : ℕ) : ℝ) := by
        have hnn : 0 ≤ 2 / ((τ₀ : ℕ) : ℝ) := by positivity
        linarith

lemma sum_inv_sq_le_one_div {τ₀ m : ℕ} (hm : m < τ₀) :
    ∑ k ∈ Finset.range m, 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) ≤ 1 / ((τ₀ - m : ℕ) : ℝ) := by
  have hterm : ∀ k ∈ Finset.range m,
      1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) ≤
        1 / ((τ₀ - (k + 1) : ℕ) : ℝ) - 1 / ((τ₀ - k : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hge2 : 2 ≤ τ₀ - k := by omega
    have hl_pos : (0 : ℝ) < ((τ₀ - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < τ₀ - k)
    have hl1_pos : (0 : ℝ) < ((τ₀ - (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < τ₀ - (k + 1))
    have hl1 : ((τ₀ - (k + 1) : ℕ) : ℝ) = ((τ₀ - k : ℕ) : ℝ) - 1 := by
      have : τ₀ - (k + 1) + 1 = τ₀ - k := by omega
      have hr : ((τ₀ - (k + 1) + 1 : ℕ) : ℝ) = ((τ₀ - k : ℕ) : ℝ) := congrArg Nat.cast this
      push_cast at hr; linarith
    rw [hl1]
    have hdiff : 1 / (((τ₀ - k : ℕ) : ℝ) - 1) - 1 / ((τ₀ - k : ℕ) : ℝ) -
        1 / (((τ₀ - k : ℕ) : ℝ) ^ 2) =
        1 / (((τ₀ - k : ℕ) : ℝ) ^ 2 * (((τ₀ - k : ℕ) : ℝ) - 1)) := by
      field_simp [hl_pos.ne', (by linarith [hl1, hl1_pos] : ((τ₀ - k : ℕ) : ℝ) - 1 ≠ 0)]
      ring
    have hnn : 0 ≤ 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2 * (((τ₀ - k : ℕ) : ℝ) - 1)) := by
      have : 0 < ((τ₀ - k : ℕ) : ℝ) - 1 := by linarith [hl1, hl1_pos]
      positivity
    linarith
  calc ∑ k ∈ Finset.range m, 1 / (((τ₀ - k : ℕ) : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.range m, (1 / ((τ₀ - (k + 1) : ℕ) : ℝ) - 1 / ((τ₀ - k : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 1 / ((τ₀ - m : ℕ) : ℝ) - 1 / ((τ₀ : ℕ) : ℝ) := by
        rw [Finset.sum_range_sub (fun k ↦ 1 / ((τ₀ - k : ℕ) : ℝ)) m, Nat.sub_zero]
    _ ≤ 1 / ((τ₀ - m : ℕ) : ℝ) := by
        have hnn : 0 ≤ 1 / ((τ₀ : ℕ) : ℝ) := by positivity
        linarith

lemma sum_oneStep_martingale_sq {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) (τ₀ : ℕ)
    (F : (k : ℕ) → (Π _ : Iic k, EpochOutcome N) → EpochOutcome N → ℝ)
    (hF_int : ∀ k h, Integrable (F k h) (resolveKernel model K T C₀ τ₀ k h))
    (hF2_int : ∀ k h, Integrable (fun e ↦ (F k h e) ^ 2) (resolveKernel model K T C₀ τ₀ k h))
    (hF_bd1 : ∀ k, ∃ C₁ : ℝ, ∀ h, ∫ e, ‖F k h e‖ ∂(resolveKernel model K T C₀ τ₀ k h) ≤ C₁)
    (hF_bd2 : ∀ k, ∃ C₂ : ℝ, ∀ h, ∫ e, (F k h e) ^ 2 ∂(resolveKernel model K T C₀ τ₀ k h) ≤ C₂)
    (hF_zero : ∀ k h, ∫ e, F k h e ∂(resolveKernel model K T C₀ τ₀ k h) = 0) :
    let P := resolveMeasure model K T C₀ τ₀
    let Mproc : ℕ → EpochTraj N → ℝ := fun m ω ↦
      ∑ k ∈ Finset.range m, F k (frestrictLe k ω) (ω (k + 1))
    Martingale Mproc Filtration.piLE P ∧
      Submartingale (fun m ω ↦ (Mproc m ω) ^ 2) Filtration.piLE P ∧
      (∀ m, Integrable (fun ω ↦ (Mproc m ω) ^ 2) P) ∧
      (∀ m, ∫ ω, (Mproc m ω) ^ 2 ∂P =
        ∑ k ∈ Finset.range m, ∫ ω, (F k (frestrictLe k ω) (ω (k + 1))) ^ 2 ∂P) := by
  dsimp only
  set P := resolveMeasure model K T C₀ τ₀
  let Δ : ℕ → EpochTraj N → ℝ := fun k ω ↦ F k (frestrictLe k ω) (ω (k + 1))
  let Mproc : ℕ → EpochTraj N → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m, Δ k ω
  have hfactor : ∀ m : ℕ, ∃ g : (Π _ : Iic m, EpochOutcome N) → ℝ,
      Mproc m = g ∘ frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) m := by
    intro m
    refine ⟨fun h ↦ ∑ k : Fin m, F k.1
        (frestrictLe₂ (π := fun _ : ℕ ↦ EpochOutcome N) k.2.le h)
        (h ⟨k.1 + 1, mem_Iic.mpr k.2⟩), ?_⟩
    funext ω
    dsimp only [Mproc, Δ, Function.comp_apply]
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  have hadp : StronglyAdapted Filtration.piLE Mproc := fun m ↦ by
    obtain ⟨g, hg⟩ := hfactor m
    rw [hg]
    exact stronglyMeasurable_comp_frestrictLe m g
  have hadp2 : StronglyAdapted Filtration.piLE (fun m ω ↦ (Mproc m ω) ^ 2) := fun m ↦ by
    obtain ⟨g, hg⟩ := hfactor m
    change StronglyMeasurable[Filtration.piLE m] (fun ω ↦ (Mproc m ω) ^ 2)
    have heq : (fun ω ↦ (Mproc m ω) ^ 2) =
        (fun h ↦ (g h) ^ 2) ∘ frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) m := by
      funext ω; simp [hg]
    rw [heq]
    exact stronglyMeasurable_comp_frestrictLe m (fun h ↦ (g h) ^ 2)
  have hΔ_int : ∀ k, Integrable (Δ k) P := fun k ↦ by
    obtain ⟨C₁, hC₁⟩ := hF_bd1 k
    exact cond_oneStep_integrable_of_bound model K T C₀ τ₀ k (F k) (hF_int k) C₁ hC₁
  have hΔ2_int : ∀ k, Integrable (fun ω ↦ (Δ k ω) ^ 2) P := fun k ↦ by
    obtain ⟨C₂, hC₂⟩ := hF_bd2 k
    refine cond_oneStep_integrable_of_bound model K T C₀ τ₀ k (fun h e ↦ (F k h e) ^ 2)
      (hF2_int k) C₂ fun h ↦ ?_
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hC₂ h
  have hM_int : ∀ m, Integrable (Mproc m) P := fun m ↦ by
    induction m with
    | zero => simp [Mproc]
    | succ m ih =>
        refine (ih.add (hΔ_int m)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp [Mproc, Finset.sum_range_succ]
  have hM2_int : ∀ m, Integrable (fun ω ↦ (Mproc m ω) ^ 2) P := fun m ↦ by
    induction m with
    | zero => simp [Mproc]
    | succ m ih =>
        have hmeas : AEStronglyMeasurable (fun ω ↦ (Mproc (m + 1) ω) ^ 2) P :=
          ((hadp2 (m + 1)).mono (Filtration.piLE.le (m + 1))).aestronglyMeasurable
        refine ((ih.const_mul 2).add ((hΔ2_int m).const_mul 2)).mono' hmeas ?_
        filter_upwards with ω
        have hsucc : Mproc (m + 1) ω = Mproc m ω + Δ m ω := by
          simp [Mproc, Finset.sum_range_succ]
        rw [hsucc, Real.norm_of_nonneg (sq_nonneg _)]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (Mproc m ω - Δ m ω)]
  have hΔ_cond : ∀ m, P[Δ m | Filtration.piLE m] =ᵐ[P] 0 := fun m ↦ by
    obtain ⟨C₁, hC₁⟩ := hF_bd1 m
    have hF_norm : Integrable
        (fun h ↦ ∫ e, ‖F m h e‖ ∂(resolveKernel model K T C₀ τ₀ m h))
        (P.map (frestrictLe m)) := by
      refine (integrable_const C₁).mono' StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with h
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hC₁ h
    filter_upwards [condExp_oneStep model K T C₀ τ₀ m (F m) (hF_int m) hF_norm] with ω hω
    simpa [Δ, hF_zero m] using hω
  have hmart : Martingale Mproc Filtration.piLE P := by
    refine martingale_nat hadp hM_int fun m ↦ ?_
    have hadd : Mproc (m + 1) = Mproc m + Δ m := by
      funext ω; simp [Mproc, Finset.sum_range_succ]
    rw [hadd]
    have hce_m : P[Mproc m | Filtration.piLE m] = Mproc m :=
      condExp_of_stronglyMeasurable (Filtration.piLE.le m) (hadp m) (hM_int m)
    filter_upwards [(condExp_add (hM_int m) (hΔ_int m) (Filtration.piLE m)).symm,
      hΔ_cond m] with ω h1 h2
    rw [← h1]
    simp only [Pi.add_apply, Pi.zero_apply] at h2 ⊢
    rw [hce_m]
    linarith
  have hcross : ∀ m : ℕ,
      Integrable (fun ω ↦ 2 * Mproc m ω * Δ m ω) P ∧
        P[fun ω ↦ 2 * Mproc m ω * Δ m ω | Filtration.piLE m] =ᵐ[P] 0 ∧
        ∫ ω, 2 * Mproc m ω * Δ m ω ∂P = 0 := by
    intro m
    obtain ⟨g, hg⟩ := hfactor m
    let G : (Π _ : Iic m, EpochOutcome N) → EpochOutcome N → ℝ :=
      fun h e ↦ 2 * g h * F m h e
    have hG_int : ∀ h, Integrable (G h) (resolveKernel model K T C₀ τ₀ m h) := fun h ↦
      (hF_int m h).const_mul (2 * g h)
    obtain ⟨C₁, hC₁⟩ := hF_bd1 m
    have hC₁_nn : 0 ≤ C₁ := by
      have h0 : (0 : ℝ) ≤ ∫ e, ‖F m (fun _ ↦ ⟨∅, []⟩) e‖
          ∂(resolveKernel model K T C₀ τ₀ m (fun _ ↦ ⟨∅, []⟩)) :=
        integral_nonneg fun _ ↦ norm_nonneg _
      exact h0.trans (hC₁ _)
    have hcomp : Integrable (g ∘ frestrictLe (π := fun _ : ℕ ↦ EpochOutcome N) m) P := by
      rw [← hg]; exact hM_int m
    have hg_int_map : Integrable g (P.map (frestrictLe m)) :=
      (integrable_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable
        (measurable_frestrictLe m).aemeasurable).mpr hcomp
    have hG_norm : Integrable
        (fun h ↦ ∫ e, ‖G h e‖ ∂(resolveKernel model K T C₀ τ₀ m h))
        (P.map (frestrictLe m)) := by
      refine ((hg_int_map.norm.const_mul (2 * C₁))).mono'
        StronglyMeasurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with h
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq : (fun e ↦ ‖G h e‖) = fun e ↦ (2 * |g h|) * ‖F m h e‖ := by
        ext e; simp [G, norm_mul, mul_assoc]
      rw [heq, integral_const_mul]
      calc (2 * |g h|) * ∫ e, ‖F m h e‖ ∂(resolveKernel model K T C₀ τ₀ m h)
          ≤ (2 * |g h|) * C₁ := mul_le_mul_of_nonneg_left (hC₁ h) (by positivity)
        _ = 2 * C₁ * ‖g h‖ := by rw [Real.norm_eq_abs]; ring
    have heq_cross : (fun ω ↦ 2 * Mproc m ω * Δ m ω) =
        fun ω ↦ G (frestrictLe m ω) (ω (m + 1)) := by
      ext ω; simp [G, Δ, hg]
    have hG_zero : ∀ h, ∫ e, G h e ∂(resolveKernel model K T C₀ τ₀ m h) = 0 := fun h ↦ by
      simp [G, integral_const_mul, hF_zero m h]
    refine ⟨?_, ?_, ?_⟩
    · rw [heq_cross]; exact cond_oneStep_integrable model K T C₀ τ₀ m G hG_int hG_norm
    · rw [heq_cross]
      filter_upwards [condExp_oneStep model K T C₀ τ₀ m G hG_int hG_norm] with ω hω
      simpa [hG_zero] using hω
    · rw [heq_cross, cond_oneStep_integral model K T C₀ τ₀ m G hG_int hG_norm]
      simp [hG_zero]
  have hsub : Submartingale (fun m ω ↦ (Mproc m ω) ^ 2) Filtration.piLE P := by
    refine submartingale_nat hadp2 hM2_int fun m ↦ ?_
    obtain ⟨hc_int, hc_cond, _⟩ := hcross m
    have hexp : (fun ω ↦ (Mproc (m + 1) ω) ^ 2) =
        ((fun ω ↦ (Mproc m ω) ^ 2) + (fun ω ↦ 2 * Mproc m ω * Δ m ω)) +
          (fun ω ↦ (Δ m ω) ^ 2) := by
      funext ω
      have hsucc : Mproc (m + 1) ω = Mproc m ω + Δ m ω := by
        simp [Mproc, Finset.sum_range_succ]
      simp only [Pi.add_apply, hsucc]; ring
    rw [hexp]
    have hce_m2 : P[fun ω ↦ (Mproc m ω) ^ 2 | Filtration.piLE m] =
        fun ω ↦ (Mproc m ω) ^ 2 :=
      condExp_of_stronglyMeasurable (Filtration.piLE.le m) (hadp2 m) (hM2_int m)
    have hce_d2 : (0 : EpochTraj N → ℝ) ≤ᵐ[P]
        P[fun ω ↦ (Δ m ω) ^ 2 | Filtration.piLE m] :=
      condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hsum_int : Integrable
        ((fun ω ↦ (Mproc m ω) ^ 2) + (fun ω ↦ 2 * Mproc m ω * Δ m ω)) P :=
      (hM2_int m).add hc_int
    filter_upwards [condExp_add hsum_int (hΔ2_int m) (Filtration.piLE m),
      condExp_add (hM2_int m) hc_int (Filtration.piLE m), hc_cond, hce_d2] with ω h1 h2 h3 h4
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, hce_m2]
    linarith
  have hvar : ∀ m, ∫ ω, (Mproc m ω) ^ 2 ∂P =
      ∑ k ∈ Finset.range m, ∫ ω, (Δ k ω) ^ 2 ∂P := by
    intro m
    induction m with
    | zero => simp [Mproc]
    | succ m ih =>
        obtain ⟨hc_int, _, hc_eq0⟩ := hcross m
        have hexp : (fun ω ↦ (Mproc (m + 1) ω) ^ 2) =
            (fun ω ↦ ((Mproc m ω) ^ 2 + 2 * Mproc m ω * Δ m ω) + (Δ m ω) ^ 2) := by
          funext ω
          have hsucc : Mproc (m + 1) ω = Mproc m ω + Δ m ω := by
            simp [Mproc, Finset.sum_range_succ]
          rw [hsucc]; ring
        have hadd1 : Integrable (fun ω ↦ Mproc m ω ^ 2 + 2 * Mproc m ω * Δ m ω) P :=
          (hM2_int m).add hc_int
        rw [hexp, integral_add hadd1 (hΔ2_int m), integral_add (hM2_int m) hc_int,
          hc_eq0, add_zero, ih, Finset.sum_range_succ]
  exact ⟨hmart, hsub, hM2_int, hvar⟩

end MartingalesAndMomentBounds

end

end Papers.arxiv_2407_05564
