module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Aponte, Lourival Lima, José Sanabria,
   "The property $(E_A)$ and local spectral theory", arXiv:2402.10170 (v1),
   https://arxiv.org/abs/2402.10170v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2402_10170.SpectraAndDuality

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-!
# The Single-Valued Extension Property (SVEP) and Localized Fredholm-Type Equivalences

This module formalizes under standard Lean axioms the single-valued extension property (SVEP)
for bounded linear operators on complex normed and Banach spaces, its domain and holomorphicity
equivalences, product-operator behavior, sufficient conditions via finite ascent and
non-clustering of the approximate point spectrum, the localized SVEP equivalences across all six
Fredholm-type classes (upper/lower semi-Fredholm, Fredholm, upper/lower semi B-Fredholm, and
B-Fredholm), and component constancy of SVEP on $\rho_{uf}(T)$ in `arXiv:2402.10170v1`.

## Main declarations

- `HasSVEPAt`, `HasSVEP`, `hasSVEPAt_iff_ball`, `hasSVEPAt_iff_isOpen_isPreconnected`,
  `hasSVEPAt_iff_differentiableOn`, `hasSVEPAt_iff_ball_differentiableOn`,
  `hasSVEPAt_prodMap_iff`, `hasSVEP_prodMap_iff`
- `hasSVEPAt_of_hasFiniteAscent`, `hasSVEPAt_of_ascent_lt_top`,
  `hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum`,
  `hasSVEPAt_of_mem_isolatedPoints_approximatePointSpectrum`,
  `hasSVEPAt_of_mem_isolatedPoints_spectrum`, `hasSVEPAt_of_notMem_spectrum`,
  `hasSVEP_of_interior_approximatePointSpectrum_eq_empty`,
  `hasSVEP_of_approximatePointSpectrum_eq_frontier_spectrum`
- `hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiFredholm`,
  `hasSVEPAt_iff_notMem_derivedSet_approximatePointSpectrum_of_isUpperSemiFredholm`,
  `hasSVEPAt_iff_hasFiniteAscent_of_isBanachLowerSemiFredholm`,
  `hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isBanachLowerSemiFredholm`,
  `hasSVEPAt_iff_hasFiniteAscent_of_isFredholm`,
  `hasSVEPAt_iff_notMem_derivedSet_approximatePointSpectrum_of_isFredholm`,
  `hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiBFredholm`,
  `hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isUpperSemiBFredholm`,
  `hasSVEPAt_iff_hasFiniteAscent_of_isLowerSemiBFredholm`,
  `hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isLowerSemiBFredholm`,
  `hasSVEPAt_iff_hasFiniteAscent_of_isBFredholm`,
  `hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isBFredholm`,
  `hasSVEPAt_iff_hasFiniteAscent_of_bFredholmType`,
  `hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_bFredholmType`,
  `exists_ball_subset_approxPointSpectrum_of_isUpperSemiFredholm_not_finiteAscent`,
  `hasSVEPAt_on_isPreconnected_compl_upperSemiFredholmSpectrum`

## Source correspondence

- `main.tex`, Section 2 (lines 281--293): definition of SVEP,
  `\cite[Theorem 3.8]{Aiena}`, non-clustering of $\mathfrak{S}_a(T)$, and Remark 2.1.
- `main.tex`, Section 3 (line 346) and Section 4 (lines 448--450):
  `\cite[Theorem 2.94]{Aiena}` and component constancy `\cite[Theorem 3.36]{Aiena2}` on
  $\rho_{uf}(T)$.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Function Module Set Submodule Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_10170

/-! ### 1. Definition and Basic Characterizations of SVEP -/

section Definitions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- $T \in \mathcal{L}(X)$ has the *single-valued extension property (SVEP) at $\mu_0$* if for
every open disc $B(c, r)$ containing $\mu_0$, the only analytic function $f \colon B(c, r) \to X$
satisfying $(\mu I - T) f(\mu) = 0$ on $B(c, r)$ is $f \equiv 0$. -/
def HasSVEPAt (T : X →L[ℂ] X) (μ₀ : ℂ) : Prop :=
  ∀ (c : ℂ) (r : ℝ), μ₀ ∈ Metric.ball c r → ∀ f : ℂ → X,
    AnalyticOnNhd ℂ f (Metric.ball c r) →
    (∀ μ ∈ Metric.ball c r, (μ • (1 : X →L[ℂ] X) - T) (f μ) = 0) →
    Set.EqOn f 0 (Metric.ball c r)

/-- Definitional expansion of `HasSVEPAt`. -/
theorem hasSVEPAt_def (T : X →L[ℂ] X) (μ₀ : ℂ) :
    HasSVEPAt T μ₀ =
      (∀ (c : ℂ) (r : ℝ), μ₀ ∈ Metric.ball c r → ∀ f : ℂ → X,
        AnalyticOnNhd ℂ f (Metric.ball c r) →
        (∀ μ ∈ Metric.ball c r, (μ • (1 : X →L[ℂ] X) - T) (f μ) = 0) →
        Set.EqOn f 0 (Metric.ball c r)) := rfl

/-- $T \in \mathcal{L}(X)$ has the *single-valued extension property (SVEP)* if it has SVEP at
every $\mu \in \mathbb{C}$. -/
def HasSVEP (T : X →L[ℂ] X) : Prop := ∀ μ : ℂ, HasSVEPAt T μ

/-- Definitional expansion of `HasSVEP`. -/
theorem hasSVEP_def (T : X →L[ℂ] X) : HasSVEP T = ∀ μ : ℂ, HasSVEPAt T μ := rfl

/-- Pointwise characterization of `HasSVEP`. -/
@[simp, grind =] theorem hasSVEP_iff (T : X →L[ℂ] X) :
    HasSVEP T ↔ ∀ μ : ℂ, HasSVEPAt T μ := Iff.rfl

/-- Centered-ball characterization of `HasSVEPAt`: it suffices to check analytic solutions on open
discs centered at $\mu_0$. -/
theorem hasSVEPAt_iff_ball (T : X →L[ℂ] X) (μ₀ : ℂ) :
    HasSVEPAt T μ₀ ↔
      ∀ r : ℝ, 0 < r → ∀ f : ℂ → X, AnalyticOnNhd ℂ f (Metric.ball μ₀ r) →
        (∀ μ ∈ Metric.ball μ₀ r, (μ • (1 : X →L[ℂ] X) - T) (f μ) = 0) →
        ∀ μ ∈ Metric.ball μ₀ r, f μ = 0 := by
  refine ⟨fun h r hr f hf hker ↦ h μ₀ r (Metric.mem_ball_self hr) f hf hker,
    fun h c r hμ₀ f hf hker ↦ ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hμ₀)
  have hvanish : Set.EqOn f 0 (Metric.ball μ₀ δ) :=
    h δ hδ f (hf.mono hsub) (fun μ hμ ↦ hker μ (hsub hμ))
  have hev : f =ᶠ[𝓝 μ₀] 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds μ₀ hδ) fun μ hμ ↦ hvanish hμ
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball c r).isPreconnected hμ₀ hev

/-- Preconnected-open-neighborhood characterization of `HasSVEPAt`. -/
theorem hasSVEPAt_iff_isOpen_isPreconnected (T : X →L[ℂ] X) (μ₀ : ℂ) :
    HasSVEPAt T μ₀ ↔
      ∀ U : Set ℂ, IsOpen U → IsPreconnected U → μ₀ ∈ U → ∀ f : ℂ → X,
        AnalyticOnNhd ℂ f U →
        (∀ μ ∈ U, (μ • (1 : X →L[ℂ] X) - T) (f μ) = 0) →
        Set.EqOn f 0 U := by
  refine ⟨fun h U hUopen hUpre hμ₀ f hf hker ↦ ?_,
    fun h c r hμ₀ f hf hker ↦
      h (Metric.ball c r) Metric.isOpen_ball (convex_ball c r).isPreconnected hμ₀ f hf hker⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hμ₀ : U ∈ 𝓝 μ₀)
  have hvanish : Set.EqOn f 0 (Metric.ball μ₀ δ) :=
    (hasSVEPAt_iff_ball T μ₀).mp h δ hδ f (hf.mono hsub) (fun μ hμ ↦ hker μ (hsub hμ))
  have hev : f =ᶠ[𝓝 μ₀] 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds μ₀ hδ) fun μ hμ ↦ hvanish hμ
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUpre hμ₀ hev

/-- On a complex Banach space, `HasSVEPAt` is equivalent to the vanishing of complex-differentiable
kernel sections on every open disc containing $\mu_0$. -/
theorem hasSVEPAt_iff_differentiableOn [CompleteSpace X] (T : X →L[ℂ] X) (μ₀ : ℂ) :
    HasSVEPAt T μ₀ ↔
      ∀ (c : ℂ) (r : ℝ), μ₀ ∈ Metric.ball c r → ∀ f : ℂ → X,
        DifferentiableOn ℂ f (Metric.ball c r) →
        (∀ μ ∈ Metric.ball c r, (μ • (1 : X →L[ℂ] X) - T) (f μ) = 0) →
        Set.EqOn f 0 (Metric.ball c r) :=
  ⟨fun h c r hμ₀ f hf hker ↦
    h c r hμ₀ f ((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hf) hker,
   fun h c r hμ₀ f hf hker ↦ h c r hμ₀ f hf.differentiableOn hker⟩

/-- Centered-ball `DifferentiableOn` characterization of `HasSVEPAt` on a complex Banach space. -/
theorem hasSVEPAt_iff_ball_differentiableOn [CompleteSpace X] (T : X →L[ℂ] X) (μ₀ : ℂ) :
    HasSVEPAt T μ₀ ↔
      ∀ r : ℝ, 0 < r → ∀ f : ℂ → X, DifferentiableOn ℂ f (Metric.ball μ₀ r) →
        (∀ μ ∈ Metric.ball μ₀ r, (μ • (1 : X →L[ℂ] X) - T) (f μ) = 0) →
        ∀ μ ∈ Metric.ball μ₀ r, f μ = 0 :=
  (hasSVEPAt_iff_ball T μ₀).trans
    ⟨fun h r hr f hf hker ↦
      h r hr f ((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hf) hker,
     fun h r hr f hf hker ↦ h r hr f hf.differentiableOn hker⟩

/-- Product-operator SVEP at $\mu_0$: $T \oplus S$ has SVEP at $\mu_0$ iff both $T$ and $S$ do. -/
theorem hasSVEPAt_prodMap_iff (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) (μ₀ : ℂ) :
    HasSVEPAt (T.prodMap S) μ₀ ↔ HasSVEPAt T μ₀ ∧ HasSVEPAt S μ₀ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hT, hS⟩ c r hμ₀ f hf hker μ hμ ↦ ?_⟩
  · rw [hasSVEPAt_iff_ball]
    intro r hr f hf hker μ hμ
    let g : ℂ → X × Y := fun z ↦ (f z, 0)
    have hg : AnalyticOnNhd ℂ g (Metric.ball μ₀ r) := hf.prod analyticOnNhd_const
    have hgker : ∀ z ∈ Metric.ball μ₀ r, (z • (1 : X × Y →L[ℂ] X × Y) - T.prodMap S) (g z) = 0 :=
      fun z hz ↦ Prod.ext (hker z hz) (by simp [g])
    exact congrArg Prod.fst (h μ₀ r (Metric.mem_ball_self hr) g hg hgker hμ)
  · rw [hasSVEPAt_iff_ball]
    intro r hr f hf hker μ hμ
    let g : ℂ → X × Y := fun z ↦ (0, f z)
    have hg : AnalyticOnNhd ℂ g (Metric.ball μ₀ r) := analyticOnNhd_const.prod hf
    have hgker : ∀ z ∈ Metric.ball μ₀ r, (z • (1 : X × Y →L[ℂ] X × Y) - T.prodMap S) (g z) = 0 :=
      fun z hz ↦ Prod.ext (by simp [g]) (hker z hz)
    exact congrArg Prod.snd (h μ₀ r (Metric.mem_ball_self hr) g hg hgker hμ)
  · have hf1 : AnalyticOnNhd ℂ (fun z ↦ (f z).1) (Metric.ball c r) :=
      ({ toLinearMap := LinearMap.fst ℂ X Y, cont := continuous_fst } :
        X × Y →L[ℂ] X).comp_analyticOnNhd hf
    have hf2 : AnalyticOnNhd ℂ (fun z ↦ (f z).2) (Metric.ball c r) :=
      ({ toLinearMap := LinearMap.snd ℂ X Y, cont := continuous_snd } :
        X × Y →L[ℂ] Y).comp_analyticOnNhd hf
    have hk1 : ∀ z ∈ Metric.ball c r, (z • (1 : X →L[ℂ] X) - T) (f z).1 = 0 :=
      fun z hz ↦ congrArg Prod.fst (hker z hz)
    have hk2 : ∀ z ∈ Metric.ball c r, (z • (1 : Y →L[ℂ] Y) - S) (f z).2 = 0 :=
      fun z hz ↦ congrArg Prod.snd (hker z hz)
    exact Prod.ext (hT c r hμ₀ _ hf1 hk1 hμ) (hS c r hμ₀ _ hf2 hk2 hμ)

/-- Product-operator global SVEP: $T \oplus S$ has SVEP iff both $T$ and $S$ do. -/
theorem hasSVEP_prodMap_iff (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) :
    HasSVEP (T.prodMap S) ↔ HasSVEP T ∧ HasSVEP S := by
  simp only [hasSVEP_iff, hasSVEPAt_prodMap_iff, forall_and]

end Definitions

/-! ### 2. Sufficient Conditions for SVEP -/

section SufficientConditions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma shifted_fpowerSeriesAt {f : ℂ → X} {μ₀ : ℂ}
    (hf : AnalyticAt ℂ f μ₀) :
    ∃ p : FormalMultilinearSeries ℂ ℂ X, HasFPowerSeriesAt (fun z ↦ f (μ₀ + z)) p 0 := by
  obtain ⟨p, r, hp⟩ := hf
  refine ⟨p, r, ⟨hp.r_le, hp.r_pos, fun {y} hy ↦ ?_⟩⟩
  simpa only [zero_add] using hp.hasSum hy

private lemma hasFPowerSeriesAt_apply_eq {p : FormalMultilinearSeries ℂ ℂ X} {F : ℂ → X}
    (hp : HasFPowerSeriesAt F p 0) (A : X →L[ℂ] X) :
    HasFPowerSeriesAt (fun z ↦ A (F z) + z • F z)
      (fun n ↦ match n with
        | 0 => A.compContinuousMultilinearMap (p 0)
        | m + 1 => A.compContinuousMultilinearMap (p (m + 1)) +
            ContinuousMultilinearMap.mkPiRing ℂ (Fin (m + 1)) (p.coeff m))
      0 := by
  let q : FormalMultilinearSeries ℂ ℂ X := fun n ↦ match n with
    | 0 => A.compContinuousMultilinearMap (p 0)
    | m + 1 => A.compContinuousMultilinearMap (p (m + 1)) +
        ContinuousMultilinearMap.mkPiRing ℂ (Fin (m + 1)) (p.coeff m)
  change HasFPowerSeriesAt (fun z ↦ A (F z) + z • F z) q 0
  rw [hasFPowerSeriesAt_iff] at hp ⊢
  filter_upwards [hp] with z hz
  have hz' : HasSum (fun n ↦ z ^ n • p.coeff n) (F z) := by simpa using hz
  have h1 : HasSum (fun n ↦ z ^ n • A (p.coeff n)) (A (F z)) := by
    simpa only [map_smul] using A.hasSum hz'
  have h2 : HasSum (fun n ↦ z ^ (n + 1) • p.coeff n) (z • F z) := by
    simpa only [pow_succ', mul_smul] using hz'.const_smul z
  have h2_shift : HasSum
      (fun n ↦ match n with | 0 => (0 : X) | m + 1 => z ^ (m + 1) • p.coeff m)
      (z • F z) :=
    (hasSum_nat_add_iff' (k := 1) (f := fun n ↦ match n with
      | 0 => (0 : X) | m + 1 => z ^ (m + 1) • p.coeff m)).mp (by simpa using h2)
  have hsum := h1.add h2_shift
  rw [zero_add]
  refine hsum.congr_fun fun n ↦ ?_
  cases n with
  | zero =>
      have hq0 : q.coeff 0 = A (p.coeff 0) := rfl
      simp [hq0]
  | succ m =>
      have hqm : q.coeff (m + 1) = A (p.coeff (m + 1)) + p.coeff m := by
        change (A.compContinuousMultilinearMap (p (m + 1)) +
          ContinuousMultilinearMap.mkPiRing ℂ (Fin (m + 1)) (p.coeff m)) 1 =
          A (p.coeff (m + 1)) + p.coeff m
        rw [add_apply, ContinuousMultilinearMap.mkPiRing_apply]
        have h1 : (∏ _i : Fin (m + 1), (1 : ℂ)) = 1 := by simp
        change A (p.coeff (m + 1)) + (∏ _i : Fin (m + 1), (1 : ℂ)) • p.coeff m =
          A (p.coeff (m + 1)) + p.coeff m
        rw [h1, one_smul]
      simp [hqm, smul_add]

/-- Finite ascent implies the single-valued extension property at $\mu_0$: if
$\mathrm{asc}(\mu_0 I - T) < \infty$, then $T$ has SVEP at $\mu_0$. -/
theorem hasSVEPAt_of_hasFiniteAscent {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hasc : Module.End.HasFiniteAscent
      ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X)) :
    HasSVEPAt T μ₀ := by
  obtain ⟨d, hd⟩ := hasc
  rw [hasSVEPAt_iff_ball]
  intro r hr f hf hker μ hμ
  let A₀ : X →L[ℂ] X := μ₀ • (1 : X →L[ℂ] X) - T
  let F : ℂ → X := fun z ↦ f (μ₀ + z)
  have hF_an : AnalyticAt ℂ F 0 := by
    obtain ⟨p, hp⟩ := shifted_fpowerSeriesAt (hf μ₀ (Metric.mem_ball_self hr))
    exact ⟨p, hp⟩
  obtain ⟨p, hp⟩ := hF_an
  have hF_eq : ∀ᶠ z in 𝓝 (0 : ℂ), A₀ (F z) + z • F z = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    have hmem : μ₀ + z ∈ Metric.ball μ₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h0 := hker (μ₀ + z) hmem
    have heq : (μ₀ + z) • (1 : X →L[ℂ] X) - T = A₀ + z • (1 : X →L[ℂ] X) := by
      dsimp [A₀]; rw [add_smul]; abel
    rw [heq, add_apply, smul_apply, one_apply_eq_self] at h0
    exact h0
  let q : FormalMultilinearSeries ℂ ℂ X := fun n ↦ match n with
    | 0 => A₀.compContinuousMultilinearMap (p 0)
    | m + 1 => A₀.compContinuousMultilinearMap (p (m + 1)) +
        ContinuousMultilinearMap.mkPiRing ℂ (Fin (m + 1)) (p.coeff m)
  have hq0 : q = 0 := (hasFPowerSeriesAt_apply_eq hp A₀).eq_zero_of_eventually hF_eq
  have h0 : A₀ (p.coeff 0) = 0 := by
    have hq_0 := congrArg (fun s : FormalMultilinearSeries ℂ ℂ X ↦ s.coeff 0) hq0
    change A₀ (p.coeff 0) = 0 at hq_0
    exact hq_0
  have hsucc (m : ℕ) : A₀ (p.coeff (m + 1)) = -p.coeff m := by
    have hq_m := congrArg (fun s : FormalMultilinearSeries ℂ ℂ X ↦ s.coeff (m + 1)) hq0
    change (A₀.compContinuousMultilinearMap (p (m + 1)) +
        ContinuousMultilinearMap.mkPiRing ℂ (Fin (m + 1)) (p.coeff m)) 1 = (0 : X) at hq_m
    rw [add_apply, ContinuousMultilinearMap.mkPiRing_apply] at hq_m
    have h1 : (∏ _i : Fin (m + 1), (1 : ℂ)) = 1 := by simp
    change A₀ (p.coeff (m + 1)) + (∏ _i : Fin (m + 1), (1 : ℂ)) • p.coeff m = 0 at hq_m
    rw [h1, one_smul] at hq_m
    exact eq_neg_of_add_eq_zero_left hq_m
  have hpow_ker : ∀ m : ℕ, ((A₀ : Module.End ℂ X) ^ (m + 1)) (p.coeff m) = 0 := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
        rw [pow_succ, _root_.mul_apply_eq_comp]
        change ((A₀ : Module.End ℂ X) ^ (m + 1)) (A₀ (p.coeff (m + 1))) = 0
        rw [hsucc m, map_neg, ih, neg_zero]
  have hshift_eq : ∀ k m : ℕ,
      p.coeff m = (-1 : ℂ) ^ k • ((A₀ : Module.End ℂ X) ^ k) (p.coeff (m + k)) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
        intro m
        calc p.coeff m
            = -(A₀ (p.coeff (m + 1))) := (neg_eq_iff_eq_neg.mpr (hsucc m)).symm
          _ = -A₀ ((-1 : ℂ) ^ k • ((A₀ : Module.End ℂ X) ^ k) (p.coeff (m + 1 + k))) := by
              rw [ih (m + 1)]
          _ = -((-1 : ℂ) ^ k • ((A₀ : Module.End ℂ X) ^ (k + 1)) (p.coeff (m + (k + 1)))) := by
              rw [map_smul, pow_succ', _root_.mul_apply_eq_comp, add_right_comm]
              rfl
          _ = (-1 : ℂ) ^ (k + 1) • ((A₀ : Module.End ℂ X) ^ (k + 1)) (p.coeff (m + (k + 1))) := by
              rw [← neg_one_smul ℂ, ← mul_smul, mul_comm, ← pow_succ]
  have hp_zero : p = 0 := by
    ext m
    rw [← p.mkPiRing_coeff_eq m]
    have hmem_ker : p.coeff (m + d) ∈ LinearMap.ker ((A₀ : Module.End ℂ X) ^ (m + d + 1)) :=
      LinearMap.mem_ker.mpr (hpow_ker (m + d))
    rw [hd.ker_pow_eq_of_le (by omega)] at hmem_ker
    have hcoeff_zero : p.coeff m = 0 := by
      rw [hshift_eq d m, LinearMap.mem_ker.mp hmem_ker, smul_zero]
    rw [hcoeff_zero]
    simp
  have hF_ev : F =ᶠ[𝓝 (0 : ℂ)] 0 := by
    obtain ⟨r₀, hr₀⟩ := hp
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr₀.r_pos] with z hz
    have hsum := hr₀.hasSum hz
    rw [zero_add] at hsum
    have h0sum : HasSum (fun n : ℕ ↦ p n fun _ ↦ z) 0 := by
      rw [hp_zero]; exact hasSum_zero
    exact HasSum.unique hsum h0sum
  have hf_ev : f =ᶠ[𝓝 μ₀] 0 := by
    have hc : Continuous (fun w : ℂ ↦ w - μ₀) := continuous_id.sub continuous_const
    have htend : Tendsto (fun w : ℂ ↦ w - μ₀) (𝓝 μ₀) (𝓝 (0 : ℂ)) := by
      rw [← sub_self μ₀]
      exact hc.continuousAt.tendsto
    filter_upwards [htend hF_ev] with w hw
    simpa [F] using hw
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball μ₀ r).isPreconnected (Metric.mem_ball_self hr) hf_ev hμ

/-- Finite ascent ($\mathrm{asc}(\mu_0 I - T) < \infty$) implies SVEP at $\mu_0$. -/
theorem hasSVEPAt_of_ascent_lt_top {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hasc : Module.End.ascent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) < ⊤) :
    HasSVEPAt T μ₀ :=
  hasSVEPAt_of_hasFiniteAscent ((Module.End.ascent_lt_top_iff _).mp hasc)

/-- If $\mu_0 \notin \mathrm{Acc}(\mathfrak{S}_a(T))$, then $T$ has SVEP at $\mu_0$. -/
theorem hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hnot : μ₀ ∉ derivedSet T.approximatePointSpectrum) : HasSVEPAt T μ₀ := by
  rw [notMem_derivedSet_iff_exists_pos] at hnot
  obtain ⟨ε, hε, hball⟩ := hnot
  rw [hasSVEPAt_iff_ball]
  intro r hr f hf hker
  let δ : ℝ := min r ε
  have hδ : 0 < δ := lt_min hr hε
  have hδ_sub : Metric.ball μ₀ δ ⊆ Metric.ball μ₀ r := Metric.ball_subset_ball (min_le_left _ _)
  have hvanish : ∀ μ ∈ Metric.ball μ₀ δ \ {μ₀}, f μ = 0 := by
    intro μ ⟨hμ_ball, hμ_ne⟩
    have hpos : 0 < ‖μ - μ₀‖ := norm_sub_pos_iff.mpr hμ_ne
    have hlt : ‖μ - μ₀‖ < ε :=
      (by simpa [Metric.mem_ball, dist_eq_norm] using hμ_ball : ‖μ - μ₀‖ < δ).trans_le
        (min_le_right _ _)
    have hnot_ap : μ ∉ T.approximatePointSpectrum := hball μ hpos hlt
    obtain ⟨c, hc, hbound⟩ := (notMem_approximatePointSpectrum_iff_smul_one_sub T μ).mp hnot_ap
    have hle : c * ‖f μ‖ ≤ 0 := by
      simpa [hker μ (hδ_sub hμ_ball)] using hbound (f μ)
    have hnorm0 : ‖f μ‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hc
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  have hfreq : ∃ᶠ μ in 𝓝[≠] μ₀, f μ = 0 := by
    rw [frequently_iff_seq_forall]
    refine ⟨fun n : ℕ ↦ μ₀ + ((δ / (n + 2 : ℝ) : ℝ) : ℂ), ?_, fun n ↦ hvanish _ ⟨?_, ?_⟩⟩
    · rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h0r : Tendsto (fun n : ℕ ↦ δ / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        have h0c : Tendsto (fun n : ℕ ↦ ((δ / (n + 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
          change Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ δ / (n + 2 : ℝ)) atTop (𝓝 (Complex.ofReal 0))
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp h0r
        simpa only [add_zero] using tendsto_const_nhds.add h0c
      · have hpos : (0 : ℝ) < δ / (n + 2 : ℝ) := div_pos hδ (by positivity)
        have hne : ((δ / (n + 2 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hne
    · have hpos : (0 : ℝ) < n + 2 := by positivity
      have hlt : δ / (n + 2 : ℝ) < δ :=
        div_lt_self hδ (by linarith : (1 : ℝ) < n + 2)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (div_pos hδ hpos).le]
      exact hlt
    · have hpos : (0 : ℝ) < δ / (n + 2 : ℝ) := div_pos hδ (by positivity)
      have hne : ((δ / (n + 2 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      simpa [Set.mem_singleton_iff] using hne
  exact hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball μ₀ r).isPreconnected (Metric.mem_ball_self hr) hfreq

/-- Every isolated point of $\mathfrak{S}_a(T)$ is a point of SVEP for $T$. -/
theorem hasSVEPAt_of_mem_isolatedPoints_approximatePointSpectrum {T : X →L[ℂ] X} {μ₀ : ℂ}
    (h : μ₀ ∈ isolatedPoints T.approximatePointSpectrum) : HasSVEPAt T μ₀ :=
  hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum h.2

/-- Every isolated point of $\mathfrak{S}(T)$ is a point of SVEP for $T$. -/
theorem hasSVEPAt_of_mem_isolatedPoints_spectrum {T : X →L[ℂ] X} {μ₀ : ℂ}
    (h : μ₀ ∈ isolatedPoints (spectrum ℂ T)) : HasSVEPAt T μ₀ :=
  hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum fun hacc ↦
    h.2 (derivedSet_mono _ _ T.approximatePointSpectrum_subset_spectrum hacc)

/-- Every point in the resolvent set $\rho(T) = \mathbb{C} \setminus \mathfrak{S}(T)$ is a point
of SVEP for $T$. -/
theorem hasSVEPAt_of_notMem_spectrum [CompleteSpace X] {T : X →L[ℂ] X} {μ₀ : ℂ}
    (h : μ₀ ∉ spectrum ℂ T) : HasSVEPAt T μ₀ := by
  have hacc : μ₀ ∉ derivedSet (spectrum ℂ T) := fun ha ↦
    h ((isClosed_iff_derivedSet_subset (spectrum ℂ T)).mp (spectrum.isClosed T) ha)
  exact hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum fun ha ↦
    hacc (derivedSet_mono _ _ T.approximatePointSpectrum_subset_spectrum ha)

/-- If $\mathrm{int}(\mathfrak{S}_a(T)) = \emptyset$, then $T$ has SVEP everywhere. -/
theorem hasSVEP_of_interior_approximatePointSpectrum_eq_empty {T : X →L[ℂ] X}
    (hint : interior T.approximatePointSpectrum = ∅) : HasSVEP T := by
  intro μ₀ c r hμ₀ f hf hker μ₁ hμ₁
  by_contra hne
  have hfcont : ContinuousAt f μ₁ := (hf μ₁ hμ₁).continuousAt
  obtain ⟨δ, hδ, hball_ne⟩ := Metric.mem_nhds_iff.mp
    ((hfcont.eventually_ne hne).and (Metric.isOpen_ball.mem_nhds hμ₁) :
      {z : ℂ | f z ≠ 0 ∧ z ∈ Metric.ball c r} ∈ 𝓝 μ₁)
  have hmem_sub : ∀ μ ∈ Metric.ball μ₁ δ, μ ∈ T.approximatePointSpectrum := by
    intro μ hμ
    have hball : μ ∈ Metric.ball c r := (hball_ne hμ).2
    have hfz : f μ ≠ 0 := (hball_ne hμ).1
    have hkerμ : (μ • (1 : X →L[ℂ] X) - T) (f μ) = 0 := hker μ hball
    rw [T.mem_approximatePointSpectrum_iff_forall_pos]
    intro ε hε
    refine ⟨(‖f μ‖⁻¹ : ℂ) • f μ, norm_smul_inv_norm hfz, ?_⟩
    have hsub : T ((‖f μ‖⁻¹ : ℂ) • f μ) - μ • ((‖f μ‖⁻¹ : ℂ) • f μ) = 0 := by
      have hTμ : T (f μ) - μ • f μ = 0 := by
        rw [← neg_eq_zero]; simpa [neg_sub] using hkerμ
      calc T ((‖f μ‖⁻¹ : ℂ) • f μ) - μ • ((‖f μ‖⁻¹ : ℂ) • f μ)
          = (‖f μ‖⁻¹ : ℂ) • (T (f μ) - μ • f μ) := by rw [map_smul, smul_sub, smul_comm]
        _ = 0 := by rw [hTμ, smul_zero]
    rw [hsub, norm_zero]
    exact hε
  have hsub_int : Metric.ball μ₁ δ ⊆ interior T.approximatePointSpectrum :=
    interior_maximal hmem_sub Metric.isOpen_ball
  have hmem_empty : μ₁ ∈ interior T.approximatePointSpectrum := hsub_int (Metric.mem_ball_self hδ)
  rw [hint] at hmem_empty
  exact hmem_empty

/-- On a complex Banach space, if $\mathfrak{S}_a(T) = \partial(\mathfrak{S}(T))$, then $T$ has
SVEP everywhere. -/
theorem hasSVEP_of_approximatePointSpectrum_eq_frontier_spectrum [CompleteSpace X]
    {T : X →L[ℂ] X} (heq : T.approximatePointSpectrum = frontier (spectrum ℂ T)) :
    HasSVEP T :=
  hasSVEP_of_interior_approximatePointSpectrum_eq_empty <|
    heq ▸ interior_frontier (spectrum.isClosed T)

end SufficientConditions

/-! ### 3. Localized SVEP Equivalences on Fredholm-Type Classes and Component Constancy -/

section LocalizedSVEPHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma hasFiniteCokernel_pow {A : X →L[ℂ] X}
    (hcoker : (A : Module.End ℂ X).HasFiniteCokernel) :
    ∀ m : ℕ, ((A : Module.End ℂ X) ^ m).HasFiniteCokernel
  | 0 => by
      rw [pow_zero, Module.End.one_eq_id, LinearMap.hasFiniteCokernel_iff, LinearMap.range_id]
      infer_instance
  | m + 1 => pow_succ' (A : Module.End ℂ X) m ▸ hcoker.comp (hasFiniteCokernel_pow hcoker m)

private def rangePowSubRestrict (T : X →L[ℂ] X) (μ₀ : ℂ) (n : ℕ) :
    LinearMap.range (((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) ^ n) →L[ℂ]
      LinearMap.range (((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) ^ n) :=
  let A₀ : X →L[ℂ] X := μ₀ • (1 : X →L[ℂ] X) - T
  let W := LinearMap.range ((A₀ : Module.End ℂ X) ^ n)
  (T.comp W.subtypeL).codRestrict W fun y ↦ by
    have hTy : T y.1 = μ₀ • y.1 - A₀ y.1 := by simp [A₀]
    change T y.1 ∈ W
    rw [hTy]
    exact W.sub_mem (W.smul_mem μ₀ y.2) (mem_range_pow_of_mem A₀ n y.2)

private lemma smul_one_sub_rangePowSubRestrict (T : X →L[ℂ] X) (μ₀ : ℂ) (n : ℕ) :
    μ₀ • (1 : LinearMap.range
        (((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) ^ n) →L[ℂ] _) -
      rangePowSubRestrict T μ₀ n =
      rangePowRestrict (μ₀ • (1 : X →L[ℂ] X) - T) n := by
  ext y
  change μ₀ • (y : X) - T (y : X) = (μ₀ • (1 : X →L[ℂ] X) - T) (y : X)
  simp

private lemma hasSVEPAt_rangePowSubRestrict {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hsvep : HasSVEPAt T μ₀) (n : ℕ) :
    HasSVEPAt (rangePowSubRestrict T μ₀ n) μ₀ := by
  let W := LinearMap.range (((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) ^ n)
  intro c r hμ₀ g hg hker μ hμ
  let f : ℂ → X := fun z ↦ W.subtypeL (g z)
  have hf : AnalyticOnNhd ℂ f (Metric.ball c r) := W.subtypeL.comp_analyticOnNhd hg
  have hf_ker : ∀ z ∈ Metric.ball c r, (z • (1 : X →L[ℂ] X) - T) (f z) = 0 := fun z hz ↦
    congrArg (Subtype.val : W → X) (hker z hz)
  exact Subtype.ext (hsvep c r hμ₀ f hf hf_ker hμ)

private lemma val_rangePowRestrict_pow_apply (A : X →L[ℂ] X) (n k : ℕ)
    (y : LinearMap.range ((A : Module.End ℂ X) ^ n)) :
    (((rangePowRestrict A n).toLinearMap ^ k) y : X) = ((A : Module.End ℂ X) ^ k) (y : X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, pow_succ', _root_.mul_apply_eq_comp]
      exact congrArg A ih

private lemma hasFiniteAscent_rangePowRestrict_iff (A : X →L[ℂ] X) (n : ℕ) :
    Module.End.HasFiniteAscent (rangePowRestrict A n).toLinearMap ↔
      Module.End.HasFiniteAscent (A : Module.End ℂ X) := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨n + d, le_antisymm (LinearMap.ker_pow_le_succ _ _) fun x hx ↦ ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, le_antisymm (LinearMap.ker_pow_le_succ _ _) fun y hy ↦ ?_⟩⟩
  · let y : LinearMap.range ((A : Module.End ℂ X) ^ n) := ⟨((A : Module.End ℂ X) ^ n) x, ⟨x, rfl⟩⟩
    have hy : y ∈ LinearMap.ker ((rangePowRestrict A n).toLinearMap ^ (d + 1)) := by
      rw [LinearMap.mem_ker]; apply Subtype.ext
      rw [val_rangePowRestrict_pow_apply, ← _root_.mul_apply_eq_comp, ← pow_add,
        Nat.add_right_comm d 1 n, Nat.add_comm d n]
      exact LinearMap.mem_ker.mp hx
    rw [← hd, LinearMap.mem_ker] at hy
    rw [LinearMap.mem_ker, add_comm n d, pow_add, _root_.mul_apply_eq_comp]
    exact (val_rangePowRestrict_pow_apply A n d y).symm.trans (congrArg Subtype.val hy)
  · have hyX : (y : X) ∈ LinearMap.ker ((A : Module.End ℂ X) ^ (p + 1)) := by
      rw [LinearMap.mem_ker, ← val_rangePowRestrict_pow_apply]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hy)
    rw [← hp, LinearMap.mem_ker] at hyX
    rw [LinearMap.mem_ker]; apply Subtype.ext
    exact (val_rangePowRestrict_pow_apply A n p y).trans hyX

end LocalizedSVEPHelpers

section LocalizedSVEP

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma notMem_derivedSet_approxPointSpectrum_of_isUpperSemiFredholm_of_hasFiniteAscent
    {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : (μ₀ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm)
    (hasc : Module.End.HasFiniteAscent
      ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X)) :
    μ₀ ∉ derivedSet T.approximatePointSpectrum := by
  let A₀ : X →L[ℂ] X := μ₀ • (1 : X →L[ℂ] X) - T
  obtain ⟨d, hd⟩ := hasc
  let Yd := LinearMap.range ((A₀ : Module.End ℂ X) ^ d)
  have hYd_closed : IsClosed (Yd : Set X) :=
    Papers.arxiv_2402_10170.IsUpperSemiFredholm.isClosed_range_pow hA₀ d
  let : CompleteSpace Yd := hYd_closed.completeSpace_coe
  let B₀ : Yd →L[ℂ] Yd := rangePowRestrict A₀ d
  have hB₀_up : B₀.IsUpperSemiFredholm :=
    Papers.arxiv_2402_10170.IsUpperSemiFredholm.isUpperSemiFredholm_rangePowRestrict hA₀ d
  have hB₀_ker : B₀.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ⟨y, hy⟩ hyk
    have hyk' : y ∈ LinearMap.ker ((A₀ : Module.End ℂ X) ^ 1) := by
      rw [pow_one, LinearMap.mem_ker]; exact congrArg Subtype.val (LinearMap.mem_ker.mp hyk)
    have hdisj := hd.disjoint_ker_pow_range_pow 1
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj y hyk' hy)
  have hB₀_null : B₀.nullity = 0 := B₀.nullity_eq_zero_iff.mpr hB₀_ker
  obtain ⟨ε₁, hε₁, hball₁⟩ := hA₀.exists_pos_norm_sub_lt
  obtain ⟨ε₂, hε₂, hball₂⟩ := hB₀_up.exists_pos_norm_sub_lt
  rw [notMem_derivedSet_iff_exists_pos]
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun μ hpos hlt ↦ ?_⟩
  have hμ_ne : μ - μ₀ ≠ 0 := norm_pos_iff.mp hpos
  let Aμ : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - T
  let Bμ : Yd →L[ℂ] Yd := B₀ + (μ - μ₀) • (1 : Yd →L[ℂ] Yd)
  have hAμ_eq : Aμ = A₀ + (μ - μ₀) • (1 : X →L[ℂ] X) := by
    dsimp [Aμ, A₀]; rw [sub_smul]; abel
  have hnormA : ‖Aμ - A₀‖ < ε₁ := by
    rw [hAμ_eq, add_sub_cancel_left]
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans_lt <|
      (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans_lt
        (hlt.trans_le (min_le_left _ _))
  have hnormB : ‖Bμ - B₀‖ < ε₂ := by
    rw [show Bμ - B₀ = (μ - μ₀) • (1 : Yd →L[ℂ] Yd) by dsimp [Bμ]; abel]
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans_lt <|
      (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans_lt
        (hlt.trans_le (min_le_right _ _))
  have hAμ_up : Aμ.IsUpperSemiFredholm := (hball₁ Aμ hnormA).1
  have hBμ_null : Bμ.nullity = 0 := by
    have hle := (hball₂ Bμ hnormB).2.1
    rw [hB₀_null] at hle
    exact le_bot_iff.mp hle
  have hBμ_inj : Function.Injective Bμ :=
    LinearMap.ker_eq_bot.mp (Bμ.nullity_eq_zero_iff.mp hBμ_null)
  have hAμ_inj : Function.Injective Aμ := by
    refine (injective_iff_map_eq_zero Aμ).mpr fun x hx ↦ ?_
    have hAx : A₀ x = (-(μ - μ₀)) • x := by
      have hx' : A₀ x + (μ - μ₀) • x = 0 := by
        simpa [hAμ_eq] using hx
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hx'
    have hpow : ∀ k : ℕ, ((A₀ : Module.End ℂ X) ^ k) x = (-(μ - μ₀)) ^ k • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ', _root_.mul_apply_eq_comp]
          change A₀ (((A₀ : Module.End ℂ X) ^ k) x) = (-(μ - μ₀)) ^ (k + 1) • x
          rw [ih, map_smul, hAx, smul_smul, mul_comm, ← pow_succ']
    have hx_mem : x ∈ Yd := by
      refine ⟨((-(μ - μ₀)) ^ d)⁻¹ • x, ?_⟩
      rw [map_smul, hpow d, smul_smul, inv_mul_cancel₀ (pow_ne_zero d (neg_ne_zero.mpr hμ_ne)),
        one_smul]
    have hBy : Bμ ⟨x, hx_mem⟩ = 0 := by
      apply Subtype.ext
      change A₀ x + (μ - μ₀) • x = 0
      simpa [hAμ_eq] using hx
    exact congrArg Subtype.val (hBμ_inj (hBy.trans (map_zero Bμ).symm))
  exact (notMem_approximatePointSpectrum_iff_injective_and_isClosed_range T μ).mpr
    ⟨hAμ_inj, hAμ_up.isClosed_range⟩

private lemma exists_ball_not_hasSVEPAt_of_closed_invariant_surjective
    {T : X →L[ℂ] X} {μ₀ : ℂ} {Z : Submodule ℂ X}
    (hZ_closed : IsClosed (Z : Set X))
    (hZ_inv : ∀ z ∈ Z, (μ₀ • (1 : X →L[ℂ] X) - T) z ∈ Z)
    (hZ_surj : ∀ y ∈ Z, ∃ z ∈ Z, (μ₀ • (1 : X →L[ℂ] X) - T) z = y)
    (hZ_ker : ∃ v₀ ∈ Z, v₀ ≠ 0 ∧ (μ₀ • (1 : X →L[ℂ] X) - T) v₀ = 0) :
    ∃ r > 0, ∀ μ₁ ∈ Metric.ball μ₀ r, ¬ HasSVEPAt T μ₁ := by
  let A₀ : X →L[ℂ] X := μ₀ • (1 : X →L[ℂ] X) - T
  let : CompleteSpace Z := hZ_closed.completeSpace_coe
  let AZ : Z →L[ℂ] Z := (A₀.comp Z.subtypeL).codRestrict Z fun z ↦ hZ_inv z.1 z.2
  have hAZ_surj : Function.Surjective AZ := fun y ↦
    let ⟨z, hzZ, hAz⟩ := hZ_surj y.1 y.2; ⟨⟨z, hzZ⟩, Subtype.ext hAz⟩
  obtain ⟨v₀_val, hv₀_mem, hv₀_ne_X, hv₀_Az⟩ := hZ_ker
  let v₀ : Z := ⟨v₀_val, hv₀_mem⟩
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hv₀_ne_X (congrArg Subtype.val h)
  have hAZ_v₀ : AZ v₀ = 0 := Subtype.ext hv₀_Az
  obtain ⟨C, hC, hpre⟩ := AZ.exists_preimage_norm_le hAZ_surj
  choose pre hpre_eq hpre_norm using hpre
  let v : ℕ → Z := fun k ↦ Nat.rec v₀ (fun _ u ↦ pre (-u)) k
  have hv_zero : v 0 = v₀ := rfl
  have hv_succ (k : ℕ) : AZ (v (k + 1)) = -v k := hpre_eq (-v k)
  have hv_norm (k : ℕ) : ‖v k‖ ≤ C ^ k * ‖v₀‖ := by
    induction k with
    | zero => simp [v]
    | succ k ih =>
        calc ‖v (k + 1)‖ = ‖pre (-v k)‖ := rfl
          _ ≤ C * ‖-v k‖ := hpre_norm (-v k)
          _ = C * ‖v k‖ := by rw [norm_neg]
          _ ≤ C * (C ^ k * ‖v₀‖) := mul_le_mul_of_nonneg_left ih hC.le
          _ = C ^ (k + 1) * ‖v₀‖ := by rw [pow_succ', mul_assoc]
  let r : ℝ := (C + 1)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  let p : FormalMultilinearSeries ℂ ℂ X :=
    fun k ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (v k).1
  have hp_radius : ENNReal.ofReal r ≤ p.radius := by
    let rnn : ℝ≥0 := ⟨r, hr.le⟩
    rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
    refine p.le_radius_of_bound ‖v₀‖ fun k ↦ ?_
    have hCr : C * r ≤ 1 := by
      dsimp [r]; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
    calc ‖p k‖ * (rnn : ℝ) ^ k = ‖v k‖ * r ^ k := by
          rw [ContinuousMultilinearMap.norm_mkPiRing]; rfl
      _ ≤ (C ^ k * ‖v₀‖) * r ^ k := mul_le_mul_of_nonneg_right (hv_norm k) (pow_nonneg hr.le k)
      _ = (C * r) ^ k * ‖v₀‖ := by rw [mul_pow]; ring
      _ ≤ 1 ^ k * ‖v₀‖ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCr k)
          (norm_nonneg _)
      _ = ‖v₀‖ := by simp
  let f : ℂ → X := fun μ ↦ p.sum (μ - μ₀)
  have hmem_eb {μ : ℂ} (hμ : μ ∈ Metric.ball μ₀ r) : μ - μ₀ ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    have hdist : ‖μ - μ₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hμ
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hdist |>.trans_le hp_radius
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball μ₀ r) := fun μ hμ ↦
    (p.analyticOnNhd _ (hmem_eb hμ)).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
  have hf_μ₀ : f μ₀ = v₀.1 := by
    have hzero : HasSum (fun n : ℕ ↦ p n fun _ ↦ (0 : ℂ)) v₀.1 := by
      convert hasSum_single (α := X) 0 fun n hn ↦ ?_
      · simp [p, hv_zero]
      · simp [p, hn]
    simpa [f, FormalMultilinearSeries.sum] using hzero.tsum_eq
  have hf_ker : ∀ μ ∈ Metric.ball μ₀ r, (μ • (1 : X →L[ℂ] X) - T) (f μ) = 0 := by
    intro μ hμ
    have hsum : HasSum (fun n : ℕ ↦ (μ - μ₀) ^ n • (v n).1) (f μ) := by
      simpa [f, p, ContinuousMultilinearMap.mkPiRing_apply] using p.hasSum (hmem_eb hμ)
    have hsum_A : HasSum (fun n : ℕ ↦ (μ - μ₀) ^ n • A₀ (v n).1) (A₀ (f μ)) := by
      simpa only [map_smul] using A₀.hasSum hsum
    have hsum_A' : HasSum
        (fun m : ℕ ↦ (μ - μ₀) ^ (m + 1) • A₀ (v (m + 1)).1) (A₀ (f μ)) := by
      have hdrop := (hasSum_nat_add_iff' (k := 1)
        (f := fun n : ℕ ↦ (μ - μ₀) ^ n • A₀ (v n).1)).mpr hsum_A
      have h0sum : ∑ i ∈ Finset.range 1, (μ - μ₀) ^ i • A₀ (v i).1 = 0 := by
        simp [hv_zero, show A₀ v₀.1 = 0 from congrArg Subtype.val hAZ_v₀]
      rwa [h0sum, sub_zero] at hdrop
    have hsum_B : HasSum (fun m : ℕ ↦ (μ - μ₀) ^ (m + 1) • (v m).1) ((μ - μ₀) • f μ) := by
      simpa only [pow_succ', mul_smul] using hsum.const_smul (μ - μ₀)
    have hzero_term (m : ℕ) :
        (μ - μ₀) ^ (m + 1) • A₀ (v (m + 1)).1 + (μ - μ₀) ^ (m + 1) • (v m).1 = 0 := by
      rw [show A₀ (v (m + 1)).1 = -(v m).1 from congrArg Subtype.val (hv_succ m),
        smul_neg, neg_add_cancel]
    have heq0 : A₀ (f μ) + (μ - μ₀) • f μ = 0 :=
      HasSum.unique (hsum_A'.add hsum_B) (by simp [hzero_term, hasSum_zero])
    have hshift : μ • (1 : X →L[ℂ] X) - T = A₀ + (μ - μ₀) • (1 : X →L[ℂ] X) := by
      dsimp [A₀]; rw [sub_smul]; abel
    rw [hshift, add_apply, smul_apply, one_apply_eq_self]
    exact heq0
  refine ⟨r, hr, fun μ₁ hμ₁ hsvep ↦ ?_⟩
  have hvanish : Set.EqOn f 0 (Metric.ball μ₀ r) :=
    (hasSVEPAt_iff_isOpen_isPreconnected T μ₁).mp hsvep (Metric.ball μ₀ r)
      Metric.isOpen_ball (convex_ball μ₀ r).isPreconnected hμ₁ f hf_an hf_ker
  have hf_zero : f μ₀ = 0 := hvanish (Metric.mem_ball_self hr)
  rw [hf_μ₀] at hf_zero
  exact hv₀_ne (Subtype.ext hf_zero)

private lemma exists_ball_not_hasSVEPAt_of_isUpperSemiFredholm_of_not_hasFiniteAscent
    {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : (μ₀ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm)
    (hnot : ¬ Module.End.HasFiniteAscent
      ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X)) :
    ∃ r > 0, ∀ μ₁ ∈ Metric.ball μ₀ r, ¬ HasSVEPAt T μ₁ := by
  let A₀ : X →L[ℂ] X := μ₀ • (1 : X →L[ℂ] X) - T
  let R : ℕ → Submodule ℂ X := fun n ↦ LinearMap.range ((A₀ : Module.End ℂ X) ^ n)
  have hR_anti : Antitone R := LinearMap.range_pow_antitone (A₀ : Module.End ℂ X)
  let Y : Submodule ℂ X := ⨅ n : ℕ, R n
  have hY_closed : IsClosed (Y : Set X) := by
    rw [show (Y : Set X) = ⋂ n : ℕ, (R n : Set X) by ext x; simp [Y]]
    exact isClosed_iInter fun n ↦
      Papers.arxiv_2402_10170.IsUpperSemiFredholm.isClosed_range_pow hA₀ n
  let K : ℕ → Submodule ℂ A₀.ker := fun n ↦ Submodule.comap A₀.ker.subtype (R n)
  have hK_anti : Antitone K := fun m n hmn ↦ Submodule.comap_mono (hR_anti hmn)
  have : FiniteDimensional ℂ A₀.ker := hA₀.finite_ker
  let d : ℕ → ℕ := fun n ↦ Module.finrank ℂ (K n)
  have hd_anti : Antitone d := fun m n hmn ↦ Submodule.finrank_mono (hK_anti hmn)
  obtain ⟨m₀, ⟨N, hN_eq⟩, hm₀_min⟩ :=
    WellFounded.has_min Nat.lt_wfRel.wf (Set.range d) ⟨d 0, 0, rfl⟩
  have hK_stab : ∀ m : ℕ, N ≤ m → K m = K N := fun m hm ↦ by
    refine Submodule.eq_of_le_of_finrank_eq (hK_anti hm) (le_antisymm (hd_anti hm) ?_)
    exact not_lt.mp fun hlt ↦ hm₀_min (d m) ⟨m, rfl⟩ (hN_eq ▸ hlt)
  have hnot_le : ¬ LinearMap.ker ((A₀ : Module.End ℂ X) ^ (N + 1)) ≤
      LinearMap.ker ((A₀ : Module.End ℂ X) ^ N) := fun hle ↦
    hnot ⟨N, le_antisymm (LinearMap.ker_pow_le_succ (A₀ : Module.End ℂ X) N) hle⟩
  obtain ⟨x₀, hx₀_succ, hx₀_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  let v₀_val : X := ((A₀ : Module.End ℂ X) ^ N) x₀
  have hv₀_ne_X : v₀_val ≠ 0 := fun h ↦ hx₀_not (LinearMap.mem_ker.mpr h)
  have hv₀_ker : v₀_val ∈ A₀.ker := by
    rw [LinearMap.mem_ker]
    change (A₀ : Module.End ℂ X) (((A₀ : Module.End ℂ X) ^ N) x₀) = 0
    rw [← _root_.mul_apply_eq_comp, ← pow_succ']
    exact LinearMap.mem_ker.mp hx₀_succ
  have hv₀_RN : v₀_val ∈ R N := ⟨x₀, rfl⟩
  have hv₀_mem : v₀_val ∈ Y := by
    rw [Submodule.mem_iInf]
    intro m
    rcases le_total m N with hmN | hNm
    · exact hR_anti hmN hv₀_RN
    · have hkN : (⟨v₀_val, hv₀_ker⟩ : A₀.ker) ∈ K N := hv₀_RN
      rwa [← hK_stab m hNm] at hkN
  have hY_inv : ∀ y ∈ Y, A₀ y ∈ Y := fun y hy ↦ by
    rw [Submodule.mem_iInf] at hy ⊢
    intro m
    obtain ⟨w, hw⟩ := hy m
    refine ⟨A₀ w, ?_⟩
    change ((A₀ : Module.End ℂ X) ^ m) ((A₀ : Module.End ℂ X) w) = A₀ y
    rw [← _root_.mul_apply_eq_comp, ← pow_succ, pow_succ', _root_.mul_apply_eq_comp]
    exact congrArg A₀ hw
  have hY_surj : ∀ y ∈ Y, ∃ z ∈ Y, A₀ z = y := by
    intro y hy
    obtain ⟨w, hw⟩ : y ∈ R (N + 1) := (Submodule.mem_iInf R).mp hy (N + 1)
    let z_val : X := ((A₀ : Module.End ℂ X) ^ N) w
    have hz_RN : z_val ∈ R N := ⟨w, rfl⟩
    have hAz : A₀ z_val = y := by
      change ((A₀ : Module.End ℂ X) * (A₀ : Module.End ℂ X) ^ N) w = y
      rwa [← pow_succ']
    refine ⟨z_val, ?_, hAz⟩
    rw [Submodule.mem_iInf]
    intro m
    rcases le_total m N with hmN | hNm
    · exact hR_anti hmN hz_RN
    · obtain ⟨u, hu⟩ : y ∈ R (m + 1) := (Submodule.mem_iInf R).mp hy (m + 1)
      let z'_val : X := ((A₀ : Module.End ℂ X) ^ m) u
      have hz'_Rm : z'_val ∈ R m := ⟨u, rfl⟩
      have hAz' : A₀ z'_val = y := by
        change ((A₀ : Module.End ℂ X) * (A₀ : Module.End ℂ X) ^ m) u = y
        rwa [← pow_succ']
      have hdiff_ker : z_val - z'_val ∈ A₀.ker := by
        rw [LinearMap.mem_ker, map_sub]; change A₀ z_val - A₀ z'_val = 0; rw [hAz, hAz', sub_self]
      have hdiff_KN : (⟨z_val - z'_val, hdiff_ker⟩ : A₀.ker) ∈ K N :=
        (R N).sub_mem hz_RN (hR_anti hNm hz'_Rm)
      rw [← hK_stab m hNm] at hdiff_KN
      simpa using (R m).add_mem (hdiff_KN : z_val - z'_val ∈ R m) hz'_Rm
  exact exists_ball_not_hasSVEPAt_of_closed_invariant_surjective hY_closed hY_inv hY_surj
    ⟨v₀_val, hv₀_mem, hv₀_ne_X, LinearMap.mem_ker.mp hv₀_ker⟩

/-- If $\mu_0 I - T \in \Phi_+(X)$ fails to have finite ascent, then some open ball around
$\mu_0$ is contained in $\mathfrak{S}_a(T)$. -/
theorem exists_ball_subset_approxPointSpectrum_of_isUpperSemiFredholm_not_finiteAscent
    {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : (μ₀ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm)
    (hnot : ¬ Module.End.HasFiniteAscent
      ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X)) :
    ∃ r > 0, Metric.ball μ₀ r ⊆ T.approximatePointSpectrum := by
  obtain ⟨r, hr, hball⟩ :=
    exists_ball_not_hasSVEPAt_of_isUpperSemiFredholm_of_not_hasFiniteAscent hA₀ hnot
  refine ⟨r, hr, fun μ₁ hμ₁ ↦ ?_⟩
  by_contra hnot_ap
  exact hball μ₁ hμ₁ (hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum fun hacc ↦
    hnot_ap ((isClosed_iff_derivedSet_subset T.approximatePointSpectrum).mp
      T.isClosed_approximatePointSpectrum hacc))

/-- Localized SVEP equivalence on $\Phi_+(X)$: if $\mu_0 I - T \in \Phi_+(X)$, then $T$ has SVEP at
$\mu_0$ if and only if $\mu_0 I - T$ has finite ascent. -/
theorem hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : (μ₀ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm) :
    HasSVEPAt T μ₀ ↔
      Module.End.HasFiniteAscent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) := by
  refine ⟨fun hsvep ↦ ?_, hasSVEPAt_of_hasFiniteAscent⟩
  by_contra hnot
  obtain ⟨r, hr, hball⟩ :=
    exists_ball_not_hasSVEPAt_of_isUpperSemiFredholm_of_not_hasFiniteAscent hA₀ hnot
  exact hball μ₀ (Metric.mem_ball_self hr) hsvep

/-- Ascent-$< \infty$ form of `hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiFredholm`. -/
theorem hasSVEPAt_iff_ascent_lt_top_of_isUpperSemiFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : (μ₀ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm) :
    HasSVEPAt T μ₀ ↔
      Module.End.ascent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) < ⊤ :=
  (hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiFredholm hA₀).trans
    (Module.End.ascent_lt_top_iff _).symm

/-- Localized SVEP equivalence on $\Phi_+(X)$: if $\mu_0 I - T \in \Phi_+(X)$, then $T$ has SVEP at
$\mu_0$ if and only if $\mathfrak{S}_a(T)$ does not cluster at $\mu_0$. -/
theorem hasSVEPAt_iff_notMem_derivedSet_approximatePointSpectrum_of_isUpperSemiFredholm
    {T : X →L[ℂ] X} {μ₀ : ℂ} (hA₀ : (μ₀ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm) :
    HasSVEPAt T μ₀ ↔ μ₀ ∉ derivedSet T.approximatePointSpectrum :=
  ⟨fun hsvep ↦
    notMem_derivedSet_approxPointSpectrum_of_isUpperSemiFredholm_of_hasFiniteAscent hA₀
      ((hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiFredholm hA₀).mp hsvep),
   hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum⟩

private lemma isUpperSemiFredholm_of_isBanachLowerSemiFredholm_of_hasFiniteAscent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} (hLF : IsBanachLowerSemiFredholm A)
    (hasc : Module.End.HasFiniteAscent (A : Module.End ℂ E)) :
    A.IsUpperSemiFredholm :=
  .of_isClosed_range_of_finite_ker A hLF.isClosed_range <|
    LinearMap.hasFiniteKernel_of_hasFiniteCokernel_of_hasFiniteAscent
      ((isBanachLowerSemiFredholm_iff_cofg_range A).mp hLF) hasc

private lemma isClosed_range_pow_of_isBanachLowerSemiFredholm {A : X →L[ℂ] X}
    (hLF : IsBanachLowerSemiFredholm A) (m : ℕ) :
    IsClosed (LinearMap.range ((A : Module.End ℂ X) ^ m) : Set X) := by
  have hcofg : (A ^ m).range.CoFG := by
    change Module.Finite ℂ (X ⧸ LinearMap.range (((A ^ m : X →L[ℂ] X) : Module.End ℂ X)))
    rw [ContinuousLinearMap.toLinearMap_pow]
    exact hasFiniteCokernel_pow ((isBanachLowerSemiFredholm_iff_cofg_range A).mp hLF) m
  simpa [ContinuousLinearMap.toLinearMap_pow] using
    ((isBanachLowerSemiFredholm_iff_cofg_range (A ^ m)).mpr hcofg).isClosed_range

private lemma exists_ball_not_hasSVEPAt_of_isBanachLowerSemiFredholm_of_not_hasFiniteAscent
    {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hLF : IsBanachLowerSemiFredholm (μ₀ • (1 : X →L[ℂ] X) - T))
    (hnot : ¬ Module.End.HasFiniteAscent
      ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X)) :
    ∃ r > 0, ∀ μ₁ ∈ Metric.ball μ₀ r, ¬ HasSVEPAt T μ₁ := by
  let A₀ : X →L[ℂ] X := μ₀ • (1 : X →L[ℂ] X) - T
  by_cases hfin_ker : FiniteDimensional ℂ A₀.ker
  · exact exists_ball_not_hasSVEPAt_of_isUpperSemiFredholm_of_not_hasFiniteAscent
      (.of_isClosed_range_of_finite_ker A₀ hLF.isClosed_range hfin_ker) hnot
  let R : ℕ → Submodule ℂ X := fun m ↦ LinearMap.range ((A₀ : Module.End ℂ X) ^ m)
  have hR_anti : Antitone R := LinearMap.range_pow_antitone (A₀ : Module.End ℂ X)
  have hR_fin : ∀ m : ℕ, FiniteDimensional ℂ (X ⧸ R m) :=
    hasFiniteCokernel_pow ((isBanachLowerSemiFredholm_iff_cofg_range A₀).mp hLF)
  let Z : Submodule ℂ X := ⨅ m : ℕ, R m
  have hZ_closed : IsClosed (Z : Set X) := by
    rw [show (Z : Set X) = ⋂ m : ℕ, (R m : Set X) by ext x; simp [Z]]
    exact isClosed_iInter (isClosed_range_pow_of_isBanachLowerSemiFredholm hLF)
  have hZ_inv : ∀ z ∈ Z, A₀ z ∈ Z := fun z hz ↦ by
    rw [Submodule.mem_iInf] at hz ⊢
    intro m
    obtain ⟨w, hw⟩ := hz m
    refine ⟨A₀ w, ?_⟩
    change ((A₀ : Module.End ℂ X) ^ m) ((A₀ : Module.End ℂ X) w) = A₀ z
    rw [← _root_.mul_apply_eq_comp, ← pow_succ, pow_succ', _root_.mul_apply_eq_comp]
    exact congrArg A₀ hw
  have hmap_R (m : ℕ) {x : X} (hx : x ∈ R m) : A₀ x ∈ R (m + 1) := by
    obtain ⟨w, rfl⟩ := hx
    exact ⟨w, by rw [pow_succ', _root_.mul_apply_eq_comp]; rfl⟩
  let Q (m : ℕ) : Submodule ℂ (X ⧸ R (m + 1)) := Submodule.map (R (m + 1)).mkQ (R m)
  have hQ_fin (m : ℕ) : FiniteDimensional ℂ (Q m) := by have := hR_fin (m + 1); infer_instance
  let Φ (m : ℕ) : (X ⧸ R (m + 1)) →ₗ[ℂ] (X ⧸ R (m + 2)) :=
    Submodule.mapQ (R (m + 1)) (R (m + 2)) (A₀ : X →ₗ[ℂ] X) fun _ hx ↦ hmap_R (m + 1) hx
  let ψ (m : ℕ) : Q m →ₗ[ℂ] Q (m + 1) :=
    ((Φ m).domRestrict (Q m)).codRestrict (Q (m + 1)) <| by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨A₀ x, hmap_R m hx, rfl⟩
  have hψ_surj (m : ℕ) : Function.Surjective (ψ m) := by
    rintro ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩⟩
    refine ⟨⟨(R (m + 1)).mkQ (((A₀ : Module.End ℂ X) ^ m) w), ⟨_, ⟨w, rfl⟩, rfl⟩⟩, Subtype.ext ?_⟩
    change (R (m + 2)).mkQ (A₀ (((A₀ : Module.End ℂ X) ^ m) w)) =
      (R (m + 2)).mkQ (((A₀ : Module.End ℂ X) ^ (m + 1)) w)
    rw [pow_succ', _root_.mul_apply_eq_comp]; rfl
  let d : ℕ → ℕ := fun m ↦ Module.finrank ℂ (Q m)
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun m ↦ by
    have := hQ_fin m; have := hQ_fin (m + 1)
    have hsum := (ψ m).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (hψ_surj m), finrank_top] at hsum
    dsimp only [d]; omega
  obtain ⟨m₀, ⟨N, hN_eq⟩, hm₀_min⟩ :=
    WellFounded.has_min Nat.lt_wfRel.wf (Set.range d) ⟨d 0, 0, rfl⟩
  have hstar : ∀ m ≥ N, ∀ x ∈ R m, A₀ x ∈ R (m + 2) → x ∈ R (m + 1) := by
    intro m hm x hx hAx
    have := hQ_fin m; have := hQ_fin (m + 1)
    have hd_eq : d (m + 1) = d m :=
      le_antisymm (hd_anti (Nat.le_succ m)) <| not_lt.mp fun hlt ↦
        hm₀_min (d (m + 1)) ⟨m + 1, rfl⟩ (hN_eq ▸ hlt.trans_le (hd_anti hm))
    have hsum := (ψ m).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (hψ_surj m), finrank_top] at hsum
    have hker0 : LinearMap.ker (ψ m) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by dsimp only [d] at hd_eq; omega)
    let q : Q m := ⟨(R (m + 1)).mkQ x, ⟨x, hx, rfl⟩⟩
    have hψq : ψ m q = 0 := Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr hAx)
    have hq0 : q = 0 := (Submodule.mem_bot ℂ).mp (hker0 ▸ LinearMap.mem_ker.mpr hψq)
    have hmk : (R (m + 1)).mkQ x = 0 := congrArg Subtype.val hq0
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
  have hZ_of_RN : ∀ z ∈ R N, (∀ k : ℕ, A₀ z ∈ R (N + k + 2)) → z ∈ Z := by
    intro z hzN hAz
    have hNk : ∀ k : ℕ, z ∈ R (N + k) := fun k ↦ by
      induction k with
      | zero => simpa using hzN
      | succ k ih => exact hstar (N + k) (Nat.le_add_right N k) z ih (hAz k)
    rw [Submodule.mem_iInf]
    intro m
    rcases le_total m N with hmN | hNm
    · exact hR_anti hmN hzN
    · simpa [Nat.add_sub_of_le hNm] using hNk (m - N)
  have hZ_surj : ∀ y ∈ Z, ∃ z ∈ Z, A₀ z = y := by
    intro y hy
    obtain ⟨w, hw⟩ : y ∈ R (N + 1) := (Submodule.mem_iInf R).mp hy (N + 1)
    let z : X := ((A₀ : Module.End ℂ X) ^ N) w
    have hAz : A₀ z = y := by
      change ((A₀ : Module.End ℂ X) * (A₀ : Module.End ℂ X) ^ N) w = y
      rwa [← pow_succ']
    exact ⟨z, hZ_of_RN z ⟨w, rfl⟩ fun k ↦ hAz ▸ (Submodule.mem_iInf R).mp hy (N + k + 2), hAz⟩
  have hnot_inj : ¬ Function.Injective ((R N).mkQ.domRestrict A₀.ker) := fun hinj ↦ by
    have := hR_fin N; exact hfin_ker (FiniteDimensional.of_injective _ hinj)
  rw [injective_iff_map_eq_zero, not_forall] at hnot_inj
  obtain ⟨u, hu⟩ := hnot_inj
  push Not at hu
  obtain ⟨hu_mk, hu_ne⟩ := hu
  have hv₀_Z : u.1 ∈ Z := hZ_of_RN u.1 ((Submodule.Quotient.mk_eq_zero _).mp hu_mk) fun _ ↦
    (show A₀ u.1 = 0 from u.2) ▸ zero_mem _
  exact exists_ball_not_hasSVEPAt_of_closed_invariant_surjective hZ_closed hZ_inv hZ_surj
    ⟨u.1, hv₀_Z, fun h ↦ hu_ne (Subtype.ext h), u.2⟩

/-- Localized SVEP equivalence for Banach lower semi-Fredholm operators: if
$\beta(\mu_0 I - T) < \infty$, then $T$ has SVEP at $\mu_0$ if and only if $\mu_0 I - T$ has finite
ascent. -/
theorem hasSVEPAt_iff_hasFiniteAscent_of_isBanachLowerSemiFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsBanachLowerSemiFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔
      Module.End.HasFiniteAscent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) := by
  refine ⟨fun hsvep ↦ ?_, hasSVEPAt_of_hasFiniteAscent⟩
  by_contra hnot
  obtain ⟨r, hr, hball⟩ :=
    exists_ball_not_hasSVEPAt_of_isBanachLowerSemiFredholm_of_not_hasFiniteAscent hA₀ hnot
  exact hball μ₀ (Metric.mem_ball_self hr) hsvep

/-- Ascent-$< \infty$ form of `hasSVEPAt_iff_hasFiniteAscent_of_isBanachLowerSemiFredholm`. -/
theorem hasSVEPAt_iff_ascent_lt_top_of_isBanachLowerSemiFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsBanachLowerSemiFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔
      Module.End.ascent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) < ⊤ :=
  (hasSVEPAt_iff_hasFiniteAscent_of_isBanachLowerSemiFredholm hA₀).trans
    (Module.End.ascent_lt_top_iff _).symm

/-- Localized SVEP equivalence for Banach lower semi-Fredholm operators: if
$\beta(\mu_0 I - T) < \infty$, then $T$ has SVEP at $\mu_0$ if and only if $\mathfrak{S}_a(T)$ does
not cluster at $\mu_0$. -/
theorem hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isBanachLowerSemiFredholm
    {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsBanachLowerSemiFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔ μ₀ ∉ derivedSet T.approximatePointSpectrum :=
  ⟨fun hsvep ↦ by
    have hasc := (hasSVEPAt_iff_hasFiniteAscent_of_isBanachLowerSemiFredholm hA₀).mp hsvep
    exact notMem_derivedSet_approxPointSpectrum_of_isUpperSemiFredholm_of_hasFiniteAscent
      (isUpperSemiFredholm_of_isBanachLowerSemiFredholm_of_hasFiniteAscent hA₀ hasc) hasc,
   hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum⟩

/-- Localized SVEP equivalence for Fredholm operators: if $\mu_0 I - T$ is Fredholm, then $T$ has
SVEP at $\mu_0$ if and only if $\mu_0 I - T$ has finite ascent. -/
theorem hasSVEPAt_iff_hasFiniteAscent_of_isFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : (μ₀ • (1 : X →L[ℂ] X) - T).IsFredholm) :
    HasSVEPAt T μ₀ ↔
      Module.End.HasFiniteAscent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) :=
  hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiFredholm hA₀.isUpperSemiFredholm

/-- Ascent-$< \infty$ form of `hasSVEPAt_iff_hasFiniteAscent_of_isFredholm`. -/
theorem hasSVEPAt_iff_ascent_lt_top_of_isFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : (μ₀ • (1 : X →L[ℂ] X) - T).IsFredholm) :
    HasSVEPAt T μ₀ ↔
      Module.End.ascent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) < ⊤ :=
  hasSVEPAt_iff_ascent_lt_top_of_isUpperSemiFredholm hA₀.isUpperSemiFredholm

/-- Localized SVEP equivalence for Fredholm operators: if $\mu_0 I - T$ is Fredholm, then $T$ has
SVEP at $\mu_0$ if and only if $\mathfrak{S}_a(T)$ does not cluster at $\mu_0$. -/
theorem hasSVEPAt_iff_notMem_derivedSet_approximatePointSpectrum_of_isFredholm
    {T : X →L[ℂ] X} {μ₀ : ℂ} (hA₀ : (μ₀ • (1 : X →L[ℂ] X) - T).IsFredholm) :
    HasSVEPAt T μ₀ ↔ μ₀ ∉ derivedSet T.approximatePointSpectrum :=
  hasSVEPAt_iff_notMem_derivedSet_approximatePointSpectrum_of_isUpperSemiFredholm
    hA₀.isUpperSemiFredholm

private lemma notMem_derivedSet_approxPointSpectrum_of_isUpperSemiBFredholm_of_hasFiniteAscent
    {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hBF : IsUpperSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T))
    (hasc : Module.End.HasFiniteAscent
      ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X)) :
    μ₀ ∉ derivedSet T.approximatePointSpectrum := by
  let A₀ : X →L[ℂ] X := μ₀ • (1 : X →L[ℂ] X) - T
  obtain ⟨n, hWn_closed, hAn_up⟩ := hBF
  let Wn := LinearMap.range ((A₀ : Module.End ℂ X) ^ n)
  let : CompleteSpace Wn := hWn_closed.completeSpace_coe
  let TW : Wn →L[ℂ] Wn := rangePowSubRestrict T μ₀ n
  have hTW_sub : μ₀ • (1 : Wn →L[ℂ] Wn) - TW = rangePowRestrict A₀ n :=
    smul_one_sub_rangePowSubRestrict T μ₀ n
  have hTW_up : (μ₀ • (1 : Wn →L[ℂ] Wn) - TW).IsUpperSemiFredholm := hTW_sub ▸ hAn_up
  have hTW_asc : Module.End.HasFiniteAscent
      ((μ₀ • (1 : Wn →L[ℂ] Wn) - TW : Wn →L[ℂ] Wn) : Module.End ℂ Wn) := by
    rw [hTW_sub]; exact (hasFiniteAscent_rangePowRestrict_iff A₀ n).mpr hasc
  have hnot_TW : μ₀ ∉ derivedSet TW.approximatePointSpectrum :=
    notMem_derivedSet_approxPointSpectrum_of_isUpperSemiFredholm_of_hasFiniteAscent hTW_up hTW_asc
  obtain ⟨ε₁, hε₁, hpunct⟩ :=
    IsUpperSemiBFredholm.exists_pos_punctured_isUpperSemiFredholm_and_extendedIndex_eq
      hWn_closed hAn_up
  obtain ⟨ε₂, hε₂, hball_TW⟩ := notMem_derivedSet_iff_exists_pos.mp hnot_TW
  rw [notMem_derivedSet_iff_exists_pos]
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun μ hpos hlt ↦ ?_⟩
  have hpos' : 0 < ‖μ₀ - μ‖ := by rwa [norm_sub_rev]
  have hlt₁ : ‖μ₀ - μ‖ < ε₁ := by
    rw [norm_sub_rev]; exact hlt.trans_le (min_le_left _ _)
  have hlt₂ : ‖μ - μ₀‖ < ε₂ := hlt.trans_le (min_le_right _ _)
  have hAμ_eq : μ • (1 : X →L[ℂ] X) - T = A₀ - (μ₀ - μ) • (1 : X →L[ℂ] X) := by
    dsimp [A₀]; rw [sub_smul]; abel
  have hAμ_up : (μ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm :=
    hAμ_eq ▸ (hpunct (μ₀ - μ) hpos' hlt₁).1
  have hTW_inj : Function.Injective (μ • (1 : Wn →L[ℂ] Wn) - TW) :=
    ((notMem_approximatePointSpectrum_iff_injective_and_isClosed_range TW μ).mp
      (hball_TW μ hpos hlt₂)).1
  have hAμ_inj : Function.Injective (μ • (1 : X →L[ℂ] X) - T) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    have hAx : A₀ x = (μ₀ - μ) • x := by
      rw [hAμ_eq, sub_apply, smul_apply, one_apply_eq_self] at hx
      exact sub_eq_zero.mp hx
    have hpow : ∀ k : ℕ, ((A₀ : Module.End ℂ X) ^ k) x = (μ₀ - μ) ^ k • x := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ', _root_.mul_apply_eq_comp]
          change A₀ (((A₀ : Module.End ℂ X) ^ k) x) = (μ₀ - μ) ^ (k + 1) • x
          rw [ih, map_smul, hAx, smul_smul, mul_comm, ← pow_succ']
    have hx_mem : x ∈ Wn := ⟨((μ₀ - μ) ^ n)⁻¹ • x, by
      rw [map_smul, hpow n, smul_smul, inv_mul_cancel₀ (pow_ne_zero n (norm_pos_iff.mp hpos')),
        one_smul]⟩
    have hTWx : (μ • (1 : Wn →L[ℂ] Wn) - TW) ⟨x, hx_mem⟩ = 0 := Subtype.ext hx
    exact congrArg Subtype.val (hTW_inj (hTWx.trans (map_zero _).symm))
  exact (notMem_approximatePointSpectrum_iff_injective_and_isClosed_range T μ).mpr
    ⟨hAμ_inj, hAμ_up.isClosed_range⟩

/-- Localized SVEP equivalence for upper semi B-Fredholm operators: if $\mu_0 I - T$ is upper semi
B-Fredholm, then $T$ has SVEP at $\mu_0$ if and only if $\mu_0 I - T$ has finite ascent. -/
theorem hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiBFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsUpperSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔
      Module.End.HasFiniteAscent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) := by
  refine ⟨fun hsvep ↦ ?_, hasSVEPAt_of_hasFiniteAscent⟩
  obtain ⟨n, hWn_closed, hAn_up⟩ := hA₀
  let : CompleteSpace (LinearMap.range
    (((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) ^ n)) :=
    hWn_closed.completeSpace_coe
  have hTW_up : (μ₀ • (1 : _ →L[ℂ] _) - rangePowSubRestrict T μ₀ n).IsUpperSemiFredholm :=
    (smul_one_sub_rangePowSubRestrict T μ₀ n) ▸ hAn_up
  have hasc_W := (hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiFredholm hTW_up).mp
    (hasSVEPAt_rangePowSubRestrict hsvep n)
  rw [smul_one_sub_rangePowSubRestrict] at hasc_W
  exact (hasFiniteAscent_rangePowRestrict_iff _ n).mp hasc_W

/-- Ascent-$< \infty$ form of `hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiBFredholm`. -/
theorem hasSVEPAt_iff_ascent_lt_top_of_isUpperSemiBFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsUpperSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔
      Module.End.ascent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) < ⊤ :=
  (hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiBFredholm hA₀).trans
    (Module.End.ascent_lt_top_iff _).symm

/-- Localized SVEP equivalence for upper semi B-Fredholm operators: if $\mu_0 I - T$ is upper semi
B-Fredholm, then $T$ has SVEP at $\mu_0$ if and only if $\mathfrak{S}_a(T)$ does not cluster at
$\mu_0$. -/
theorem hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isUpperSemiBFredholm
    {T : X →L[ℂ] X} {μ₀ : ℂ} (hA₀ : IsUpperSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔ μ₀ ∉ derivedSet T.approximatePointSpectrum :=
  ⟨fun hsvep ↦
    notMem_derivedSet_approxPointSpectrum_of_isUpperSemiBFredholm_of_hasFiniteAscent hA₀
      ((hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiBFredholm hA₀).mp hsvep),
   hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum⟩

/-- Localized SVEP equivalence for lower semi B-Fredholm operators: if $\mu_0 I - T$ is lower semi
B-Fredholm, then $T$ has SVEP at $\mu_0$ if and only if $\mu_0 I - T$ has finite ascent. -/
theorem hasSVEPAt_iff_hasFiniteAscent_of_isLowerSemiBFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsLowerSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔
      Module.End.HasFiniteAscent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) := by
  refine ⟨fun hsvep ↦ ?_, hasSVEPAt_of_hasFiniteAscent⟩
  obtain ⟨n, hWn_closed, hAn_lf⟩ := hA₀
  let : CompleteSpace (LinearMap.range
    (((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) ^ n)) :=
    hWn_closed.completeSpace_coe
  have hTW_lf : IsBanachLowerSemiFredholm (μ₀ • (1 : _ →L[ℂ] _) - rangePowSubRestrict T μ₀ n) :=
    (smul_one_sub_rangePowSubRestrict T μ₀ n) ▸ hAn_lf
  have hasc_W := (hasSVEPAt_iff_hasFiniteAscent_of_isBanachLowerSemiFredholm hTW_lf).mp
    (hasSVEPAt_rangePowSubRestrict hsvep n)
  rw [smul_one_sub_rangePowSubRestrict] at hasc_W
  exact (hasFiniteAscent_rangePowRestrict_iff _ n).mp hasc_W

/-- Ascent-$< \infty$ form of `hasSVEPAt_iff_hasFiniteAscent_of_isLowerSemiBFredholm`. -/
theorem hasSVEPAt_iff_ascent_lt_top_of_isLowerSemiBFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsLowerSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔
      Module.End.ascent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) < ⊤ :=
  (hasSVEPAt_iff_hasFiniteAscent_of_isLowerSemiBFredholm hA₀).trans
    (Module.End.ascent_lt_top_iff _).symm

/-- Localized SVEP equivalence for lower semi B-Fredholm operators: if $\mu_0 I - T$ is lower semi
B-Fredholm, then $T$ has SVEP at $\mu_0$ if and only if $\mathfrak{S}_a(T)$ does not cluster at
$\mu_0$. -/
theorem hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isLowerSemiBFredholm
    {T : X →L[ℂ] X} {μ₀ : ℂ} (hA₀ : IsLowerSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔ μ₀ ∉ derivedSet T.approximatePointSpectrum := by
  refine ⟨fun hsvep ↦ ?_, hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum⟩
  have hasc := (hasSVEPAt_iff_hasFiniteAscent_of_isLowerSemiBFredholm hA₀).mp hsvep
  obtain ⟨n, hWn_closed, hAn_lf⟩ := hA₀
  let : CompleteSpace (LinearMap.range
    (((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) ^ n)) :=
    hWn_closed.completeSpace_coe
  have hAn_up := isUpperSemiFredholm_of_isBanachLowerSemiFredholm_of_hasFiniteAscent hAn_lf
    ((hasFiniteAscent_rangePowRestrict_iff _ n).mpr hasc)
  exact notMem_derivedSet_approxPointSpectrum_of_isUpperSemiBFredholm_of_hasFiniteAscent
    ⟨n, hWn_closed, hAn_up⟩ hasc

/-- Localized SVEP equivalence for B-Fredholm operators: if $\mu_0 I - T$ is B-Fredholm, then $T$
has SVEP at $\mu_0$ if and only if $\mu_0 I - T$ has finite ascent. -/
theorem hasSVEPAt_iff_hasFiniteAscent_of_isBFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔
      Module.End.HasFiniteAscent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) :=
  hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiBFredholm hA₀.isUpperSemiBFredholm

/-- Ascent-$< \infty$ form of `hasSVEPAt_iff_hasFiniteAscent_of_isBFredholm`. -/
theorem hasSVEPAt_iff_ascent_lt_top_of_isBFredholm {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔
      Module.End.ascent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) < ⊤ :=
  hasSVEPAt_iff_ascent_lt_top_of_isUpperSemiBFredholm hA₀.isUpperSemiBFredholm

/-- Localized SVEP equivalence for B-Fredholm operators: if $\mu_0 I - T$ is B-Fredholm, then $T$
has SVEP at $\mu_0$ if and only if $\mathfrak{S}_a(T)$ does not cluster at $\mu_0$. -/
theorem hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isBFredholm
    {T : X →L[ℂ] X} {μ₀ : ℂ} (hA₀ : IsBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔ μ₀ ∉ derivedSet T.approximatePointSpectrum :=
  hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isUpperSemiBFredholm
    hA₀.isUpperSemiBFredholm

/-- Unified localized SVEP equivalence across all Fredholm-type classes: if $\mu_0 I - T$ is upper
or lower semi B-Fredholm (which subsumes upper/lower semi-Fredholm, Fredholm, and B-Fredholm), then
$T$ has SVEP at $\mu_0$ if and only if $\mu_0 I - T$ has finite ascent. -/
theorem hasSVEPAt_iff_hasFiniteAscent_of_bFredholmType {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsUpperSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T) ∨
      IsLowerSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔
      Module.End.HasFiniteAscent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) := by
  rcases hA₀ with h | h
  · exact hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiBFredholm h
  · exact hasSVEPAt_iff_hasFiniteAscent_of_isLowerSemiBFredholm h

/-- Ascent-$< \infty$ form of `hasSVEPAt_iff_hasFiniteAscent_of_bFredholmType`. -/
theorem hasSVEPAt_iff_ascent_lt_top_of_bFredholmType {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsUpperSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T) ∨
      IsLowerSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔
      Module.End.ascent ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) < ⊤ :=
  (hasSVEPAt_iff_hasFiniteAscent_of_bFredholmType hA₀).trans
    (Module.End.ascent_lt_top_iff _).symm

/-- Unified localized SVEP equivalence across all Fredholm-type classes: if $\mu_0 I - T$ is upper
or lower semi B-Fredholm (which subsumes upper/lower semi-Fredholm, Fredholm, and B-Fredholm), then
$T$ has SVEP at $\mu_0$ if and only if $\mathfrak{S}_a(T)$ does not cluster at $\mu_0$. -/
theorem hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_bFredholmType
    {T : X →L[ℂ] X} {μ₀ : ℂ}
    (hA₀ : IsUpperSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T) ∨
      IsLowerSemiBFredholm (μ₀ • (1 : X →L[ℂ] X) - T)) :
    HasSVEPAt T μ₀ ↔ μ₀ ∉ derivedSet T.approximatePointSpectrum := by
  rcases hA₀ with h | h
  · exact hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isUpperSemiBFredholm h
  · exact hasSVEPAt_iff_notMem_derivedSet_approxPointSpectrum_of_isLowerSemiBFredholm h

/-- Component constancy of SVEP on the upper semi-Fredholm resolvent: if $\Omega \subseteq
\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$ is preconnected and $T$ has SVEP at some $\mu_0 \in
\Omega$, then $T$ has SVEP at every $\mu \in \Omega$. -/
theorem hasSVEPAt_on_isPreconnected_compl_upperSemiFredholmSpectrum {T : X →L[ℂ] X}
    {Ω : Set ℂ} (hΩ_pre : IsPreconnected Ω)
    (hΩ_sub : Ω ⊆ (T.upperSemiFredholmSpectrum ℂ)ᶜ)
    {μ₀ : ℂ} (hμ₀Ω : μ₀ ∈ Ω) (hμ₀_svep : HasSVEPAt T μ₀) :
    ∀ μ ∈ Ω, HasSVEPAt T μ := by
  let U : Set ℂ := (T.upperSemiFredholmSpectrum ℂ)ᶜ ∩ (derivedSet T.approximatePointSpectrum)ᶜ
  let V : Set ℂ := {μ : ℂ | μ ∈ (T.upperSemiFredholmSpectrum ℂ)ᶜ ∧ ¬ HasSVEPAt T μ}
  have hU_open : IsOpen U :=
    (isClosed_upperSemiFredholmSpectrum T).isOpen_compl.inter
      (isClosed_derivedSet T.approximatePointSpectrum).isOpen_compl
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro μ ⟨hμ_uf, hμ_not⟩
    have hA : (μ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm := by
      rwa [Set.mem_compl_iff, mem_upperSemiFredholmSpectrum_iff_smul_one_sub, not_not] at hμ_uf
    have hnot_asc : ¬ Module.End.HasFiniteAscent
        ((μ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) :=
      fun hasc ↦ hμ_not (hasSVEPAt_of_hasFiniteAscent hasc)
    obtain ⟨r₁, hr₁, hball₁⟩ :=
      exists_ball_not_hasSVEPAt_of_isUpperSemiFredholm_of_not_hasFiniteAscent hA hnot_asc
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp
      ((isClosed_upperSemiFredholmSpectrum T).isOpen_compl.mem_nhds hμ_uf)
    exact Filter.mem_of_superset (Metric.ball_mem_nhds μ (lt_min hr₁ hr₂)) fun z hz ↦
      ⟨hball₂ (Metric.ball_subset_ball (min_le_right _ _) hz),
       hball₁ z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩
  have hΩ_sub_UV : Ω ⊆ U ∪ V := by
    intro μ hμΩ
    have hμ_uf : μ ∈ (T.upperSemiFredholmSpectrum ℂ)ᶜ := hΩ_sub hμΩ
    have hA : (μ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm := by
      rwa [Set.mem_compl_iff, mem_upperSemiFredholmSpectrum_iff_smul_one_sub, not_not] at hμ_uf
    by_cases hsvep : HasSVEPAt T μ
    · exact Or.inl ⟨hμ_uf,
        (hasSVEPAt_iff_notMem_derivedSet_approximatePointSpectrum_of_isUpperSemiFredholm hA).mp
          hsvep⟩
    · exact Or.inr ⟨hμ_uf, hsvep⟩
  have hUV_disj : Disjoint U V := Set.disjoint_left.mpr fun μ ⟨_, hμ_not⟩ ⟨_, hnot⟩ ↦
    hnot (hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum hμ_not)
  have hμ₀_U : μ₀ ∈ U := by
    have hμ₀_uf : μ₀ ∈ (T.upperSemiFredholmSpectrum ℂ)ᶜ := hΩ_sub hμ₀Ω
    have hA₀ : (μ₀ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm := by
      rwa [Set.mem_compl_iff, mem_upperSemiFredholmSpectrum_iff_smul_one_sub, not_not] at hμ₀_uf
    exact ⟨hμ₀_uf,
      (hasSVEPAt_iff_notMem_derivedSet_approximatePointSpectrum_of_isUpperSemiFredholm hA₀).mp
        hμ₀_svep⟩
  have hΩ_sub_U : Ω ⊆ U := by
    by_contra hnot_sub
    obtain ⟨μ₁, hμ₁Ω, hμ₁_nU⟩ := Set.not_subset.mp hnot_sub
    have hμ₁_V : μ₁ ∈ V := (hΩ_sub_UV hμ₁Ω).resolve_left hμ₁_nU
    obtain ⟨μ, -, hμU, hμV⟩ := hΩ_pre U V hU_open hV_open hΩ_sub_UV
      ⟨μ₀, hμ₀Ω, hμ₀_U⟩ ⟨μ₁, hμ₁Ω, hμ₁_V⟩
    exact Set.disjoint_left.mp hUV_disj hμU hμV
  intro μ hμΩ
  exact hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum (hΩ_sub_U hμΩ).2

end LocalizedSVEP

end Papers.arxiv_2402_10170
