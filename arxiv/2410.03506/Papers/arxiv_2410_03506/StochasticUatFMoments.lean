module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.StochasticGaussianMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-!
# Stochastic Independence, Orthogonal Sums, and Symbol Moments

Independence and second-moment decomposition machinery supporting the Section II-B Use-and-Then-
Forget (UatF) downlink derivation for `arXiv:2410.03506v1`:

1. **Disjoint-primitive and cross-AP independence**: independence of arbitrary measurable functions
   of disjoint subsets of primitive random variables on `CFMIMOOutcome`, AP-level channel/pilot
   blocks `apChannelData`, and independence between true channels/residuals and pilot-based MMSE
   estimates across distinct users, groups, and services.
2. **Orthogonal sum and symbol-weighted sum packages**: second-moment additivity across APs and
   independent zero-mean unit-variance data/noise symbols.
3. **Symbol and receiver noise moments**: $L^2$ integrability, zero mean, unit second moment, and
   joint mutual independence for unicast/multicast data symbols and receiver noises.
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators ComplexConjugate ENNReal NNReal
open MeasureTheory ProbabilityTheory

section PrimitiveIndependence

variable {N U M : Type*} {K : M → Type*} {L τ : ℕ}

private lemma measurable_cfMIMOPrimRV (k : CFMIMOPrimIndex N U M K) :
    Measurable (cfMIMOPrimRV (N := N) (U := U) (M := M) (K := K) (L := L) (τ := τ) k) := by
  rcases k with (nu | (mnk | n)) | (u | (m | (u | mk)))
  · rw [show cfMIMOPrimRV (.inl (.inl nu)) = fun ω : CFMIMOOutcome N U M K L τ ↦
        .inl (outcomeUnicastFading ω nu.1 nu.2) from funext (cfMIMOPrimRV_unicastFading nu)]
    exact measurable_inl.comp (measurable_outcomeUnicastFading nu.1 nu.2)
  · rw [show cfMIMOPrimRV (.inl (.inr (.inl mnk))) = fun ω : CFMIMOOutcome N U M K L τ ↦
        .inl (outcomeMulticastFading ω mnk.1 mnk.2.1 mnk.2.2) from
      funext (cfMIMOPrimRV_multicastFading mnk)]
    exact measurable_inl.comp (measurable_outcomeMulticastFading mnk.1 mnk.2.1 mnk.2.2)
  · rw [show cfMIMOPrimRV (.inl (.inr (.inr n))) = fun ω : CFMIMOOutcome N U M K L τ ↦
        .inr (.inl (outcomePilotNoise ω n)) from funext (cfMIMOPrimRV_pilotNoise n)]
    exact measurable_inr.comp (measurable_inl.comp (measurable_outcomePilotNoise n))
  · rw [show cfMIMOPrimRV (.inr (.inl u)) = fun ω : CFMIMOOutcome N U M K L τ ↦
        .inr (.inr (outcomeUnicastSymbol ω u)) from funext (cfMIMOPrimRV_unicastSymbol u)]
    exact measurable_inr.comp (measurable_inr.comp (measurable_outcomeUnicastSymbol u))
  · rw [show cfMIMOPrimRV (.inr (.inr (.inl m))) = fun ω : CFMIMOOutcome N U M K L τ ↦
        .inr (.inr (outcomeMulticastSymbol ω m)) from funext (cfMIMOPrimRV_multicastSymbol m)]
    exact measurable_inr.comp (measurable_inr.comp (measurable_outcomeMulticastSymbol m))
  · rw [show cfMIMOPrimRV (.inr (.inr (.inr (.inl u)))) = fun ω : CFMIMOOutcome N U M K L τ ↦
        .inr (.inr (outcomeUnicastNoise ω u)) from funext (cfMIMOPrimRV_unicastNoise u)]
    exact measurable_inr.comp (measurable_inr.comp (measurable_outcomeUnicastNoise u))
  · rw [show cfMIMOPrimRV (.inr (.inr (.inr (.inr mk)))) = fun ω : CFMIMOOutcome N U M K L τ ↦
        .inr (.inr (outcomeMulticastNoise ω mk.1 mk.2)) from
      funext (cfMIMOPrimRV_multicastNoise mk)]
    exact measurable_inr.comp (measurable_inr.comp (measurable_outcomeMulticastNoise mk.1 mk.2))

/-- Disjoint sets of primitive random variables on `CFMIMOOutcome` generate independent measurable
functions under `cfMIMOProbMeasure`. -/
theorem indepFun_of_disjoint_primSet [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {μ_q : U → Measure ℂ} {μ_qmc : M → Measure ℂ}
    {μ_w : U → Measure ℂ} {μ_wmc : (Σ m : M, K m) → Measure ℂ}
    [∀ u, IsProbabilityMeasure (μ_q u)] [∀ m, IsProbabilityMeasure (μ_qmc m)]
    [∀ u, IsProbabilityMeasure (μ_w u)] [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
    {S T : Set (CFMIMOPrimIndex N U M K)} (hST : Disjoint S T)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : (S → CFMIMOPrimVal L τ) → α} {g : (T → CFMIMOPrimVal L τ) → β}
    (hf : Measurable f) (hg : Measurable g) :
    (fun ω : CFMIMOOutcome N U M K L τ ↦ f fun i ↦ cfMIMOPrimRV i.1 ω) ⟂ᵢ[
      cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω : CFMIMOOutcome N U M K L τ ↦ g fun j ↦ cfMIMOPrimRV j.1 ω) :=
  ((iIndepFun_allPrimitives_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc).indepFun_set S T hST
    measurable_cfMIMOPrimRV).comp hf hg

/-- All channel fading and uplink pilot noise primitives attached to AP `n`. -/
def apChannelData (n : N) (ω : CFMIMOOutcome N U M K L τ) :
    (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ :=
  (outcomeUnicastFading ω n, fun mk ↦ outcomeMulticastFading ω mk.1 n mk.2, outcomePilotNoise ω n)

/-- Unfolding lemma for `apChannelData`. -/
lemma apChannelData_def (n : N) (ω : CFMIMOOutcome N U M K L τ) :
    apChannelData n ω =
      (outcomeUnicastFading ω n, fun mk ↦ outcomeMulticastFading ω mk.1 n mk.2,
        outcomePilotNoise ω n) := by rfl

/-- Measurability of `apChannelData n`. -/
@[fun_prop]
theorem measurable_apChannelData (n : N) :
    Measurable (apChannelData (N := N) (U := U) (M := M) (K := K) (L := L) (τ := τ) n) :=
  (Measurable.of_eval fun u ↦ measurable_outcomeUnicastFading n u).prodMk
    ((Measurable.of_eval fun (mk : Σ m : M, K m) ↦
      measurable_outcomeMulticastFading mk.1 n mk.2).prodMk (measurable_outcomePilotNoise n))

/-- The channel and pilot-noise blocks at two distinct APs $n_1 \ne n_2$ are independent under
`cfMIMOProbMeasure`. -/
theorem indepFun_apChannelData_of_ne [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    {μ_q : U → Measure ℂ} {μ_qmc : M → Measure ℂ}
    {μ_w : U → Measure ℂ} {μ_wmc : (Σ m : M, K m) → Measure ℂ}
    [∀ u, IsProbabilityMeasure (μ_q u)] [∀ m, IsProbabilityMeasure (μ_qmc m)]
    [∀ u, IsProbabilityMeasure (μ_w u)] [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
    {n₁ n₂ : N} (hn : n₁ ≠ n₂) :
    apChannelData (N := N) (U := U) (M := M) (K := K) (L := L) (τ := τ) n₁ ⟂ᵢ[
      cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      apChannelData (N := N) (U := U) (M := M) (K := K) (L := L) (τ := τ) n₂ := by
  let apSet (n : N) : Set (CFMIMOPrimIndex N U M K) :=
    {p | (∃ u, p = .inl (.inl (n, u))) ∨ (∃ m k, p = .inl (.inr (.inl ⟨m, (n, k)⟩))) ∨
      p = .inl (.inr (.inr n))}
  have hdisj : Disjoint (apSet n₁) (apSet n₂) := by
    refine Set.disjoint_left.mpr fun p h1 h2 ↦ ?_
    rcases h1 with ⟨u₁, rfl⟩ | ⟨m₁, k₁, rfl⟩ | rfl
    · rcases h2 with ⟨u₂, h⟩ | ⟨_, _, h⟩ | h <;> cases h; exact hn rfl
    · rcases h2 with ⟨_, h⟩ | ⟨m₂, k₂, h⟩ | h <;> cases h; exact hn rfl
    · rcases h2 with ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> cases h; exact hn rfl
  let extAP (n : N) :
      (apSet n → CFMIMOPrimVal L τ) →
        (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ :=
    fun blk ↦
      (fun u ↦ Sum.elim id (fun _ ↦ 0) (blk ⟨.inl (.inl (n, u)), Or.inl ⟨u, rfl⟩⟩),
       fun mk ↦ Sum.elim id (fun _ ↦ 0)
         (blk ⟨.inl (.inr (.inl ⟨mk.1, (n, mk.2)⟩)), Or.inr (Or.inl ⟨mk.1, mk.2, rfl⟩)⟩),
       Sum.elim (fun _ ↦ 0) (Sum.elim id (fun _ ↦ 0))
         (blk ⟨.inl (.inr (.inr n)), Or.inr (Or.inr rfl)⟩))
  have hm_ext (n : N) : Measurable (extAP n) :=
    (Measurable.of_eval fun _ ↦ (measurable_id.sumElim measurable_const).comp
      (measurable_pi_apply _)).prodMk
      ((Measurable.of_eval fun _ ↦ (measurable_id.sumElim measurable_const).comp
        (measurable_pi_apply _)).prodMk
        ((measurable_const.sumElim (measurable_id.sumElim measurable_const)).comp
          (measurable_pi_apply _)))
  have h := indepFun_of_disjoint_primSet (μ_q := μ_q) (μ_qmc := μ_qmc) (μ_w := μ_w)
    (μ_wmc := μ_wmc) hdisj (hm_ext n₁) (hm_ext n₂)
  have h1 : (fun ω ↦ extAP n₁ fun i ↦ cfMIMOPrimRV i.1 ω) = apChannelData n₁ := by
    ext ω <;> simp [apChannelData, extAP]
  have h2 : (fun ω ↦ extAP n₂ fun i ↦ cfMIMOPrimRV i.1 ω) = apChannelData n₂ := by
    ext ω <;> simp [apChannelData, extAP]
  rwa [h1, h2] at h

/-- AP-local unicast channel vector as a measurable function of `apChannelData n ω`. -/
noncomputable def apUnicastChannel (β : N → U → ℝ) (n : N) (u : U)
    (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ) :
    Fin L → ℂ :=
  unicastChannelVec (β n u) (d.1 u)

/-- Unfolding lemma for `apUnicastChannel`. -/
lemma apUnicastChannel_def (β : N → U → ℝ) (n : N) (u : U)
    (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ) :
    apUnicastChannel β n u d = unicastChannelVec (β n u) (d.1 u) := by rfl

/-- Measurability of `apUnicastChannel`. -/
@[fun_prop]
theorem measurable_apUnicastChannel (β : N → U → ℝ) (n : N) (u : U) :
    Measurable (apUnicastChannel (K := K) (L := L) (τ := τ) β n u) :=
  Measurable.of_eval fun _ ↦ by simp only [apUnicastChannel, unicastChannelVec_apply]; fun_prop

/-- Evaluating `apUnicastChannel` on `apChannelData n ω` yields `outcomeUnicastChannel`. -/
lemma apUnicastChannel_apChannelData (β : N → U → ℝ) (n : N) (u : U)
    (ω : CFMIMOOutcome N U M K L τ) :
    apUnicastChannel β n u (apChannelData n ω) = outcomeUnicastChannel β ω n u := by
  rw [apUnicastChannel, apChannelData, outcomeUnicastChannel_def]

/-- AP-local multicast channel vector as a measurable function of `apChannelData n ω`. -/
noncomputable def apMulticastChannel (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (n : N) (m : M) (k : K m)
    (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ) :
    Fin L → ℂ :=
  multicastChannelVec (lam_mc n m k) (d.2.1 ⟨m, k⟩)

/-- Unfolding lemma for `apMulticastChannel`. -/
lemma apMulticastChannel_def (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (n : N) (m : M) (k : K m)
    (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ) :
    apMulticastChannel lam_mc n m k d =
      multicastChannelVec (lam_mc n m k) (d.2.1 ⟨m, k⟩) := by rfl

/-- Measurability of `apMulticastChannel`. -/
@[fun_prop]
theorem measurable_apMulticastChannel (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (n : N) (m : M) (k : K m) :
    Measurable (apMulticastChannel (U := U) (L := L) (τ := τ) lam_mc n m k) :=
  Measurable.of_eval fun _ ↦ by
    simp only [apMulticastChannel, multicastChannelVec_apply]; fun_prop

/-- Evaluating `apMulticastChannel` on `apChannelData n ω` yields `outcomeMulticastChannel`. -/
lemma apMulticastChannel_apChannelData (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (n : N) (m : M) (k : K m) (ω : CFMIMOOutcome N U M K L τ) :
    apMulticastChannel (U := U) lam_mc n m k (apChannelData n ω) =
      outcomeMulticastChannel lam_mc ω n m k := by
  rw [apMulticastChannel, apChannelData, outcomeMulticastChannel_def]

/-- AP-local unicast MMSE channel estimate as a measurable function of `apChannelData n ω`. -/
noncomputable def apUnicastChannelEst [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (n : N) (u : U)
    (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ) :
    Fin L → ℂ :=
  unicastChannelEst τ p_ul (β n u)
    (projectPilot
      (receivedPilotMatrix p_ul (fun u' ↦ apUnicastChannel β n u' d)
        (fun m' k' ↦ apMulticastChannel (U := U) lam_mc n m' k' d) φ φ_mc (fun l s ↦ d.2.2 l s))
      (φ u))

/-- Unfolding lemma for `apUnicastChannelEst`. -/
lemma apUnicastChannelEst_def [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (n : N) (u : U)
    (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ) :
    apUnicastChannelEst p_ul β lam_mc φ φ_mc n u d =
      unicastChannelEst τ p_ul (β n u)
        (projectPilot
          (receivedPilotMatrix p_ul (fun u' ↦ apUnicastChannel β n u' d)
            (fun m' k' ↦ apMulticastChannel (U := U) lam_mc n m' k' d) φ φ_mc
            (fun l s ↦ d.2.2 l s))
          (φ u)) := by rfl

/-- Measurability of `apUnicastChannelEst`. -/
@[fun_prop]
theorem measurable_apUnicastChannelEst [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (n : N) (u : U) :
    Measurable (apUnicastChannelEst (L := L) (τ := τ) p_ul β lam_mc φ φ_mc n u) :=
  Measurable.of_eval fun _ ↦ by
    simp only [apUnicastChannelEst, unicastChannelEst_apply, projectPilot_apply,
      receivedPilotMatrix_apply]
    fun_prop

/-- Evaluating `apUnicastChannelEst` on `apChannelData n ω` yields `outcomeUnicastChannelEst`. -/
lemma apUnicastChannelEst_apChannelData [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (n : N) (u : U)
    (ω : CFMIMOOutcome N U M K L τ) :
    apUnicastChannelEst p_ul β lam_mc φ φ_mc n u (apChannelData n ω) =
      outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u := by
  simp only [apUnicastChannelEst, apChannelData, outcomeUnicastChannelEst_def,
    outcomeUnicastPilotProj_def, outcomeReceivedPilot_def, apUnicastChannel, apMulticastChannel,
    outcomeMulticastChannel_def]
  rw [show outcomeUnicastChannel β ω n = fun u' ↦ unicastChannelVec (β n u')
    (outcomeUnicastFading ω n u') from funext fun u' ↦ outcomeUnicastChannel_def β ω n u']

/-- AP-local aggregate multicast group estimate as a measurable function of `apChannelData n ω`. -/
noncomputable def apMulticastGroupChannelEst [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (n : N) (m : M)
    (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ) :
    Fin L → ℂ :=
  multicastGroupChannelEst τ p_ul (lam_mc n m)
    (projectPilot
      (receivedPilotMatrix p_ul (fun u' ↦ apUnicastChannel β n u' d)
        (fun m' k' ↦ apMulticastChannel (U := U) lam_mc n m' k' d) φ φ_mc (fun l s ↦ d.2.2 l s))
      (φ_mc m))

/-- Unfolding lemma for `apMulticastGroupChannelEst`. -/
lemma apMulticastGroupChannelEst_def [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (n : N) (m : M)
    (d : (U → Fin L → ℂ) × ((Σ m : M, K m) → Fin L → ℂ) × Matrix (Fin L) (Fin τ) ℂ) :
    apMulticastGroupChannelEst p_ul β lam_mc φ φ_mc n m d =
      multicastGroupChannelEst τ p_ul (lam_mc n m)
        (projectPilot
          (receivedPilotMatrix p_ul (fun u' ↦ apUnicastChannel β n u' d)
            (fun m' k' ↦ apMulticastChannel (U := U) lam_mc n m' k' d) φ φ_mc
            (fun l s ↦ d.2.2 l s))
          (φ_mc m)) := by rfl

/-- Measurability of `apMulticastGroupChannelEst`. -/
@[fun_prop]
theorem measurable_apMulticastGroupChannelEst [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (n : N) (m : M) :
    Measurable (apMulticastGroupChannelEst (L := L) (τ := τ) p_ul β lam_mc φ φ_mc n m) :=
  Measurable.of_eval fun _ ↦ by
    simp only [apMulticastGroupChannelEst, multicastGroupChannelEst_apply, projectPilot_apply,
      receivedPilotMatrix_apply]
    fun_prop

/-- Evaluating `apMulticastGroupChannelEst` on `apChannelData n ω` yields
`outcomeMulticastGroupChannelEst`. -/
lemma apMulticastGroupChannelEst_apChannelData [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (p_ul : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ) (n : N) (m : M)
    (ω : CFMIMOOutcome N U M K L τ) :
    apMulticastGroupChannelEst p_ul β lam_mc φ φ_mc n m (apChannelData n ω) =
      outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m := by
  simp only [apMulticastGroupChannelEst, apChannelData, outcomeMulticastGroupChannelEst_def,
    outcomeMulticastPilotProj_def, outcomeReceivedPilot_def, apUnicastChannel, apMulticastChannel,
    outcomeMulticastChannel_def]
  rw [show outcomeUnicastChannel β ω n = fun u' ↦ unicastChannelVec (β n u')
    (outcomeUnicastFading ω n u') from funext fun u' ↦ outcomeUnicastChannel_def β ω n u']

end PrimitiveIndependence

section CrossChannelIndependence

variable {N U M : Type*} {K : M → Type*} [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
  {L τ : ℕ} (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ) (μ_w : U → Measure ℂ)
  (μ_wmc : (Σ m : M, K m) → Measure ℂ) [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)] (p_ul : ℝ) (β : N → U → ℝ)
  (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)

private lemma indepFun_primVec_pilotComb {κ : Type*} [Fintype κ]
    (n : N) (p₀ : CFMIMOPrimIndex N U M K) (idx : κ → CFMIMOPrimIndex N U M K)
    (hp₀_ne : p₀ ≠ .inl (.inr (.inr n))) (hdisj : ∀ j : κ, idx j ≠ p₀)
    (c₀ c_est c_tp : ℂ) (w : κ → ℂ) (ψ : Fin τ → ℂ) :
    (fun ω : CFMIMOOutcome N U M K L τ ↦ fun l : Fin L ↦
        c₀ * Sum.elim id (fun _ ↦ 0) (cfMIMOPrimRV p₀ ω) l) ⟂ᵢ[
      cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω : CFMIMOOutcome N U M K L τ ↦ fun l : Fin L ↦
        c_est * (c_tp * (∑ j : κ, w j * Sum.elim id (fun _ ↦ 0) (cfMIMOPrimRV (idx j) ω) l) +
          projectPilot (fun l s ↦ outcomePilotNoise ω n l s) ψ l)) := by
  let S : Set (CFMIMOPrimIndex N U M K) := {p₀}
  let T : Set (CFMIMOPrimIndex N U M K) :=
    {p | (∃ j : κ, p = idx j) ∨ p = .inl (.inr (.inr n))}
  have hST : Disjoint S T := by
    refine Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rw [Set.mem_singleton_iff] at hp1; subst hp1
    rcases hp2 with ⟨j, h⟩ | h
    · exact hdisj j h.symm
    · exact hp₀_ne h
  let f : (S → CFMIMOPrimVal L τ) → Fin L → ℂ := fun blk l ↦
    c₀ * Sum.elim id (fun _ ↦ 0) (blk ⟨p₀, rfl⟩) l
  let g : (T → CFMIMOPrimVal L τ) → Fin L → ℂ := fun blk l ↦
    c_est * (c_tp * (∑ j : κ, w j * Sum.elim id (fun _ ↦ 0) (blk ⟨idx j, Or.inl ⟨j, rfl⟩⟩) l) +
      projectPilot
        (fun l s ↦ Sum.elim (fun _ ↦ 0) (Sum.elim id (fun _ ↦ 0))
          (blk ⟨.inl (.inr (.inr n)), Or.inr rfl⟩) l s)
        ψ l)
  have hf : Measurable f := Measurable.of_eval fun l ↦
    measurable_const.mul ((measurable_pi_apply l).comp
      ((measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)))
  have hg : Measurable g := by
    refine Measurable.of_eval fun l ↦ Measurable.mul measurable_const (Measurable.add
      (Measurable.mul measurable_const (Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.mul measurable_const ((measurable_pi_apply l).comp
          ((measurable_id.sumElim measurable_const).comp
            (measurable_pi_apply (⟨idx j, Or.inl ⟨j, rfl⟩⟩ : T)))))) ?_)
    simp only [projectPilot_apply]
    exact Finset.measurable_sum Finset.univ fun s _ ↦ Measurable.mul_const
      ((measurable_pi_apply s).comp ((measurable_pi_apply l).comp
        ((measurable_const.sumElim (measurable_id.sumElim measurable_const)).comp
          (measurable_pi_apply (⟨.inl (.inr (.inr n)), Or.inr rfl⟩ : T))))) _
  have h := indepFun_of_disjoint_primSet (μ_q := μ_q) (μ_qmc := μ_qmc) (μ_w := μ_w)
    (μ_wmc := μ_wmc) hST hf hg
  convert h using 1; ext ω l; simp [g]

/-- For $u' \ne u$, $\mathbf{c}_{n,u}$ is independent of $\mathbf{\hat{c}}_{n,u'}$. -/
theorem indepFun_unicastChannel_unicastChannelEst_ne [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (n : N) {u u' : U} (hu : u' ≠ u) :
    (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeUnicastChannel β ω n u) ⟂ᵢ[
      cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u') := by
  have h := indepFun_primVec_pilotComb (N := N) (U := U) (M := M) (K := K) (L := L)
    μ_q μ_qmc μ_w μ_wmc n (.inl (.inl (n, u))) (fun _ : Unit ↦ .inl (.inl (n, u')))
    (fun h ↦ by cases h) (fun _ h ↦ by cases h; exact hu rfl) (Real.sqrt (β n u) : ℂ)
    (unicastMMSECoeff (τ : ℝ) p_ul (β n u') : ℂ) (Real.sqrt ((τ : ℝ) * p_ul) : ℂ)
    (fun _ ↦ (Real.sqrt (β n u') : ℂ)) (φ u')
  convert h using 1
  · ext ω l; simp [outcomeUnicastChannel_def]
  · ext ω l
    rw [outcomeUnicastChannelEst_def, unicastChannelEst_apply, outcomeUnicastPilotProj_def,
      outcomeReceivedPilot_def, projectPilot_unicast_eq p_ul _ _ φ φ_mc _ h_orth u' l]
    simp [outcomeUnicastChannel_def]

/-- Under `cfMIMOProbMeasure`, $\mathbf{c}_{n,u}$ is independent of $\mathbf{\hat{t}}_{n,m}$. -/
theorem indepFun_unicastChannel_multicastGroupChannelEst [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (n : N) (u : U) (m : M) :
    (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeUnicastChannel β ω n u) ⟂ᵢ[
      cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω ↦ outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m) := by
  have h := indepFun_primVec_pilotComb (N := N) (U := U) (M := M) (K := K) (L := L)
    μ_q μ_qmc μ_w μ_wmc n (.inl (.inl (n, u))) (fun k : K m ↦ .inl (.inr (.inl ⟨m, (n, k)⟩)))
    (fun h ↦ by cases h) (fun _ h ↦ by cases h) (Real.sqrt (β n u) : ℂ)
    (multicastGroupMMSECoeff (τ : ℝ) p_ul (lam_mc n m) : ℂ) (Real.sqrt ((τ : ℝ) * p_ul) : ℂ)
    (fun k ↦ (Real.sqrt (lam_mc n m k) : ℂ)) (φ_mc m)
  convert h using 1
  · ext ω l; simp [outcomeUnicastChannel_def]
  · ext ω l
    rw [outcomeMulticastGroupChannelEst_def, multicastGroupChannelEst_apply,
      outcomeMulticastPilotProj_def, outcomeReceivedPilot_def,
      projectPilot_multicast_eq p_ul _ _ φ φ_mc _ h_orth m l]
    simp [outcomeMulticastChannel_def]

/-- For $m' \ne m$, $\mathbf{t}_{n,m,k}$ is independent of $\mathbf{\hat{t}}_{n,m'}$. -/
theorem indepFun_multicastChannel_multicastGroupChannelEst_ne [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (n : N) {m m' : M} (hm : m' ≠ m) (k : K m) :
    (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeMulticastChannel lam_mc ω n m k) ⟂ᵢ[
      cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω ↦ outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m') := by
  have h := indepFun_primVec_pilotComb (N := N) (U := U) (M := M) (K := K) (L := L)
    μ_q μ_qmc μ_w μ_wmc n (.inl (.inr (.inl ⟨m, (n, k)⟩)))
    (fun k' : K m' ↦ .inl (.inr (.inl ⟨m', (n, k')⟩)))
    (fun h ↦ by cases h) (fun _ h ↦ by cases h; exact hm rfl) (Real.sqrt (lam_mc n m k) : ℂ)
    (multicastGroupMMSECoeff (τ : ℝ) p_ul (lam_mc n m') : ℂ) (Real.sqrt ((τ : ℝ) * p_ul) : ℂ)
    (fun k' ↦ (Real.sqrt (lam_mc n m' k') : ℂ)) (φ_mc m')
  convert h using 1
  · ext ω l; simp [outcomeMulticastChannel_def]
  · ext ω l
    rw [outcomeMulticastGroupChannelEst_def, multicastGroupChannelEst_apply,
      outcomeMulticastPilotProj_def, outcomeReceivedPilot_def,
      projectPilot_multicast_eq p_ul _ _ φ φ_mc _ h_orth m' l]
    simp [outcomeMulticastChannel_def]

/-- Under `cfMIMOProbMeasure`, $\mathbf{t}_{n,m,k}$ is independent of $\mathbf{\hat{c}}_{n,u}$. -/
theorem indepFun_multicastChannel_unicastChannelEst [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (n : N) (m : M) (k : K m) (u : U) :
    (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeMulticastChannel lam_mc ω n m k) ⟂ᵢ[
      cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u) := by
  have h := indepFun_primVec_pilotComb (N := N) (U := U) (M := M) (K := K) (L := L)
    μ_q μ_qmc μ_w μ_wmc n (.inl (.inr (.inl ⟨m, (n, k)⟩))) (fun _ : Unit ↦ .inl (.inl (n, u)))
    (fun h ↦ by cases h) (fun _ h ↦ by cases h) (Real.sqrt (lam_mc n m k) : ℂ)
    (unicastMMSECoeff (τ : ℝ) p_ul (β n u) : ℂ) (Real.sqrt ((τ : ℝ) * p_ul) : ℂ)
    (fun _ ↦ (Real.sqrt (β n u) : ℂ)) (φ u)
  convert h using 1
  · ext ω l; simp [outcomeMulticastChannel_def]
  · ext ω l
    rw [outcomeUnicastChannelEst_def, unicastChannelEst_apply, outcomeUnicastPilotProj_def,
      outcomeReceivedPilot_def, projectPilot_unicast_eq p_ul _ _ φ φ_mc _ h_orth u l]
    simp [outcomeUnicastChannel_def]

/-- Under `cfMIMOProbMeasure`, the unicast MMSE residual $\mathbf{c}_{n,u} - \mathbf{\hat{c}}_{n,u}$
is independent of $\mathbf{\hat{c}}_{n,u}$ for every antenna count $L$. -/
theorem indepFun_unicastEstResidual_unicastChannelEst [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hβ : ∀ n u, 0 ≤ β n u)
    (n : N) (u : U) :
    (fun (ω : CFMIMOOutcome N U M K L τ) (l : Fin L) ↦
        outcomeUnicastChannel β ω n u l - outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l) ⟂ᵢ[
      cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u) := by
  have hbase := indepFun_unicastEstResidual_pilotProj_cfMIMOProbMeasure (L := L) μ_q μ_qmc μ_w
    μ_wmc p_ul β lam_mc φ φ_mc h_orth hp hβ n u
  have hmap : Measurable (unicastChannelEst (L := L) τ p_ul (β n u)) :=
    Measurable.of_eval fun _ ↦ by simp only [unicastChannelEst_apply]; fun_prop
  have hcomp := hbase.comp measurable_id hmap
  rwa [show (unicastChannelEst (L := L) τ p_ul (β n u) ∘ fun ω ↦
      outcomeUnicastPilotProj p_ul β lam_mc φ φ_mc ω n u) =
      fun ω ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u from
    funext fun ω ↦ (outcomeUnicastChannelEst_def p_ul β lam_mc φ φ_mc ω n u).symm] at hcomp

/-- Under `cfMIMOProbMeasure`, the multicast MMSE residual $\mathbf{t}_{n,m,k} -
\mathbf{\hat{t}}_{n,m,k}$ is independent of the group estimate $\mathbf{\hat{t}}_{n,m}$ for every
antenna count $L$. -/
theorem indepFun_multicastEstResidual_multicastGroupChannelEst [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (hlam : ∀ n m k, 0 ≤ lam_mc n m k)
    (n : N) (m : M) (k : K m) :
    (fun (ω : CFMIMOOutcome N U M K L τ) (l : Fin L) ↦
        outcomeMulticastChannel lam_mc ω n m k l -
          outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l) ⟂ᵢ[
      cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc]
      (fun ω ↦ outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m) := by
  have hbase := indepFun_multicastEstResidual_pilotProj_cfMIMOProbMeasure (L := L) μ_q μ_qmc
    μ_w μ_wmc p_ul β lam_mc φ φ_mc h_orth hp hlam n m k
  have hmap : Measurable (multicastGroupChannelEst (L := L) τ p_ul (lam_mc n m)) :=
    Measurable.of_eval fun _ ↦ by simp only [multicastGroupChannelEst_apply]; fun_prop
  have hcomp := hbase.comp measurable_id hmap
  rwa [show (multicastGroupChannelEst (L := L) τ p_ul (lam_mc n m) ∘ fun ω ↦
      outcomeMulticastPilotProj p_ul β lam_mc φ φ_mc ω n m) =
      fun ω ↦ outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m from
    funext fun ω ↦ (outcomeMulticastGroupChannelEst_def p_ul β lam_mc φ φ_mc ω n m).symm] at hcomp

end CrossChannelIndependence

section OrthogonalSumEngines

/-- A finite sum of pairwise-independent zero-mean $L^2$ complex random variables has finite second
moment, zero mean, and second moment equal to the sum of the individual second moments. -/
theorem integral_normSq_apSum_eq_sum {Ω N : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype N] {X : N → Ω → ℂ} (hmem : ∀ n, MemLp (X n) 2 P)
    (hmean : ∀ n, ∫ ω, X n ω ∂P = 0) (hind : ∀ n₁ n₂, n₁ ≠ n₂ → X n₁ ⟂ᵢ[P] X n₂) :
    MemLp (fun ω ↦ ∑ n : N, X n ω) 2 P ∧
    ∫ ω, (∑ n : N, X n ω) ∂P = 0 ∧
    ∫ ω, Complex.normSq (∑ n : N, X n ω) ∂P = ∑ n : N, ∫ ω, Complex.normSq (X n ω) ∂P := by
  classical
  have hsum_mem : MemLp (fun ω ↦ ∑ n : N, X n ω) 2 P := memLp_finsetSum Finset.univ fun n _ ↦ hmem n
  by_cases hSub : Subsingleton N
  · rcases isEmpty_or_nonempty N with hEmp | ⟨⟨n₀⟩⟩
    · refine ⟨hsum_mem, by simp, by simp⟩
    · have hsum_eq (ω : Ω) : ∑ n : N, X n ω = X n₀ ω :=
        Fintype.sum_subsingleton (fun n ↦ X n ω) n₀
      refine ⟨hsum_mem, ?_, ?_⟩
      · simp_rw [hsum_eq]; exact hmean n₀
      · simp_rw [hsum_eq, Fintype.sum_subsingleton (fun n ↦ ∫ ω, Complex.normSq (X n ω) ∂P) n₀]
  by_cases hAllZero : ∀ n : N, X n =ᵐ[P] 0
  · have hfin : ∀ᵐ ω ∂P, ∀ n ∈ (Finset.univ : Finset N), X n ω = 0 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun n _ ↦ hAllZero n
    have hsum_zero : (fun ω ↦ ∑ n : N, X n ω) =ᵐ[P] fun _ ↦ 0 :=
      hfin.mono fun ω hω ↦ Finset.sum_eq_zero fun n hn ↦ hω n hn
    have hns_zero : (fun ω ↦ Complex.normSq (∑ n : N, X n ω)) =ᵐ[P] fun _ ↦ 0 :=
      hfin.mono fun ω hω ↦ by simp [Finset.sum_eq_zero fun n hn ↦ hω n hn]
    refine ⟨hsum_mem, by rw [integral_congr_ae hsum_zero, integral_zero], ?_⟩
    rw [integral_congr_ae hns_zero, integral_zero]
    exact (Finset.sum_eq_zero fun n _ ↦ by
      have hn_zero : (fun ω ↦ Complex.normSq (X n ω)) =ᵐ[P] fun _ ↦ 0 :=
        (hAllZero n).mono fun ω hω ↦ by simp [show X n ω = 0 from hω]
      rw [integral_congr_ae hn_zero, integral_zero]).symm
  have : IsFiniteMeasure P := by
    obtain ⟨n₀, hn₀⟩ := not_forall.mp hAllZero
    rw [not_subsingleton_iff_nontrivial] at hSub; obtain ⟨n₁, n₂, h12⟩ := hSub.exists_pair_ne
    obtain ⟨n', hn'⟩ : ∃ n' : N, n₀ ≠ n' :=
      if h : n₀ = n₁ then ⟨n₂, h ▸ h12⟩ else ⟨n₁, h⟩
    let Y : Ω → ℂ := (hmem n₀).aestronglyMeasurable.aemeasurable.mk (X n₀)
    have hXY : X n₀ =ᵐ[P] Y := (hmem n₀).aestronglyMeasurable.aemeasurable.ae_eq_mk
    have hY_mem : MemLp Y 2 P := (hmem n₀).ae_eq hXY
    have hY_nz : ¬ (Y =ᵐ[P] 0) := fun hY0 ↦ hn₀ (hXY.trans hY0)
    have hex : ∃ k : ℕ, P {ω | ((1 : ℝ≥0) / (k + 1)) ≤ ‖Y ω‖₊} ≠ 0 := by
      by_contra hzero; push Not at hzero
      have hunion : P (⋃ k : ℕ, {ω | ((1 : ℝ≥0) / (k + 1)) ≤ ‖Y ω‖₊}) = 0 :=
        measure_iUnion_null hzero
      apply hY_nz; rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun ω (hω : Y ω ≠ 0) ↦ ?_) hunion
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hω)
      exact Set.mem_iUnion.mpr ⟨k, le_of_lt (by exact_mod_cast hk)⟩
    obtain ⟨k, hk_ne⟩ := hex
    let ε : ℝ≥0 := (1 : ℝ≥0) / (k + 1)
    have hε : ε ≠ 0 := by simp [ε]
    have hlt : P {ω | ε ≤ ‖Y ω‖₊} < ⊤ := hY_mem.meas_ge_lt_top (by simp) (by simp) hε
    let S : Set ℂ := {z : ℂ | ε ≤ ‖z‖₊}
    have hS : MeasurableSet S := measurableSet_le measurable_const continuous_nnNorm.measurable
    have hS_eq : P (X n₀ ⁻¹' S) = P {ω | ε ≤ ‖Y ω‖₊} :=
      measure_congr (hXY.mono fun ω h ↦ by simp [S, h])
    have hind_meas :=
      (hind n₀ n' hn').measure_inter_preimage_eq_mul S Set.univ hS MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_univ, hS_eq] at hind_meas
    have hP1 : P Set.univ = 1 := (ENNReal.mul_eq_left hk_ne hlt.ne).mp hind_meas.symm
    exact ⟨by simp [hP1]⟩
  have hsum_mean : ∫ ω, (∑ n : N, X n ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun n _ ↦ (hmem n).integrable one_le_two]
    exact Finset.sum_eq_zero fun n _ ↦ hmean n
  have hint_pair (n₁ n₂ : N) : Integrable (fun ω ↦ X n₁ ω * star (X n₂ ω)) P := by
    simpa only [Pi.mul_def, Pi.star_apply] using (hmem n₁).integrable_mul (hmem n₂).star
  have hint_all : Integrable (fun ω ↦ ∑ n₁ : N, ∑ n₂ : N, X n₁ ω * star (X n₂ ω)) P :=
    integrable_finsetSum Finset.univ fun n₁ _ ↦
      integrable_finsetSum Finset.univ fun n₂ _ ↦ hint_pair n₁ n₂
  have hpt (ω : Ω) :
      Complex.normSq (∑ n : N, X n ω) =
        RCLike.re (∑ n₁ : N, ∑ n₂ : N, X n₁ ω * star (X n₂ ω)) := by
    rw [RCLike.re_eq_complex_re, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    congr 1; rw [← Complex.star_def, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n₁ _ ↦ Finset.mul_sum _ _ _
  have hpair_val (n₁ n₂ : N) :
      ∫ ω, X n₁ ω * star (X n₂ ω) ∂P =
        if n₁ = n₂ then ((∫ ω, Complex.normSq (X n₁ ω) ∂P : ℝ) : ℂ) else 0 := by
    by_cases h12 : n₁ = n₂
    · subst h12; simp only [↓reduceIte, Complex.star_def, Complex.mul_conj]; exact integral_ofReal
    · simp only [h12, ↓reduceIte]
      have hind_c := (hind n₁ n₂ h12).comp measurable_id continuous_star.measurable
      change (fun ω ↦ X n₁ ω) ⟂ᵢ[P] (fun ω ↦ star (X n₂ ω)) at hind_c
      rw [hind_c.integral_fun_mul_eq_mul_integral (hmem n₁).aestronglyMeasurable
        (hmem n₂).star.aestronglyMeasurable, hmean n₁, zero_mul]
  refine ⟨hsum_mem, hsum_mean, ?_⟩
  simp_rw [hpt]
  rw [integral_re hint_all, integral_finsetSum Finset.univ fun n₁ _ ↦
    integrable_finsetSum Finset.univ fun n₂ _ ↦ hint_pair n₁ n₂]
  simp_rw [integral_finsetSum Finset.univ fun n₂ _ ↦ hint_pair _ n₂, hpair_val]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Complex.ofReal_sum,
    RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- Given channel-block $L^2$ coefficients $A_i(\omega.1)$ and mutually independent zero-mean
unit-variance data/noise symbols $s_i(\omega.2)$ on `CFMIMOOutcome`, the weighted sum
$\sum_i A_i s_i$ lies in $L^2$, has zero mean, satisfies $\mathbb{E}[|\sum_i A_i s_i|^2] =
\sum_i \mathbb{E}[|A_i|^2]$, and has symbol inner product $\mathbb{E}[(\sum_i A_i s_i) s_{i_0}^*]
= \mathbb{E}[A_{i_0}]$. -/
theorem integral_dataSymbolSum_package {N U M ι : Type*} {K : M → Type*} [Fintype N] [Fintype U]
    [Fintype M] [∀ m, Fintype (K m)] {L τ : ℕ} [Fintype ι]
    {μ_q : U → Measure ℂ} {μ_qmc : M → Measure ℂ} {μ_w : U → Measure ℂ}
    {μ_wmc : (Σ m : M, K m) → Measure ℂ} [∀ u, IsProbabilityMeasure (μ_q u)]
    [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
    [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
    {A s : ι → CFMIMOOutcome N U M K L τ → ℂ}
    (hA_mem : ∀ i, MemLp (A i) 2 (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
    (hA_fst : ∀ i, ∃ f : ChannelNoiseSpace N U M K L τ → ℂ, Measurable f ∧ ∀ ω, A i ω = f ω.1)
    (hi_s : iIndepFun s (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
    (hs_mem : ∀ i, MemLp (s i) 2 (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
    (hs_snd : ∀ i, ∃ g : DataNoiseSpace U M K → ℂ, Measurable g ∧ ∀ ω, s i ω = g ω.2)
    (hs_mean : ∀ i, ∫ ω, s i ω ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = 0)
    (hs_normSq :
      ∀ i, ∫ ω, Complex.normSq (s i ω) ∂(cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) = 1) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    MemLp (fun ω ↦ ∑ i : ι, A i ω * s i ω) 2 P ∧
    ∫ ω, (∑ i : ι, A i ω * s i ω) ∂P = 0 ∧
    ∫ ω, Complex.normSq (∑ i : ι, A i ω * s i ω) ∂P = ∑ i : ι, ∫ ω, Complex.normSq (A i ω) ∂P ∧
    ∀ i₀ : ι, ∫ ω, (∑ i : ι, A i ω * s i ω) * star (s i₀ ω) ∂P = ∫ ω, A i₀ ω ∂P := by
  classical
  intro P
  choose f hf_meas hf_eq using hA_fst
  choose g hg_meas hg_eq using hs_snd
  have hAs_ind (i : ι) : (A i) ⟂ᵢ[P] (s i) := by
    rw [show A i = fun ω ↦ f i ω.1 from funext (hf_eq i),
      show s i = fun ω ↦ g i ω.2 from funext (hg_eq i)]
    exact (indepFun_channel_data_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc).comp
      (hf_meas i) (hg_meas i)
  have hterm_mem2 (i : ι) : MemLp (fun ω ↦ A i ω * s i ω) 2 P := by
    have hind_ns : (fun ω ↦ Complex.normSq (A i ω)) ⟂ᵢ[P] (fun ω ↦ Complex.normSq (s i ω)) :=
      (hAs_ind i).comp Complex.continuous_normSq.measurable Complex.continuous_normSq.measurable
    have hns (f : CFMIMOOutcome N U M K L τ → ℂ) (hf : MemLp f 2 P) :
        Integrable (fun ω ↦ Complex.normSq (f ω)) P := by
      simpa only [Complex.normSq_eq_norm_sq] using hf.norm.integrable_sq
    have hint : Integrable (fun ω ↦ Complex.normSq (A i ω * s i ω)) P := by
      have h0 : Integrable (fun ω ↦ Complex.normSq (A i ω) * Complex.normSq (s i ω)) P := by
        simpa only [Pi.mul_def] using hind_ns.integrable_mul (hns _ (hA_mem i)) (hns _ (hs_mem i))
      simpa only [map_mul] using h0
    refine (memLp_two_iff_integrable_sq_norm
      ((hA_mem i).aestronglyMeasurable.fun_mul (hs_mem i).aestronglyMeasurable)).mpr ?_
    simpa only [Complex.normSq_eq_norm_sq] using hint
  have hsum_mem : MemLp (fun ω ↦ ∑ i : ι, A i ω * s i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hterm_mem2 i
  have hsum_mean : ∫ ω, (∑ i : ι, A i ω * s i ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hterm_mem2 i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [(hAs_ind i).integral_fun_mul_eq_mul_integral (hA_mem i).aestronglyMeasurable
        (hs_mem i).aestronglyMeasurable, hs_mean i, mul_zero]
  have hint_pair (i j : ι) : Integrable (fun ω ↦ (A i ω * s i ω) * star (A j ω * s j ω)) P := by
    simpa only [Pi.mul_def, Pi.star_apply] using (hterm_mem2 i).integrable_mul (hterm_mem2 j).star
  have hint_all :
      Integrable (fun ω ↦ ∑ i : ι, ∑ j : ι, (A i ω * s i ω) * star (A j ω * s j ω)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j
  have hpt (ω : CFMIMOOutcome N U M K L τ) :
      Complex.normSq (∑ i : ι, A i ω * s i ω) =
        RCLike.re (∑ i : ι, ∑ j : ι, (A i ω * s i ω) * star (A j ω * s j ω)) := by
    rw [RCLike.re_eq_complex_re, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    congr 1; rw [← Complex.star_def, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have h_ofReal (h : CFMIMOOutcome N U M K L τ → ℝ) :
      ∫ x, (h x : ℂ) ∂P = ((∫ x, h x ∂P : ℝ) : ℂ) := integral_ofReal
  have hpair_val (i j : ι) :
      ∫ ω, (A i ω * s i ω) * star (A j ω * s j ω) ∂P =
        if i = j then ((∫ ω, Complex.normSq (A i ω) ∂P : ℝ) : ℂ) else 0 := by
    have hreord : (fun ω ↦ (A i ω * s i ω) * star (A j ω * s j ω)) =
        fun ω ↦ (A i ω * star (A j ω)) * (s i ω * star (s j ω)) := by
      ext ω; rw [star_mul]; ring
    have hind_cd : (fun ω ↦ A i ω * star (A j ω)) ⟂ᵢ[P] (fun ω ↦ s i ω * star (s j ω)) := by
      rw [show (fun ω ↦ A i ω * star (A j ω)) = fun ω ↦ f i ω.1 * star (f j ω.1) by
          ext ω; simp [hf_eq],
        show (fun ω ↦ s i ω * star (s j ω)) = fun ω ↦ g i ω.2 * star (g j ω.2) by
          ext ω; simp [hg_eq]]
      exact (indepFun_channel_data_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc).comp
        ((hf_meas i).mul (continuous_star.measurable.comp (hf_meas j)))
        ((hg_meas i).mul (continuous_star.measurable.comp (hg_meas j)))
    rw [hreord, hind_cd.integral_fun_mul_eq_mul_integral
      ((hA_mem i).integrable_mul (hA_mem j).star).aestronglyMeasurable
      ((hs_mem i).integrable_mul (hs_mem j).star).aestronglyMeasurable]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Complex.star_def, Complex.mul_conj]
      rw [h_ofReal, h_ofReal, hs_normSq i, Complex.ofReal_one, mul_one]
    · simp only [hij, ↓reduceIte]
      have hss := (hi_s.indepFun hij).comp measurable_id continuous_star.measurable
      change (fun ω ↦ s i ω) ⟂ᵢ[P] (fun ω ↦ star (s j ω)) at hss
      rw [hss.integral_fun_mul_eq_mul_integral (hs_mem i).aestronglyMeasurable
        (hs_mem j).star.aestronglyMeasurable, hs_mean i, zero_mul, mul_zero]
  have hnormSq_sum :
      ∫ ω, Complex.normSq (∑ i : ι, A i ω * s i ω) ∂P =
        ∑ i : ι, ∫ ω, Complex.normSq (A i ω) ∂P := by
    simp_rw [hpt]
    rw [integral_re hint_all, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_pair _ j, hpair_val]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Complex.ofReal_sum,
      RCLike.re_eq_complex_re, Complex.ofReal_re]
  refine ⟨hsum_mem, hsum_mean, hnormSq_sum, fun i₀ ↦ ?_⟩
  have hind_As (i : ι) : (A i) ⟂ᵢ[P] (fun ω ↦ s i ω * star (s i₀ ω)) := by
    rw [show A i = fun ω ↦ f i ω.1 from funext (hf_eq i),
      show (fun ω ↦ s i ω * star (s i₀ ω)) = fun ω ↦ g i ω.2 * star (g i₀ ω.2) by
        ext ω; simp [hg_eq]]
    exact (indepFun_channel_data_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc).comp (hf_meas i)
      ((hg_meas i).mul (continuous_star.measurable.comp (hg_meas i₀)))
  have hterm_s_int (i : ι) : Integrable (fun ω ↦ (A i ω * s i ω) * star (s i₀ ω)) P := by
    rw [show (fun ω ↦ (A i ω * s i ω) * star (s i₀ ω)) =
        fun ω ↦ A i ω * (s i ω * star (s i₀ ω)) by ext ω; ring]
    have hss_int : Integrable (fun ω ↦ s i ω * star (s i₀ ω)) P := by
      simpa only [Pi.mul_def, Pi.star_apply] using (hs_mem i).integrable_mul (hs_mem i₀).star
    exact (hind_As i).integrable_mul ((hA_mem i).integrable one_le_two) hss_int
  have hterm_s_val (i : ι) :
      ∫ ω, (A i ω * s i ω) * star (s i₀ ω) ∂P = if i = i₀ then ∫ ω, A i₀ ω ∂P else 0 := by
    rw [show (fun ω ↦ (A i ω * s i ω) * star (s i₀ ω)) =
        fun ω ↦ A i ω * (s i ω * star (s i₀ ω)) by ext ω; ring,
      (hind_As i).integral_fun_mul_eq_mul_integral (hA_mem i).aestronglyMeasurable
        ((hs_mem i).integrable_mul (hs_mem i₀).star).aestronglyMeasurable]
    by_cases hii₀ : i = i₀
    · subst hii₀; simp only [↓reduceIte, Complex.star_def, Complex.mul_conj]
      rw [h_ofReal, hs_normSq i, Complex.ofReal_one, mul_one]
    · simp only [hii₀, ↓reduceIte]
      have hss := (hi_s.indepFun hii₀).comp measurable_id continuous_star.measurable
      change (fun ω ↦ s i ω) ⟂ᵢ[P] (fun ω ↦ star (s i₀ ω)) at hss
      rw [hss.integral_fun_mul_eq_mul_integral (hs_mem i).aestronglyMeasurable
        (hs_mem i₀).star.aestronglyMeasurable, hs_mean i, zero_mul, mul_zero]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_s_int i,
    Finset.sum_congr rfl fun i _ ↦ hterm_s_val i]; simp

end OrthogonalSumEngines

section SymbolAndNoiseMoments

variable {N U M : Type*} {K : M → Type*} [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
  {L τ : ℕ} (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ) (μ_w : U → Measure ℂ)
  (μ_wmc : (Σ m : M, K m) → Measure ℂ) [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)]

private lemma moments_of_hasLaw_zeroMeanUnitVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {μ : Measure ℂ} (hX : HasLaw X μ P) (hμ : IsZeroMeanUnitVar μ) :
    MemLp X 2 P ∧ ∫ ω, X ω ∂P = 0 ∧ ∫ ω, Complex.normSq (X ω) ∂P = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have hm := hμ.memLp_two
    rwa [← hX.map_eq, memLp_map_measure_iff (by fun_prop) hX.aemeasurable] at hm
  · rw [← integral_map (f := fun z : ℂ ↦ z) hX.aemeasurable (by fun_prop), hX.map_eq, hμ.mean_zero]
  · rw [← integral_map hX.aemeasurable Complex.continuous_normSq.aestronglyMeasurable,
      hX.map_eq, hμ.second_moment_one]

/-- Every unicast symbol $q_u$ with `IsZeroMeanUnitVar (μ_q u)` has $L^2$ moment, zero mean, and
unit second moment under `cfMIMOProbMeasure`. -/
theorem moments_outcomeUnicastSymbol (u : U) (hμ : IsZeroMeanUnitVar (μ_q u)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    MemLp (fun ω ↦ outcomeUnicastSymbol ω u) 2 P ∧
    ∫ ω, outcomeUnicastSymbol ω u ∂P = 0 ∧
    ∫ ω, Complex.normSq (outcomeUnicastSymbol ω u) ∂P = 1 :=
  moments_of_hasLaw_zeroMeanUnitVar
    (hasLaw_outcomeUnicastSymbol_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc u) hμ

/-- Every multicast symbol $\bar{q}_m$ with `IsZeroMeanUnitVar (μ_qmc m)` has $L^2$ moment, zero
mean, and unit second moment under `cfMIMOProbMeasure`. -/
theorem moments_outcomeMulticastSymbol (m : M) (hμ : IsZeroMeanUnitVar (μ_qmc m)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    MemLp (fun ω ↦ outcomeMulticastSymbol ω m) 2 P ∧
    ∫ ω, outcomeMulticastSymbol ω m ∂P = 0 ∧
    ∫ ω, Complex.normSq (outcomeMulticastSymbol ω m) ∂P = 1 :=
  moments_of_hasLaw_zeroMeanUnitVar
    (hasLaw_outcomeMulticastSymbol_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc m) hμ

/-- Every unicast receiver noise $w_u$ with `IsZeroMeanUnitVar (μ_w u)` has $L^2$ moment, zero
mean, and unit second moment under `cfMIMOProbMeasure`. -/
theorem moments_outcomeUnicastNoise (u : U) (hμ : IsZeroMeanUnitVar (μ_w u)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    MemLp (fun ω ↦ outcomeUnicastNoise ω u) 2 P ∧
    ∫ ω, outcomeUnicastNoise ω u ∂P = 0 ∧
    ∫ ω, Complex.normSq (outcomeUnicastNoise ω u) ∂P = 1 :=
  moments_of_hasLaw_zeroMeanUnitVar
    (hasLaw_outcomeUnicastNoise_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc u) hμ

/-- Every multicast receiver noise $w_{m,k}$ with `IsZeroMeanUnitVar (μ_wmc ⟨m, k⟩)` has $L^2$
moment, zero mean, and unit second moment under `cfMIMOProbMeasure`. -/
theorem moments_outcomeMulticastNoise (m : M) (k : K m) (hμ : IsZeroMeanUnitVar (μ_wmc ⟨m, k⟩)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    MemLp (fun ω ↦ outcomeMulticastNoise ω m k) 2 P ∧
    ∫ ω, outcomeMulticastNoise ω m k ∂P = 0 ∧
    ∫ ω, Complex.normSq (outcomeMulticastNoise ω m k) ∂P = 1 :=
  moments_of_hasLaw_zeroMeanUnitVar
    (hasLaw_outcomeMulticastNoise_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc m k) hμ

/-- Joint mutual independence of all unicast and multicast data symbols $\{q_u\} \cup \{\bar{q}_m\}$
under `cfMIMOProbMeasure`. -/
theorem iIndepFun_dataSymbols_cfMIMOProbMeasure :
    iIndepFun (fun (i : U ⊕ M) (ω : CFMIMOOutcome N U M K L τ) ↦
        Sum.elim (outcomeUnicastSymbol ω) (outcomeMulticastSymbol ω) i)
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := by
  let g : U ⊕ M → CFMIMOPrimIndex N U M K
    | .inl u => .inr (.inl u)
    | .inr m => .inr (.inr (.inl m))
  have hg : Function.Injective g := by rintro (u₁ | m₁) (u₂ | m₂) h <;> cases h <;> rfl
  let f : CFMIMOPrimVal L τ → ℂ := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) id)
  convert ((iIndepFun_allPrimitives_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc).precomp hg).comp
    (fun _ ↦ f) (fun _ ↦ measurable_const.sumElim (measurable_const.sumElim measurable_id))
    using 1
  ext (u | m) ω <;> simp [g, f]

/-- Joint mutual independence of $\{q_{u'}\} \cup \{\bar{q}_m\} \cup \{w_u\}$ for a fixed unicast
user $u$ under `cfMIMOProbMeasure`. -/
theorem iIndepFun_unicastDataAndNoise_cfMIMOProbMeasure (u : U) :
    iIndepFun (fun (i : Option (U ⊕ M)) (ω : CFMIMOOutcome N U M K L τ) ↦
        Option.elim i (outcomeUnicastNoise ω u)
          (Sum.elim (outcomeUnicastSymbol ω) (outcomeMulticastSymbol ω)))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := by
  let g : Option (U ⊕ M) → CFMIMOPrimIndex N U M K
    | none => .inr (.inr (.inr (.inl u)))
    | some (.inl u') => .inr (.inl u')
    | some (.inr m) => .inr (.inr (.inl m))
  have hg : Function.Injective g := by rintro (_ | (u₁ | m₁)) (_ | (u₂ | m₂)) h <;> cases h <;> rfl
  let f : CFMIMOPrimVal L τ → ℂ := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) id)
  convert ((iIndepFun_allPrimitives_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc).precomp hg).comp
    (fun _ ↦ f) (fun _ ↦ measurable_const.sumElim (measurable_const.sumElim measurable_id))
    using 1
  ext (_ | (u' | m)) ω <;> simp [g, f]

/-- Joint mutual independence of $\{\bar{q}_{m'}\} \cup \{q_u\} \cup \{w_{m,k}\}$ for a fixed
multicast user $(m, k)$ under `cfMIMOProbMeasure`. -/
theorem iIndepFun_multicastDataAndNoise_cfMIMOProbMeasure (m : M) (k : K m) :
    iIndepFun (fun (i : Option (M ⊕ U)) (ω : CFMIMOOutcome N U M K L τ) ↦
        Option.elim i (outcomeMulticastNoise ω m k)
          (Sum.elim (outcomeMulticastSymbol ω) (outcomeUnicastSymbol ω)))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := by
  let g : Option (M ⊕ U) → CFMIMOPrimIndex N U M K
    | none => .inr (.inr (.inr (.inr ⟨m, k⟩)))
    | some (.inl m') => .inr (.inr (.inl m'))
    | some (.inr u) => .inr (.inl u)
  have hg : Function.Injective g := by rintro (_ | (m₁ | u₁)) (_ | (m₂ | u₂)) h <;> cases h <;> rfl
  let f : CFMIMOPrimVal L τ → ℂ := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) id)
  convert ((iIndepFun_allPrimitives_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc).precomp hg).comp
    (fun _ ↦ f) (fun _ ↦ measurable_const.sumElim (measurable_const.sumElim measurable_id))
    using 1
  ext (_ | (m' | u)) ω <;> simp [g, f]

end SymbolAndNoiseMoments

end Papers.arxiv_2410_03506

end
