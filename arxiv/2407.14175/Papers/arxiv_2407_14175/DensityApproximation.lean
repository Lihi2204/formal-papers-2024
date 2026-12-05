module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Density
public import Papers.arxiv_2407_14175.ReturnConvergence

import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Probability.Distributions.Affine

/-!
# Return Densities via Hitting Times (Theorem 23 and Corollary 24)

This module formalizes Section 5.2 (`\label{sec:densities}`) and Appendix E (`\label{app_proof_24}`)
of `arXiv:2407.14175v1`: hitting times $\tau_{\mathcal{G}}$ on trajectories, punctured discounted
returns, the conditional return density formula (`returnPdf`), Theorem 23
(`returnDist_eq_withDensity_returnPdf`), and Corollary 24 (`returnPdf_le_of_bounded`,
`abs_returnPdf_sub_le_of_holder`).

## Main declarations

- `Papers.«arxiv-2407.14175».MdpOutcome`, `Papers.«arxiv-2407.14175».hittingTime`,
  `Papers.«arxiv-2407.14175».hittingTransition`: trajectory outcome space, hitting time
  $\tau_{\mathcal{G}}$, and transition triple at hitting time.
- `Papers.«arxiv-2407.14175».DistributionalMDP.puncturedReturnRV`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.returnPdf`: punctured return $Z$ and return density
  formula $f^*_{s_0}$ (`\label{eq:pdf}`).
- `Papers.«arxiv-2407.14175».DistributionalMDP.returnDist_eq_withDensity_returnPdf`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.integrable_returnPdf`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.cdf_returnDist_eq_integral_returnPdf`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.hasPDF_returnDist`:
  Theorem 23 (`\label{thm:density}`).
- `Papers.«arxiv-2407.14175».DistributionalMDP.hittingTimeMgf`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.returnPdf_le_of_bounded`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.abs_returnPdf_sub_le_of_holder`: Corollary 24
  (`\label{cor:density}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`), Section 5.2
(`\label{sec:densities}`, `\label{thm:density}`, `\label{eq:pdf}`, `\label{cor:density}`) and
Appendix E (`\label{app_proof_24}`).

## Formalization notes

None for Theorem 23 and Corollary 24.
-/

public section
noncomputable section

open ENNReal (ofReal)
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

private lemma continuous_of_holder_real {f : ℝ → ℝ} {C τ : ℝ} (hτ : 0 < τ)
    (hf : ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ τ) : Continuous f := by
  let C₀ : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  let τ₀ : ℝ≥0 := ⟨τ, hτ.le⟩
  have hHold : HolderWith C₀ τ₀ f := fun x y ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_nnreal_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) τ₀.coe_nonneg,
      ← ENNReal.ofReal_mul C₀.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal ((hf x y).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg (abs_nonneg _) _)))
  exact hHold.continuous (NNReal.coe_pos.mp hτ)

/-! ### 4. Return Densities via Hitting Times (Section 5.2, Theorem 23, Corollary 24) -/

/-- Trajectory-reward sample space $(\mathbb{N} \to \mathrm{MdpTransition}\;S\;A) \times
(\mathbb{N} \to \mathbb{R})$. -/
abbrev MdpOutcome (S A : Type*) : Type _ := (ℕ → MdpTransition S A) × (ℕ → ℝ)
/-- Random hitting time $\tau_{\mathcal{G}}(\omega)$ (`\label{sec:densities}`, line 848). -/
def hittingTime {S A : Type*} (Gset : Set (S × A × S)) (ω : MdpOutcome S A) : ℕ∞ := sInf ((↑) ''
  {t : ℕ | ((ω.1 t).state, (ω.1 t).action, (ω.1 t).nextState) ∈ Gset})
lemma hittingTime_def {S A : Type*} (Gset : Set (S × A × S)) (ω : MdpOutcome S A) : hittingTime
    Gset ω = sInf ((↑) '' {t : ℕ | ((ω.1 t).state, (ω.1 t).action, (ω.1 t).nextState) ∈ Gset}) :=
    by
  unfold hittingTime; rfl
/-- Hitting-step transition triple at $\tau_{\mathcal{G}}$ (`\label{thm:density}`, line 856). -/
def hittingTransition {S A : Type*} (Gset : Set (S × A × S)) (ω : MdpOutcome S A) : S × A × S :=
  let τ := (hittingTime Gset ω).toNat; ((ω.1 τ).state, (ω.1 τ).action, (ω.1 τ).nextState)
lemma hittingTransition_def {S A : Type*} (Gset : Set (S × A × S))
    (ω : MdpOutcome S A) : hittingTransition Gset ω =
      ((ω.1 (hittingTime Gset ω).toNat).state, (ω.1 (hittingTime Gset ω).toNat).action,
        (ω.1 (hittingTime Gset ω).toNat).nextState) := by unfold hittingTransition; rfl
theorem hittingTime_eq_nat_iff {S A : Type*} (Gset : Set (S × A × S)) (ω : MdpOutcome S A) (t : ℕ)
    : hittingTime Gset ω = (t : ℕ∞) ↔ ((ω.1 t).state, (ω.1 t).action, (ω.1 t).nextState) ∈ Gset ∧
    ∀ j < t, ((ω.1 j).state, (ω.1 j).action, (ω.1 j).nextState) ∉ Gset := by
  rw [hittingTime_def]; let P : ℕ → Prop := fun k ↦ ((ω.1 k).state, (ω.1 k).action, (ω.1
    k).nextState) ∈ Gset; change sInf ((↑) '' {k : ℕ | P k}) = (t : ℕ∞) ↔ P t ∧ ∀ j < t, ¬ P j
  refine ⟨fun hs ↦ ?_, fun ⟨ht, hlt⟩ ↦ ?_⟩
  · have hne : ((↑) '' {k : ℕ | P k} : Set ℕ∞).Nonempty := Set.nonempty_iff_ne_empty.mpr
      fun hemp ↦ ENat.natCast_ne_top t (by rw [hemp, sInf_empty] at hs; exact hs.symm)
    rcases (hs ▸ csInf_mem hne : (t : ℕ∞) ∈ ((↑) '' {k : ℕ | P k} : Set ℕ∞)) with ⟨k, hk, hkt⟩
    obtain rfl := Nat.cast_injective hkt; refine ⟨hk, fun j hj hPj ↦ ?_⟩; have hle : sInf ((↑) ''
      {k : ℕ | P k}) ≤ (j : ℕ∞) := csInf_le (OrderBot.bddBelow _) ⟨j, hPj, rfl⟩
    rw [hs, Nat.cast_le] at hle; omega
  · refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨t, ht, rfl⟩) (le_csInf ⟨(t : ℕ∞), t, ht,
      rfl⟩ ?_)
    rintro _ ⟨k, hk, rfl⟩; rw [Nat.cast_le]; by_contra hnk; exact hlt k (not_le.mp hnk) hk
theorem hittingTime_eq_top_iff {S A : Type*} (Gset : Set (S × A × S)) (ω : MdpOutcome S A) :
    hittingTime Gset ω = ⊤ ↔ ∀ t : ℕ, ((ω.1 t).state, (ω.1 t).action, (ω.1 t).nextState) ∉ Gset :=
    by
  rw [hittingTime_def, sInf_eq_top]
  exact ⟨fun h t ht ↦ ENat.natCast_ne_top t (h (t : ℕ∞) ⟨t, ht, rfl⟩),
    fun h _ ⟨t, ht, htx⟩ ↦ by subst htx; exact absurd ht (h t)⟩
theorem hittingTransition_mem {S A : Type*} {Gset : Set (S × A × S)} {ω : MdpOutcome S A} (h :
    hittingTime Gset ω < ⊤) : hittingTransition Gset ω ∈ Gset := by
  lift hittingTime Gset ω to ℕ using h.ne with t ht; rw [hittingTransition_def, ← ht,
    ENat.toNat_natCast]; exact ((hittingTime_eq_nat_iff Gset ω t).mp ht.symm).1
theorem measurable_hittingTime {S A : Type*} (Gset : Set (S × A × S)) : Measurable (hittingTime
    Gset : MdpOutcome S A → ℕ∞) := by
  refine measurable_to_countable' fun x ↦ ?_
  have hstep (k : ℕ) : MeasurableSet {ω : MdpOutcome S A | ((ω.1 k).state, (ω.1 k).action, (ω.1
    k).nextState) ∈ Gset} := (MeasurableSet.of_discrete : MeasurableSet {tr : MdpTransition S A |
    (tr.state, tr.action, tr.nextState) ∈ Gset}).preimage ((measurable_pi_apply k).comp
    measurable_fst)
  cases x with
  | top =>
    exact (show hittingTime Gset ⁻¹' {(⊤ : ℕ∞)} = ⋂ t : ℕ, {ω | ((ω.1 t).state, (ω.1 t).action,
      (ω.1 t).nextState) ∈ Gset}ᶜ by ext ω; simp [hittingTime_eq_top_iff]) ▸
      MeasurableSet.iInter fun t ↦ (hstep t).compl
  | coe t =>
    have heq : hittingTime Gset ⁻¹' {(t : ℕ∞)} = {ω | ((ω.1 t).state, (ω.1 t).action, (ω.1
      t).nextState) ∈ Gset} ∩ ⋂ j : Fin t, {ω | ((ω.1 j.1).state, (ω.1 j.1).action, (ω.1
        j.1).nextState) ∈ Gset}ᶜ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, hittingTime_eq_nat_iff, mem_inter_iff,
        mem_iInter, mem_compl_iff, mem_ofPred]
      exact and_congr_right fun _ ↦ ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩
    exact heq ▸ (hstep t).inter (MeasurableSet.iInter fun j ↦ (hstep j.1).compl)
private lemma measurable_update_pair (t₀ : ℕ) :
    Measurable (fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 t₀ p.1) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_; by_cases hk : k = t₀
  · subst hk; have heq : (fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 k p.1 k) = Prod.fst := by
      ext p; simp
    rw [heq]; exact measurable_fst
  · have heq : (fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 t₀ p.1 k) =
        (fun f : ℕ → ℝ ↦ f k) ∘ Prod.snd := by ext p; simp [hk]
    rw [heq]; exact (measurable_pi_apply k).comp measurable_snd
private lemma infinitePi_map_update (μ : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (μ t)] (t₀ : ℕ)
    : ((μ t₀).prod (Measure.infinitePi μ)).map (fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 t₀ p.1)
    = Measure.infinitePi μ := by
  let Φ : ℝ × (ℕ → ℝ) → ℕ → ℝ := fun p ↦ Function.update p.2 t₀ p.1
  have hΦ : Measurable Φ := measurable_update_pair t₀
  let C : ℕ → Set (Set ℝ) := fun _ ↦ {u : Set ℝ | MeasurableSet u}
  have hpi : IsPiSystem (squareCylinders C) := isPiSystem_squareCylinders (fun _ _ hs' _ ht' _ ↦
    mem_ofPred.mpr (hs'.inter ht')) fun _ ↦ mem_ofPred.mpr MeasurableSet.univ
  refine MeasureTheory.ext_of_generate_finite (squareCylinders C) generateFrom_squareCylinders.symm
    hpi ?_ (by rw [Measure.map_apply hΦ MeasurableSet.univ, preimage_univ, measure_univ,
      measure_univ])
  intro u hu; rw [squareCylinders_eq_iUnion_image] at hu
  rcases mem_iUnion.mp hu with ⟨I, T, hT, rfl⟩
  have hmT : ∀ k ∈ I, MeasurableSet (T k) := fun k _ ↦ hT k (mem_univ k)
  rw [Measure.map_apply hΦ (MeasurableSet.pi I.countable_toSet hmT), Measure.infinitePi_pi _ hmT]
  by_cases ht₀ : t₀ ∈ I
  · let J : Finset ℕ := I.erase t₀
    have hmJ : ∀ k ∈ J, MeasurableSet (T k) := fun k hk ↦ hmT k (Finset.mem_of_mem_erase hk)
    have hpre : Φ ⁻¹' ((I : Set ℕ).pi T) = T t₀ ×ˢ ((J : Set ℕ).pi T) := by
      ext ⟨y, r⟩; simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, J,
        Finset.mem_erase, Φ]
      refine ⟨fun h ↦ ⟨by simpa using h t₀ ht₀, fun k hk ↦ by simpa [hk.1] using h k hk.2⟩, ?_⟩
      rintro ⟨hy, hr⟩ k hk; by_cases hkt : k = t₀
      · subst hkt; simpa using hy
      · simpa [hkt] using hr k ⟨hkt, hk⟩
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ hmJ,
      ← Finset.mul_prod_erase I (fun k ↦ μ k (T k)) ht₀]
  · have hpre : Φ ⁻¹' ((I : Set ℕ).pi T) = Set.univ ×ˢ ((I : Set ℕ).pi T) := by
      ext ⟨y, r⟩; simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod,
        mem_univ, true_and, Φ]
      exact forall₂_congr fun k hk ↦ by simp [show k ≠ t₀ from fun h ↦ ht₀ (h ▸ hk)]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul, Measure.infinitePi_pi _ hmT]
private lemma pdf_le_add_one_of_holder {h : ℝ → ℝ} {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hh_nn : ∀
    u : ℝ, 0 ≤ h u) (hh_int : Integrable h volume) (hh_le_one : ∫ u : ℝ, h u ≤ 1) (hh_hold : ∀ u v
    : ℝ, |h u - h v| ≤ C * |u - v| ^ τ) (u : ℝ) : h u ≤ C + 1 := by
  have hlower : ∀ v ∈ Ioc u (u + 1), h u - C ≤ h v := fun v hv ↦ by
    have habs : |u - v| ≤ 1 := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hv.1)]; linarith [hv.2]
    have hpow : |u - v| ^ τ ≤ 1 := Real.rpow_le_one (abs_nonneg _) habs hτ.le
    linarith [le_abs_self (h u - h v), (hh_hold u v).trans (by nlinarith : C * |u - v| ^ τ ≤ C)]
  have hconst_int : ∫ _v in Ioc u (u + 1), (h u - C) = h u - C := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc]; norm_num
  have hint_le : h u - C ≤ ∫ v in Ioc u (u + 1), h v := hconst_int ▸ setIntegral_mono_on
    (integrableOn_const (by simp [Real.volume_Ioc])) hh_int.integrableOn measurableSet_Ioc hlower
  linarith [(setIntegral_le_integral (s := Ioc u (u + 1)) hh_int (.of_forall hh_nn)).trans
    hh_le_one]
namespace DistributionalMDP
section ReturnDensity
variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)
private lemma ae_hittingTime_lt_top {Gset : Set (S × A × S)} {s₀ : S} (hτ : (∫⁻ ω, (hittingTime
  Gset ω : ℝ≥0∞) ∂(mdp.mdpPathMeasure s₀)) ≠ ∞) : ∀ᵐ ω ∂(mdp.mdpPathMeasure s₀), hittingTime Gset
  ω < ⊤ := (ae_lt_top ((measurable_from_top : Measurable (ENat.toENNReal : ℕ∞ → ℝ≥0∞)).comp
  (measurable_hittingTime Gset)) hτ).mono fun _ hω ↦ ENat.toENNReal_lt.mp
  (by simpa [ENat.toENNReal_top] using hω)
/-- $\mathbb{E}_{s_0}[\tau_{\mathcal{G}}] < \infty$ gives $\mathcal{G} \ne \emptyset$ and
$\tau_{\mathcal{G}} < \infty$ a.s. (`\label{sec:densities}`). -/
theorem hittingTime_lt_top_of_lintegral_ne_top {Gset : Set (S × A × S)} {s₀ : S} (hτ : (∫⁻ ω,
    (hittingTime Gset ω : ℝ≥0∞) ∂(mdp.mdpPathMeasure s₀)) ≠ ∞) : Gset.Nonempty ∧
    mdp.mdpPathMeasure s₀ {ω | hittingTime Gset ω < ⊤} = 1 := by
  have hm_lt : MeasurableSet {ω : MdpOutcome S A | hittingTime Gset ω < ⊤} :=
    (MeasurableSet.of_discrete : MeasurableSet {x : ℕ∞ | x < ⊤}).preimage
      (measurable_hittingTime Gset)
  have hprob1 : mdp.mdpPathMeasure s₀ {ω | hittingTime Gset ω < ⊤} = 1 := by
    have hc0 : mdp.mdpPathMeasure s₀ ({ω | hittingTime Gset ω < ⊤}ᶜ) = 0 :=
      ae_iff.mp (mdp.ae_hittingTime_lt_top hτ)
    have hsum := measure_add_measure_compl (μ := mdp.mdpPathMeasure s₀) hm_lt
    rwa [hc0, add_zero, measure_univ] at hsum
  obtain ⟨ω, hω⟩ : ({ω : MdpOutcome S A | hittingTime Gset ω < ⊤}).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦ zero_ne_one (by rwa [hemp, measure_empty] at hprob1)
  exact ⟨⟨hittingTransition Gset ω, hittingTransition_mem hω⟩, hprob1⟩
/-- Punctured discounted return $Z(\omega)$ (`\label{thm:density}`, line 856). -/
def puncturedReturnRV (Gset : Set (S × A × S)) (ω : MdpOutcome S A) : ℝ := if hittingTime Gset ω =
  ⊤ then mdp.returnRV ω else ∑' t : ℕ, if t = (hittingTime Gset ω).toNat then 0 else mdp.γ ^ t *
  ω.2 t
lemma puncturedReturnRV_def (Gset : Set (S × A × S)) (ω : MdpOutcome S A) : mdp.puncturedReturnRV
    Gset ω = if hittingTime Gset ω = ⊤ then mdp.returnRV ω else ∑' t : ℕ, if t = (hittingTime Gset
    ω).toNat then 0 else mdp.γ ^ t * ω.2 t := by unfold puncturedReturnRV; rfl
/-- Decomposition $G^*(\omega) = \gamma^{\tau_{\mathcal{G}}} R^{(\tau_{\mathcal{G}})} + Z(\omega)$
(`\label{app_proof_24}`). -/
theorem returnRV_eq_add_puncturedReturnRV {Gset : Set (S × A × S)} {ω : MdpOutcome S A} (hfin :
    hittingTime Gset ω < ⊤) (hsum : Summable (fun t : ℕ ↦ mdp.γ ^ t * ω.2 t)) : mdp.returnRV ω =
    mdp.γ ^ (hittingTime Gset ω).toNat * ω.2 (hittingTime Gset ω).toNat + mdp.puncturedReturnRV
    Gset ω := by
  let τ : ℕ := (hittingTime Gset ω).toNat
  have hsingle : Summable (fun t : ℕ ↦ if t = τ then mdp.γ ^ τ * ω.2 τ else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {τ}) fun t ht ↦ ite_eq_right (Finset.notMem_singleton.mp ht)
  have hpunc_sum : Summable (fun t : ℕ ↦ if t = τ then (0 : ℝ) else mdp.γ ^ t * ω.2 t) :=
    (hsum.sub hsingle).congr fun t ↦ by by_cases ht : t = τ <;> simp [ht]
  have htot : (fun t : ℕ ↦ mdp.γ ^ t * ω.2 t) = fun t ↦ (if t = τ then mdp.γ ^ τ * ω.2 τ else 0) +
      (if t = τ then 0 else mdp.γ ^ t * ω.2 t) := by ext t; by_cases ht : t = τ <;> simp [ht]
  rw [returnRV_def, puncturedReturnRV_def, ite_eq_right hfin.ne]
  conv_lhs => rw [htot]; rw [hsingle.tsum_add hpunc_sum, tsum_ite_eq]
private def returnPdfRealIntegrand (Gset : Set (S × A × S)) (f : S × A × S → ℝ → ℝ) (x : ℝ) (ω :
  MdpOutcome S A) : ℝ := if hittingTime Gset ω < ⊤ then (mdp.γ ^ (hittingTime Gset ω).toNat)⁻¹ * f
  (hittingTransition Gset ω) ((x - mdp.puncturedReturnRV Gset ω) / mdp.γ ^ (hittingTime Gset
  ω).toNat) else 0
/-- Return density $f^*_{s_0}(x)$ in `\eqref{eq:pdf}` of Theorem 23 (`\label{thm:density}`). -/
def returnPdf (Gset : Set (S × A × S)) (f : S × A × S → ℝ → ℝ) (s₀ : S) (x : ℝ) : ℝ := ∫ ω, (if
  hittingTime Gset ω < ⊤ then (mdp.γ ^ (hittingTime Gset ω).toNat)⁻¹ * f (hittingTransition Gset
  ω) ((x - mdp.puncturedReturnRV Gset ω) / mdp.γ ^ (hittingTime Gset ω).toNat) else 0)
  ∂(mdp.mdpPathMeasure s₀)
lemma returnPdf_def (Gset : Set (S × A × S)) (f : S × A × S → ℝ → ℝ) (s₀ : S) (x : ℝ) :
    mdp.returnPdf Gset f s₀ x =
      ∫ ω, (if hittingTime Gset ω < ⊤ then (mdp.γ ^ (hittingTime Gset ω).toNat)⁻¹ *
          f (hittingTransition Gset ω)
            ((x - mdp.puncturedReturnRV Gset ω) / mdp.γ ^ (hittingTime Gset ω).toNat)
        else 0) ∂(mdp.mdpPathMeasure s₀) := by unfold returnPdf; rfl
private def returnPdfEIntegrand (Gset : Set (S × A × S)) (f : S × A × S → ℝ → ℝ) (ω : MdpOutcome S
  A) (x : ℝ) : ℝ≥0∞ := ofReal (mdp.returnPdfRealIntegrand Gset f x ω)
private lemma returnPdfRealIntegrand_nonneg (Gset : Set (S × A × S)) {f : S × A × S → ℝ → ℝ}
    (hf_nn : ∀ tr ∈ Gset, ∀ u : ℝ, 0 ≤ f tr u) (x : ℝ) (ω : MdpOutcome S A) : 0 ≤
    mdp.returnPdfRealIntegrand Gset f x ω := by
  dsimp [returnPdfRealIntegrand]; split_ifs with hlt
  · exact mul_nonneg (inv_nonneg.mpr (pow_nonneg mdp.γ_nonneg _))
      (hf_nn _ (hittingTransition_mem hlt) _)
  · exact le_rfl
theorem returnPdf_nonneg (Gset : Set (S × A × S)) {f : S × A × S → ℝ → ℝ} (hf_nn : ∀ tr ∈ Gset, ∀
    u : ℝ, 0 ≤ f tr u) (s₀ : S) (x : ℝ) : 0 ≤ mdp.returnPdf Gset f s₀ x := by
  rw [returnPdf_def]; exact integral_nonneg (mdp.returnPdfRealIntegrand_nonneg Gset hf_nn x)
private lemma measurable_returnPdfEIntegrand (Gset : Set (S × A × S)) {f : S × A × S → ℝ → ℝ}
    (hf_meas : ∀ tr ∈ Gset, Measurable (f tr)) : Measurable fun p : MdpOutcome S A × ℝ ↦
    mdp.returnPdfEIntegrand Gset f p.1 p.2 := by
  classical
  let hitSet (t : ℕ) (tr : S × A × S) : Set (MdpOutcome S A × ℝ) :=
    {q | hittingTime Gset q.1 = (t : ℕ∞) ∧ hittingTransition Gset q.1 = tr}
  let piece (t : ℕ) (tr : S × A × S) : (MdpOutcome S A × ℝ) → ℝ≥0∞ :=
    if htr : tr ∈ Gset then (hitSet t tr).indicator (fun q ↦ ofReal ((mdp.γ ^ t)⁻¹ * f tr
      ((q.2 - ∑' j : ℕ, if j = t then 0 else mdp.γ ^ j * q.1.2 j) / mdp.γ ^ t))) else fun _ ↦ 0
  have hpiece_meas (t : ℕ) (tr : S × A × S) : Measurable (piece t tr) := by
    dsimp only [piece]; split_ifs with htr
    · have hm1 : MeasurableSet {ω : MdpOutcome S A | hittingTime Gset ω = (t : ℕ∞)} :=
        (MeasurableSet.of_discrete : MeasurableSet {(t : ℕ∞)}).preimage
          (measurable_hittingTime Gset)
      have hm2 : MeasurableSet {ω : MdpOutcome S A | ((ω.1 t).state, (ω.1 t).action, (ω.1
        t).nextState) = tr} := (MeasurableSet.of_discrete : MeasurableSet {u : MdpTransition S A |
        (u.state, u.action, u.nextState) = tr}).preimage ((measurable_pi_apply t).comp
        measurable_fst)
      have heq_set : hitSet t tr = (Prod.fst ⁻¹' {ω | hittingTime Gset ω = (t : ℕ∞)}) ∩ (Prod.fst
          ⁻¹' {ω | ((ω.1 t).state, (ω.1 t).action, (ω.1 t).nextState) = tr}) := by
        ext ⟨ω, x⟩; simp only [hitSet, mem_ofPred, mem_inter_iff, mem_preimage]
        exact and_congr_right fun hh ↦ by simp [hittingTransition_def, hh]
      have hm_z : Measurable fun q : MdpOutcome S A × ℝ ↦
          ∑' j : ℕ, if j = t then (0 : ℝ) else mdp.γ ^ j * q.1.2 j := Measurable.tsum fun j ↦ by
        by_cases hj : j = t; · simp [hj]
        · simp only [hj, ↓reduceIte]; exact ((measurable_pi_apply j).comp (measurable_snd.comp
            measurable_fst)).const_mul _
      exact ((((hf_meas tr htr).comp ((measurable_snd.sub hm_z).div_const _)).const_mul
        _).ennreal_ofReal).indicator
        (heq_set ▸ (hm1.preimage measurable_fst).inter (hm2.preimage measurable_fst))
    · exact measurable_const
  have heq : (fun p : MdpOutcome S A × ℝ ↦ mdp.returnPdfEIntegrand Gset f p.1 p.2) = fun p ↦ ∑' t
      : ℕ, ∑ tr : S × A × S, piece t tr p := by
    ext ⟨ω, x⟩; dsimp only [returnPdfEIntegrand, returnPdfRealIntegrand]
    have hnot (t : ℕ) (tr : S × A × S) (hn : (ω, x) ∉ hitSet t tr) : piece t tr (ω, x) = 0 := by
      dsimp only [piece]; split_ifs with htr; exacts [indicator_of_notMem hn _, rfl]
    by_cases hlt : hittingTime Gset ω < ⊤
    · rw [ite_eq_left hlt]; have htr_mem := hittingTransition_mem hlt
      lift hittingTime Gset ω to ℕ using hlt.ne with t₀ ht₀; rw [tsum_eq_single t₀]
      · rw [Finset.sum_eq_single (hittingTransition Gset ω)]
        · have hm : (ω, x) ∈ hitSet t₀ (hittingTransition Gset ω) := ⟨ht₀.symm, rfl⟩
          dsimp only [piece]; rw [dite_eq_left htr_mem, indicator_of_mem hm]
          simp [puncturedReturnRV_def, ← ht₀]
        · exact fun tr _ hne ↦ hnot t₀ tr fun h ↦ hne h.2.symm
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      · exact fun t ht ↦ Finset.sum_eq_zero fun tr _ ↦
          hnot t tr fun h ↦ ht (Nat.cast_injective (ht₀.trans h.1)).symm
    · rw [ite_eq_right hlt, ENNReal.ofReal_zero]; simp [fun t tr ↦ hnot t tr fun h ↦
        ENat.natCast_ne_top t (h.1.symm.trans (top_unique (not_lt.mp hlt)))]
  exact heq ▸ Measurable.tsum fun t ↦ Finset.measurable_sum Finset.univ fun tr _ ↦ hpiece_meas t tr
private lemma measurable_returnPdfRealIntegrand (Gset : Set (S × A × S)) {f : S × A × S → ℝ → ℝ}
    (hf_meas : ∀ tr ∈ Gset, Measurable (f tr)) (hf_nn : ∀ tr ∈ Gset, ∀ u : ℝ, 0 ≤ f tr u) (x : ℝ)
    : Measurable (mdp.returnPdfRealIntegrand Gset f x) := by
  let insX : MdpOutcome S A → MdpOutcome S A × ℝ := fun ω ↦ (ω, x)
  have hm_ω := (mdp.measurable_returnPdfEIntegrand Gset hf_meas).comp
    (measurable_id.prodMk measurable_const : Measurable insX)
  exact (show mdp.returnPdfRealIntegrand Gset f x = fun ω ↦
      (((fun p : MdpOutcome S A × ℝ ↦ mdp.returnPdfEIntegrand Gset f p.1 p.2) ∘ insX) ω).toReal by
    ext ω; dsimp [insX, returnPdfEIntegrand]
    rw [ENNReal.toReal_ofReal (mdp.returnPdfRealIntegrand_nonneg Gset hf_nn x ω)]) ▸
      hm_ω.ennreal_toReal
private lemma returnPdf_eq_lintegral_toReal (Gset : Set (S × A × S)) {f : S × A × S → ℝ → ℝ}
    (hf_meas : ∀ tr ∈ Gset, Measurable (f tr)) (hf_nn : ∀ tr ∈ Gset, ∀ u : ℝ, 0 ≤ f tr u) (s₀ : S)
    (x : ℝ) : mdp.returnPdf Gset f s₀ x = (∫⁻ ω, mdp.returnPdfEIntegrand Gset f ω x
    ∂(mdp.mdpPathMeasure s₀)).toReal := by
  rw [returnPdf_def]; change ∫ ω, mdp.returnPdfRealIntegrand Gset f x ω ∂(mdp.mdpPathMeasure s₀) = _
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (mdp.returnPdfRealIntegrand_nonneg Gset
    hf_nn x)) (mdp.measurable_returnPdfRealIntegrand Gset hf_meas hf_nn x).aestronglyMeasurable]
  rfl
private theorem lintegral_returnPdfEIntegrand_eq_returnDist {Gset : Set (S × A × S)} {f : S × A ×
    S → ℝ → ℝ} {s₀ : S} (hlog : mdp.HasLogMoment) (hτ : (∫⁻ ω, (hittingTime Gset ω : ℝ≥0∞)
    ∂(mdp.mdpPathMeasure s₀)) ≠ ∞) (hf_meas : ∀ tr ∈ Gset, Measurable (f tr)) (hf_pdf : ∀ tr ∈
    Gset, (mdp.r tr.1 tr.2.1 tr.2.2 : Measure ℝ) = volume.withDensity (fun u ↦ ofReal (f tr u)))
    {B : Set ℝ} (hB : MeasurableSet B) : (mdp.returnDist s₀ : Measure ℝ) B = ∫⁻ x in B, ∫⁻ ω,
    mdp.returnPdfEIntegrand Gset f ω x ∂(mdp.mdpPathMeasure s₀) := by
  have hae_comp : ∀ᵐ ω ∂((mdp.stateChainMeasure s₀) ⊗ₘ mdp.rewardChainKernel),
      hittingTime Gset ω < ⊤ ∧ Summable (fun t : ℕ ↦ mdp.γ ^ t * ω.2 t) := by
    rw [← mdpPathMeasure_def]
    exact (mdp.ae_hittingTime_lt_top hτ).and (mdp.ae_summable_returnRV hlog s₀)
  have hm_joint := mdp.measurable_returnPdfEIntegrand Gset hf_meas
  rw [lintegral_lintegral_swap (f := fun x ω ↦ mdp.returnPdfEIntegrand Gset f ω x)
    (hm_joint.comp (measurable_swap (α := ℝ) (β := MdpOutcome S A))).aemeasurable, returnDist_def,
    Measure.map_apply mdp.measurable_returnRV hB, mdpPathMeasure_def, Measure.compProd_apply
    (hB.preimage mdp.measurable_returnRV), Measure.lintegral_compProd
    (Measurable.lintegral_prod_right' (ν := volume.restrict B) hm_joint)]
  refine lintegral_congr_ae ((Measure.ae_ae_of_ae_compProd hae_comp).mono fun sas hsas ↦ ?_)
  obtain ⟨r₀, hr₀_hit, _⟩ := hsas.exists
  have htr_mem₀ : hittingTransition Gset (sas, r₀) ∈ Gset := hittingTransition_mem hr₀_hit
  lift hittingTime Gset (sas, r₀) to ℕ using hr₀_hit.ne with t₀ ht₀
  have hhit_const (r : ℕ → ℝ) : hittingTime Gset (sas, r) = (t₀ : ℕ∞) := ht₀.symm
  let tr : S × A × S := ((sas t₀).state, (sas t₀).action, (sas t₀).nextState)
  have htr_const (r : ℕ → ℝ) : hittingTransition Gset (sas, r) = tr := by
    simp [hittingTransition_def, hhit_const r, tr]
  have htr_mem : tr ∈ Gset := htr_const r₀ ▸ htr_mem₀
  let μ : ℕ → Measure ℝ := fun t ↦ mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState
  have hΦ : Measurable (fun p : ℝ × (ℕ → ℝ) ↦ Function.update p.2 t₀ p.1) :=
    measurable_update_pair t₀
  have hm_ret_sas : Measurable fun r : ℕ → ℝ ↦ mdp.returnRV (sas, r) :=
    mdp.measurable_returnRV.comp (measurable_const.prodMk measurable_id)
  have hlhs : mdp.rewardChainKernel sas (Prod.mk sas ⁻¹' (mdp.returnRV ⁻¹' B)) = ∫⁻ r : ℕ → ℝ, (μ
      t₀) {y : ℝ | mdp.returnRV (sas, Function.update r t₀ y) ∈ B} ∂(Measure.infinitePi μ) := by
    have hpre_eq : Prod.mk sas ⁻¹' (mdp.returnRV ⁻¹' B) =
        (fun r : ℕ → ℝ ↦ mdp.returnRV (sas, r)) ⁻¹' B := rfl
    conv_lhs => rw [hpre_eq, rewardChainKernel_apply, ← infinitePi_map_update μ t₀,
      Measure.map_apply hΦ (hB.preimage hm_ret_sas),
      Measure.prod_apply_symm ((hB.preimage hm_ret_sas).preimage hΦ)]
    rfl
  rw [hlhs, rewardChainKernel_apply]; refine lintegral_congr_ae ?_; rw [← rewardChainKernel_apply]
  filter_upwards [hsas] with r ⟨_, hr_sum⟩
  have hpunc_upd (y : ℝ) : mdp.puncturedReturnRV Gset (sas, Function.update r t₀ y) =
      mdp.puncturedReturnRV Gset (sas, r) := by
    rw [puncturedReturnRV_def, puncturedReturnRV_def, hhit_const, hhit_const]
    simp only [ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast]
    congr 1; ext t; by_cases ht : t = t₀ <;> simp [ht]
  have hret_upd (y : ℝ) : mdp.returnRV (sas, Function.update r t₀ y) =
      mdp.puncturedReturnRV Gset (sas, r) + mdp.γ ^ t₀ * y := by
    have hdiff : Summable (fun t : ℕ ↦ if t = t₀ then mdp.γ ^ t₀ * (y - r t₀) else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := {t₀}) fun t ht ↦ ite_eq_right (Finset.notMem_singleton.mp ht)
    have hsum_upd : Summable (fun t : ℕ ↦ mdp.γ ^ t * Function.update r t₀ y t) :=
      (hr_sum.add hdiff).congr fun t ↦ by
        by_cases ht : t = t₀; · subst ht; simp; ring
        · simp [ht]
    have hlt_y : hittingTime Gset (sas, Function.update r t₀ y) < ⊤ :=
      hhit_const _ ▸ ENat.natCast_lt_top t₀
    rw [mdp.returnRV_eq_add_puncturedReturnRV hlt_y hsum_upd, hpunc_upd y, hhit_const,
      ENat.toNat_natCast]; dsimp only; rw [Function.update_self, add_comm]
  have hset_eq : {y : ℝ | mdp.returnRV (sas, Function.update r t₀ y) ∈ B} =
      (fun y : ℝ ↦ mdp.puncturedReturnRV Gset (sas, r) + mdp.γ ^ t₀ * y) ⁻¹' B := by
    ext y; simp [hret_upd y]
  have hpow_pos : 0 < mdp.γ ^ t₀ := pow_pos mdp.γ_pos t₀
  have hμt₀ : μ t₀ = volume.withDensity (fun u ↦ ofReal (f tr u)) := by
    dsimp [μ, tr]; rw [rewardMeasure_def]; exact hf_pdf tr htr_mem
  rw [hset_eq, ← Measure.map_apply (by fun_prop) hB, hμt₀,
    TauCeti.Probability.map_affine_withDensity_volume _ hpow_pos.ne', withDensity_apply _ hB]
  refine setLIntegral_congr_fun hB fun x _ ↦ ?_
  rw [TauCeti.Probability.affineDensity_apply, abs_of_pos hpow_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpow_pos.le)]
  dsimp only [returnPdfEIntegrand, returnPdfRealIntegrand]
  have hlt_r : hittingTime Gset (sas, r) < ⊤ := hhit_const _ ▸ ENat.natCast_lt_top t₀
  rw [ite_eq_left hlt_r, hhit_const, ENat.toNat_natCast, htr_const]
/-- Measurability of $f^*_{s_0}$ (`\label{thm:density}`). -/
theorem measurable_returnPdf (Gset : Set (S × A × S)) {f : S × A × S → ℝ → ℝ} (hf_meas : ∀ tr ∈
    Gset, Measurable (f tr)) (hf_nn : ∀ tr ∈ Gset, ∀ u : ℝ, 0 ≤ f tr u) (s₀ : S) : Measurable
    (mdp.returnPdf Gset f s₀) := by
  have hF_meas := Measurable.lintegral_prod_right' (ν := mdp.mdpPathMeasure s₀)
    ((mdp.measurable_returnPdfEIntegrand Gset hf_meas).comp
      (measurable_swap (α := ℝ) (β := MdpOutcome S A)))
  exact (funext (mdp.returnPdf_eq_lintegral_toReal Gset hf_meas hf_nn s₀)) ▸
    hF_meas.ennreal_toReal
/-- Theorem 23 (`\label{thm:density}`, `\label{eq:pdf}`): $\eta^*_{s_0}$ has PDF `returnPdf`. -/
theorem returnDist_eq_withDensity_returnPdf {Gset : Set (S × A × S)} {f : S × A × S → ℝ → ℝ} {s₀ :
    S} (hlog : mdp.HasLogMoment) (hτ : (∫⁻ ω, (hittingTime Gset ω : ℝ≥0∞) ∂(mdp.mdpPathMeasure
    s₀)) ≠ ∞) (hf_meas : ∀ tr ∈ Gset, Measurable (f tr)) (hf_nn : ∀ tr ∈ Gset, ∀ u : ℝ, 0 ≤ f tr
    u) (hf_pdf : ∀ tr ∈ Gset, (mdp.r tr.1 tr.2.1 tr.2.2 : Measure ℝ) = volume.withDensity (fun u ↦
    ofReal (f tr u))) : (mdp.returnDist s₀ : Measure ℝ) = volume.withDensity (fun x ↦ ofReal
    (mdp.returnPdf Gset f s₀ x)) := by
  have hm_swap := (mdp.measurable_returnPdfEIntegrand Gset hf_meas).comp
    (measurable_swap (α := ℝ) (β := MdpOutcome S A))
  have hF_meas : Measurable (fun x : ℝ ↦ ∫⁻ ω, mdp.returnPdfEIntegrand Gset f ω x
      ∂(mdp.mdpPathMeasure s₀)) := by
    simpa only [Function.comp_apply, Prod.swap_prod_mk] using
      Measurable.lintegral_prod_right' (ν := mdp.mdpPathMeasure s₀) hm_swap
  have huniv := mdp.lintegral_returnPdfEIntegrand_eq_returnDist hlog hτ hf_meas hf_pdf
    MeasurableSet.univ
  rw [measure_univ, Measure.restrict_univ] at huniv
  have hae_fin : ∀ᵐ x ∂volume, (∫⁻ ω, mdp.returnPdfEIntegrand Gset f ω x ∂(mdp.mdpPathMeasure
    s₀)) < ∞ := ae_lt_top hF_meas (by rw [← huniv]; exact ENNReal.one_ne_top)
  have hwd_eq : volume.withDensity (fun x ↦ ∫⁻ ω, mdp.returnPdfEIntegrand Gset f ω x
      ∂(mdp.mdpPathMeasure s₀)) =
      volume.withDensity (fun x ↦ ofReal (mdp.returnPdf Gset f s₀ x)) :=
    withDensity_congr_ae (hae_fin.mono fun x hx ↦ by
      dsimp only; rw [mdp.returnPdf_eq_lintegral_toReal Gset hf_meas hf_nn s₀ x,
        ENNReal.ofReal_toReal hx.ne])
  rw [← hwd_eq]; ext B hB; rw [withDensity_apply _ hB]
  exact mdp.lintegral_returnPdfEIntegrand_eq_returnDist hlog hτ hf_meas hf_pdf hB
/-- Integrability of `returnPdf` on `ℝ` (`\label{thm:density}`). -/
theorem integrable_returnPdf {Gset : Set (S × A × S)} {f : S × A × S → ℝ → ℝ} {s₀ : S} (hlog :
  mdp.HasLogMoment) (hτ : (∫⁻ ω, (hittingTime Gset ω : ℝ≥0∞) ∂(mdp.mdpPathMeasure s₀)) ≠ ∞)
  (hf_meas : ∀ tr ∈ Gset, Measurable (f tr)) (hf_nn : ∀ tr ∈ Gset, ∀ u : ℝ, 0 ≤ f tr u) (hf_pdf :
  ∀ tr ∈ Gset, (mdp.r tr.1 tr.2.1 tr.2.2 : Measure ℝ) = volume.withDensity (fun u ↦ ofReal (f tr
  u))) : Integrable (mdp.returnPdf Gset f s₀) volume :=
  TauCeti.Probability.integrable_of_eq_withDensity (mdp.returnDist_eq_withDensity_returnPdf hlog
  hτ hf_meas hf_nn hf_pdf) (mdp.measurable_returnPdf Gset hf_meas hf_nn s₀).aemeasurable
  (.of_forall (mdp.returnPdf_nonneg Gset hf_nn s₀))
/-- CDF integral representation for `returnDist` (`\label{thm:density}`). -/
theorem cdf_returnDist_eq_integral_returnPdf {Gset : Set (S × A × S)} {f : S × A × S → ℝ → ℝ} {s₀
    : S} (hlog : mdp.HasLogMoment) (hτ : (∫⁻ ω, (hittingTime Gset ω : ℝ≥0∞) ∂(mdp.mdpPathMeasure
    s₀)) ≠ ∞) (hf_meas : ∀ tr ∈ Gset, Measurable (f tr)) (hf_nn : ∀ tr ∈ Gset, ∀ u : ℝ, 0 ≤ f tr
    u) (hf_pdf : ∀ tr ∈ Gset, (mdp.r tr.1 tr.2.1 tr.2.2 : Measure ℝ) = volume.withDensity (fun u ↦
    ofReal (f tr u))) (x : ℝ) : cdf (mdp.returnDist s₀ : Measure ℝ) x = ∫ y in Iic x,
    mdp.returnPdf Gset f s₀ y := by
  rw [cdf_eq_real, mdp.returnDist_eq_withDensity_returnPdf hlog hτ hf_meas hf_nn hf_pdf]
  exact TauCeti.Probability.measureReal_withDensity_ofReal
    (.of_forall (mdp.returnPdf_nonneg Gset hf_nn s₀)) measurableSet_Iic
    (mdp.measurable_returnPdf Gset hf_meas hf_nn s₀).aemeasurable
/-- `HasPDF` instances for `returnDist` and `returnRV` (`\label{thm:density}`). -/
theorem hasPDF_returnDist {Gset : Set (S × A × S)} {f : S × A × S → ℝ → ℝ} {s₀ : S} (hlog :
    mdp.HasLogMoment) (hτ : (∫⁻ ω, (hittingTime Gset ω : ℝ≥0∞) ∂(mdp.mdpPathMeasure s₀)) ≠ ∞)
    (hf_meas : ∀ tr ∈ Gset, Measurable (f tr)) (hf_nn : ∀ tr ∈ Gset, ∀ u : ℝ, 0 ≤ f tr u) (hf_pdf
    : ∀ tr ∈ Gset, (mdp.r tr.1 tr.2.1 tr.2.2 : Measure ℝ) = volume.withDensity (fun u ↦ ofReal (f
    tr u))) : HasPDF (id : ℝ → ℝ) (mdp.returnDist s₀ : Measure ℝ) volume ∧ HasPDF mdp.returnRV
    (mdp.mdpPathMeasure s₀) volume := by
  have hwd := mdp.returnDist_eq_withDensity_returnPdf hlog hτ hf_meas hf_nn hf_pdf
  have hm_enn : AEMeasurable (fun x : ℝ ↦ ofReal (mdp.returnPdf Gset f s₀ x)) volume :=
    (mdp.measurable_returnPdf Gset hf_meas hf_nn s₀).ennreal_ofReal.aemeasurable
  exact ⟨hasPDF_of_map_eq_withDensity aemeasurable_id _ hm_enn (by simpa using hwd),
    hasPDF_of_map_eq_withDensity mdp.measurable_returnRV.aemeasurable _ hm_enn
      (by rwa [← returnDist_def])⟩
/-- Moment generating function $\Psi(z) = \mathbb{E}_{s_0}[e^{z\tau_{\mathcal{G}}}]$
(`\label{sec:densities}`). -/
def hittingTimeMgf (Gset : Set (S × A × S)) (s₀ : S) (z : ℝ) : ℝ≥0∞ := ∫⁻ ω, (if hittingTime Gset
  ω = ⊤ then if 0 < z then ∞ else if z = 0 then 1 else 0 else ofReal (Real.exp (z * ((hittingTime
  Gset ω).toNat : ℝ)))) ∂(mdp.mdpPathMeasure s₀)
lemma hittingTimeMgf_def (Gset : Set (S × A × S)) (s₀ : S) (z : ℝ) : mdp.hittingTimeMgf Gset s₀ z =
    ∫⁻ ω, (if hittingTime Gset ω = ⊤ then if 0 < z then ∞ else if z = 0 then 1 else 0
      else ofReal (Real.exp (z * ((hittingTime Gset ω).toNat : ℝ))))
      ∂(mdp.mdpPathMeasure s₀) := by unfold hittingTimeMgf; rfl
/-- $\Psi(z) < \infty$ ($z > 0$) implies $\mathbb{E}_{s_0}[\tau_{\mathcal{G}}] < \infty$
(`\label{sec:densities}`). -/
theorem hittingTime_lintegral_ne_top_of_mgf_ne_top {Gset : Set (S × A × S)} {s₀ : S} {z : ℝ} (hz :
    0 < z) (hmgf : mdp.hittingTimeMgf Gset s₀ z ≠ ∞) : (∫⁻ ω, (hittingTime Gset ω : ℝ≥0∞)
    ∂(mdp.mdpPathMeasure s₀)) ≠ ∞ := by
  have hle : ofReal z * (∫⁻ ω, (hittingTime Gset ω : ℝ≥0∞) ∂(mdp.mdpPathMeasure s₀)) ≤
      mdp.hittingTimeMgf Gset s₀ z := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hittingTimeMgf_def]
    refine lintegral_mono fun ω ↦ ?_; cases hω : hittingTime Gset ω with
    | top => simp [ENat.toENNReal_top, hz]
    | coe k =>
      simp only [ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast, ENat.toENNReal_coe]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hz.le]
      exact ENNReal.ofReal_le_ofReal
        ((by linarith : z * (k : ℝ) ≤ z * (k : ℝ) + 1).trans (Real.add_one_le_exp _))
  intro htop; rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hz)] at hle
  exact hmgf (top_unique hle)
theorem hittingTimeMgf_eq_lintegral_of_lintegral_ne_top {Gset : Set (S × A × S)} {s₀ : S} (hτ :
    (∫⁻ ω, (hittingTime Gset ω : ℝ≥0∞) ∂(mdp.mdpPathMeasure s₀)) ≠ ∞) (z : ℝ) : mdp.hittingTimeMgf
    Gset s₀ z = ∫⁻ ω, ofReal (Real.exp (z * ((hittingTime Gset ω).toNat : ℝ)))
    ∂(mdp.mdpPathMeasure s₀) := by
  rw [hittingTimeMgf_def]; exact lintegral_congr_ae
    ((mdp.ae_hittingTime_lt_top hτ).mono fun _ hω ↦ ite_eq_right hω.ne)
private lemma inv_gamma_pow_eq_exp_log (k : ℕ) : (mdp.γ ^ k)⁻¹ = Real.exp (Real.log (1 / mdp.γ) *
    (k : ℝ)) := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (one_div_pos.mpr mdp.γ_pos), one_div, inv_pow]
/-- Corollary 24(a) (`\label{cor:density}`): $f^*_{s_0}(x) \le M \Psi(\log(1/\gamma))$ for bounded
$f$. -/
theorem returnPdf_le_of_bounded {Gset : Set (S × A × S)} {f : S × A × S → ℝ → ℝ} {s₀ : S} {M : ℝ}
    (hM : 0 ≤ M) (hf_meas : ∀ tr ∈ Gset, Measurable (f tr)) (hf_nn : ∀ tr ∈ Gset, ∀ u : ℝ, 0 ≤ f
    tr u) (hf_le : ∀ tr ∈ Gset, ∀ u : ℝ, f tr u ≤ M) (hmgf : mdp.hittingTimeMgf Gset s₀ (Real.log
    (1 / mdp.γ)) ≠ ∞) (x : ℝ) : mdp.returnPdf Gset f s₀ x ≤ M * (mdp.hittingTimeMgf Gset s₀
    (Real.log (1 / mdp.γ))).toReal := by
  have hlog_pos : 0 < Real.log (1 / mdp.γ) := Real.log_pos ((one_lt_div mdp.γ_pos).mpr mdp.γ_lt_one)
  have hτ := mdp.hittingTime_lintegral_ne_top_of_mgf_ne_top hlog_pos hmgf
  have hlint_le : (∫⁻ ω, mdp.returnPdfEIntegrand Gset f ω x ∂(mdp.mdpPathMeasure s₀)) ≤ ofReal M *
      mdp.hittingTimeMgf Gset s₀ (Real.log (1 / mdp.γ)) := by
    rw [mdp.hittingTimeMgf_eq_lintegral_of_lintegral_ne_top hτ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω ↦ ?_; dsimp [returnPdfEIntegrand, returnPdfRealIntegrand]
    split_ifs with hlt
    · rw [← ENNReal.ofReal_mul hM, ← mdp.inv_gamma_pow_eq_exp_log, mul_comm M]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hf_le _ (hittingTransition_mem hlt) _) (inv_nonneg.mpr (pow_nonneg mdp.γ_nonneg _)))
    · simp
  rw [mdp.returnPdf_eq_lintegral_toReal Gset hf_meas hf_nn s₀ x]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmgf) hlint_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at htr
/-- Corollary 24(b) (`\label{cor:density}`): $\tau$-Hölder bound on $f^*_{s_0}$ via
$\Psi((\tau+1)\log(1/\gamma))$. -/
theorem abs_returnPdf_sub_le_of_holder {Gset : Set (S × A × S)} {f : S × A × S → ℝ → ℝ} {s₀ : S}
    {C τ : ℝ} (hC : 0 ≤ C) (hτ_pos : 0 < τ) (hf_nn : ∀ tr ∈ Gset, ∀ u : ℝ, 0 ≤ f tr u) (hf_pdf : ∀
    tr ∈ Gset, (mdp.r tr.1 tr.2.1 tr.2.2 : Measure ℝ) = volume.withDensity (fun u ↦ ofReal (f tr
    u))) (hf_hold : ∀ tr ∈ Gset, ∀ u v : ℝ, |f tr u - f tr v| ≤ C * |u - v| ^ τ) (hmgf :
    mdp.hittingTimeMgf Gset s₀ ((τ + 1) * Real.log (1 / mdp.γ)) ≠ ∞) (x y : ℝ) : |mdp.returnPdf
    Gset f s₀ x - mdp.returnPdf Gset f s₀ y| ≤ C * (mdp.hittingTimeMgf Gset s₀ ((τ + 1) * Real.log
    (1 / mdp.γ))).toReal * |x - y| ^ τ := by
  have hf_meas : ∀ tr ∈ Gset, Measurable (f tr) := fun tr htr ↦
    (continuous_of_holder_real hτ_pos (hf_hold tr htr)).measurable
  have hlog_pos : 0 < Real.log (1 / mdp.γ) := Real.log_pos ((one_lt_div mdp.γ_pos).mpr mdp.γ_lt_one)
  have hτ_fin :=
    mdp.hittingTime_lintegral_ne_top_of_mgf_ne_top (mul_pos (by linarith) hlog_pos) hmgf
  have hmgf1 : mdp.hittingTimeMgf Gset s₀ (Real.log (1 / mdp.γ)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hmgf ?_
    rw [mdp.hittingTimeMgf_eq_lintegral_of_lintegral_ne_top hτ_fin,
      mdp.hittingTimeMgf_eq_lintegral_of_lintegral_ne_top hτ_fin]
    exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hlog_pos.le (by linarith))
        (Nat.cast_nonneg _)))
  have hgx_int (z : ℝ) : Integrable (mdp.returnPdfRealIntegrand Gset f z) (mdp.mdpPathMeasure s₀) :=
    ⟨(mdp.measurable_returnPdfRealIntegrand Gset hf_meas hf_nn z).aestronglyMeasurable, by
      simp_rw [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mdp.returnPdfRealIntegrand_nonneg Gset hf_nn z _)]
      refine lt_of_le_of_lt (?_ : _ ≤ ofReal (C + 1) * _)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmgf1.lt_top)
      rw [mdp.hittingTimeMgf_eq_lintegral_of_lintegral_ne_top hτ_fin,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω ↦ ?_; dsimp [returnPdfRealIntegrand]; split_ifs with hlt
      · have htr := hittingTransition_mem hlt; let tr := hittingTransition Gset ω
        have hint := TauCeti.Probability.integrable_of_eq_withDensity (hf_pdf _ htr)
          (hf_meas _ htr).aemeasurable (.of_forall (hf_nn _ htr))
        have hprob : (mdp.r tr.1 tr.2.1 tr.2.2 : Measure ℝ).real Set.univ = 1 := by simp
        rw [hf_pdf _ htr, TauCeti.Probability.measureReal_withDensity_ofReal
          (.of_forall (hf_nn _ htr)) MeasurableSet.univ (hf_meas _ htr).aemeasurable,
          Measure.restrict_univ] at hprob
        have hbdd := pdf_le_add_one_of_holder hC hτ_pos (hf_nn _ htr) hint hprob.le (hf_hold _ htr)
        rw [← ENNReal.ofReal_mul (by linarith), ← mdp.inv_gamma_pow_eq_exp_log, mul_comm (C + 1)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hbdd _) (inv_nonneg.mpr (pow_nonneg mdp.γ_nonneg _)))
      · simp⟩
  let dom : MdpOutcome S A → ℝ := fun ω ↦ C * Real.exp (((τ + 1) * Real.log (1 / mdp.γ)) *
    ((hittingTime Gset ω).toNat : ℝ)) * |x - y| ^ τ
  have hdom_meas : Measurable dom := ((measurable_const.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_from_top : Measurable fun n : ℕ∞ ↦ (n.toNat : ℝ)).comp
    (measurable_hittingTime Gset))))).mul measurable_const)
  have hdom_nn (ω) : 0 ≤ dom ω := by dsimp [dom]; positivity
  have hdom_lint : (∫⁻ ω, ofReal (dom ω) ∂(mdp.mdpPathMeasure s₀)) = ofReal (C * |x - y| ^ τ) *
      mdp.hittingTimeMgf Gset s₀ ((τ + 1) * Real.log (1 / mdp.γ)) := by
    rw [mdp.hittingTimeMgf_eq_lintegral_of_lintegral_ne_top hτ_fin,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun ω ↦ by
      dsimp [dom]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hdom_int : Integrable dom (mdp.mdpPathMeasure s₀) :=
    ⟨hdom_meas.aestronglyMeasurable, by
      simp_rw [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hdom_nn _), hdom_lint]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmgf.lt_top⟩
  have hpt (ω) : ‖mdp.returnPdfRealIntegrand Gset f x ω - mdp.returnPdfRealIntegrand Gset f y ω‖ ≤
      dom ω := by
    rw [Real.norm_eq_abs]; dsimp [returnPdfRealIntegrand]; split_ifs with hlt
    · let k : ℕ := (hittingTime Gset ω).toNat; have hk_pos : 0 < mdp.γ ^ k := pow_pos mdp.γ_pos k
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
      have hdiff_arg : (x - mdp.puncturedReturnRV Gset ω) / mdp.γ ^ k -
          (y - mdp.puncturedReturnRV Gset ω) / mdp.γ ^ k = (x - y) / mdp.γ ^ k := by ring
      have hhold := hf_hold _ (hittingTransition_mem hlt) ((x - mdp.puncturedReturnRV Gset ω) /
        mdp.γ ^ k) ((y - mdp.puncturedReturnRV Gset ω) / mdp.γ ^ k)
      rw [hdiff_arg, abs_div, abs_of_pos hk_pos, Real.div_rpow (abs_nonneg _) hk_pos.le,
        div_eq_mul_inv (|x - y| ^ τ), ← Real.inv_rpow hk_pos.le] at hhold
      have hexp_eq : (mdp.γ ^ k)⁻¹ * ((mdp.γ ^ k)⁻¹) ^ τ = Real.exp (((τ + 1) * Real.log (1 /
          mdp.γ)) * (k : ℝ)) := by
        rw [mul_comm, ← Real.rpow_add_one (inv_ne_zero hk_pos.ne'), mdp.inv_gamma_pow_eq_exp_log k,
          ← Real.exp_mul]; ring_nf
      refine (mul_le_mul_of_nonneg_left hhold (inv_nonneg.mpr hk_pos.le)).trans_eq ?_
      dsimp [dom, k]; rw [← hexp_eq]; ring
    · rw [sub_self, abs_zero]; exact hdom_nn ω
  rw [show mdp.returnPdf Gset f s₀ x = ∫ ω, mdp.returnPdfRealIntegrand Gset f x ω
        ∂(mdp.mdpPathMeasure s₀) from rfl,
      show mdp.returnPdf Gset f s₀ y = ∫ ω, mdp.returnPdfRealIntegrand Gset f y ω
        ∂(mdp.mdpPathMeasure s₀) from rfl, ← integral_sub (hgx_int x) (hgx_int y),
      ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono ((hgx_int x).sub (hgx_int y)).norm hdom_int hpt).trans_eq (by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hdom_nn) hdom_meas.aestronglyMeasurable,
        hdom_lint, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring))
end ReturnDensity
end DistributionalMDP

end Papers.arxiv_2407_14175
