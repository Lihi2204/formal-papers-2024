module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.TotalVariation

import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.MarkovChain

/-!
# Embedded Return Kernel and Khasminskii Cycle-Occupation Measure

Formalizes the embedded renewal constructions from Section 4 of Lukasz Stettner,
*Stability of long run functionals with respect to stationary Markov controls* (`arXiv:2412.00587`):
* Stopping-time measurability and finiteness of `firstEntranceTime` and `returnTimeAfterExit`
  under `(EC)`.
* Embedded return Markov kernel `Π^u` on `R`, its unique stationary probability measure `μ^u`
  under `(ER)`, and geometric ergodicity `(\\ref{oszac})`.
* Khasminskii's cycle-occupation probability measure `π^u` on `E` and proof that it is invariant
  under `controlledKernel P u hu`.

## Main declarations

* `Papers.arxiv_2412_00587.isStoppingTime_firstEntranceTime`,
  `Papers.arxiv_2412_00587.isStoppingTime_returnTimeAfterExit`,
  `Papers.arxiv_2412_00587.ae_returnTimeAfterExit_ne_top_and_pos`: stopping-time and
  moment/positivity properties under `(EC)`.
* `Papers.arxiv_2412_00587.embeddedReturnKernel`,
  `Papers.arxiv_2412_00587.embeddedInvariantMeasure`,
  `Papers.arxiv_2412_00587.abs_pow_sub_embeddedInvariantMeasure_le`: embedded renewal kernel
  `Π^u` and stationary measure `μ^u` satisfying `(\\ref{oszac})`.
* `Papers.arxiv_2412_00587.isProbabilityMeasure_renewalInvariantMeasure`,
  `Papers.arxiv_2412_00587.invariant_renewalInvariantMeasure`: Khasminskii's cycle-occupation
  measure `π^u` and its invariance under `P^{u(x)}(x, ·)`.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 4 (lines 375–410):
* Lines 376–383 (`(EC)`): `isStoppingTime_firstEntranceTime`, `isStoppingTime_returnTimeAfterExit`,
  `ae_returnTimeAfterExit_ne_top_and_pos`.
* Lines 384–398 (`(ER)`, `\\label{oszac}`): `embeddedReturnKernel`, `embeddedInvariantMeasure`,
  `abs_pow_sub_embeddedInvariantMeasure_le`.
* Lines 406–410: `isProbabilityMeasure_renewalInvariantMeasure`,
  `invariant_renewalInvariantMeasure`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Stopping Times and Embedded Return Kernel -/

section EmbeddedKernel

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

theorem measurable_of_isStoppingTime_piLE {τ : (ℕ → E) → ℕ∞}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E)) τ) :
    Measurable τ := by
  refine measurable_to_countable' fun a ↦ ?_
  cases a with
  | coe k =>
    exact (Filtration.piLE (X := fun _ : ℕ ↦ E)).le k _ (hτ.measurableSet_eq_of_countable k)
  | top =>
    have htop : τ ⁻¹' {⊤} = (⋃ k : ℕ, τ ⁻¹' {(k : ℕ∞)})ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      cases τ ω <;> simp
    rw [htop]
    exact (MeasurableSet.iUnion fun k ↦
      (Filtration.piLE (X := fun _ : ℕ ↦ E)).le k _ (hτ.measurableSet_eq_of_countable k)).compl

/-- First entrance time `D_B` is a stopping time of the natural path filtration `piLE`. -/
theorem isStoppingTime_firstEntranceTime {B : Set E} (hB : MeasurableSet B) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E)) (firstEntranceTime B) := by
  rw [funext (firstEntranceTime_def B)]
  exact Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hB

/-- First entrance time `D_B` is measurable on path space `ℕ → E`. -/
theorem measurable_firstEntranceTime {B : Set E} (hB : MeasurableSet B) :
    Measurable (firstEntranceTime B) :=
  measurable_of_isStoppingTime_piLE (isStoppingTime_firstEntranceTime hB)

theorem measurableSet_preimage_shift_iterate_piLE (k m : ℕ) {A : Set (ℕ → E)}
    (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) m] A) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) (k + m)] ((shift E)^[k] ⁻¹' A) := by
  rw [Filtration.piLE_eq_comap_prefix] at hA ⊢
  obtain ⟨S, hS, rfl⟩ := hA
  let proj : (Fin (k + m + 1) → E) → (Fin (m + 1) → E) :=
    fun w i ↦ w ⟨k + i.1, by omega⟩
  have hproj : Measurable proj := by fun_prop
  refine ⟨proj ⁻¹' S, hS.preimage hproj, ?_⟩
  ext ω
  simp only [mem_preimage, proj, shift_iterate_apply]
  have hfn : (fun i : Fin (m + 1) ↦ ω (k + i.1)) = fun i : Fin (m + 1) ↦ ω (i.1 + k) :=
    funext fun i ↦ by rw [Nat.add_comm]
  rw [hfn]

/-- Return time `τ_R` after exiting `R₁` is a stopping time of `Filtration.piLE`. -/
theorem isStoppingTime_returnTimeAfterExit {R R₁ : Set E}
    (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E)) (returnTimeAfterExit R R₁) := by
  intro n
  change MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) n]
    {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≤ (n : ℕ∞)}
  have heq : {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≤ (n : ℕ∞)} =
      ⋃ k ∈ Finset.range (n + 1),
        {ω : ℕ → E | firstEntranceTime R₁ᶜ ω = (k : ℕ∞)} ∩
          ((shift E)^[k]) ⁻¹' {ω' : ℕ → E | firstEntranceTime R ω' ≤ ((n - k : ℕ) : ℕ∞)} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.mem_range, mem_iUnion, mem_inter_iff, mem_preimage,
      returnTimeAfterExit_def]
    constructor
    · intro hle
      have hd1_top : firstEntranceTime R₁ᶜ ω ≠ ⊤ := by
        intro htop
        simp [htop] at hle
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1_top)] at hle
      lift firstEntranceTime R₁ᶜ ω to ℕ using hd1_top with k hk
      have hk_le : k ≤ n := by
        have h1 : (k : ℕ∞) ≤ (n : ℕ∞) := le_trans le_self_add hle
        exact Nat.cast_le.mp h1
      refine ⟨k, Nat.lt_succ_of_le hk_le, rfl, ?_⟩
      have hshift : (fun s ↦ ω (k + s)) = (shift E)^[k] ω := by
        ext s
        simp [shift_iterate_apply, Nat.add_comm]
      rw [← hshift]
      rw [ENat.toNat_natCast] at hle
      have hd2_top : firstEntranceTime R (fun s ↦ ω (k + s)) ≠ ⊤ := by
        intro htop
        simp [htop] at hle
      lift firstEntranceTime R (fun s ↦ ω (k + s)) to ℕ using hd2_top with m hm
      have hkm : k + m ≤ n := by
        have h1 : ((k + m : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
          rw [Nat.cast_add]
          exact hle
        exact Nat.cast_le.mp h1
      have hmn : m ≤ n - k := by omega
      exact Nat.cast_le.mpr hmn
    · rintro ⟨k, hk_lt, hk, hm⟩
      have hk_top : firstEntranceTime R₁ᶜ ω ≠ ⊤ := by simp [hk]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_top), hk, ENat.toNat_natCast]
      have hshift : (fun s ↦ ω (k + s)) = (shift E)^[k] ω := by
        ext s
        simp [shift_iterate_apply, Nat.add_comm]
      rw [hshift]
      have hm_top : firstEntranceTime R ((shift E)^[k] ω) ≠ ⊤ := by
        intro htop
        simp [htop] at hm
      lift firstEntranceTime R ((shift E)^[k] ω) to ℕ using hm_top with m hm'
      have hmn : m ≤ n - k := Nat.cast_le.mp hm
      have hkm : k + m ≤ n := by omega
      simpa [← Nat.cast_add] using (Nat.cast_le.mpr hkm : ((k + m : ℕ) : ℕ∞) ≤ (n : ℕ∞))
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) n]
      {ω : ℕ → E | firstEntranceTime R₁ᶜ ω = (k : ℕ∞)} :=
    (Filtration.piLE (X := fun _ : ℕ ↦ E)).mono hk_le _
      ((isStoppingTime_firstEntranceTime hR₁.compl).measurableSet_eq_of_countable k)
  have h2 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) (k + (n - k))]
      (((shift E)^[k]) ⁻¹' {ω' : ℕ → E | firstEntranceTime R ω' ≤ ((n - k : ℕ) : ℕ∞)}) :=
    measurableSet_preimage_shift_iterate_piLE k (n - k)
      (isStoppingTime_firstEntranceTime hR (n - k))
  have hkn : k + (n - k) = n := Nat.add_sub_of_le hk_le
  rw [hkn] at h2
  exact h1.inter h2

/-- Return time `τ_R` is measurable on path space `ℕ → E`. -/
theorem measurable_returnTimeAfterExit {R R₁ : Set E}
    (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) :
    Measurable (returnTimeAfterExit R R₁) :=
  measurable_of_isStoppingTime_piLE (isStoppingTime_returnTimeAfterExit hR hR₁)

omit [MeasurableSpace E] in
/-- Whenever `τ_R(ω) < ∞`, the state `ω (τ_R ω).toNat` belongs to `R`. -/
theorem returnTimeAfterExit_mem_R {R R₁ : Set E} {ω : ℕ → E}
    (hfin : returnTimeAfterExit R R₁ ω ≠ ⊤) :
    ω (returnTimeAfterExit R R₁ ω).toNat ∈ R := by
  rw [returnTimeAfterExit_def] at hfin ⊢
  dsimp only at hfin ⊢
  have hd1 : firstEntranceTime R₁ᶜ ω ≠ ⊤ := by
    intro htop
    simp [htop] at hfin
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1)] at hfin ⊢
  have hd2 : firstEntranceTime R (fun s ↦ ω ((firstEntranceTime R₁ᶜ ω).toNat + s)) ≠ ⊤ := by
    intro htop
    simp [htop] at hfin
  have hd2' : hittingAfter (fun (n : ℕ) (ω' : ℕ → E) ↦ ω' n) R 0
      (fun s ↦ ω ((firstEntranceTime R₁ᶜ ω).toNat + s)) ≠ ⊤ := by
    rwa [← firstEntranceTime_def]
  have hmem := hittingAfter_mem_set_of_ne_top hd2'
  have htoNat :
      (firstEntranceTime R₁ᶜ ω +
        firstEntranceTime R (fun s ↦ ω ((firstEntranceTime R₁ᶜ ω).toNat + s))).toNat =
      (firstEntranceTime R₁ᶜ ω).toNat +
        (hittingAfter (fun (n : ℕ) (ω' : ℕ → E) ↦ ω' n) R 0
          (fun s ↦ ω ((firstEntranceTime R₁ᶜ ω).toNat + s))).untopA := by
    rw [← firstEntranceTime_def]
    lift firstEntranceTime R₁ᶜ ω to ℕ using hd1 with k
    lift firstEntranceTime R (fun s ↦ ω ((k : ℕ∞).toNat + s)) to ℕ using hd2 with m
    simp [← Nat.cast_add, ENat.toNat_natCast]
  rw [htoNat]
  exact hmem

omit [MeasurableSpace E] in
/-- If `R ⊆ R₁`, `ω 0 ∈ R`, and `τ_R(ω) < ∞`, then `1 ≤ (τ_R ω).toNat`. -/
theorem one_le_returnTimeAfterExit_of_mem {R R₁ : Set E} (hsub : R ⊆ R₁) {ω : ℕ → E}
    (h0 : ω 0 ∈ R) (hfin : returnTimeAfterExit R R₁ ω ≠ ⊤) :
    1 ≤ (returnTimeAfterExit R R₁ ω).toNat := by
  rw [returnTimeAfterExit_def] at hfin ⊢
  dsimp only at hfin ⊢
  have hd1 : firstEntranceTime R₁ᶜ ω ≠ ⊤ := by
    intro htop
    simp [htop] at hfin
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1)] at hfin ⊢
  have hd2 : firstEntranceTime R (fun s ↦ ω ((firstEntranceTime R₁ᶜ ω).toNat + s)) ≠ ⊤ := by
    intro htop
    simp [htop] at hfin
  have hd1' : hittingAfter (fun (n : ℕ) (ω' : ℕ → E) ↦ ω' n) R₁ᶜ 0 ω ≠ ⊤ := by
    rwa [← firstEntranceTime_def]
  have hnot0 : firstEntranceTime R₁ᶜ ω ≠ 0 := by
    intro hzero
    have hmem0 := hittingAfter_mem_set_of_ne_top hd1'
    rw [← firstEntranceTime_def, hzero] at hmem0
    exact hmem0 (hsub h0)
  lift firstEntranceTime R₁ᶜ ω to ℕ using hd1 with k
  lift firstEntranceTime R (fun s ↦ ω ((k : ℕ∞).toNat + s)) to ℕ using hd2 with m
  have hk0 : k ≠ 0 := by
    intro hk
    subst hk
    exact hnot0 rfl
  simp only [← Nat.cast_add, ENat.toNat_natCast]
  omega

private lemma enat_toENNReal_le_sq (m : ℕ∞) :
    ENat.toENNReal m ≤ ENat.toENNReal m ^ 2 := by
  cases m with
  | top => simp
  | coe k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [ENat.toENNReal_coe, sq]
      have h1 : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := Nat.one_le_cast.mpr hk
      simpa using mul_le_mul_right h1 (k : ℝ≥0∞)

theorem lintegral_returnTimeAfterExit_le_of_EC (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) :
    ∫⁻ ω, ENat.toENNReal (returnTimeAfterExit R R₁ ω) ∂(controlledChainLaw P u hu x) ≤
      ENNReal.ofReal M₂ := by
  refine (lintegral_mono fun ω ↦ enat_toENNReal_le_sq _).trans ?_
  exact (embeddedCycleBound_iff.mp hEC).2 u hu x hx

theorem setLIntegral_returnTimeAfterExit_ge_le (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ ω in {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω},
        ENat.toENNReal (returnTimeAfterExit R R₁ ω) ∂(controlledChainLaw P u hu x) ≤
      ENNReal.ofReal (M₂ / (N : ℝ)) := by
  have hNpos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_top : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  have hS : MeasurableSet {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω} :=
    (measurable_returnTimeAfterExit hR hR₁) (t := Set.Ici (N : ℕ∞)) trivial
  have hm : Measurable (fun ω : ℕ → E ↦ ENat.toENNReal (returnTimeAfterExit R R₁ ω)) :=
    (measurable_of_countable ENat.toENNReal).comp (measurable_returnTimeAfterExit hR hR₁)
  have hmul : (N : ℝ≥0∞) *
      ∫⁻ ω in {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω},
        ENat.toENNReal (returnTimeAfterExit R R₁ ω) ∂(controlledChainLaw P u hu x) ≤
      ENNReal.ofReal M₂ := by
    rw [← lintegral_const_mul _ hm]
    refine (setLIntegral_mono' hS fun ω hω ↦ ?_).trans
      ((setLIntegral_le_lintegral _ _).trans ((embeddedCycleBound_iff.mp hEC).2 u hu x hx))
    have hle : (N : ℝ≥0∞) ≤ ENat.toENNReal (returnTimeAfterExit R R₁ ω) :=
      ENat.toENNReal_le.mpr hω
    rw [sq]
    exact mul_le_mul_left hle _
  have hdiv : ∫⁻ ω in {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω},
        ENat.toENNReal (returnTimeAfterExit R R₁ ω) ∂(controlledChainLaw P u hu x) ≤
      ENNReal.ofReal M₂ / (N : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hN_ne0) (Or.inl hN_top)).mpr (by simpa [mul_comm] using hmul)
  have hofReal : ENNReal.ofReal M₂ / (N : ℝ≥0∞) = ENNReal.ofReal (M₂ / (N : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hNpos_real, ENNReal.ofReal_natCast]
  rwa [hofReal] at hdiv

theorem probReal_returnTimeAfterExit_ge_le (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) {N : ℕ} (hN : 1 ≤ N) :
    (controlledChainLaw P u hu x).real {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω} ≤
      M₂ / (N : ℝ) := by
  have hNpos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hS : MeasurableSet {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω} :=
    (measurable_returnTimeAfterExit hR hR₁) (t := Set.Ici (N : ℕ∞)) trivial
  have hmul : (N : ℝ≥0∞) *
      (controlledChainLaw P u hu x) {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω} ≤
      ENNReal.ofReal (M₂ / (N : ℝ)) := by
    have h1 : (N : ℝ≥0∞) *
        (controlledChainLaw P u hu x) {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω} =
        ∫⁻ _ in {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω},
          (N : ℝ≥0∞) ∂(controlledChainLaw P u hu x) := by
      rw [setLIntegral_const, mul_comm]
    rw [h1]
    exact (setLIntegral_mono' hS fun ω hω ↦ ENat.toENNReal_le.mpr hω).trans
      (setLIntegral_returnTimeAfterExit_ge_le P hR hR₁ hEC u hu hx hN)
  have hle : (controlledChainLaw P u hu x) {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω} ≤
      ENNReal.ofReal (M₂ / (N : ℝ)) :=
    le_trans (le_mul_of_one_le_left (zero_le : (0 : ℝ≥0∞) ≤ _) (Nat.one_le_cast.mpr hN)) hmul
  rw [Measure.real, ← ENNReal.toReal_ofReal
    (div_nonneg (embeddedCycleBound_iff.mp hEC).1.le hNpos_real.le)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Under `(EC)`, starting from `x ∈ R`, the return time `τ_R` is almost surely finite and
strictly positive. -/
theorem ae_returnTimeAfterExit_ne_top_and_pos (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) :
    (controlledChainLaw P u hu x) {ω : ℕ → E | returnTimeAfterExit R R₁ ω = ⊤} = 0 ∧
      (controlledChainLaw P u hu x) {ω : ℕ → E | (returnTimeAfterExit R R₁ ω).toNat = 0} = 0 := by
  have hfin : (controlledChainLaw P u hu x) {ω : ℕ → E | returnTimeAfterExit R R₁ ω = ⊤} = 0 := by
    by_contra hne
    have hS : MeasurableSet {ω : ℕ → E | returnTimeAfterExit R R₁ ω = ⊤} :=
      (measurableSet_singleton ⊤).preimage (measurable_returnTimeAfterExit hR hR₁)
    have hinf : ∫⁻ ω, ENat.toENNReal (returnTimeAfterExit R R₁ ω)
        ∂(controlledChainLaw P u hu x) = ∞ := by
      refine eq_top_iff.mpr ?_
      calc
        ∞ = ∞ * (controlledChainLaw P u hu x) {ω : ℕ → E | returnTimeAfterExit R R₁ ω = ⊤} :=
          (ENNReal.top_mul hne).symm
        _ = ∫⁻ _ in {ω : ℕ → E | returnTimeAfterExit R R₁ ω = ⊤},
              ∞ ∂(controlledChainLaw P u hu x) := by rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ ω in {ω : ℕ → E | returnTimeAfterExit R R₁ ω = ⊤},
              ENat.toENNReal (returnTimeAfterExit R R₁ ω) ∂(controlledChainLaw P u hu x) := by
          refine setLIntegral_mono' hS fun ω hω ↦ ?_
          rw [mem_ofPred_eq] at hω
          simp [hω]
        _ ≤ ∫⁻ ω, ENat.toENNReal (returnTimeAfterExit R R₁ ω) ∂(controlledChainLaw P u hu x) :=
          setLIntegral_le_lintegral _ _
    have hle := lintegral_returnTimeAfterExit_le_of_EC P hEC u hu hx
    rw [hinf] at hle
    exact not_le_of_gt ENNReal.coe_lt_top hle
  refine ⟨hfin, ?_⟩
  have h0_mem : (controlledChainLaw P u hu x) {ω : ℕ → E | ω 0 ∉ R} = 0 := by
    have hmap : ((controlledChainLaw P u hu x).map (fun ω ↦ ω 0)) Rᶜ =
        (controlledChainLaw P u hu x) {ω : ℕ → E | ω 0 ∉ R} :=
      Measure.map_apply (measurable_pi_apply 0) hR.compl
    rw [← hmap, controlledChainLaw_def, markovChainLaw_map_eval_zero,
      Measure.dirac_apply' _ hR.compl]
    simp [hx]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null hfin h0_mem)
  by_cases htop : returnTimeAfterExit R R₁ ω = ⊤
  · exact Or.inl htop
  · refine Or.inr fun h0 ↦ ?_
    have h1 := one_le_returnTimeAfterExit_of_mem hsub h0 htop
    rw [mem_ofPred_eq] at hω
    omega

theorem measurable_eval_returnTimeAfterExit {R R₁ : Set E}
    (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) :
    Measurable (fun ω : ℕ → E ↦ ω (returnTimeAfterExit R R₁ ω).toNat) := by
  intro s hs
  have heq : (fun ω : ℕ → E ↦ ω (returnTimeAfterExit R R₁ ω).toNat) ⁻¹' s =
      ⋃ k : ℕ, {ω : ℕ → E | (returnTimeAfterExit R R₁ ω).toNat = k} ∩ {ω : ℕ → E | ω k ∈ s} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left']
  rw [heq]
  have htoNat : Measurable (fun ω : ℕ → E ↦ (returnTimeAfterExit R R₁ ω).toNat) :=
    (measurable_of_countable ENat.toNat).comp (measurable_returnTimeAfterExit hR hR₁)
  exact MeasurableSet.iUnion fun k ↦
    ((measurableSet_singleton k).preimage htoNat).inter ((measurable_pi_apply k) hs)

private def rawEmbeddedReturnKernel (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    (u : E → U) (hu : Measurable u) : Kernel R E :=
  ((((controlledKernel P u hu).markovChainKernel.comap Subtype.val measurable_subtype_coe).restrict
    ((measurableSet_singleton ⊤).preimage (measurable_returnTimeAfterExit hR hR₁)).compl).map
    (fun ω : ℕ → E ↦ ω (returnTimeAfterExit R R₁ ω).toNat))

/-- Embedded Markov transition kernel `Π^u : Kernel R R` of `X_{τ_R}^u` on `R`. -/
def embeddedReturnKernel (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    (u : E → U) (hu : Measurable u) : Kernel R R where
  toFun x := (rawEmbeddedReturnKernel P R R₁ hR hR₁ u hu x).comap Subtype.val
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hB_E : MeasurableSet (Subtype.val '' B) :=
      (MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr hB
    have heq :
        (fun x : R ↦ ((rawEmbeddedReturnKernel P R R₁ hR hR₁ u hu x).comap Subtype.val) B) =
          fun x : R ↦ rawEmbeddedReturnKernel P R R₁ hR hR₁ u hu x (Subtype.val '' B) :=
      funext fun x ↦ Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr hs) _ hB
    rw [heq]
    exact (rawEmbeddedReturnKernel P R R₁ hR hR₁ u hu).measurable_coe hB_E

@[simp]
theorem embeddedReturnKernel_apply (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    (u : E → U) (hu : Measurable u) (x : R) :
    embeddedReturnKernel P R R₁ hR hR₁ u hu x =
      embeddedReturnMeasure P R R₁ u hu x := by
  change (rawEmbeddedReturnKernel P R R₁ hR hR₁ u hu x).comap Subtype.val = _
  simp only [rawEmbeddedReturnKernel,
    Kernel.map_apply _ (measurable_eval_returnTimeAfterExit hR hR₁),
    Kernel.restrict_apply, Kernel.comap_apply, Kernel.markovChainKernel_apply,
    controlledChainLaw_def, embeddedReturnMeasure_def]
  rfl

/-- Under `(EC)`, `embeddedReturnKernel` is a Markov kernel on `R`. -/
theorem isMarkovKernel_embeddedReturnKernel (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    (u : E → U) (hu : Measurable u) {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) :
    IsMarkovKernel (embeddedReturnKernel P R R₁ hR hR₁ u hu) where
  isProbabilityMeasure x := by
    rw [embeddedReturnKernel_apply]
    refine ⟨?_⟩
    rw [embeddedReturnMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr hs) _
      MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      Measure.map_apply (measurable_eval_returnTimeAfterExit hR hR₁) hR,
      Measure.restrict_apply ((measurable_eval_returnTimeAfterExit hR hR₁) hR)]
    have hinter : (fun ω : ℕ → E ↦ ω (returnTimeAfterExit R R₁ ω).toNat) ⁻¹' R ∩
        {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤} =
        {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun hfin ↦ returnTimeAfterExit_mem_R hfin
    have hS : MeasurableSet {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤} :=
      ((measurableSet_singleton ⊤).preimage (measurable_returnTimeAfterExit hR hR₁)).compl
    have hcompl : {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤}ᶜ =
        {ω : ℕ → E | returnTimeAfterExit R R₁ ω = ⊤} := by
      ext ω; simp
    rw [hinter, ← prob_compl_eq_zero_iff hS, hcompl]
    exact (ae_returnTimeAfterExit_ne_top_and_pos P hR hR₁ hsub hEC u hu x.2).1

/-- Unique stationary probability measure `μ^u` on `R` of the embedded return kernel `Π^u` under
`(EC)` and `(ER)` (`main.tex` lines 395–398). -/
def embeddedInvariantMeasure (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    (u : E → U) (hu : Measurable u) {M₂ Δ_R : ℝ}
    (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R) : Measure R :=
  let _ := isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub u hu hEC
  invariantMeasureOfSubLe (embeddedReturnKernel P R R₁ hR hR₁ u hu)
    (embeddedUniformErgodic_iff.mp hER).1 (embeddedUniformErgodic_iff.mp hER).2.1
    (fun x x' B hB ↦ by
      rw [embeddedReturnKernel_apply, embeddedReturnKernel_apply]
      exact (embeddedUniformErgodic_iff.mp hER).2.2 u hu x x' hB)

instance isProbabilityMeasure_embeddedInvariantMeasure (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    (u : E → U) (hu : Measurable u) {M₂ Δ_R : ℝ}
    (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R) :
    IsProbabilityMeasure (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER) := by
  let _ := isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub u hu hEC
  exact isProbabilityMeasure_invariantMeasureOfSubLe _
    (embeddedUniformErgodic_iff.mp hER).1 (embeddedUniformErgodic_iff.mp hER).2.1 _

theorem invariant_embeddedInvariantMeasure (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    (u : E → U) (hu : Measurable u) {M₂ Δ_R : ℝ}
    (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R) :
    (embeddedReturnKernel P R R₁ hR hR₁ u hu).Invariant
      (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER) := by
  let _ := isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub u hu hEC
  exact invariant_invariantMeasureOfSubLe _
    (embeddedUniformErgodic_iff.mp hER).1 (embeddedUniformErgodic_iff.mp hER).2.1 _

/-- Equation `(\ref{oszac})` (`main.tex` line 397):
`sup_{B ∈ ℬ(R)} |(Π^u)^n(x, B) - μ^u(B)| ≤ (Δ_R)^n`. -/
theorem abs_pow_sub_embeddedInvariantMeasure_le (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    (u : E → U) (hu : Measurable u) {M₂ Δ_R : ℝ}
    (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (x : R) (n : ℕ) {B : Set R} (hB : MeasurableSet B) :
    |((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ n : Kernel R R) x).real B -
      (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER).real B| ≤ Δ_R ^ n := by
  let _ := isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub u hu hEC
  exact abs_pow_sub_invariantMeasureOfSubLe_le _
    (embeddedUniformErgodic_iff.mp hER).1 (embeddedUniformErgodic_iff.mp hER).2.1 _ x n hB

end EmbeddedKernel

/-! ### Khasminskii Cycle-Occupation Invariant Measure (`main.tex` lines 406–410) -/

section KhasminskiiInvariant

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

theorem measurable_finset_range_sum_toNat {T : (ℕ → E) → ℕ} (hT : Measurable T)
    {g : ℕ → (ℕ → E) → ℝ≥0∞} (hg : ∀ k, Measurable (g k)) :
    Measurable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range (T ω), g i ω) := by
  have heq : (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range (T ω), g i ω) =
      fun ω : ℕ → E ↦ ∑' k : ℕ, {ω' : ℕ → E | k < T ω'}.indicator (g k) ω := by
    ext ω
    have hfin : (∑' k : ℕ, {ω' : ℕ → E | k < T ω'}.indicator (g k) ω) =
        ∑ k ∈ Finset.range (T ω), {ω' : ℕ → E | k < T ω'}.indicator (g k) ω := by
      refine tsum_eq_sum fun k hk ↦ ?_
      simp only [Finset.mem_range, not_lt] at hk
      exact Set.indicator_of_notMem (by simp [hk]) _
    rw [hfin]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (Set.indicator_of_mem
      (show ω ∈ {ω' : ℕ → E | k < T ω'} from Finset.mem_range.mp hk) _).symm
  rw [heq]
  refine Measurable.tsum fun k ↦ ?_
  have hlt : MeasurableSet {ω' : ℕ → E | k < T ω'} :=
    (measurableSet_Ioi (a := k)).preimage hT
  exact (hg k).indicator hlt

theorem measurable_cycleOccupationMeasure {R R₁ : Set E}
    (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) :
    Measurable (fun ω : ℕ → E ↦
      Measure.sum fun i : Fin (returnTimeAfterExit R R₁ ω).toNat ↦ Measure.dirac (ω i.1)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have htoNat : Measurable (fun ω : ℕ → E ↦ (returnTimeAfterExit R R₁ ω).toNat) :=
    (measurable_of_countable ENat.toNat).comp (measurable_returnTimeAfterExit hR hR₁)
  have heq : (fun ω : ℕ → E ↦
        (Measure.sum fun i : Fin (returnTimeAfterExit R R₁ ω).toNat ↦ Measure.dirac (ω i.1)) B) =
      fun ω : ℕ → E ↦ ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω i) := by
    ext ω
    rw [Measure.sum_apply _ hB, tsum_fintype,
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (Measure.dirac (ω i)) B)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ hB]
    rfl
  rw [heq]
  exact measurable_finset_range_sum_toNat htoNat fun k ↦
    (measurable_indicator_const_iff 1).mpr ((measurable_pi_apply k) hB)

theorem renewalInvariantMeasure_apply (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    (u : E → U) (hu : Measurable u) (μ : Measure R) {B : Set E} (hB : MeasurableSet B) :
    renewalInvariantMeasure P R R₁ u hu μ B =
      (∫⁻ x : R,
        (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x.1))
        ∂μ)⁻¹ *
        ∫⁻ x : R,
          (∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
            B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω i) ∂(controlledChainLaw P u hu x.1)) ∂μ := by
  rw [renewalInvariantMeasure_def, smul_apply, smul_eq_mul]
  congr 1
  have hm_occ := measurable_cycleOccupationMeasure hR hR₁
  have hm_law : Measurable (fun x : R ↦ controlledChainLaw P u hu x.1) := by
    have heq : (fun x : R ↦ controlledChainLaw P u hu x.1) =
        (fun y : E ↦ markovChainLaw (Measure.dirac y) (controlledKernel P u hu)) ∘ Subtype.val :=
      funext fun x ↦ controlledChainLaw_def P u hu x.1
    rw [heq]
    exact (controlledKernel P u hu).measurable_markovChainLaw_dirac.comp measurable_subtype_coe
  have hm_bind : Measurable (fun x : R ↦ (controlledChainLaw P u hu x.1).bind fun ω ↦
      Measure.sum fun i : Fin (returnTimeAfterExit R R₁ ω).toNat ↦ Measure.dirac (ω i.1)) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp_rw [Measure.bind_apply hA hm_occ.aemeasurable]
    exact (Measure.measurable_lintegral ((Measure.measurable_coe hA).comp hm_occ)).comp hm_law
  rw [Measure.bind_apply hB hm_bind.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.bind_apply hB hm_occ.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [Measure.sum_apply _ hB, tsum_fintype,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (Measure.dirac (ω i)) B)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ hB]
  rfl

theorem one_le_lintegral_toNat_returnTimeAfterExit (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) :
    1 ≤ ∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x) := by
  have hae := ae_returnTimeAfterExit_ne_top_and_pos P hR hR₁ hsub hEC u hu hx
  have hpos_ae : ∀ᵐ ω ∂(controlledChainLaw P u hu x),
      (1 : ℝ≥0∞) ≤ ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) := by
    have hnull : (controlledChainLaw P u hu x) {ω | (returnTimeAfterExit R R₁ ω).toNat = 0} = 0 :=
      hae.2
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hnull
    simp only [mem_ofPred_eq, Nat.one_le_cast, not_le, Nat.lt_one_iff] at hω ⊢
    exact hω
  calc
    (1 : ℝ≥0∞) = ∫⁻ _ : ℕ → E, (1 : ℝ≥0∞) ∂(controlledChainLaw P u hu x) := by simp
    _ ≤ ∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x) :=
        lintegral_mono_ae hpos_ae

theorem lintegral_toNat_returnTimeAfterExit_le (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) :
    ∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x) ≤
      ENNReal.ofReal M₂ := by
  refine (lintegral_mono fun ω ↦ ?_).trans (lintegral_returnTimeAfterExit_le_of_EC P hEC u hu hx)
  cases returnTimeAfterExit R R₁ ω with
  | top => simp
  | coe k => simp

theorem renewalDenom_bounds (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) (μ : Measure R) [IsProbabilityMeasure μ] :
    1 ≤ ∫⁻ x : R,
        (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x.1)) ∂μ ∧
      ∫⁻ x : R,
        (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x.1)) ∂μ ≤
        ENNReal.ofReal M₂ := by
  refine ⟨?_, ?_⟩
  · calc
      (1 : ℝ≥0∞) = ∫⁻ _ : R, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ x : R,
            (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞)
              ∂(controlledChainLaw P u hu x.1)) ∂μ :=
          lintegral_mono fun x ↦
            one_le_lintegral_toNat_returnTimeAfterExit P hR hR₁ hsub hEC u hu x.2
  · calc
      ∫⁻ x : R,
          (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x.1)) ∂μ
        ≤ ∫⁻ _ : R, ENNReal.ofReal M₂ ∂μ :=
          lintegral_mono fun x ↦ lintegral_toNat_returnTimeAfterExit_le P hEC u hu x.2
      _ = ENNReal.ofReal M₂ := by simp

/-- Under `(EC)`, for any probability measure `μ` on `R`, `renewalInvariantMeasure P R R₁ u hu μ`
is a probability measure on `E`. -/
theorem isProbabilityMeasure_renewalInvariantMeasure_of_prob (P : Kernel (E × U) E)
    [IsMarkovKernel P] {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    (hsub : R ⊆ R₁) {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) (μ : Measure R) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (renewalInvariantMeasure P R R₁ u hu μ) where
  measure_univ := by
    rw [renewalInvariantMeasure_apply P hR hR₁ u hu μ MeasurableSet.univ]
    simp only [Set.indicator_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    obtain ⟨h1, h2⟩ := renewalDenom_bounds P hR hR₁ hsub hEC u hu μ
    have hne0 : (∫⁻ x : R,
        (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x.1)) ∂μ) ≠
        0 := (zero_lt_one.trans_le h1).ne'
    have hnetop : (∫⁻ x : R,
        (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x.1)) ∂μ) ≠
        ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
    exact ENNReal.inv_mul_cancel hne0 hnetop

/-- Under `(EC)` and `(ER)`, Khasminskii's measure `π^u` is a probability measure on `E`. -/
instance isProbabilityMeasure_renewalInvariantMeasure (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    (u : E → U) (hu : Measurable u) {M₂ Δ_R : ℝ}
    (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R) :
    IsProbabilityMeasure
      (renewalInvariantMeasure P R R₁ u hu
        (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)) :=
  isProbabilityMeasure_renewalInvariantMeasure_of_prob P hR hR₁ hsub hEC u hu _

private lemma setLIntegral_indicator_eval_succ {μ : Measure (ℕ → E)}
    {B : Set E} (hB : MeasurableSet B) (k : ℕ) {A : Set (ℕ → E)} :
    ∫⁻ ω in A, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω (k + 1)) ∂μ =
      μ (A ∩ (fun ω : ℕ → E ↦ ω (k + 1)) ⁻¹' B) := by
  have heq : (fun ω : ℕ → E ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω (k + 1))) =
      ((fun ω : ℕ → E ↦ ω (k + 1)) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext ω
    by_cases hω : ω (k + 1) ∈ B <;> simp [hω]
  rw [heq, setLIntegral_indicator ((measurable_pi_apply (k + 1)) hB), setLIntegral_const,
    one_mul, Set.inter_comm]

private lemma lintegral_cycleSum_kernel_eq_shift (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) {B : Set E} (hB : MeasurableSet B) :
    ∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
        controlledKernel P u hu (ω i) B ∂(controlledChainLaw P u hu x) =
      ∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω (i + 1)) ∂(controlledChainLaw P u hu x) := by
  have htsum_eq : ∀ (g : ℕ → (ℕ → E) → ℝ≥0∞) (ω : ℕ → E),
      returnTimeAfterExit R R₁ ω ≠ ⊤ →
      (∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g i ω) =
        ∑' k : ℕ, {ω' : ℕ → E | (k : ℕ∞) < returnTimeAfterExit R R₁ ω'}.indicator (g k) ω := by
    intro g ω hfin
    lift returnTimeAfterExit R R₁ ω to ℕ using hfin with T hT
    rw [ENat.toNat_natCast]
    have hfin' :
        (∑' k : ℕ, {ω' : ℕ → E | (k : ℕ∞) < returnTimeAfterExit R R₁ ω'}.indicator (g k) ω) =
        ∑ k ∈ Finset.range T,
          {ω' : ℕ → E | (k : ℕ∞) < returnTimeAfterExit R R₁ ω'}.indicator (g k) ω := by
      refine tsum_eq_sum fun k hk ↦ ?_
      simp only [Finset.mem_range, not_lt] at hk
      refine Set.indicator_of_notMem ?_ _
      simp only [mem_ofPred_eq, ← hT, Nat.cast_lt, not_lt]
      exact hk
    rw [hfin']
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    refine (Set.indicator_of_mem ?_ _).symm
    simp only [mem_ofPred_eq, ← hT, Nat.cast_lt]
    exact Finset.mem_range.mp hk
  have hae_fin : ∀ᵐ ω ∂(controlledChainLaw P u hu x), returnTimeAfterExit R R₁ ω ≠ ⊤ := by
    rw [ae_iff]
    have hcomp : {ω : ℕ → E | ¬returnTimeAfterExit R R₁ ω ≠ ⊤} =
        {ω : ℕ → E | returnTimeAfterExit R R₁ ω = ⊤} := by ext ω; simp
    rw [hcomp]
    exact (ae_returnTimeAfterExit_ne_top_and_pos P hR hR₁ hsub hEC u hu hx).1
  have hlt_meas : ∀ k : ℕ,
      MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) k]
        {ω' : ℕ → E | (k : ℕ∞) < returnTimeAfterExit R R₁ ω'} := by
    intro k
    have hcompl : {ω' : ℕ → E | (k : ℕ∞) < returnTimeAfterExit R R₁ ω'} =
        {ω' : ℕ → E | returnTimeAfterExit R R₁ ω' ≤ (k : ℕ∞)}ᶜ := by
      ext ω'; simp
    rw [hcompl]
    exact (isStoppingTime_returnTimeAfterExit hR hR₁ k).compl
  have hlt_meas' : ∀ k : ℕ,
      MeasurableSet {ω' : ℕ → E | (k : ℕ∞) < returnTimeAfterExit R R₁ ω'} := fun k ↦
    (Filtration.piLE (X := fun _ : ℕ ↦ E)).le k _ (hlt_meas k)
  have hm1 : ∀ k : ℕ, Measurable
      ({ω' : ℕ → E | (k : ℕ∞) < returnTimeAfterExit R R₁ ω'}.indicator
        (fun ω ↦ controlledKernel P u hu (ω k) B)) := fun k ↦
    (((controlledKernel P u hu).measurable_coe hB).comp (measurable_pi_apply k)).indicator
      (hlt_meas' k)
  have hm2 : ∀ k : ℕ, Measurable
      ({ω' : ℕ → E | (k : ℕ∞) < returnTimeAfterExit R R₁ ω'}.indicator
        (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω (k + 1)))) := fun k ↦
    ((measurable_indicator_const_iff 1).mpr ((measurable_pi_apply (k + 1)) hB)).indicator
      (hlt_meas' k)
  rw [lintegral_congr_ae
      (hae_fin.mono fun ω hfin ↦ htsum_eq (fun k ω' ↦ controlledKernel P u hu (ω' k) B) ω hfin),
    lintegral_congr_ae
      (hae_fin.mono fun ω hfin ↦
        htsum_eq (fun k ω' ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω' (k + 1))) ω hfin),
    lintegral_tsum fun k ↦ (hm1 k).aemeasurable,
    lintegral_tsum fun k ↦ (hm2 k).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator (hlt_meas' k), lintegral_indicator (hlt_meas' k),
    setLIntegral_indicator_eval_succ hB k, controlledChainLaw_def,
    Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x) (controlledKernel P u hu) k
      (hlt_meas k) hB]

/-- Under `(EC)`, if `μ` is an invariant probability measure on `R` for `embeddedReturnKernel`,
then `renewalInvariantMeasure P R R₁ u hu μ` is invariant under `controlledKernel P u hu`. -/
theorem invariant_renewalInvariantMeasure_of_invariant (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) (μ : Measure R) [IsProbabilityMeasure μ]
    (hμ : (embeddedReturnKernel P R R₁ hR hR₁ u hu).Invariant μ) :
    (controlledKernel P u hu).Invariant (renewalInvariantMeasure P R R₁ u hu μ) := by
  ext B hB
  rw [Measure.bind_apply hB (controlledKernel P u hu).aemeasurable,
    renewalInvariantMeasure_apply P hR hR₁ u hu μ hB,
    renewalInvariantMeasure_def, lintegral_smul_measure]
  congr 1
  have hm_occ := measurable_cycleOccupationMeasure hR hR₁
  have hm_law : Measurable (fun x : R ↦ controlledChainLaw P u hu x.1) := by
    have heq : (fun x : R ↦ controlledChainLaw P u hu x.1) =
        (fun y : E ↦ markovChainLaw (Measure.dirac y) (controlledKernel P u hu)) ∘ Subtype.val :=
      funext fun x ↦ controlledChainLaw_def P u hu x.1
    rw [heq]
    exact (controlledKernel P u hu).measurable_markovChainLaw_dirac.comp measurable_subtype_coe
  have hm_bind : Measurable (fun x : R ↦ (controlledChainLaw P u hu x.1).bind fun ω ↦
      Measure.sum fun i : Fin (returnTimeAfterExit R R₁ ω).toNat ↦ Measure.dirac (ω i.1)) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp_rw [Measure.bind_apply hA hm_occ.aemeasurable]
    exact (Measure.measurable_lintegral ((Measure.measurable_coe hA).comp hm_occ)).comp hm_law
  have hκ_meas : Measurable (fun y : E ↦ controlledKernel P u hu y B) :=
    (controlledKernel P u hu).measurable_coe hB
  rw [Measure.lintegral_bind hm_bind.aemeasurable hκ_meas.aemeasurable]
  have hL : ∫⁻ x : R,
      (∫⁻ y, controlledKernel P u hu y B ∂((controlledChainLaw P u hu x.1).bind fun ω ↦
        Measure.sum fun i : Fin (returnTimeAfterExit R R₁ ω).toNat ↦ Measure.dirac (ω i.1))) ∂μ =
      ∫⁻ x : R,
        (∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω (i + 1)) ∂(controlledChainLaw P u hu x.1)) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [Measure.lintegral_bind hm_occ.aemeasurable hκ_meas.aemeasurable]
    have hinner : ∫⁻ ω,
        (∫⁻ y, controlledKernel P u hu y B
          ∂(Measure.sum fun i : Fin (returnTimeAfterExit R R₁ ω).toNat ↦
            Measure.dirac (ω i.1))) ∂(controlledChainLaw P u hu x.1) =
        ∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
          controlledKernel P u hu (ω i) B ∂(controlledChainLaw P u hu x.1) := by
      refine lintegral_congr fun ω ↦ ?_
      rw [lintegral_sum_measure, tsum_fintype,
        Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦ ∫⁻ y, controlledKernel P u hu y B ∂Measure.dirac (ω i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lintegral_dirac' _ hκ_meas]
    rw [hinner, lintegral_cycleSum_kernel_eq_shift P hR hR₁ hsub hEC u hu x.2 hB]
  rw [hL]
  let g : E → ℝ≥0∞ := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have htele_x : ∀ x : R,
      (∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω (i + 1))
          ∂(controlledChainLaw P u hu x.1)) + g x.1 =
        (∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
          ∂(controlledChainLaw P u hu x.1)) +
        (embeddedReturnKernel P R R₁ hR hR₁ u hu x) (Subtype.val ⁻¹' B) := by
    intro x
    obtain ⟨hfin0, hpos0⟩ := ae_returnTimeAfterExit_ne_top_and_pos P hR hR₁ hsub hEC u hu x.2
    have hae_x : ∀ᵐ ω ∂(controlledChainLaw P u hu x.1),
        returnTimeAfterExit R R₁ ω ≠ ⊤ ∧ 1 ≤ (returnTimeAfterExit R R₁ ω).toNat := by
      have hnull : (controlledChainLaw P u hu x.1)
          ({ω | returnTimeAfterExit R R₁ ω = ⊤} ∪
            {ω | (returnTimeAfterExit R R₁ ω).toNat = 0}) = 0 :=
        measure_union_null hfin0 hpos0
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) hnull
      simp only [mem_ofPred_eq, not_and, not_le, Nat.lt_one_iff] at hω
      by_cases h1 : returnTimeAfterExit R R₁ ω = ⊤
      · exact Or.inl h1
      · exact Or.inr (hω h1)
    have hsum_id : ∀ᵐ ω ∂(controlledChainLaw P u hu x.1),
        (∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω (i + 1))) + g (ω 0) =
          (∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)) +
            g (ω (returnTimeAfterExit R R₁ ω).toNat) := by
      refine hae_x.mono fun ω ⟨_, hpos⟩ ↦ ?_
      set T := (returnTimeAfterExit R R₁ ω).toNat
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hk, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.succ_eq_add_one]
      ac_rfl
    have h0_int : ∫⁻ ω, g (ω 0) ∂(controlledChainLaw P u hu x.1) = g x.1 := by
      have hm_g : Measurable g := (measurable_indicator_const_iff 1).mpr hB
      rw [← lintegral_map hm_g (measurable_pi_apply 0), controlledChainLaw_def,
        markovChainLaw_map_eval_zero, lintegral_dirac' _ hm_g]
    have hT_int : ∫⁻ ω, g (ω (returnTimeAfterExit R R₁ ω).toNat)
        ∂(controlledChainLaw P u hu x.1) =
        (embeddedReturnKernel P R R₁ hR hR₁ u hu x) (Subtype.val ⁻¹' B) := by
      rw [embeddedReturnKernel_apply, embeddedReturnMeasure_def]
      have hsubB : MeasurableSet (Subtype.val ⁻¹' B : Set R) := hB.preimage measurable_subtype_coe
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr hs) _ hsubB,
        Measure.map_apply (measurable_eval_returnTimeAfterExit hR hR₁)
          ((MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr hsubB),
        Measure.restrict_apply ((measurable_eval_returnTimeAfterExit hR hR₁)
          ((MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr hsubB))]
      have hset_eq : (fun ω : ℕ → E ↦ ω (returnTimeAfterExit R R₁ ω).toNat) ⁻¹'
            (Subtype.val '' (Subtype.val ⁻¹' B : Set R)) ∩
            {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤} =
          (fun ω : ℕ → E ↦ ω (returnTimeAfterExit R R₁ ω).toNat) ⁻¹' B ∩
            {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤} := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_image, mem_ofPred_eq, Subtype.exists,
          exists_and_right, exists_eq_right]
        refine ⟨fun ⟨⟨_, hy⟩, hfin⟩ ↦ ⟨hy, hfin⟩, fun ⟨hy, hfin⟩ ↦ ?_⟩
        exact ⟨⟨returnTimeAfterExit_mem_R hfin, hy⟩, hfin⟩
      rw [hset_eq]
      have hS_fin : MeasurableSet {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤} :=
        ((measurableSet_singleton ⊤).preimage (measurable_returnTimeAfterExit hR hR₁)).compl
      have hae_ind : (fun ω : ℕ → E ↦ g (ω (returnTimeAfterExit R R₁ ω).toNat)) =ᵐ[
          controlledChainLaw P u hu x.1]
          ((fun ω : ℕ → E ↦ ω (returnTimeAfterExit R R₁ ω).toNat) ⁻¹' B ∩
            {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        refine hae_x.mono fun ω ⟨hfin, _⟩ ↦ ?_
        by_cases hmem : ω (returnTimeAfterExit R R₁ ω).toNat ∈ B <;> simp [g, hmem, hfin]
      rw [lintegral_congr_ae hae_ind, lintegral_indicator
        (((measurable_eval_returnTimeAfterExit hR hR₁) hB).inter hS_fin),
        lintegral_const, one_mul, Measure.restrict_apply_univ]
    have htoNat : Measurable (fun ω : ℕ → E ↦ (returnTimeAfterExit R R₁ ω).toNat) :=
      (measurable_of_countable ENat.toNat).comp (measurable_returnTimeAfterExit hR hR₁)
    have hm_sum1 : Measurable (fun ω : ℕ → E ↦
        ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω (i + 1))) :=
      measurable_finset_range_sum_toNat htoNat fun k ↦
        ((measurable_indicator_const_iff 1).mpr hB).comp (measurable_pi_apply (k + 1))
    have hm_sum0 : Measurable (fun ω : ℕ → E ↦
        ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)) :=
      measurable_finset_range_sum_toNat htoNat fun k ↦
        ((measurable_indicator_const_iff 1).mpr hB).comp (measurable_pi_apply k)
    calc
      (∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω (i + 1))
            ∂(controlledChainLaw P u hu x.1)) + g x.1
        = ∫⁻ ω, ((∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω (i + 1))) + g (ω 0))
            ∂(controlledChainLaw P u hu x.1) := by
          rw [lintegral_add_left hm_sum1, h0_int]
      _ = ∫⁻ ω, ((∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)) +
            g (ω (returnTimeAfterExit R R₁ ω).toNat)) ∂(controlledChainLaw P u hu x.1) :=
          lintegral_congr_ae hsum_id
      _ = (∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
            ∂(controlledChainLaw P u hu x.1)) +
          (embeddedReturnKernel P R R₁ hR hR₁ u hu x) (Subtype.val ⁻¹' B) := by
          rw [lintegral_add_left hm_sum0, hT_int]
  have hm_gx : Measurable (fun x : R ↦ g x.1) :=
    ((measurable_indicator_const_iff 1).mpr hB).comp measurable_subtype_coe
  have hm_ret : Measurable (fun x : R ↦
      (embeddedReturnKernel P R R₁ hR hR₁ u hu x) (Subtype.val ⁻¹' B)) :=
    (embeddedReturnKernel P R R₁ hR hR₁ u hu).measurable_coe (hB.preimage measurable_subtype_coe)
  have hsum_mu :
      (∫⁻ x : R,
        (∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω (i + 1))
          ∂(controlledChainLaw P u hu x.1)) ∂μ) + ∫⁻ x : R, g x.1 ∂μ =
      (∫⁻ x : R,
        (∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
          ∂(controlledChainLaw P u hu x.1)) ∂μ) +
      ∫⁻ x : R, (embeddedReturnKernel P R R₁ hR hR₁ u hu x) (Subtype.val ⁻¹' B) ∂μ := by
    rw [← lintegral_add_right _ hm_gx, ← lintegral_add_right _ hm_ret]
    exact lintegral_congr htele_x
  have hinv_eq : ∫⁻ x : R,
      (embeddedReturnKernel P R R₁ hR hR₁ u hu x) (Subtype.val ⁻¹' B) ∂μ =
      ∫⁻ x : R, g x.1 ∂μ := by
    have hsubB : MeasurableSet (Subtype.val ⁻¹' B : Set R) := hB.preimage measurable_subtype_coe
    have h1 : ∫⁻ x : R, (embeddedReturnKernel P R R₁ hR hR₁ u hu x) (Subtype.val ⁻¹' B) ∂μ =
        ((embeddedReturnKernel P R R₁ hR hR₁ u hu) ∘ₘ μ) (Subtype.val ⁻¹' B) :=
      (Measure.bind_apply hsubB (embeddedReturnKernel P R R₁ hR hR₁ u hu).aemeasurable).symm
    have h2 : μ (Subtype.val ⁻¹' B) = ∫⁻ x : R, g x.1 ∂μ := by
      have heq :
          (fun x : R ↦ g x.1) = (Subtype.val ⁻¹' B : Set R).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x
        by_cases hx : x.1 ∈ B <;> simp [g, hx]
      rw [heq, lintegral_indicator hsubB, lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [h1, hμ.def, h2]
  rw [hinv_eq] at hsum_mu
  have hfin_mu : ∫⁻ x : R, g x.1 ∂μ ≠ ∞ := by
    have hle : ∫⁻ x : R, g x.1 ∂μ ≤ ∫⁻ _ : R, (1 : ℝ≥0∞) ∂μ :=
      lintegral_mono fun x ↦ by simp only [g]; exact Set.indicator_apply_le fun _ ↦ le_rfl
    simpa using ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq (by simp))
  exact (ENNReal.add_left_inj hfin_mu).mp hsum_mu

/-- Under `(EC)` and `(ER)`, Khasminskii's cycle-occupation measure `π^u` on `E` is invariant
under `controlledKernel P u hu` (`main.tex` lines 406–410). -/
theorem invariant_renewalInvariantMeasure (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    (u : E → U) (hu : Measurable u) {M₂ Δ_R : ℝ}
    (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R) :
    (controlledKernel P u hu).Invariant
      (renewalInvariantMeasure P R R₁ u hu
        (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)) :=
  invariant_renewalInvariantMeasure_of_invariant P hR hR₁ hsub hEC u hu _
    (invariant_embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)

end KhasminskiiInvariant

end Papers.arxiv_2412_00587
