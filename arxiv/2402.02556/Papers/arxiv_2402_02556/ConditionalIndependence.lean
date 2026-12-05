module

/- Source paper attribution (adapted work):
   Adapted from: Marcello Basili and Luca Pratelli, "A new approach for Imprecise
   Probabilities", arXiv:2402.02556 (v1), https://arxiv.org/abs/2402.02556.
   Copyright (c) 2024 Marcello Basili, Luca Pratelli. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2402_02556.ConditionalProbability

/-!
# Conditional Interval Independence and the Keynes–Ramsey Controversy

This module formalizes Section 5 (*Independence of an event $A$ conditioned to $H$*), Section 7
(*A possible solution of controversy between Keynes and Ramsey*), and Section 8 (*Conclusion*) of
Marcello Basili and Luca Pratelli, *"A new approach for Imprecise Probabilities"*
(`arXiv:2402.02556v1`), under standard Lean axioms.

## Main declarations

- **Conditional interval independence**: `IsCondIndependentOfFamily`,
  `IsCondIndependentOfWeakCompl`, `isCondIndependentOfFamily_weakComplUncertaintyFamily_iff`,
  `isCondIndependentOfWeakCompl_iff`, `isCondIndependentOfWeakCompl_zCompl_iff`.
- **Block independence and asymmetry**: `isCondIndependentOfWeakCompl_zCompl_block`,
  `isCondIndependentOfWeakCompl_zCompl_block_self`,
  `isCondIndependentOfWeakCompl_zCompl_block_symm`,
  `isCondIndependentOfWeakCompl_zCompl_twoBlock_compl`,
  `twoBlock_asymmetric_condIndependent`, `umbrella_asymmetric_condIndependent`.
- **Null-set perturbation and IPCC Example 17 continued**:
  `ipccEvent_not_condIndependent_and_blockUnion_condIndependent`,
  `ipccProb_example17_independence_transition`, `ipccProb_line596_oneIndexed_counterexample`.
- **Keynes–Ramsey resolution and umbrella decision analysis**:
  `ramsey_trivialPartition_intervalProb`, `nonUnique_zIntervalProb_same_leftMeasure_umbrella`,
  `infinite_distinct_zIntervalProb_same_leftMeasure_nat`,
  `umbrella_keynes_prior_and_conditionals`, `umbrella_cond_Z1_subset_prior`,
  `umbrella_cond_union_ne_union_cond`, `umbrella_width_agreeing_and_midpoint_straddle`,
  `umbrellaRefinedThreePartition`, `umbrella_refinedThreePartition_intervalProb`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.02556v1`):

- Section 5, Eq. (24) & factorization characterization (lines 566–574):
  `IsCondIndependentOfFamily`, `IsCondIndependentOfWeakCompl`,
  `isCondIndependentOfFamily_weakComplUncertaintyFamily_iff`,
  `isCondIndependentOfWeakCompl_iff`, `isCondIndependentOfWeakCompl_zCompl_iff`.
- Section 5, asymmetry and block independence (lines 576–589):
  `isCondIndependentOfWeakCompl_zCompl_block`, `isCondIndependentOfWeakCompl_zCompl_block_self`,
  `isCondIndependentOfWeakCompl_zCompl_block_symm`,
  `isCondIndependentOfWeakCompl_zCompl_twoBlock_compl`,
  `twoBlock_asymmetric_condIndependent`, `umbrella_asymmetric_condIndependent`.
- Section 5, null-set sensitivity and Example 17 continued (lines 590–605):
  `ipccEvent_not_condIndependent_and_blockUnion_condIndependent`,
  `ipccProb_example17_independence_transition`, `ipccProb_line596_oneIndexed_counterexample`.
- Section 7 & Section 8, Keynes–Ramsey resolution and umbrella model (lines 684–774):
  `ramsey_trivialPartition_intervalProb`, `nonUnique_zIntervalProb_same_leftMeasure_umbrella`,
  `infinite_distinct_zIntervalProb_same_leftMeasure_nat`,
  `umbrella_keynes_prior_and_conditionals`, `umbrella_cond_Z1_subset_prior`,
  `umbrella_cond_union_ne_union_cond`, `umbrella_width_agreeing_and_midpoint_straddle`,
  `umbrellaRefinedThreePartition`, `umbrella_refinedThreePartition_intervalProb`.

## Formalization Notes

Two statement discrepancies in Sections 5 and 7 of `arXiv:2402.02556v1` are recorded alongside
their corrected counterparts:

1. In Example 17 (continued) (`main.tex` lines 596–603), the prefix block unions are written
   with lower index $i = 1$ ($\bigcup_{i=1}^{m-1} Z_i$, $\sum_{i=1}^{m-1} P(Z_i)$) rather than
   $i = 0$ ($\bigcup_{i=0}^{m-1} Z_i$, $\sum_{i=0}^{m-1} P(Z_i)$) as defined in Eq. (17)
   (`main.tex` line 476) and Eq. (23) (`main.tex` line 537). When $P(Z_0) = 2/100 > 0$, the
   $1$-indexed sum omits $P(Z_0)$ (`ipccProb_line596_oneIndexed_counterexample`).
2. In Section 7 (`main.tex` line 741), the inclusion between the conditional and prior interval
   probabilities of $\{\omega_{00}\} \cup \{\omega_{11}\} = Z_1$ given $H = \{\omega_{10}\}$ is
   printed as $P_{\psi_{\mathcal{Z}}}(\{\omega_{00}\} \cup \{\omega_{11}\} \mid H) \supset
   P_{\psi_{\mathcal{Z}}}(\{\omega_{00}\} \cup \{\omega_{11}\})$. Because $P(Z_1) / (1 -
   P(\{\omega_{01}\})) \ge P(Z_1)$, the conditional interval is a subinterval of the prior
   interval $[P(Z_1), 1]$, with strict inclusion whenever $P(\{\omega_{01}\}) > 0$ and
   $P(Z_1) > 0$ (`umbrella_cond_Z1_subset_prior`).
-/

public section

namespace Papers.arxiv_2402_02556

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Conditional interval independence -/

section ConditionalIndependence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Event $A$ is conditionally independent of $H$ relative to $P_{\mathcal{Y}}$ when $H$ is not
$P_{\mathcal{Y}}$-negligible ($P_{\mathcal{Y}}(H) \neq [0, 0]$) and
$P_{\mathcal{Y}}(A \mid H) = P_{\mathcal{Y}}(A)$. -/
def IsCondIndependentOfFamily (P : Measure Ω) (Y : Set Ω → Ω → ℝ) (A H : Set Ω) : Prop :=
  intervalProbOfFamily P Y H ≠ NonemptyInterval.pure 0 ∧
    condIntervalProbOfFamily P Y A H = intervalProbOfFamily P Y A

theorem IsCondIndependentOfFamily_def (P : Measure Ω) (Y : Set Ω → Ω → ℝ) (A H : Set Ω) :
    IsCondIndependentOfFamily P Y A H =
      (intervalProbOfFamily P Y H ≠ NonemptyInterval.pure 0 ∧
        condIntervalProbOfFamily P Y A H = intervalProbOfFamily P Y A) := by rfl

@[simp, grind =]
theorem isCondIndependentOfFamily_iff (P : Measure Ω) (Y : Set Ω → Ω → ℝ) (A H : Set Ω) :
    IsCondIndependentOfFamily P Y A H ↔
      intervalProbOfFamily P Y H ≠ NonemptyInterval.pure 0 ∧
        condIntervalProbOfFamily P Y A H = intervalProbOfFamily P Y A := by rfl

/-- Event $A$ is conditionally independent of $H$ relative to $P_\psi$ when $H$ is not
$P_\psi$-negligible ($P_\psi(H) \neq [0, 0]$) and $P_\psi(A \mid H) = P_\psi(A)$. -/
def IsCondIndependentOfWeakCompl (P : Measure Ω) (ψ : Set Ω → Set Ω) (A H : Set Ω) : Prop :=
  intervalProbOfWeakCompl P ψ H ≠ NonemptyInterval.pure 0 ∧
    condIntervalProbOfWeakCompl P ψ A H = intervalProbOfWeakCompl P ψ A

theorem IsCondIndependentOfWeakCompl_def (P : Measure Ω) (ψ : Set Ω → Set Ω) (A H : Set Ω) :
    IsCondIndependentOfWeakCompl P ψ A H =
      (intervalProbOfWeakCompl P ψ H ≠ NonemptyInterval.pure 0 ∧
        condIntervalProbOfWeakCompl P ψ A H = intervalProbOfWeakCompl P ψ A) := by rfl

@[simp, grind =]
theorem isCondIndependentOfWeakCompl_iff (P : Measure Ω) (ψ : Set Ω → Set Ω) (A H : Set Ω) :
    IsCondIndependentOfWeakCompl P ψ A H ↔
      intervalProbOfWeakCompl P ψ H ≠ NonemptyInterval.pure 0 ∧
        condIntervalProbOfWeakCompl P ψ A H = intervalProbOfWeakCompl P ψ A := by rfl

/-- For a weak complementation $\psi$ on measurable events and measurable $A, H$, conditional
independence under `weakComplUncertaintyFamily ψ` coincides with `IsCondIndependentOfWeakCompl`. -/
theorem isCondIndependentOfFamily_weakComplUncertaintyFamily_iff (P : Measure Ω)
    [IsFiniteMeasure P] {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ)
    {A H : Set Ω} (hA : MeasurableSet A) (hH : MeasurableSet H) :
    IsCondIndependentOfFamily P (weakComplUncertaintyFamily ψ) A H ↔
      IsCondIndependentOfWeakCompl P ψ A H := by
  simp only [isCondIndependentOfFamily_iff, isCondIndependentOfWeakCompl_iff,
    ← intervalProbOfWeakCompl_eq_intervalProbOfFamily P hψ hH,
    ← intervalProbOfWeakCompl_eq_intervalProbOfFamily P hψ hA]
  refine and_congr_right fun hne ↦ ?_
  have hc := (intervalProbOfWeakCompl_ne_pure_zero_iff P hψ hH).mp hne
  rw [condIntervalProbOfFamily_weakComplUncertaintyFamily P hψ hA hH hc]

private lemma cond_real_apply (P : Measure Ω) {S : Set Ω} (hS : MeasurableSet S) (E : Set Ω) :
    (P[|S]).real E = P.real (E ∩ S) / P.real S := by
  simp [Measure.real, cond_apply hS, Set.inter_comm, ← ENNReal.div_eq_inv_mul, ENNReal.toReal_div]

private lemma cond_real_eq_iff_inter_eq_mul (P : Measure Ω) [IsFiniteMeasure P]
    {S : Set Ω} (hS : MeasurableSet S) (hc : P S ≠ 0) (E : Set Ω) :
    (P[|S]).real E = P.real E ↔ P.real (E ∩ S) = P.real E * P.real S := by
  have hd : P.real S ≠ 0 := (measureReal_ne_zero_iff).mpr hc
  rw [cond_real_apply P hS E, div_eq_iff hd]

/-- Characterization of $P_\psi$-independence: under a probability measure $P$, $A$ is
$P_\psi$-independent of $H$ iff $P((\psi H)^c) \neq 0$ and both $A$ and $\psi(A)$ are
$P$-independent of $(\psi H)^c$. -/
theorem isCondIndependentOfWeakCompl_factorization_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ)
    {A H : Set Ω} (hA : MeasurableSet A) (hH : MeasurableSet H) :
    IsCondIndependentOfWeakCompl P ψ A H ↔
      P (ψ H)ᶜ ≠ 0 ∧ P.real (A ∩ (ψ H)ᶜ) = P.real A * P.real (ψ H)ᶜ ∧
        P.real (ψ A ∩ (ψ H)ᶜ) = P.real (ψ A) * P.real (ψ H)ᶜ := by
  rw [isCondIndependentOfWeakCompl_iff, intervalProbOfWeakCompl_ne_pure_zero_iff P hψ hH]
  refine and_congr_right fun hc ↦ ?_
  have hψH_meas : MeasurableSet (ψ H)ᶜ :=
    (mem_measurableBooleanSubalgebra.mp (hψ.mem (mem_measurableBooleanSubalgebra.mpr hH))).compl
  have hψA_meas : MeasurableSet (ψ A) :=
    mem_measurableBooleanSubalgebra.mp (hψ.mem (mem_measurableBooleanSubalgebra.mpr hA))
  have := cond_isProbabilityMeasure hc
  rw [NonemptyInterval.ext_iff, Prod.ext_iff, condIntervalProbOfWeakCompl_fst,
    intervalProbOfWeakCompl_fst, (condIntervalProbOfWeakCompl_snd_eq_one_sub P hψ hA hc).2,
    intervalProbOfWeakCompl_snd_eq_one_sub P hψ hA, sub_right_inj,
    cond_real_eq_iff_inter_eq_mul P hψH_meas hc A,
    cond_real_eq_iff_inter_eq_mul P hψH_meas hc (ψ A)]

/-- Specialization of `isCondIndependentOfWeakCompl_factorization_iff` to
$\mathcal{Z}$-complementation for a countable measurable partition $\mathcal{Z}$. -/
theorem isCondIndependentOfWeakCompl_zCompl_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {mathcalZ : Set (Set Ω)} (hcount : mathcalZ.Countable)
    (hmeas : ∀ Z ∈ mathcalZ, MeasurableSet Z) {A H : Set Ω}
    (hA : MeasurableSet A) (hH : MeasurableSet H) :
    IsCondIndependentOfWeakCompl P (zCompl mathcalZ) A H ↔
      P (zCompl mathcalZ H)ᶜ ≠ 0 ∧
        P.real (A ∩ (zCompl mathcalZ H)ᶜ) = P.real A * P.real (zCompl mathcalZ H)ᶜ ∧
        P.real (zCompl mathcalZ A ∩ (zCompl mathcalZ H)ᶜ) =
          P.real (zCompl mathcalZ A) * P.real (zCompl mathcalZ H)ᶜ :=
  isCondIndependentOfWeakCompl_factorization_iff P
    (isWeakComplementation_zCompl_measurableBooleanSubalgebra hcount hmeas) hA hH

end ConditionalIndependence

/-! ### 2. Block mutual independence and asymmetry of interval independence -/

section BlockAndAsymmetry

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- For any measurable indexed partition $Z$ and any blocks $Z_m, Z_n$ with $P(Z_n) \neq 0$,
$Z_m$ is $P_{\psi_{\mathcal{Z}}}$-independent of $Z_n$. -/
theorem isCondIndependentOfWeakCompl_zCompl_block (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ι → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    {m n : ι} (hZn : P (Z n) ≠ 0) :
    IsCondIndependentOfWeakCompl P (zCompl (Set.range Z)) (Z m) (Z n) := by
  refine ⟨fun h0 ↦ hZn ((measureReal_eq_zero_iff).mp ?_),
    (condIntervalProbOfWeakCompl_zCompl_block P hZ hZ_meas m n).2⟩
  have h1 := congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) h0
  simpa [intervalProbOfWeakCompl_fst] using h1

/-- Every non-null partition block $Z_n$ is $P_{\psi_{\mathcal{Z}}}$-independent of itself. -/
theorem isCondIndependentOfWeakCompl_zCompl_block_self (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ι → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    {n : ι} (hZn : P (Z n) ≠ 0) :
    IsCondIndependentOfWeakCompl P (zCompl (Set.range Z)) (Z n) (Z n) :=
  isCondIndependentOfWeakCompl_zCompl_block P hZ hZ_meas hZn

/-- Two non-null partition blocks $Z_m, Z_n$ are mutually $P_{\psi_{\mathcal{Z}}}$-independent. -/
theorem isCondIndependentOfWeakCompl_zCompl_block_symm (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ι → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    {m n : ι} (hZm : P (Z m) ≠ 0) (hZn : P (Z n) ≠ 0) :
    IsCondIndependentOfWeakCompl P (zCompl (Set.range Z)) (Z m) (Z n) ∧
      IsCondIndependentOfWeakCompl P (zCompl (Set.range Z)) (Z n) (Z m) :=
  ⟨isCondIndependentOfWeakCompl_zCompl_block P hZ hZ_meas hZn,
    isCondIndependentOfWeakCompl_zCompl_block P hZ hZ_meas hZm⟩

/-- On a 2-block measurable partition `Z : Fin 2 → Set Ω` with non-null blocks, $Z_1$ and $Z_1^c$
are mutually $P_{\psi_{\mathcal{Z}}}$-independent. -/
theorem isCondIndependentOfWeakCompl_zCompl_twoBlock_compl (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Fin 2 → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    (hZ0 : P (Z 0) ≠ 0) (hZ1 : P (Z 1) ≠ 0) :
    IsCondIndependentOfWeakCompl P (zCompl (Set.range Z)) (Z 1) (Z 1)ᶜ ∧
      IsCondIndependentOfWeakCompl P (zCompl (Set.range Z)) (Z 1)ᶜ (Z 1) := by
  have hcompl : (Z 1)ᶜ = Z 0 := by
    ext ω; constructor
    · intro hω1
      have hω := hZ.mem_index ω
      rcases Fin.exists_fin_two.mp ⟨hZ.index ω, rfl⟩ with h0 | h1
      · rwa [h0] at hω
      · rw [h1] at hω; exact False.elim (hω1 hω)
    · intro hω0 hω1
      exact Set.disjoint_left.mp (hZ.disjoint (by decide : (0 : Fin 2) ≠ 1)) hω0 hω1
  rw [hcompl]
  exact isCondIndependentOfWeakCompl_zCompl_block_symm P hZ hZ_meas hZ1 hZ0

/-- General asymmetry theorem (`main.tex` lines 576–584): on a 2-block measurable partition
`Z : Fin 2 → Set Ω`, if a measurable event $H$ intersects both $Z_0$ and $Z_1$ with
$P(H \cap Z_1) = 0$, $P(H) > 0$, and $P(Z_1) > 0$, then $H$ is $P_{\psi_{\mathcal{Z}}}$-independent
of $Z_0$ ($P_{\psi_{\mathcal{Z}}}(H \mid Z_0) = P_{\psi_{\mathcal{Z}}}(H) = [P(H), P(H)]$), whereas
$Z_0$ is NOT $P_{\psi_{\mathcal{Z}}}$-independent of $H$ ($P_{\psi_{\mathcal{Z}}}(Z_0) =
[P(Z_0), 1]$ while $P_{\psi_{\mathcal{Z}}}(Z_0 \mid H) = [1, 1]$). -/
theorem twoBlock_asymmetric_condIndependent (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Fin 2 → Set Ω} (hZ : IndexedPartition Z) (hZ_meas : ∀ i, MeasurableSet (Z i))
    {H : Set Ω} (hH : MeasurableSet H) (hHZ0 : (H ∩ Z 0).Nonempty) (hHZ1 : (H ∩ Z 1).Nonempty)
    (hPHZ1 : P (H ∩ Z 1) = 0) (hPH_pos : 0 < P.real H) (hPZ1_pos : 0 < P.real (Z 1)) :
    let ψ := zCompl (Set.range Z)
    intervalProbOfWeakCompl P ψ H = NonemptyInterval.pure (P.real H) ∧
      condIntervalProbOfWeakCompl P ψ H (Z 0) = NonemptyInterval.pure (P.real H) ∧
      IsCondIndependentOfWeakCompl P ψ H (Z 0) ∧
      intervalProbOfWeakCompl P ψ (Z 0) =
        ⟨(P.real (Z 0), 1), (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩ ∧
      condIntervalProbOfWeakCompl P ψ (Z 0) H = NonemptyInterval.pure 1 ∧
      ¬ IsCondIndependentOfWeakCompl P ψ (Z 0) H := by
  intro ψ
  have hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ :=
    isWeakComplementation_zCompl_measurableBooleanSubalgebra (Set.countable_range Z)
      (by rintro _ ⟨i, rfl⟩; exact hZ_meas i)
  have hUH : uncertainSet ψ H = ∅ := by
    rw [uncertainSet_zCompl_range_eq_biUnion_disjoint hZ]
    ext ω; simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro i hdisj _
    fin_cases i
    · obtain ⟨x, hx⟩ := hHZ0; exact Set.notMem_empty x (hdisj ▸ hx)
    · obtain ⟨x, hx⟩ := hHZ1; exact Set.notMem_empty x (hdisj ▸ hx)
  have hψHc : (ψ H)ᶜ = H := by
    rw [compl_zCompl_eq_union_uncertainSet, hUH, Set.union_empty]
  have hPH_ne : P H ≠ 0 := (measureReal_ne_zero_iff).mp hPH_pos.ne'
  have hPZ0_add : P.real (Z 0) + P.real (Z 1) = 1 := by
    have huniv : Z 0 ∪ Z 1 = Set.univ := by
      ext ω; simp only [Set.mem_union, Set.mem_univ, iff_true]
      have hω := hZ.mem_index ω
      rcases Fin.exists_fin_two.mp ⟨hZ.index ω, rfl⟩ with h0 | h1
      · exact Or.inl (h0 ▸ hω)
      · exact Or.inr (h1 ▸ hω)
    rw [← measureReal_union (hZ.disjoint (by decide : (0 : Fin 2) ≠ 1)) (hZ_meas 1), huniv,
      probReal_univ]
  have hPZ0_lt : P.real (Z 0) < 1 := by linarith
  have hH_sub_Z0_ae : P.real (H ∩ Z 0) = P.real H := by
    have hunion : (H ∩ Z 0) ∪ (H ∩ Z 1) = H := by
      ext ω; simp only [Set.mem_union, Set.mem_inter_iff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hωH ↦ ?_⟩
      have hω := hZ.mem_index ω
      rcases Fin.exists_fin_two.mp ⟨hZ.index ω, rfl⟩ with h0 | h1
      · exact Or.inl ⟨hωH, h0 ▸ hω⟩
      · exact Or.inr ⟨hωH, h1 ▸ hω⟩
    have hdisj : Disjoint (H ∩ Z 0) (H ∩ Z 1) :=
      (hZ.disjoint (by decide : (0 : Fin 2) ≠ 1)).mono Set.inter_subset_right Set.inter_subset_right
    have h0 : P.real (H ∩ Z 1) = 0 := (measureReal_eq_zero_iff).mpr hPHZ1
    nth_rw 2 [← hunion]
    rw [measureReal_union hdisj (hH.inter (hZ_meas 1)), h0, add_zero]
  have hprior_H : intervalProbOfWeakCompl P ψ H = NonemptyInterval.pure (P.real H) := by
    rw [intervalProbOfWeakCompl_eq_pure_iff, hUH, measure_empty]
  have hcond_H : condIntervalProbOfWeakCompl P ψ H (Z 0) = NonemptyInterval.pure (P.real H) := by
    rw [condIntervalProbOfWeakCompl_eq_intervalProbOfWeakCompl_cond P hψ hH (Z 0)]
    dsimp only [ψ]
    rw [zCompl_range_apply hZ 0, Set.compl_empty, cond_univ, hprior_H]
  have hZ_disj : (Set.range Z).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hZ.disjoint fun h ↦ hij (congrArg Z h)
  have hprior_Z0 : intervalProbOfWeakCompl P ψ (Z 0) =
      ⟨(P.real (Z 0), 1), (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩ := by
    simpa using intervalProbOfWeakCompl_zCompl_sUnion P hZ_disj
      (Set.singleton_subset_iff.mpr ⟨0, rfl⟩) (by simpa using hZ_meas 0)
  have hcond_Z0 : condIntervalProbOfWeakCompl P ψ (Z 0) H = NonemptyInterval.pure 1 := by
    have := cond_isProbabilityMeasure (hψHc.symm ▸ hPH_ne)
    ext : 1; refine Prod.ext ?_ ?_
    · rw [condIntervalProbOfWeakCompl_fst, hψHc, cond_real_apply P hH _, Set.inter_comm (Z 0) H,
        hH_sub_Z0_ae, div_self hPH_pos.ne', NonemptyInterval.pure_fst]
    · rw [(condIntervalProbOfWeakCompl_snd_eq_one_sub P hψ (hZ_meas 0) (hψHc.symm ▸ hPH_ne)).2]
      dsimp only [ψ]
      rw [zCompl_range_apply hZ 0, measureReal_empty, sub_zero, NonemptyInterval.pure_snd]
  refine ⟨hprior_H, hcond_H, ⟨?_, hcond_H.trans hprior_H.symm⟩, hprior_Z0, hcond_Z0, fun hInd ↦ ?_⟩
  · rw [intervalProbOfWeakCompl_ne_pure_zero_iff P hψ (hZ_meas 0)]
    dsimp only [ψ]
    rw [zCompl_range_apply hZ 0, Set.compl_empty, measure_univ]
    exact one_ne_zero
  · have hEq := congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) hInd.2
    rw [hcond_Z0, hprior_Z0, NonemptyInterval.pure_fst] at hEq
    dsimp only at hEq
    linarith

/-- Concrete witness on `UmbrellaSpace` illustrating asymmetry of conditional interval independence:
with $P = \frac{1}{2}\delta_{(1,0)} + \frac{1}{2}\delta_{(0,0)}$ and $H = \{(1,0), (1,1)\}$,
$H$ is $P_{\psi_{\mathcal{Z}}}$-independent of $Z_0$ whereas $Z_0$ is NOT
$P_{\psi_{\mathcal{Z}}}$-independent of $H$. -/
theorem umbrella_asymmetric_condIndependent :
    let P : Measure UmbrellaSpace :=
      (1 / 2 : ℝ≥0) • Measure.dirac (true, false) + (1 / 2 : ℝ≥0) • Measure.dirac (false, false)
    let H : Set UmbrellaSpace := {(true, false), (true, true)}
    let ψ := zCompl umbrellaPartition
    IsProbabilityMeasure P ∧
      IsCondIndependentOfWeakCompl P ψ H umbrellaZ0 ∧
      ¬ IsCondIndependentOfWeakCompl P ψ umbrellaZ0 H := by
  intro P H ψ
  have hP_apply (S : Set UmbrellaSpace) :
      P S = (1 / 2 : ℝ≥0∞) * Measure.dirac (true, false) S +
        (1 / 2 : ℝ≥0∞) * Measure.dirac (false, false) S := by
    simp [P, add_apply, ENNReal.smul_def, smul_apply]
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩; rw [hP_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [one_div]; exact ENNReal.inv_two_add_inv_two
  have hP_real_tf : P.real {(true, false)} = 1 / 2 := by
    rw [Measure.real, hP_apply]; simp
  have hP_real_ff : P.real {(false, false)} = 1 / 2 := by
    rw [Measure.real, hP_apply]; simp
  have hP_real_tt : P.real {(true, true)} = 0 := by
    rw [Measure.real, hP_apply]; simp
  have hHZ1 : H ∩ umbrellaBlock 1 = {(true, true)} := by
    ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [H, umbrellaZ1_def]
  have hPH_real : P.real H = 1 / 2 := by
    have hunion : H = {(true, false)} ∪ {(true, true)} := rfl
    rw [hunion, measureReal_union (by simp) .of_discrete, hP_real_tf, hP_real_tt, add_zero]
  have hPZ1_real : P.real (umbrellaBlock 1) = 1 / 2 := by
    have hunion : umbrellaBlock 1 = {(true, true)} ∪ {(false, false)} := by
      rw [umbrellaBlock_one, umbrellaZ1_def]; rfl
    rw [hunion, measureReal_union (by simp) .of_discrete, hP_real_tt, hP_real_ff, zero_add]
  have hres := twoBlock_asymmetric_condIndependent P umbrellaBlockIndexedPartition
    (fun _ ↦ .of_discrete) (H := H) .of_discrete
    ⟨(true, false), by simp [H], by simp [umbrellaZ0_def]⟩
    ⟨(true, true), by simp [H], by simp [umbrellaZ1_def]⟩
    ((measureReal_eq_zero_iff).mp (by rw [hHZ1, hP_real_tt]))
    (by rw [hPH_real]; norm_num) (by rw [hPZ1_real]; norm_num)
  dsimp only [ψ]
  rw [umbrellaPartition_def, ← umbrellaBlock_zero]
  exact ⟨hP_prob, hres.2.2.1, hres.2.2.2.2.2⟩

end BlockAndAsymmetry

/-! ### 3. Null-set sensitivity and IPCC Example 17 (continued) -/

section NullSetSensitivity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Null-set perturbation transition (`main.tex` lines 590–605): for a measurable 7-bin
partition $Z$ and nonempty measurable $P$-null sets $W_j \subseteq Z_j$, when $m < n < 6$ with
$0 < P(Z_m)$ and $\sum_{i \le n} P(Z_i) < 1$, the events $H_m$ and $\bigcup_{i < m} Z_i$ agree
$P$-almost everywhere, yet $H_m$ is NOT $P_{\psi_{\mathcal{Z}}}$-independent of $H_n$ while
$\bigcup_{i < m} Z_i$ IS $P_{\psi_{\mathcal{Z}}}$-independent of $\bigcup_{i < n} Z_i$. -/
theorem ipccEvent_not_condIndependent_and_blockUnion_condIndependent (P : Measure Ω)
    [IsProbabilityMeasure P] {Z W : Fin 7 → Set Ω} (hZ : IndexedPartition Z)
    (hZ_meas : ∀ i, MeasurableSet (Z i)) (hW_meas : ∀ j, MeasurableSet (W j))
    (hW_ne : ∀ j, (W j).Nonempty) (hW_sub : ∀ j, W j ⊆ Z j) (hW_null : ∀ j, P (W j) = 0)
    {m n : Fin 7} (hmn : m < n) (hZm_pos : 0 < P.real (Z m))
    (hsum_lt : ∑ i ∈ Finset.univ.filter (· ≤ n), P.real (Z i) < 1) :
    let ψ := zCompl (Set.range Z)
    let Um := ⋃ i ∈ Finset.univ.filter (· < m), Z i
    let Un := ⋃ i ∈ Finset.univ.filter (· < n), Z i
    P (symmDiff (ipccEvent Z W m) Um) = 0 ∧
      P (symmDiff (ipccEvent Z W n) Un) = 0 ∧
      ¬ IsCondIndependentOfWeakCompl P ψ (ipccEvent Z W m) (ipccEvent Z W n) ∧
      condIntervalProbOfWeakCompl P ψ Um Un =
        ⟨(∑ i ∈ Finset.univ.filter (· < m), P.real (Z i), 1),
          (Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ ↦ measureReal_nonneg)).trans_eq
            (by
              have huniv : (⋃ b ∈ Finset.univ, Z b) = Set.univ := by
                ext ω; simp only [Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and,
                  Set.mem_univ, iff_true]
                exact ⟨hZ.index ω, hZ.mem_index ω⟩
              rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hZ.disjoint hij)
                (fun i _ ↦ hZ_meas i), huniv, probReal_univ])⟩ ∧
      IsCondIndependentOfWeakCompl P ψ Um Un := by
  intro ψ Um Un
  have hdiff_null (k : Fin 7) :
      P (symmDiff (ipccEvent Z W k) (⋃ i ∈ Finset.univ.filter (· < k), Z i)) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_)
      ((measure_biUnion_null_iff
        (Finset.countable_toSet (Finset.univ.filter (k < ·)))).mpr fun j _ ↦ hW_null j)
    rcases Set.mem_symmDiff.mp hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases mem_ipccEvent.mp h1 with ⟨i, hik, hωi⟩ | ⟨j, hkj, hωj⟩
      · exact False.elim (h2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩) hωi))
      · exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩) hωj
    · rcases Set.mem_iUnion₂.mp h1 with ⟨i, hi, hωi⟩
      exact False.elim (h2 (mem_ipccEvent.mpr (Or.inl ⟨i, (Finset.mem_filter.mp hi).2, hωi⟩)))
  have hZ_disj : (Set.range Z).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hZ.disjoint fun h ↦ hij (congrArg Z h)
  have hS_eq (k : Fin 7) :
      (⋃ i ∈ Finset.univ.filter (· < k), Z i) = ⋃₀ ((fun i ↦ Z i) '' {i : Fin 7 | i < k}) := by
    ext ω; simp
  have hUm_meas : MeasurableSet Um :=
    Finset.measurableSet_biUnion _ fun i _ ↦ hZ_meas i
  have hUn_meas : MeasurableSet Un :=
    Finset.measurableSet_biUnion _ fun i _ ↦ hZ_meas i
  have hS_meas_m : MeasurableSet (⋃₀ ((fun i ↦ Z i) '' {i : Fin 7 | i < m})) :=
    hS_eq m ▸ hUm_meas
  have hUm_real : P.real Um = ∑ i ∈ Finset.univ.filter (· < m), P.real (Z i) :=
    measureReal_biUnion_finset (fun i _ j _ hij ↦ hZ.disjoint hij) (fun i _ ↦ hZ_meas i)
  have hprior_Um : intervalProbOfWeakCompl P ψ Um =
      ⟨(∑ i ∈ Finset.univ.filter (· < m), P.real (Z i), 1),
        hUm_real ▸ (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩ := by
    have h := intervalProbOfWeakCompl_zCompl_sUnion P hZ_disj
      (Set.image_subset_range _ _) hS_meas_m
    rw [← hS_eq m] at h
    ext : 1; refine Prod.ext ?_ ?_
    · exact (intervalProbOfWeakCompl_fst P ψ Um).trans hUm_real
    · change (intervalProbOfWeakCompl P ψ Um).snd = 1
      exact congrArg (fun x : NonemptyInterval ℝ ↦ x.snd) h
  have hψ : IsWeakComplementation (measurableBooleanSubalgebra Ω) ψ :=
    isWeakComplementation_zCompl_measurableBooleanSubalgebra (Set.countable_range Z)
      (by rintro _ ⟨i, rfl⟩; exact hZ_meas i)
  have hψUn_compl : (ψ Un)ᶜ = Set.univ := by
    dsimp only [ψ, Un]
    rw [hS_eq n, zCompl_sUnion_of_subset hZ_disj (Set.image_subset_range _ _), Set.compl_empty]
  have hcond_Um : condIntervalProbOfWeakCompl P ψ Um Un = intervalProbOfWeakCompl P ψ Um := by
    rw [condIntervalProbOfWeakCompl_eq_intervalProbOfWeakCompl_cond P hψ hUm_meas Un,
      hψUn_compl, cond_univ]
  have hnot_ind : ¬ IsCondIndependentOfWeakCompl P ψ (ipccEvent Z W m) (ipccEvent Z W n) := by
    intro hInd
    exact (condIntervalProbOfWeakCompl_ipccEvent_length_lt P hZ hZ_meas hW_meas hW_ne hW_sub
      hW_null hmn hZm_pos hsum_lt).2 hInd.2
  refine ⟨hdiff_null m, hdiff_null n, hnot_ind, hcond_Um.trans hprior_Um, ?_, hcond_Um⟩
  rw [intervalProbOfWeakCompl_ne_pure_zero_iff P hψ hUn_meas, hψUn_compl]
  simp

/-- Concrete Example 17 (continued) instantiation on `ipccProb`: for $m = 1, n = 2$, $H_1$ is NOT
$P_{\psi_{\mathcal{Z}}}$-independent of $H_2$, whereas $Z_0$ IS $P_{\psi_{\mathcal{Z}}}$-independent
of $Z_0 \cup Z_1$. -/
theorem ipccProb_example17_independence_transition :
    let ψ := zCompl (Set.range ipccBlock)
    let H₁ := ipccEvent ipccBlock ipccNullSub 1
    let H₂ := ipccEvent ipccBlock ipccNullSub 2
    let U₁ := ⋃ i ∈ Finset.univ.filter (· < (1 : Fin 7)), ipccBlock i
    let U₂ := ⋃ i ∈ Finset.univ.filter (· < (2 : Fin 7)), ipccBlock i
    ipccProb (symmDiff H₁ U₁) = 0 ∧ ipccProb (symmDiff H₂ U₂) = 0 ∧
      ¬ IsCondIndependentOfWeakCompl ipccProb ψ H₁ H₂ ∧
      IsCondIndependentOfWeakCompl ipccProb ψ U₁ U₂ := by
  intro ψ H₁ H₂ U₁ U₂
  have hm_pos : 0 < ipccProb.real (ipccBlock 1) := by
    rw [ipccProb_real_block, ipccWeight_def]; norm_num
  have hsum_lt : ∑ i ∈ Finset.univ.filter (· ≤ (2 : Fin 7)), ipccProb.real (ipccBlock i) < 1 := by
    rw [Finset.sum_filter, Fin.sum_univ_seven]
    simp only [ipccProb_real_block, ipccWeight_def, Fin.isValue]; norm_num
  have hres := ipccEvent_not_condIndependent_and_blockUnion_condIndependent ipccProb
    ipccBlockIndexedPartition (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete)
    (fun j ↦ ipccNullSub_def j ▸ Set.singleton_nonempty _)
    (fun j _ hx ↦ mem_ipccBlock.mpr (by rw [mem_ipccNullSub.mp hx])) ipccProb_nullSub
    (by decide : (1 : Fin 7) < 2) hm_pos hsum_lt
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.2⟩

/-- Counterexample on `ipccProb` showing that the $1$-indexed sum in `main.tex` lines 596–603
omits $P(Z_0) = 2 / 100$ (for $m = 2$, $P(Z_0 \cup Z_1) = 10 / 100 \neq 8 / 100 = P(Z_1)$). -/
theorem ipccProb_line596_oneIndexed_counterexample :
    (∑ i ∈ Finset.univ.filter (· < (2 : Fin 7)), ipccProb.real (ipccBlock i)) = 10 / 100 ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin 7 ↦ 0 < i ∧ i < 2),
        ipccProb.real (ipccBlock i)) = 8 / 100 ∧
      (∑ i ∈ Finset.univ.filter (· < (2 : Fin 7)), ipccProb.real (ipccBlock i)) ≠
        (∑ i ∈ Finset.univ.filter (fun i : Fin 7 ↦ 0 < i ∧ i < 2),
          ipccProb.real (ipccBlock i)) := by
  have h0 :
      (∑ i ∈ Finset.univ.filter (· < (2 : Fin 7)), ipccProb.real (ipccBlock i)) = 10 / 100 := by
    rw [Finset.sum_filter, Fin.sum_univ_seven]
    simp only [ipccProb_real_block, ipccWeight_def, Fin.isValue]; norm_num
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin 7 ↦ 0 < i ∧ i < 2),
      ipccProb.real (ipccBlock i)) = 8 / 100 := by
    rw [Finset.sum_filter, Fin.sum_univ_seven]
    simp only [ipccProb_real_block, ipccWeight_def, Fin.isValue]; norm_num
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]; norm_num

end NullSetSensitivity

/-! ### 4. Keynes–Ramsey resolution and Keynes's umbrella analysis -/

section KeynesRamsey

/-- Ramsey specialization (`main.tex` lines 246, 703–706, 756): under the trivial single-block
partition `mathcalZ' = {Set.univ}`, every nonempty event $H$ satisfies
$\psi_{\mathcal{Z}'}(H) = H^c$ and $P_{\psi_{\mathcal{Z}'}}(H) = [P(H), P(H)]$. -/
theorem ramsey_trivialPartition_intervalProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {H : Set Ω} (hH_ne : H.Nonempty) :
    zCompl ({Set.univ} : Set (Set Ω)) H = Hᶜ ∧
      intervalProbOfWeakCompl P (zCompl ({Set.univ} : Set (Set Ω))) H =
        NonemptyInterval.pure (P.real H) := by
  have hψ := zCompl_singleton_univ_of_nonempty hH_ne
  refine ⟨hψ, ?_⟩
  rw [intervalProbOfWeakCompl_eq_pure_iff, uncertainSet_def, hψ, Set.sdiff_self, measure_empty]

/-- Non-uniqueness of $P_{\psi_{\mathcal{Z}}}$ for a fixed probability measure (`main.tex` lines
707, 754, 771–773): on `UmbrellaSpace` with `umbrellaUniformProb`, the two partitions
`umbrellaPartition` and `{Set.univ}` yield distinct interval probability measures with the exact
same left-endpoint probability measure `umbrellaUniformProb`. -/
theorem nonUnique_zIntervalProb_same_leftMeasure_umbrella :
    let Q₁ := intervalProbOfWeakCompl umbrellaUniformProb (zCompl umbrellaPartition)
    let Q₂ := intervalProbOfWeakCompl umbrellaUniformProb
      (zCompl ({Set.univ} : Set (Set UmbrellaSpace)))
    IsIntervalProbMeasure Q₁ ∧ IsIntervalProbMeasure Q₂ ∧
      (∀ H : Set UmbrellaSpace, (Q₁ H).fst = (Q₂ H).fst) ∧
      Q₁ {(false, true)} ≠ Q₂ {(false, true)} := by
  intro Q₁ Q₂
  have hψ₁ : IsWeakComplementation (measurableBooleanSubalgebra UmbrellaSpace)
      (zCompl umbrellaPartition) :=
    isWeakComplementation_zCompl_measurableBooleanSubalgebra
      (umbrellaPartition_def ▸ Set.countable_range _) fun _ _ ↦ .of_discrete
  have hψ₂ : IsWeakComplementation (measurableBooleanSubalgebra UmbrellaSpace)
      (zCompl ({Set.univ} : Set (Set UmbrellaSpace))) :=
    isWeakComplementation_zCompl_measurableBooleanSubalgebra (Set.countable_singleton _)
      fun _ _ ↦ .of_discrete
  refine ⟨isIntervalProbMeasure_intervalProbOfWeakCompl hψ₁,
    isIntervalProbMeasure_intervalProbOfWeakCompl hψ₂,
    fun H ↦ by dsimp only [Q₁, Q₂]; simp only [intervalProbOfWeakCompl_fst], fun hEq ↦ ?_⟩
  have h1 : Q₁ {(false, true)} = ⟨(1 / 4, 3 / 4), by norm_num⟩ := by
    dsimp only [Q₁]
    ext : 1; refine Prod.ext (by simp) ?_
    rw [intervalProbOfWeakCompl_snd, uncertainSet_umbrella_false_true,
      umbrellaUniformProb_real_singleton, umbrellaUniformProb_real_umbrellaZ1]; norm_num
  have h2 : Q₂ {(false, true)} = NonemptyInterval.pure (1 / 4) := by
    dsimp only [Q₂]
    rw [(ramsey_trivialPartition_intervalProb umbrellaUniformProb (Set.singleton_nonempty _)).2,
      umbrellaUniformProb_real_singleton]
  rw [h1, h2, NonemptyInterval.ext_iff, Prod.ext_iff] at hEq; norm_num at hEq

/-- Three-block refined umbrella partition $\mathcal{Z}' = \{\{\omega_{10}\}, \{\omega_{01}\},
Z_1\}$ (`main.tex` line 751). -/
def umbrellaRefinedThreePartition : Set (Set UmbrellaSpace) :=
  {{(true, false)}, {(false, true)}, umbrellaZ1}

theorem umbrellaRefinedThreePartition_def :
    umbrellaRefinedThreePartition = ({{(true, false)}, {(false, true)}, umbrellaZ1} :
      Set (Set UmbrellaSpace)) := by rfl

/-- `umbrellaRefinedThreePartition` is a partition of `UmbrellaSpace`. -/
theorem umbrellaRefinedThreePartition_isPartition :
    Setoid.IsPartition umbrellaRefinedThreePartition := by
  refine ⟨?_, fun x ↦ ?_⟩
  · simp only [umbrellaRefinedThreePartition_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    · exact Set.singleton_ne_empty _ h.symm
    · exact Set.singleton_ne_empty _ h.symm
    · exact Set.notMem_empty (true, true) (h ▸ by simp [umbrellaZ1_def])
  · rcases x with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂
    · refine ⟨umbrellaZ1, ?_, fun S hS ↦ ?_⟩
      · simp [umbrellaRefinedThreePartition_def, umbrellaZ1_def]
      · simp only [umbrellaRefinedThreePartition_def, Set.mem_insert_iff, Set.mem_singleton_iff]
          at hS
        rcases hS with ⟨rfl | rfl | rfl, hxS⟩ <;> simp [umbrellaZ1_def] at hxS ⊢
    · refine ⟨{(false, true)}, ?_, fun S hS ↦ ?_⟩
      · simp [umbrellaRefinedThreePartition_def]
      · simp only [umbrellaRefinedThreePartition_def, Set.mem_insert_iff, Set.mem_singleton_iff]
          at hS
        rcases hS with ⟨rfl | rfl | rfl, hxS⟩ <;> simp [umbrellaZ1_def] at hxS ⊢
    · refine ⟨{(true, false)}, ?_, fun S hS ↦ ?_⟩
      · simp [umbrellaRefinedThreePartition_def]
      · simp only [umbrellaRefinedThreePartition_def, Set.mem_insert_iff, Set.mem_singleton_iff]
          at hS
        rcases hS with ⟨rfl | rfl | rfl, hxS⟩ <;> simp [umbrellaZ1_def] at hxS ⊢
    · refine ⟨umbrellaZ1, ?_, fun S hS ↦ ?_⟩
      · simp [umbrellaRefinedThreePartition_def, umbrellaZ1_def]
      · simp only [umbrellaRefinedThreePartition_def, Set.mem_insert_iff, Set.mem_singleton_iff]
          at hS
        rcases hS with ⟨rfl | rfl | rfl, hxS⟩ <;> simp [umbrellaZ1_def] at hxS ⊢

/-- Under $\mathcal{Z}' = \{\{\omega_{10}\}, \{\omega_{01}\}, Z_1\}$,
$\psi_{\mathcal{Z}'}(\{\omega_{10}\}) = \emptyset$ and
$P_{\psi_{\mathcal{Z}'}}(\{\omega_{10}\}) = [P(\{\omega_{10}\}), 1]$ (`main.tex` line 751). -/
theorem umbrella_refinedThreePartition_intervalProb (P : Measure UmbrellaSpace)
    [IsProbabilityMeasure P] :
    zCompl umbrellaRefinedThreePartition {(true, false)} = ∅ ∧
      intervalProbOfWeakCompl P (zCompl umbrellaRefinedThreePartition) {(true, false)} =
        ⟨(P.real {(true, false)}, 1),
          (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩ := by
  have hmem : ({(true, false)} : Set UmbrellaSpace) ∈ umbrellaRefinedThreePartition := by
    simp [umbrellaRefinedThreePartition_def]
  exact ⟨zCompl_mem_of_pairwiseDisjoint umbrellaRefinedThreePartition_isPartition.pairwiseDisjoint
      hmem,
    intervalProbOfWeakCompl_zCompl_mem P umbrellaRefinedThreePartition_isPartition hmem
      .of_discrete⟩

/-- Partition probability sum identity across the four states of `UmbrellaSpace`. -/
theorem umbrella_prob_partition_sum (P : Measure UmbrellaSpace) [IsProbabilityMeasure P] :
    P.real {(false, true)} + P.real {(true, false)} +
      P.real {(true, true)} + P.real {(false, false)} = 1 := by
  have huniv : ({(false, true)} : Set UmbrellaSpace) ∪ {(true, false)} ∪
      {(true, true)} ∪ {(false, false)} = Set.univ := by
    ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
  rw [← probReal_univ (μ := P), ← huniv,
    measureReal_union (by simp) .of_discrete,
    measureReal_union (by simp) .of_discrete,
    measureReal_union (by simp) .of_discrete]

/-- Upper bound `P.real {(true, false)} ≤ 1 - P.real {(false, true)}` on `UmbrellaSpace`. -/
theorem umbrella_tf_le_one_sub (P : Measure UmbrellaSpace) [IsProbabilityMeasure P] :
    P.real {(true, false)} ≤ 1 - P.real {(false, true)} := by
  have hsum := umbrella_prob_partition_sum P
  have h1 : 0 ≤ P.real ({(true, true)} : Set UmbrellaSpace) := measureReal_nonneg
  have h2 : 0 ≤ P.real ({(false, false)} : Set UmbrellaSpace) := measureReal_nonneg
  linarith

/-- Upper bound `P.real {(false, false)} + P.real {(true, true)} ≤ 1 - P.real {(false, true)}`
on `UmbrellaSpace`. -/
theorem umbrella_z1_sum_le_one_sub (P : Measure UmbrellaSpace) [IsProbabilityMeasure P] :
    P.real {(false, false)} + P.real {(true, true)} ≤ 1 - P.real {(false, true)} := by
  have hsum := umbrella_prob_partition_sum P
  have h1 : 0 ≤ P.real ({(true, false)} : Set UmbrellaSpace) := measureReal_nonneg
  linarith

/-- Keynes's umbrella prior and conditional interval formulas (`main.tex` lines 738–741): for any
probability measure $P$ on `UmbrellaSpace` with $P(\{\omega_{01}\}) < 1$ and $H = \{\omega_{10}\}$,
computes $P_{\psi_{\mathcal{Z}}}(H)$, $P_{\psi_{\mathcal{Z}}}(\{\omega_{11}\} \mid H)$,
$P_{\psi_{\mathcal{Z}}}(\{\omega_{00}\} \mid H)$, and
$P_{\psi_{\mathcal{Z}}}(\{\omega_{00}\} \cup \{\omega_{11}\} \mid H)$. -/
theorem umbrella_keynes_prior_and_conditionals (P : Measure UmbrellaSpace)
    [IsProbabilityMeasure P] (h01 : P.real {(false, true)} < 1) :
    let ψ := zCompl umbrellaPartition
    let H : Set UmbrellaSpace := {(true, false)}
    let d := 1 - P.real {(false, true)}
    intervalProbOfWeakCompl P ψ H = ⟨(P.real H, d), umbrella_tf_le_one_sub P⟩ ∧
      condIntervalProbOfWeakCompl P ψ {(true, true)} H =
        ⟨(P.real {(true, true)} / d, (P.real {(true, true)} + P.real H) / d),
          div_le_div_of_nonneg_right (le_add_of_nonneg_right measureReal_nonneg) (by linarith)⟩ ∧
      condIntervalProbOfWeakCompl P ψ {(false, false)} H =
        ⟨(P.real {(false, false)} / d, (P.real {(false, false)} + P.real H) / d),
          div_le_div_of_nonneg_right (le_add_of_nonneg_right measureReal_nonneg) (by linarith)⟩ ∧
      condIntervalProbOfWeakCompl P ψ ({(false, false)} ∪ {(true, true)}) H =
        ⟨((P.real {(false, false)} + P.real {(true, true)}) / d, 1),
          (div_le_one (by linarith)).mpr (umbrella_z1_sum_le_one_sub P)⟩ := by
  intro ψ H d
  have hsum := umbrella_prob_partition_sum P
  have hd_pos : 0 < d := by linarith
  have hψ : IsWeakComplementation (measurableBooleanSubalgebra UmbrellaSpace) ψ :=
    isWeakComplementation_zCompl_measurableBooleanSubalgebra
      (umbrellaPartition_def ▸ Set.countable_range _) fun _ _ ↦ .of_discrete
  have hψH : ψ H = {(false, true)} := zCompl_umbrella_true_false
  have hψHc_real : P.real (ψ H)ᶜ = d := by
    rw [hψH, probReal_compl_eq_one_sub .of_discrete]
  have hc : P (ψ H)ᶜ ≠ 0 := (measureReal_ne_zero_iff).mp (hψHc_real.symm ▸ hd_pos.ne')
  have hprior : intervalProbOfWeakCompl P ψ H = ⟨(P.real H, d), umbrella_tf_le_one_sub P⟩ := by
    ext : 1; refine Prod.ext (by simp only [intervalProbOfWeakCompl_fst]) ?_
    rw [intervalProbOfWeakCompl_snd_eq_one_sub P hψ .of_discrete, hψH]
  have hcond_tt : condIntervalProbOfWeakCompl P ψ {(true, true)} H =
      ⟨(P.real {(true, true)} / d, (P.real {(true, true)} + P.real H) / d),
        div_le_div_of_nonneg_right (le_add_of_nonneg_right measureReal_nonneg) hd_pos.le⟩ := by
    have hψtt : ψ {(true, true)} = {(false, false)} := by
      have h := zCompl_range_eq_inter_compl_of_subset umbrellaBlockIndexedPartition (n := 1)
        (H := {(true, true)}) (by simp [umbrellaZ1_def]) (Set.singleton_nonempty _)
      dsimp only [ψ]; rw [umbrellaPartition_def, h, umbrellaBlock_one]
      ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [umbrellaZ1_def]
    have hinter1 : ({(true, true)} : Set UmbrellaSpace) ∩ (ψ H)ᶜ = {(true, true)} := by
      rw [hψH]; ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
    have hinter2 : (ψ {(true, true)}) ∩ (ψ H)ᶜ = {(false, false)} := by
      rw [hψtt, hψH]; ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
    ext : 1; refine Prod.ext ?_ ?_
    · rw [condIntervalProbOfWeakCompl_fst, cond_real_apply P .of_discrete _, hinter1, hψHc_real]
    · rw [(condIntervalProbOfWeakCompl_snd_eq_one_sub P hψ MeasurableSet.of_discrete hc).2,
        cond_real_apply P .of_discrete _, hinter2, hψHc_real, one_sub_div hd_pos.ne']
      congr 1; linarith
  have hcond_ff : condIntervalProbOfWeakCompl P ψ {(false, false)} H =
      ⟨(P.real {(false, false)} / d, (P.real {(false, false)} + P.real H) / d),
        div_le_div_of_nonneg_right (le_add_of_nonneg_right measureReal_nonneg) hd_pos.le⟩ := by
    have hψff : ψ {(false, false)} = {(true, true)} := by
      have h := zCompl_range_eq_inter_compl_of_subset umbrellaBlockIndexedPartition (n := 1)
        (H := {(false, false)}) (by simp [umbrellaZ1_def]) (Set.singleton_nonempty _)
      dsimp only [ψ]; rw [umbrellaPartition_def, h, umbrellaBlock_one]
      ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [umbrellaZ1_def]
    have hinter1 : ({(false, false)} : Set UmbrellaSpace) ∩ (ψ H)ᶜ = {(false, false)} := by
      rw [hψH]; ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
    have hinter2 : (ψ {(false, false)}) ∩ (ψ H)ᶜ = {(true, true)} := by
      rw [hψff, hψH]; ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
    ext : 1; refine Prod.ext ?_ ?_
    · rw [condIntervalProbOfWeakCompl_fst, cond_real_apply P .of_discrete _, hinter1, hψHc_real]
    · rw [(condIntervalProbOfWeakCompl_snd_eq_one_sub P hψ MeasurableSet.of_discrete hc).2,
        cond_real_apply P .of_discrete _, hinter2, hψHc_real, one_sub_div hd_pos.ne']
      congr 1; linarith
  have hcond_Z1 : condIntervalProbOfWeakCompl P ψ ({(false, false)} ∪ {(true, true)}) H =
      ⟨((P.real {(false, false)} + P.real {(true, true)}) / d, 1),
        (div_le_one hd_pos).mpr (umbrella_z1_sum_le_one_sub P)⟩ := by
    have hZ1_eq : ({(false, false)} : Set UmbrellaSpace) ∪ {(true, true)} = umbrellaZ1 := by
      rw [umbrellaZ1_def]; ext x; simp [or_comm]
    have hψZ1 : ψ ({(false, false)} ∪ {(true, true)}) = ∅ := by
      dsimp only [ψ]
      rw [hZ1_eq, umbrellaPartition_def, ← umbrellaBlock_one]
      exact zCompl_range_apply umbrellaBlockIndexedPartition 1
    have hinter1 : (({(false, false)} : Set UmbrellaSpace) ∪ {(true, true)}) ∩ (ψ H)ᶜ =
        {(false, false)} ∪ {(true, true)} := by
      rw [hψH]; ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
    ext : 1; refine Prod.ext ?_ ?_
    · rw [condIntervalProbOfWeakCompl_fst, cond_real_apply P .of_discrete _, hinter1, hψHc_real,
        measureReal_union (by simp) .of_discrete]
    · rw [(condIntervalProbOfWeakCompl_snd_eq_one_sub P hψ MeasurableSet.of_discrete hc).2, hψZ1,
        measureReal_empty, sub_zero]
  exact ⟨hprior, hcond_tt, hcond_ff, hcond_Z1⟩

/-- Inclusion relation between the conditional and prior interval probabilities of
$\{\omega_{00}\} \cup \{\omega_{11}\} = Z_1$ given $H = \{\omega_{10}\}$ (`main.tex` line 741):
$P_{\psi_{\mathcal{Z}}}(\{\omega_{00}\} \cup \{\omega_{11}\} \mid H) \subseteq
P_{\psi_{\mathcal{Z}}}(\{\omega_{00}\} \cup \{\omega_{11}\})$, with strict inclusion whenever
$P(\{\omega_{01}\}) > 0$ and $P(Z_1) > 0$ (refuting the reversed $\supset$ printed in line 741). -/
theorem umbrella_cond_Z1_subset_prior (P : Measure UmbrellaSpace) [IsProbabilityMeasure P]
    (h01 : P.real {(false, true)} < 1) :
    let ψ := zCompl umbrellaPartition
    let H : Set UmbrellaSpace := {(true, false)}
    let E : Set UmbrellaSpace := {(false, false)} ∪ {(true, true)}
    (condIntervalProbOfWeakCompl P ψ E H : Set ℝ) ⊆ (intervalProbOfWeakCompl P ψ E : Set ℝ) ∧
      (0 < P.real {(false, true)} → 0 < P.real E →
        (condIntervalProbOfWeakCompl P ψ E H : Set ℝ) ⊂
          (intervalProbOfWeakCompl P ψ E : Set ℝ)) := by
  intro ψ H E
  have hZ1_eq : E = umbrellaZ1 := by rw [umbrellaZ1_def]; ext x; simp [E, or_comm]
  have hmem1 : umbrellaZ1 ∈ umbrellaPartition := by
    rw [umbrellaPartition_def]; exact ⟨1, umbrellaBlock_one⟩
  have hprior : intervalProbOfWeakCompl P ψ E =
      ⟨(P.real E, 1), (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩ := by
    dsimp only [ψ]; rw [hZ1_eq]
    exact intervalProbOfWeakCompl_zCompl_mem P umbrellaPartition_isPartition hmem1 .of_discrete
  have hcond := (umbrella_keynes_prior_and_conditionals P h01).2.2.2
  have hPE_eq : P.real E = P.real {(false, false)} + P.real {(true, true)} :=
    measureReal_union (by simp) .of_discrete
  have hnn01 : 0 ≤ P.real ({(false, true)} : Set UmbrellaSpace) := measureReal_nonneg
  have hd_pos : 0 < 1 - P.real {(false, true)} := by linarith
  have hd_le_one : 1 - P.real {(false, true)} ≤ 1 := by linarith
  have hfst_ge : P.real E ≤ P.real E / (1 - P.real {(false, true)}) :=
    (le_div_iff₀ hd_pos).mpr (mul_le_of_le_one_right measureReal_nonneg hd_le_one)
  refine ⟨fun x hx ↦ ?_, fun h01_pos hE_pos ↦ ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩⟩
  · change (condIntervalProbOfWeakCompl P ψ E H).fst ≤ x ∧
      x ≤ (condIntervalProbOfWeakCompl P ψ E H).snd at hx
    change (intervalProbOfWeakCompl P ψ E).fst ≤ x ∧
      x ≤ (intervalProbOfWeakCompl P ψ E).snd
    dsimp only [ψ, E, H] at hx; rw [hcond] at hx; rw [hprior]; dsimp only at hx ⊢
    exact ⟨hfst_ge.trans (hPE_eq ▸ hx.1), hx.2⟩
  · change (condIntervalProbOfWeakCompl P ψ E H).fst ≤ x ∧
      x ≤ (condIntervalProbOfWeakCompl P ψ E H).snd at hx
    change (intervalProbOfWeakCompl P ψ E).fst ≤ x ∧
      x ≤ (intervalProbOfWeakCompl P ψ E).snd
    dsimp only [ψ, E, H] at hx; rw [hcond] at hx; rw [hprior]; dsimp only at hx ⊢
    exact ⟨hfst_ge.trans (hPE_eq ▸ hx.1), hx.2⟩
  · have hmem : P.real E ∈ (intervalProbOfWeakCompl P ψ E : Set ℝ) := by
      change (intervalProbOfWeakCompl P ψ E).fst ≤ P.real E ∧
        P.real E ≤ (intervalProbOfWeakCompl P ψ E).snd
      rw [hprior]; exact ⟨le_rfl, (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩
    have hmem' := hsub hmem
    change (condIntervalProbOfWeakCompl P ψ E H).fst ≤ P.real E ∧
      P.real E ≤ (condIntervalProbOfWeakCompl P ψ E H).snd at hmem'
    dsimp only [ψ, E, H] at hmem'; rw [hcond] at hmem'; dsimp only at hmem'
    rw [← hPE_eq] at hmem'
    have hlt : P.real E < P.real E / (1 - P.real {(false, true)}) :=
      (lt_div_iff₀ hd_pos).mpr (mul_lt_of_lt_one_right hE_pos (by linarith))
    linarith [hmem'.1]

/-- Non-union-additivity of conditional interval probabilities on disjoint states (`main.tex` line
742): for $H = \{\omega_{10}\}$, whenever $P(\{\omega_{01}\}) < 1$, $P(\{\omega_{00}\}) > 0$, and
$P(\{\omega_{11}\}) > 0$, $P_{\psi_{\mathcal{Z}}}(\{\omega_{00}\} \cup \{\omega_{11}\} \mid H)
\neq P_{\psi_{\mathcal{Z}}}(\{\omega_{00}\} \mid H) \cup
P_{\psi_{\mathcal{Z}}}(\{\omega_{11}\} \mid H)$ as sets in $\mathbb{R}$. -/
theorem umbrella_cond_union_ne_union_cond (P : Measure UmbrellaSpace) [IsProbabilityMeasure P]
    (h01 : P.real {(false, true)} < 1)
    (h00_pos : 0 < P.real {(false, false)}) (h11_pos : 0 < P.real {(true, true)}) :
    let ψ := zCompl umbrellaPartition
    let H : Set UmbrellaSpace := {(true, false)}
    (condIntervalProbOfWeakCompl P ψ ({(false, false)} ∪ {(true, true)}) H : Set ℝ) ≠
      (condIntervalProbOfWeakCompl P ψ {(false, false)} H : Set ℝ) ∪
        (condIntervalProbOfWeakCompl P ψ {(true, true)} H : Set ℝ) := by
  intro ψ H hEq
  have hsum := umbrella_prob_partition_sum P
  have hd_pos : 0 < 1 - P.real {(false, true)} := by linarith
  obtain ⟨_, hcond_tt, hcond_ff, hcond_Z1⟩ := umbrella_keynes_prior_and_conditionals P h01
  have h1_mem : (1 : ℝ) ∈
      (condIntervalProbOfWeakCompl P ψ ({(false, false)} ∪ {(true, true)}) H : Set ℝ) := by
    change (condIntervalProbOfWeakCompl P ψ ({(false, false)} ∪ {(true, true)}) H).fst ≤ 1 ∧
      1 ≤ (condIntervalProbOfWeakCompl P ψ ({(false, false)} ∪ {(true, true)}) H).snd
    dsimp only [ψ, H]; rw [hcond_Z1]; dsimp only
    exact ⟨(div_le_one hd_pos).mpr (umbrella_z1_sum_le_one_sub P), le_rfl⟩
  rw [hEq] at h1_mem
  rcases h1_mem with h1_ff | h1_tt
  · change (condIntervalProbOfWeakCompl P ψ {(false, false)} H).fst ≤ 1 ∧
      1 ≤ (condIntervalProbOfWeakCompl P ψ {(false, false)} H).snd at h1_ff
    dsimp only [ψ, H] at h1_ff; rw [hcond_ff] at h1_ff; dsimp only at h1_ff
    have hle := (one_le_div hd_pos).mp h1_ff.2
    linarith
  · change (condIntervalProbOfWeakCompl P ψ {(true, true)} H).fst ≤ 1 ∧
      1 ≤ (condIntervalProbOfWeakCompl P ψ {(true, true)} H).snd at h1_tt
    dsimp only [ψ, H] at h1_tt; rw [hcond_tt] at h1_tt; dsimp only at h1_tt
    have hle := (one_le_div hd_pos).mp h1_tt.2
    linarith

/-- Block-width formulas and midpoint straddling of $1 / 2$ (`main.tex` lines 744–750):
$|P_{\psi_{\mathcal{Z}}}(\{\omega_{00}\})| = P(Z_0)$ while
$|P_{\psi_{\mathcal{Z}}}(\{\omega_{10}\})| = 1 - P(Z_0)$, and whenever $P(Z_0) < 1 / 2$, the
threshold $1 / 2$ lies strictly in the interior of $P_{\psi_{\mathcal{Z}}}(\{\omega_{10}\})$, even
when $P(\{\omega_{10}\}) > P(\{\omega_{01}\})$ (or conversely). -/
theorem umbrella_width_agreeing_and_midpoint_straddle (P : Measure UmbrellaSpace)
    [IsProbabilityMeasure P] :
    let ψ := zCompl umbrellaPartition
    (intervalProbOfWeakCompl P ψ {(false, false)}).length = P.real umbrellaZ0 ∧
      (intervalProbOfWeakCompl P ψ {(true, false)}).length = 1 - P.real umbrellaZ0 ∧
      (P.real umbrellaZ0 < 1 / 2 →
        (intervalProbOfWeakCompl P ψ {(true, false)}).fst < 1 / 2 ∧
          1 / 2 < (intervalProbOfWeakCompl P ψ {(true, false)}).snd) := by
  intro ψ
  have hψ : IsWeakComplementation (measurableBooleanSubalgebra UmbrellaSpace) ψ :=
    isWeakComplementation_zCompl_measurableBooleanSubalgebra
      (umbrellaPartition_def ▸ Set.countable_range _) fun _ _ ↦ .of_discrete
  have hZ0_eq : umbrellaZ0 = ({(false, true)} : Set UmbrellaSpace) ∪ {(true, false)} := by
    rw [umbrellaZ0_def]; ext x; simp [or_comm]
  have hPZ0 : P.real umbrellaZ0 = P.real {(false, true)} + P.real {(true, false)} := by
    rw [hZ0_eq, measureReal_union (by simp) .of_discrete]
  have hnn01 : 0 ≤ P.real ({(false, true)} : Set UmbrellaSpace) := measureReal_nonneg
  have hnn10 : 0 ≤ P.real ({(true, false)} : Set UmbrellaSpace) := measureReal_nonneg
  have hU_ff : uncertainSet ψ {(false, false)} = umbrellaZ0 := by
    have h := uncertainSet_zCompl_range_eq_compl_of_subset umbrellaBlockIndexedPartition (n := 1)
      (H := {(false, false)}) (by simp [umbrellaZ1_def]) (Set.singleton_nonempty _)
    dsimp only [ψ]; rw [umbrellaPartition_def, h, umbrellaBlock_one]
    ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [umbrellaZ0_def, umbrellaZ1_def]
  have hU_tf : uncertainSet ψ {(true, false)} = umbrellaZ0ᶜ := by
    have h := uncertainSet_zCompl_range_eq_compl_of_subset umbrellaBlockIndexedPartition (n := 0)
      (H := {(true, false)}) (by simp [umbrellaZ0_def]) (Set.singleton_nonempty _)
    dsimp only [ψ]; rw [umbrellaPartition_def, h, umbrellaBlock_zero]
  refine ⟨?_, ?_, fun hZ0_lt ↦ ?_⟩
  · rw [intervalProbOfWeakCompl_length, hU_ff]
  · rw [intervalProbOfWeakCompl_length, hU_tf, probReal_compl_eq_one_sub .of_discrete]
  · rw [intervalProbOfWeakCompl_fst, intervalProbOfWeakCompl_snd_eq_one_sub P hψ .of_discrete]
    change P.real {(true, false)} < 1 / 2 ∧
      1 / 2 < 1 - P.real (zCompl umbrellaPartition {(true, false)})
    rw [zCompl_umbrella_true_false]
    exact ⟨by linarith, by linarith⟩

/-- Countably many distinct partitions of `ℕ` induce pairwise distinct interval probability
measures sharing the exact same left-endpoint probability measure $P = \sum_{n \ge 0} 2^{-(n+1)}
\delta_n$ (`main.tex` lines 707, 754, 771–773). -/
theorem infinite_distinct_zIntervalProb_same_leftMeasure_nat :
    let P : Measure ℕ := Measure.sum fun n : ℕ ↦ (1 / 2 : ℝ≥0) ^ (n + 1) • Measure.dirac n
    let mathcalZ : ℕ → Set (Set ℕ) := fun k ↦ {{n : ℕ | n ≤ k}, {n : ℕ | k < n}}
    IsProbabilityMeasure P ∧
      (∀ k, Setoid.IsPartition (mathcalZ k)) ∧
      (∀ k, IsIntervalProbMeasure (intervalProbOfWeakCompl P (zCompl (mathcalZ k)))) ∧
      (∀ j k H, (intervalProbOfWeakCompl P (zCompl (mathcalZ j)) H).fst =
        (intervalProbOfWeakCompl P (zCompl (mathcalZ k)) H).fst) ∧
      (∀ j k, j < k → intervalProbOfWeakCompl P (zCompl (mathcalZ j)) {k} ≠
        intervalProbOfWeakCompl P (zCompl (mathcalZ k)) {k}) := by
  intro P mathcalZ
  have hP_apply (S : Set ℕ) :
      P S = ∑' n : ℕ, ((1 / 2 : ℝ≥0∞) ^ (n + 1)) * Measure.dirac n S := by
    rw [Measure.sum_apply _ .of_discrete]; congr 1 with n
    rw [ENNReal.smul_def, smul_apply, smul_eq_mul]; congr 1
    rw [ENNReal.coe_pow]; simp
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩; rw [hP_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    have hgeom : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) =
        (1 / 2 : ℝ≥0∞) * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n := by
      rw [← ENNReal.tsum_mul_left]; congr 1 with n; rw [pow_succ']
    rw [hgeom, ENNReal.tsum_geometric, one_div, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hP_sing (m : ℕ) : P {m} = (1 / 2 : ℝ≥0∞) ^ (m + 1) := by
    rw [hP_apply, tsum_eq_single m]
    · simp
    · intro n hnm; simp [hnm.symm]
  have hP_sing_pos (m : ℕ) : 0 < P.real {m} := by
    rw [Measure.real, hP_sing, ENNReal.toReal_pow]; exact pow_pos (by norm_num) _
  have hP_zero : P.real ({0} : Set ℕ) = 1 / 2 := by
    rw [Measure.real, hP_sing]; norm_num
  have hpart (k : ℕ) : Setoid.IsPartition (mathcalZ k) := by
    refine ⟨?_, fun n ↦ ?_⟩
    · simp only [mathcalZ, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h)
      · exact Set.notMem_empty 0 (h ▸ Nat.zero_le k)
      · exact Set.notMem_empty (k + 1) (h ▸ Nat.lt_succ_self k)
    · by_cases hnk : n ≤ k
      · refine ⟨{m : ℕ | m ≤ k}, by simp [mathcalZ, hnk], fun S hS ↦ ?_⟩
        simp only [mathcalZ, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
        rcases hS with ⟨rfl | rfl, hnS⟩
        · rfl
        · exact False.elim (not_lt_of_ge hnk hnS)
      · refine ⟨{m : ℕ | k < m}, by simp [mathcalZ, lt_of_not_ge hnk], fun S hS ↦ ?_⟩
        simp only [mathcalZ, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
        rcases hS with ⟨rfl | rfl, hnS⟩
        · exact False.elim (hnk hnS)
        · rfl
  have hI (k : ℕ) : IsIntervalProbMeasure (intervalProbOfWeakCompl P (zCompl (mathcalZ k))) :=
    isIntervalProbMeasure_intervalProbOfWeakCompl
      (isWeakComplementation_zCompl_measurableBooleanSubalgebra (Set.to_countable _)
        fun _ _ ↦ .of_discrete)
  refine ⟨hP_prob, hpart, hI, fun j k H ↦ by simp only [intervalProbOfWeakCompl_fst],
    fun j k hjk hEq ↦ ?_⟩
  have hU_j : uncertainSet (zCompl (mathcalZ j)) {k} = {n : ℕ | n ≤ j} := by
    rw [uncertainSet_zCompl_eq_biUnion_disjoint (hpart j)]
    ext n; simp only [mathcalZ, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion,
      exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, rfl | rfl, hdisj, hnS⟩
      · exact hnS
      · exact False.elim (Set.notMem_empty k (hdisj ▸ ⟨rfl, hjk⟩))
    · intro hnj
      refine ⟨{m : ℕ | m ≤ j}, Or.inl rfl,
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr (not_le_of_gt hjk)),
        hnj⟩
  have hU_k : uncertainSet (zCompl (mathcalZ k)) {k} = {n : ℕ | k < n} := by
    rw [uncertainSet_zCompl_eq_biUnion_disjoint (hpart k)]
    ext n; simp only [mathcalZ, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion,
      exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, rfl | rfl, hdisj, hnS⟩
      · exact False.elim (Set.notMem_empty k (hdisj ▸ ⟨rfl, (le_rfl : k ≤ k)⟩))
      · exact hnS
    · intro hkn
      refine ⟨{m : ℕ | k < m}, Or.inr rfl,
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr (lt_irrefl k)), hkn⟩
  have hge_half : 1 / 2 ≤ P.real {n : ℕ | n ≤ j} := by
    rw [← hP_zero]
    exact measureReal_mono (Set.singleton_subset_iff.mpr (Nat.zero_le j))
  have hdisj_0k : Disjoint ({n : ℕ | k < n} : Set ℕ) ({0} ∪ {k}) :=
    Set.disjoint_left.mpr fun n (hkn : k < n) hn0k ↦ by
      rcases hn0k with hn0 | hnk
      · rw [Set.mem_singleton_iff] at hn0; subst hn0; exact Nat.not_lt_zero k hkn
      · rw [Set.mem_singleton_iff] at hnk; subst hnk; exact lt_irrefl n hkn
  have hlt_half : P.real {n : ℕ | k < n} < 1 / 2 := by
    have hsub : ({n : ℕ | k < n} : Set ℕ) ∪ ({0} ∪ {k}) ⊆ Set.univ := Set.subset_univ _
    have hm := measureReal_mono (μ := P) hsub
    have h0k_ne : (0 : ℕ) ≠ k := Nat.ne_of_lt (Nat.zero_lt_of_lt hjk)
    rw [measureReal_union hdisj_0k .of_discrete,
      measureReal_union (Set.disjoint_singleton.mpr h0k_ne) .of_discrete,
      probReal_univ, hP_zero] at hm
    linarith [hP_sing_pos k]
  have hlen_eq : (intervalProbOfWeakCompl P (zCompl (mathcalZ j)) {k}).length =
      (intervalProbOfWeakCompl P (zCompl (mathcalZ k)) {k}).length := congrArg _ hEq
  rw [intervalProbOfWeakCompl_length, intervalProbOfWeakCompl_length, hU_j, hU_k] at hlen_eq
  linarith

end KeynesRamsey

end Papers.arxiv_2402_02556
