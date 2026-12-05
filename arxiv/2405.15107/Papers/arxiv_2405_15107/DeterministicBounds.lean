module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15107.PartitionMultinomial
public import Papers.arxiv_2405_15107.PerturbationLemmas

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Computational and Statistical Power Upper Bounds for Deterministic Algorithms

Formalization of the computational and statistical power upper bounds for assumption-free black-box
testing of algorithmic stability of deterministic algorithms (Theorem 2 and Appendix E) from
Yuetian Luo and Rina Foygel Barber, *Is Algorithmic Stability Testable? A Unified Framework under
Computational Constraints* (`arXiv:2405.15107v1`), proved under standard Lean axioms.

## Main declarations

- `thm_limits_evaluate_deter_comp_of_atom_le`, `thm_limits_evaluate_deter_comp`.
- `thm_limits_evaluate_deter_stat_Y`, `thm_limits_evaluate_deter_stat_X`,
  `thm_limits_evaluate_deter_stat`, `thm_limits_evaluate_deter`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Section 3 (`\label{thm:limits_evaluate-deter}`, `\eqref{ineq:power-bound-comp-deter}`,
  lines 339–351): `thm_limits_evaluate_deter_comp_of_atom_le`, `thm_limits_evaluate_deter_comp`,
  `thm_limits_evaluate_deter_stat_Y`, `thm_limits_evaluate_deter_stat_X`,
  `thm_limits_evaluate_deter_stat`, `thm_limits_evaluate_deter`.
- Appendix E (lines 773–852): `thm_limits_evaluate_deter_comp_of_atom_le`,
  `thm_limits_evaluate_deter`.

## Formalization Notes

In `\eqref{ineq:power-bound-comp-deter}` (lines 346–348 and Appendix E line 840), choosing
$\rho = (\delta - \delta^*_\epsilon + 1 / n) / (1 - \delta^*_\epsilon) < 1$ with positive
denominator $1 - \delta - 1 / n > 0$ requires $\delta + 1 / n < 1$; see
`README.md#formalization-notes`.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_15107

/-! ### 1. Measure-Theoretic and Black-Box Query Helpers -/

section DeterministicHelpers

private lemma stabMeasure_map_trainPrefixN {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] (n : ℕ) :
    (stabMeasure P n).map (fun ω ↦ trainPrefixN n ω.1) = Measure.pi (fun _ : Fin n ↦ P) := by
  have hmeas : Measurable (fun ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 ↦
      trainPrefixN n ω.1) :=
    Measurable.of_eval fun i : Fin n ↦ (measurable_pi_apply i.castSucc).comp measurable_fst
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), stabMeasure_def]
  have hpre : (fun ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 ↦ trainPrefixN n ω.1) ⁻¹'
      Set.univ.pi s = Set.univ.pi (Fin.lastCases Set.univ s) ×ˢ Set.univ := by
    ext ⟨D, ξ⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, trainPrefixN_def,
      Set.mem_prod, and_true]
    exact ⟨fun h j ↦ Fin.lastCases (by simp) (fun i ↦ by simpa using h i) j,
      fun h i ↦ by simpa using h i.castSucc⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc, measure_univ, mul_one]
  simp [measure_univ]

private lemma alpha_nonneg_of_validDeter {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train : ℝ} (T : BlackBoxTest X Y B_train) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1) (hT : IsAssumpFreeValidDeter T n hn ε δ α) :
    0 ≤ α := by
  let A₁ : Algorithm X Y :=
    { run := fun m _ _ _ ↦ if m = n then 1 + |ε| else 0
      measurable_run := fun m ↦ by split_ifs <;> exact measurable_const }
  have hinstab : instabilityProb A₁ P hn ε = 1 := by
    have huniv : {ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 | ε < predDiff A₁ hn ω} =
        Set.univ := by
      ext ⟨D, ξ⟩; have hne : n - 1 ≠ n := by omega
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, predDiff_def, A₁, ↓reduceIte, hne,
        sub_zero, abs_of_pos (by positivity : 0 < 1 + |ε|)]; linarith [le_abs_self ε]
    rw [instabilityProb_def, huniv, probReal_univ]
  have hnot_stab : ¬ IsAlgStable A₁ P hn ε δ := by
    rw [isAlgStable_iff, not_and_or, not_le, hinstab]; exact Or.inr hδ
  exact (testPower_nonneg T A₁ P 0 0).trans (hT P A₁ (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    hnot_stab 0 0)

private lemma measurableSet_forall_queryAt_data {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {B_train : ℝ} (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (pred : (m : ℕ) → (Fin m → X × Y) → Prop)
    (hpred : ∀ m : ℕ, MeasurableSet {D : Fin m → X × Y | pred m D}) :
    MeasurableSet {ω : TestSample X Y N_ℓ N_u |
      ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) → pred D.1 D.2} := by
  classical
  let gData : LabeledDataset X Y → Bool := fun d ↦ decide (pred d.1 d.2)
  have hgData : Measurable gData :=
    Measurable.of_comap_le <| le_iInf fun m ↦ by
      rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
      refine (measurable_to_bool ?_).comap_le
      have hpre : (gData ∘ Sigma.mk m) ⁻¹' {true} = {D | pred m D} := by ext D; simp [gData]
      exact hpre ▸ hpred m
  let gOpt : Option (LabeledDataset X Y × Set.Icc (0 : ℝ) 1) → Bool :=
    fun o ↦ o.elim true (fun p ↦ gData p.1)
  have hgOpt : Measurable gOpt := Option.measurable_elim true (hgData.comp measurable_fst)
  have heq : {ω : TestSample X Y N_ℓ N_u |
        ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) → pred D.1 D.2} =
      ⋂ r : ℕ, ({ω | T.roundCount A ω ≤ r} ∪
        ((fun ω ↦ gOpt (T.queryAt A r ω)) ⁻¹' {true})) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine ⟨fun h r ↦ ?_, fun h r hr D ξ hq ↦ ?_⟩
    · by_cases hr : r < T.roundCount A ω
      · obtain ⟨D, ξ, hq⟩ := T.queryAt_eq_some_of_lt_roundCount A ω hr
        exact Or.inr (by rw [hq]; simpa [gOpt, gData] using h r hr D ξ hq)
      · exact Or.inl (not_lt.mp hr)
    · rcases h r with hle | hg
      · omega
      · rw [hq] at hg; simpa [gOpt, gData] using hg
  rw [heq]
  exact MeasurableSet.iInter fun r ↦ ((T.measurable_roundCount' A) measurableSet_Iic).union
    ((hgOpt.comp (T.measurable_queryAt' A r)) (measurableSet_singleton true))

private lemma weighted_indicator_measureReal_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    (F : Finset ι) {E : ι → Set Ω} (hE : ∀ i ∈ F, MeasurableSet (E i))
    {w : ι → ℝ} (hw : ∀ i ∈ F, 0 ≤ w i) {c : ℝ}
    (hpt : ∀ ω ∈ A, c ≤ ∑ i ∈ F, (E i).indicator (fun _ ↦ w i) ω) :
    c * μ.real A ≤ ∑ i ∈ F, w i * μ.real (E i) := by
  classical
  have hR : Integrable (fun ω ↦ ∑ i ∈ F, (E i).indicator (fun _ ↦ w i) ω) μ ∧
      (∫ ω, (∑ i ∈ F, (E i).indicator (fun _ ↦ w i) ω) ∂μ) = ∑ i ∈ F, w i * μ.real (E i) := by
    revert hE hw
    refine Finset.induction_on F (fun _ _ ↦ ⟨integrable_zero _ _ _, by simp⟩)
      fun a s ha ih hEs hws ↦ ?_
    obtain ⟨h_int, h_eq⟩ := ih (fun i hi ↦ hEs i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hws i (Finset.mem_insert_of_mem hi))
    have ha_m : MeasurableSet (E a) := hEs a (Finset.mem_insert_self a s)
    have ha_int : Integrable ((E a).indicator fun _ ↦ w a) μ :=
      (integrable_const (w a)).indicator ha_m
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add h_int, by
      rw [integral_add ha_int h_int, integral_indicator_const _ ha_m, smul_eq_mul, mul_comm, h_eq]⟩
  have hle : ∀ ω, A.indicator (fun _ ↦ c) ω ≤ ∑ i ∈ F, (E i).indicator (fun _ ↦ w i) ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; exact hpt ω hω
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg fun i hi ↦ Set.indicator_nonneg (fun _ _ ↦ hw i hi) ω
  have hint := integral_mono ((integrable_const c).indicator hA) hR.1 hle
  rwa [integral_indicator_const _ hA, smul_eq_mul, mul_comm, hR.2] at hint

private lemma nonempty_of_isProbabilityMeasure {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] : Nonempty Z := by
  by_contra h; rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set Z), measure_empty] at h1; exact zero_ne_one h1

end DeterministicHelpers

/-! ### 2. Computational Power Upper Bound for Deterministic Algorithms -/
section DeterministicComputationalBound

/-- Computational power upper bound for deterministic algorithms under a uniform point-mass bound
$\gamma \in [0, 1/5)$: there exists a constant $C > 0$ depending only on $\gamma$ such that for
every countably separated product space $\mathcal{X} \times \mathcal{Y}$, probability measure $P$
with $\sup_z P(\{z\}) \le \gamma$, sample size $n \ge 1$ with $\delta + 1 / n < 1$, budget
$B_{\mathrm{train}} \ge 0$, deterministic $(\epsilon, \delta)$-stable algorithm $\mathcal{A}$, and
deterministically valid test $\hat{T}$ at level $\alpha$,
$\mathbb{P}_P\{\hat{T} = 1\} \le
  (\alpha + C / n) ((1 - \delta^*_\epsilon) / (1 - \delta - 1 / n))^{B_{\mathrm{train}} / n}$. -/
theorem thm_limits_evaluate_deter_comp_of_atom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
        [MeasurableSpace.CountablySeparated (X × Y)] (P : Measure (X × Y)) [IsProbabilityMeasure P],
        (∀ z : X × Y, P.real {z} ≤ γ) →
        ∀ {n : ℕ} (hn : 1 ≤ n) {B_train : ℝ}, 0 ≤ B_train → ∀ (T : BlackBoxTest X Y B_train)
          {A : Algorithm X Y}, A.IsDeterministic → ∀ {ε δ α : ℝ},
          δ + 1 / (n : ℝ) < 1 → IsAlgStable A P hn ε δ →
          IsAssumpFreeValidDeter T n hn ε δ α → ∀ (N_ℓ N_u : ℕ),
          testPower T A P N_ℓ N_u ≤
            (α + C / (n : ℝ)) *
              ((1 - instabilityProb A P hn ε) / (1 - δ - 1 / (n : ℝ))) ^ (B_train / (n : ℝ)) := by
  have hγ6 : γ < 1 / ((6 : ℝ) - 1) := by norm_num; exact hγ
  obtain ⟨C6, hC6_pos, hdata⟩ := lem_data_counts (M := 6) (by omega) hγ0 hγ6
  refine ⟨C6 ^ 2, sq_pos_of_pos hC6_pos,
    fun {X Y} _ _ _ P _ hP {n} hn {B_train} hB T {A} hdet {ε δ α} hδn hstab hT N_ℓ N_u ↦ ?_⟩
  classical
  obtain ⟨C_part, hC_meas, hC_disj, hC_union, hC_bound⟩ := hdata P hP
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n_pos : 0 < 1 / (n : ℝ) := div_pos one_pos hn_pos
  let δ_star := instabilityProb A P hn ε
  have hδ_star_le : δ_star ≤ δ := (isAlgStable_iff A P hn ε δ).mp hstab |>.2
  have hAsym : A.IsSymmetric := (isAlgStable_iff A P hn ε δ).mp hstab |>.1
  have h1_sub_star_pos : 0 < 1 - δ_star := by linarith
  have h1_sub_δn_pos : 0 < 1 - δ - 1 / (n : ℝ) := by linarith
  let p : HistIndex n 6 → ℝ := fun i ↦ (stabMeasure P n).real
    {ω | predDiff A hn ω ≤ ε ∧ histIndexOf hC_disj hC_union (trainPrefixN n ω.1) = i}
  have hp_nn : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  let B_inf : ℝ := C6 / (n : ℝ) ^ ((5 : ℝ) / 2)
  have hB_inf_pos : 0 < B_inf := div_pos hC6_pos (Real.rpow_pos_of_pos hn_pos _)
  have hp_le : ∀ i, p i ≤ B_inf := fun i ↦ by
    have hsub : {ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 |
          predDiff A hn ω ≤ ε ∧ histIndexOf hC_disj hC_union (trainPrefixN n ω.1) = i} ⊆
        (fun ω ↦ trainPrefixN n ω.1) ⁻¹' {D | dataCountVec C_part D = fun m ↦ (i.1 m : ℕ)} :=
      fun ω hω ↦ (histIndexOf_eq_iff hC_disj hC_union _ i).mp hω.2
    have hproj_meas : Measurable
        (fun ω : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 ↦ trainPrefixN n ω.1) :=
      Measurable.of_eval fun j : Fin n ↦ (measurable_pi_apply j.castSucc).comp measurable_fst
    have hmeas_k : MeasurableSet
        {D : Fin n → X × Y | dataCountVec C_part D = fun m ↦ (i.1 m : ℕ)} :=
      (measurable_dataCountVec hC_meas hC_disj hC_union) (measurableSet_singleton _)
    have hmap_eq : (stabMeasure P n).real
        ((fun ω ↦ trainPrefixN n ω.1) ⁻¹' {D | dataCountVec C_part D = fun m ↦ (i.1 m : ℕ)}) =
        (Measure.pi (fun _ : Fin n ↦ P)).real
          {D | dataCountVec C_part D = fun m ↦ (i.1 m : ℕ)} := by
      rw [Measure.real_def, ← Measure.map_apply hproj_meas hmeas_k,
        stabMeasure_map_trainPrefixN P n, Measure.real_def]
    refine (measureReal_mono hsub).trans (hmap_eq.trans_le ?_)
    have hb := hC_bound hn (fun m ↦ (i.1 m : ℕ)); norm_num at hb; exact hb
  have hp_sum : ∑ i : HistIndex n 6, p i = 1 - δ_star := by
    have h0 := one_sub_instabilityProb_histOverrideAlg A P hn ε hC_meas hC_disj hC_union
      (fun _ ↦ false)
    simp only [Bool.false_eq_true, ↓reduceIte, histOverrideAlg_false] at h0
    exact h0.symm
  have hS2_le : ∑ i : HistIndex n 6, (p i) ^ 2 ≤ B_inf := by
    have h1 : ∑ i : HistIndex n 6, (p i) ^ 2 ≤ ∑ i : HistIndex n 6, B_inf * p i :=
      Finset.sum_le_sum fun i _ ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (hp_le i) (hp_nn i)
    rw [← Finset.mul_sum, hp_sum] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (sub_le_self 1 (instabilityProb_nonneg A P hn ε))
      hB_inf_pos.le).trans_eq (mul_one _))
  have hS2_pos : 0 < ∑ i : HistIndex n 6, (p i) ^ 2 := by
    by_contra hnot
    have hzero : ∀ i : HistIndex n 6, p i = 0 := fun i ↦
      sq_eq_zero_iff.mp (le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (p j)) (Finset.mem_univ i)).trans
          (not_lt.mp hnot)) (sq_nonneg _))
    have hsum0 : ∑ i : HistIndex n 6, p i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
    linarith
  let ρ_val : ℝ := (δ - δ_star + 1 / (n : ℝ)) / (1 - δ_star)
  have hρ_pos : 0 < ρ_val := div_pos (by linarith) h1_sub_star_pos
  have hρ_lt1 : ρ_val < 1 := (div_lt_one h1_sub_star_pos).mpr (by linarith)
  let ρ : unitInterval := ⟨ρ_val, ⟨hρ_pos.le, hρ_lt1.le⟩⟩
  have h1_sub_ρ : 1 - (ρ : ℝ) = (1 - δ - 1 / (n : ℝ)) / (1 - δ_star) := by
    change 1 - ρ_val = _; dsimp only [ρ_val]; field_simp [h1_sub_star_pos.ne']; ring
  have h1_sub_ρ_pos : 0 < 1 - (ρ : ℝ) := h1_sub_ρ.symm ▸ div_pos h1_sub_δn_pos h1_sub_star_pos
  let QSpace := HistIndex n 6 → Bool
  let μ_q : Measure QSpace :=
    Measure.pi (fun _ : HistIndex n 6 ↦ ProbabilityTheory.bernoulliMeasure true false ρ)
  let μ_P := testMeasure P N_ℓ N_u
  let A_out : Set (TestSample X Y N_ℓ N_u) := {ω | T.output A ω = true}
  have hA_out_meas : MeasurableSet A_out := (T.measurable_output' A) (measurableSet_singleton true)
  let E_q : QSpace → Set (TestSample X Y N_ℓ N_u) := fun q ↦
    A_out ∩ {ω | ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
      ∀ h : D.1 = n, q (histIndexOf hC_disj hC_union (h ▸ D.2)) = false}
  have hEq_meas : ∀ q : QSpace, MeasurableSet (E_q q) := fun q ↦ by
    refine hA_out_meas.inter (measurableSet_forall_queryAt_data T A
      (fun m D ↦ ∀ h : m = n, q (histIndexOf hC_disj hC_union (h ▸ D)) = false) fun m ↦ ?_)
    by_cases hmn : m = n
    · subst hmn
      have heq : {D : Fin m → X × Y |
            ∀ h : m = m, q (histIndexOf hC_disj hC_union (h ▸ D)) = false} =
          (fun D ↦ q (histIndexOf hC_disj hC_union D)) ⁻¹' {false} := by ext D; simp
      exact heq ▸ (Measurable.of_discrete.comp (measurable_histIndexOf hC_meas hC_disj hC_union))
        (measurableSet_singleton false)
    · have heq : {D : Fin m → X × Y |
            ∀ h : m = n, q (histIndexOf hC_disj hC_union (h ▸ D)) = false} = Set.univ := by
        ext D; simp [hmn]
      exact heq ▸ MeasurableSet.univ
  have hq_upper : ∀ q : QSpace, μ_P.real (E_q q) ≤
      α + {q' : QSpace | 1 - δ ≤ ∑ i : HistIndex n 6, (if q' i then 0 else p i)}.indicator
        (fun _ ↦ (1 : ℝ)) q := fun q ↦ by
    let A'_q := histOverrideAlg A ε n hC_meas hC_disj hC_union q
    have hle_pow : μ_P.real (E_q q) ≤ testPower T A'_q P N_ℓ N_u := by
      rw [testPower_def]
      refine measureReal_mono fun ω ⟨hout, havoid⟩ ↦ ?_
      have hcongr := (T.output_congr_of_agree (A := A) (A' := A'_q) (ω := ω) fun r hr D ξ hq _ ↦ by
        funext x
        exact histOverrideAlg_run_of_ne_true A ε n hC_meas hC_disj hC_union q
          (havoid r hr D ξ hq) ξ x).2.2
      simp only [A_out, Set.mem_ofPred_eq] at hout ⊢
      exact hcongr.trans hout
    by_cases hge : 1 - δ ≤ ∑ i : HistIndex n 6, (if q i then 0 else p i)
    · rw [Set.indicator_of_mem hge]
      have hα_nn := alpha_nonneg_of_validDeter T P hn (by linarith) hT
      exact hle_pow.trans ((testPower_le_one T A'_q P N_ℓ N_u).trans (by linarith))
    · rw [Set.indicator_of_notMem hge, add_zero]
      push Not at hge
      have hnot_stab : ¬ IsAlgStable A'_q P hn ε δ := by
        rw [isAlgStable_iff, not_and_or, not_le]
        have h1 := one_sub_instabilityProb_histOverrideAlg A P hn ε hC_meas hC_disj hC_union q
        exact Or.inr (by linarith)
      exact hle_pow.trans (hT P A'_q
        (histOverrideAlg_isSymmetric hAsym ε n hC_meas hC_disj hC_union q)
        (histOverrideAlg_isDeterministic hdet ε n hC_meas hC_disj hC_union q) hnot_stab N_ℓ N_u)
  have hμq_decomp : ∀ U : Set QSpace,
      μ_q.real U = ∑ q : QSpace, U.indicator (fun _ ↦ μ_q.real {q}) q := fun U ↦ by
    have hU : U = ⋃ q ∈ Finset.univ.filter (fun q : QSpace ↦ q ∈ U), ({q} : Set QSpace) := by
      ext q; simp
    conv_lhs => rw [hU]
    rw [Measure.real_def,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ MeasurableSet.of_discrete),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ_q _), Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hqU : q ∈ U <;> simp [hqU, Measure.real_def]
  have hsum_upper : ∑ q : QSpace, μ_q.real {q} * μ_P.real (E_q q) ≤
      α + μ_q.real {q : QSpace | 1 - δ ≤ ∑ i : HistIndex n 6, (if q i then 0 else p i)} := by
    let TailSet : Set QSpace := {q | 1 - δ ≤ ∑ i : HistIndex n 6, (if q i then 0 else p i)}
    refine (Finset.sum_le_sum fun q _ ↦
      mul_le_mul_of_nonneg_left (hq_upper q) measureReal_nonneg).trans_eq ?_
    have hdist : (∑ q : QSpace, μ_q.real {q} * (α + TailSet.indicator (fun _ ↦ (1 : ℝ)) q)) =
        (∑ q : QSpace, μ_q.real {q}) * α +
          ∑ q : QSpace, TailSet.indicator (fun _ ↦ μ_q.real {q}) q := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hqT : q ∈ TailSet <;> simp [hqT, mul_add]
    have huniv : ∑ q : QSpace, μ_q.real {q} = 1 := by
      have h1 := (hμq_decomp Set.univ).symm
      rw [probReal_univ] at h1
      simp only [Set.indicator_univ] at h1
      exact h1
    rw [hdist, huniv, one_mul, ← hμq_decomp]
  have hsum_lower : (1 - (ρ : ℝ)) ^ (B_train / (n : ℝ)) * testPower T A P N_ℓ N_u ≤
      ∑ q : QSpace, μ_q.real {q} * μ_P.real (E_q q) := by
    rw [testPower_def]
    refine weighted_indicator_measureReal_le μ_P hA_out_meas Finset.univ
      (fun q _ ↦ hEq_meas q) (fun _ _ ↦ measureReal_nonneg) fun ω hω ↦ ?_
    let optHist : ℕ → Finset (HistIndex n 6) := fun r ↦ match T.queryAt A r ω with
      | some (D, _) => if h : D.1 = n then {histIndexOf hC_disj hC_union (h ▸ D.2)} else ∅
      | none => ∅
    let S_ω : Finset (HistIndex n 6) := (Finset.range (T.roundCount A ω)).biUnion optHist
    have havoid_iff : ∀ q : QSpace, ω ∈ E_q q ↔ ∀ i ∈ S_ω, q i = false := fun q ↦ by
      simp only [E_q, Set.mem_inter_iff, hω, true_and, Set.mem_ofPred_eq, S_ω,
        Finset.mem_biUnion, Finset.mem_range]
      refine ⟨fun h i ⟨r, hr, hi⟩ ↦ ?_,
        fun h r hr D ξ hq hmn ↦ h _ ⟨r, hr, by simp [optHist, hq, hmn]⟩⟩
      dsimp only [optHist] at hi
      cases hq : T.queryAt A r ω with
      | none => simp [hq] at hi
      | some p_q =>
        rcases p_q with ⟨D, ξ⟩; simp only [hq] at hi; split_ifs at hi with hmn
        · exact Finset.mem_singleton.mp hi ▸ h r hr D ξ hq hmn
        · simp at hi
    have hcard_le : (S_ω.card : ℝ) ≤ B_train / (n : ℝ) := by
      have hbi : (S_ω.card : ℝ) ≤
          ∑ r ∈ Finset.range (T.roundCount A ω), ((optHist r).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h1 : (S_ω.card : ℝ) * (n : ℝ) ≤ ∑ r ∈ Finset.range (T.roundCount A ω),
          (match T.queryAt A r ω with | some (D, _) => (D.1 : ℝ) | none => 0) := by
        refine (mul_le_mul_of_nonneg_right hbi hn_pos.le).trans ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r _ ↦ ?_
        dsimp only [optHist]; cases T.queryAt A r ω with
        | none => simp
        | some p_q =>
          rcases p_q with ⟨D, ξ⟩; dsimp only; split_ifs with hmn
          · simp [hmn]
          · simp [Nat.cast_nonneg D.1]
      exact (le_div_iff₀ hn_pos).mpr
        (h1.trans (T.sum_query_size_le_budget hB A ω _ (fun _ hr ↦ Finset.mem_range.mp hr)))
    have hcongr : (∑ q : QSpace, (E_q q).indicator (fun _ ↦ μ_q.real {q}) ω) =
        ∑ q : QSpace, {q' : QSpace | ∀ i ∈ S_ω, q' i = false}.indicator (fun _ ↦ μ_q.real {q}) q :=
      Finset.sum_congr rfl fun q _ ↦ by
        by_cases hqE : ω ∈ E_q q
        · rw [Set.indicator_of_mem hqE, Set.indicator_of_mem ((havoid_iff q).mp hqE)]
        · rw [Set.indicator_of_notMem hqE, Set.indicator_of_notMem (mt (havoid_iff q).mpr hqE)]
    rw [hcongr, ← hμq_decomp, measureReal_pi_bernoulli_false ρ S_ω, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h1_sub_ρ_pos (by linarith [hρ_pos]) hcard_le
  have htail : μ_q.real {q : QSpace | 1 - δ ≤ ∑ i : HistIndex n 6, (if q i then 0 else p i)} ≤
      C6 ^ 2 / (n : ℝ) := by
    have hmean_eq : (1 - (ρ : ℝ)) * (∑ i : HistIndex n 6, p i) + 1 / (n : ℝ) = 1 - δ := by
      rw [hp_sum, h1_sub_ρ, div_mul_cancel₀ _ h1_sub_star_pos.ne']; ring
    rw [← hmean_eq]
    refine (hoeffding_bernoulli_weighted_sum ρ hp_nn h1n_pos.le).trans ?_
    rw [show -2 * (1 / (n : ℝ)) ^ 2 / (∑ i : HistIndex n 6, (p i) ^ 2) =
      -2 / ((n : ℝ) ^ 2 * ∑ i : HistIndex n 6, (p i) ^ 2) by field_simp [hn_pos.ne', hS2_pos.ne']]
    exact exp_neg_two_div_sq_mul_le hC6_pos hn hS2_pos hS2_le
  have hcomb := hsum_lower.trans (hsum_upper.trans (add_le_add le_rfl htail))
  have hrpow_pos : 0 < (1 - (ρ : ℝ)) ^ (B_train / (n : ℝ)) := Real.rpow_pos_of_pos h1_sub_ρ_pos _
  have hinv_eq : ((1 - (ρ : ℝ)) ^ (B_train / (n : ℝ)))⁻¹ =
      ((1 - δ_star) / (1 - δ - 1 / (n : ℝ))) ^ (B_train / (n : ℝ)) := by
    rw [← Real.inv_rpow h1_sub_ρ_pos.le, h1_sub_ρ, inv_div]
  calc testPower T A P N_ℓ N_u
      ≤ (α + C6 ^ 2 / (n : ℝ)) / (1 - (ρ : ℝ)) ^ (B_train / (n : ℝ)) :=
        (le_div_iff₀ hrpow_pos).mpr (by linarith)
    _ = (α + C6 ^ 2 / (n : ℝ)) *
          ((1 - δ_star) / (1 - δ - 1 / (n : ℝ))) ^ (B_train / (n : ℝ)) := by
        rw [div_eq_mul_inv, hinv_eq]

/-- Computational power upper bound for deterministic algorithms for a fixed probability measure
$P$ satisfying $\sup_{z \in \mathcal{X} \times \mathcal{Y}} P(\{z\}) < 1 / 5$. -/
theorem thm_limits_evaluate_deter_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated (X × Y)] (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (hP : (⨆ z : X × Y, P.real {z}) < 1 / 5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} (hn : 1 ≤ n) {B_train : ℝ}, 0 ≤ B_train → ∀ (T : BlackBoxTest X Y B_train)
        {A : Algorithm X Y}, A.IsDeterministic → ∀ {ε δ α : ℝ},
        δ + 1 / (n : ℝ) < 1 → IsAlgStable A P hn ε δ →
        IsAssumpFreeValidDeter T n hn ε δ α → ∀ (N_ℓ N_u : ℕ),
        testPower T A P N_ℓ N_u ≤
          (α + C / (n : ℝ)) *
            ((1 - instabilityProb A P hn ε) / (1 - δ - 1 / (n : ℝ))) ^ (B_train / (n : ℝ)) := by
  have ⟨z₀⟩ := nonempty_of_isProbabilityMeasure P
  have hbdd : BddAbove (Set.range fun z : X × Y ↦ P.real {z}) :=
    ⟨1, by rintro _ ⟨z, rfl⟩; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hle : ∀ z : X × Y, P.real {z} ≤ ⨆ w : X × Y, P.real {w} := fun z ↦ le_ciSup hbdd z
  obtain ⟨C, hC_pos, hbound⟩ :=
    thm_limits_evaluate_deter_comp_of_atom_le (measureReal_nonneg.trans (hle z₀)) hP
  exact ⟨C, hC_pos, fun {n} hn {B_train} hB T {A} hdet {ε δ α} hδn hstab hT N_ℓ N_u ↦
    hbound P hle hn hB T hdet hδn hstab hT N_ℓ N_u⟩

end DeterministicComputationalBound

/-! ### 3. Statistical Power Upper Bounds and Unified Deterministic Impossibility Theorem -/

section DeterministicStatisticalAndMain

private lemma pigeonhole_coord_power_bound {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    {B_train : ℝ} (hB : 0 ≤ B_train) (T : BlackBoxTest X Y B_train) (A : Algorithm X Y)
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {N_ℓ N_u : ℕ}
    (proj : X × Y → S) (hproj : Measurable proj) {U : ℝ} (hcard : cardRatio B_train S < 1)
    (havoid_le : ∀ s : S,
      (testMeasure P N_ℓ N_u).real ({ω | T.output A ω = true} ∩
        {ω | ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
          ∀ i : Fin D.1, proj (D.2 i) ≠ s}) ≤ U) :
    testPower T A P N_ℓ N_u ≤ U / (1 - cardRatio B_train S) := by
  classical
  let μ_P := testMeasure P N_ℓ N_u
  let A_out : Set (TestSample X Y N_ℓ N_u) := {ω | T.output A ω = true}
  have hA_out_meas : MeasurableSet A_out := (T.measurable_output' A) (measurableSet_singleton true)
  let E : S → Set (TestSample X Y N_ℓ N_u) := fun s ↦ A_out ∩
    {ω | ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) → ∀ i, proj (D.2 i) ≠ s}
  have hE_meas : ∀ s : S, MeasurableSet (E s) := fun s ↦ by
    refine hA_out_meas.inter (measurableSet_forall_queryAt_data T A
      (fun m D ↦ ∀ i : Fin m, proj (D i) ≠ s) fun m ↦ ?_)
    have heq : {D : Fin m → X × Y | ∀ i : Fin m, proj (D i) ≠ s} =
        ⋂ i : Fin m, (proj ∘ fun D : Fin m → X × Y ↦ D i) ⁻¹' ({s}ᶜ : Set S) := by ext D; simp
    exact heq ▸ MeasurableSet.iInter fun i ↦
      (hproj.comp (measurable_pi_apply i)) (measurableSet_singleton s).compl
  have hfinset_bound : ∀ F : Finset S, B_train < (F.card : ℝ) →
      testPower T A P N_ℓ N_u ≤ U / (1 - B_train / (F.card : ℝ)) := fun F hF ↦ by
    have hF_pos : (0 : ℝ) < (F.card : ℝ) := lt_of_le_of_lt hB hF
    have hdiff_pos : 0 < (F.card : ℝ) - B_train := sub_pos.mpr hF
    have hlow : ((F.card : ℝ) - B_train) * μ_P.real A_out ≤ ∑ s ∈ F, (1 : ℝ) * μ_P.real (E s) := by
      refine weighted_indicator_measureReal_le μ_P hA_out_meas F (fun s _ ↦ hE_meas s)
        (fun _ _ ↦ zero_le_one) fun ω hω ↦ ?_
      let hitRound : ℕ → Finset S := fun r ↦ match T.queryAt A r ω with
        | some (D, _) => Finset.univ.image (fun i : Fin D.1 ↦ proj (D.2 i))
        | none => ∅
      let H_ω : Finset S := (Finset.range (T.roundCount A ω)).biUnion hitRound
      have hH_card : (H_ω.card : ℝ) ≤ B_train := by
        have h1 : (H_ω.card : ℝ) ≤
            ∑ r ∈ Finset.range (T.roundCount A ω), ((hitRound r).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have h2 : ∑ r ∈ Finset.range (T.roundCount A ω), ((hitRound r).card : ℝ) ≤
            ∑ r ∈ Finset.range (T.roundCount A ω),
              (match T.queryAt A r ω with | some (D, _) => (D.1 : ℝ) | none => 0) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          dsimp only [hitRound]; cases T.queryAt A r ω with
          | none => simp
          | some p_q =>
            rcases p_q with ⟨D, ξ⟩; dsimp only
            exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_fin D.1)
        exact h1.trans (h2.trans
          (T.sum_query_size_le_budget hB A ω _ (fun _ hr ↦ Finset.mem_range.mp hr)))
      have hsdiff_sub : F \ H_ω ⊆ F.filter (fun s ↦ ω ∈ E s) := fun s hs ↦ by
        rw [Finset.mem_sdiff] at hs
        refine Finset.mem_filter.mpr ⟨hs.1, hω, fun r hr D ξ hq i hps ↦ hs.2 ?_⟩
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, by
          simp only [hitRound, hq, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨i, hps⟩⟩
      have hadd : F.card ≤ (F \ H_ω).card + H_ω.card := by
        rw [← Finset.card_sdiff_add_card_inter F H_ω]
        exact Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
      have hadd_r : (F.card : ℝ) ≤ ((F \ H_ω).card : ℝ) + (H_ω.card : ℝ) := by exact_mod_cast hadd
      have hsub_r : ((F \ H_ω).card : ℝ) ≤ ((F.filter fun s ↦ ω ∈ E s).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsdiff_sub
      have hcard_ge : (F.card : ℝ) - B_train ≤ ((F.filter fun s ↦ ω ∈ E s).card : ℝ) := by linarith
      rw [Finset.card_filter, Nat.cast_sum] at hcard_ge
      exact hcard_ge.trans_eq (Finset.sum_congr rfl fun s _ ↦ by
        by_cases hsE : ω ∈ E s <;> simp [hsE])
    have hmul : ((F.card : ℝ) - B_train) * testPower T A P N_ℓ N_u ≤ (F.card : ℝ) * U := by
      rw [testPower_def]
      refine hlow.trans ((Finset.sum_le_sum fun s _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
      simpa only [one_mul] using havoid_le s
    calc testPower T A P N_ℓ N_u
        ≤ ((F.card : ℝ) * U) / ((F.card : ℝ) - B_train) := (le_div_iff₀ hdiff_pos).mpr (by linarith)
      _ = U / (1 - B_train / (F.card : ℝ)) := by field_simp [hF_pos.ne', hdiff_pos.ne']
  by_cases hfin : Finite S
  · let _ := Fintype.ofFinite S
    rw [cardRatio_of_finite] at hcard ⊢
    have hcard_pos : (0 : ℝ) < (Nat.card S : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hlt : B_train < ((Finset.univ : Finset S).card : ℝ) := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact (div_lt_one hcard_pos).mp hcard
    simpa [Finset.card_univ, ← Nat.card_eq_fintype_card] using hfinset_bound Finset.univ hlt
  · have hinf : Infinite S := not_finite_iff_infinite.mp hfin
    rw [cardRatio_of_infinite, sub_zero, div_one]
    let seq : ℕ → ℝ := fun k ↦ U / (1 - B_train / (((k + ⌊B_train⌋₊ + 1 : ℕ) : ℝ)))
    have hbound_k : ∀ k : ℕ, testPower T A P N_ℓ N_u ≤ seq k := fun k ↦ by
      obtain ⟨F, hF_card⟩ := Infinite.exists_subset_card_eq S (k + ⌊B_train⌋₊ + 1)
      have hgt : B_train < (F.card : ℝ) := by
        rw [hF_card]; push_cast
        linarith [Nat.lt_floor_add_one B_train, Nat.cast_nonneg (α := ℝ) k]
      simpa [seq, hF_card] using hfinset_bound F hgt
    have htend : Filter.Tendsto seq Filter.atTop (nhds U) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Filter.Tendsto (fun k : ℕ ↦ 1 / (((k + ⌊B_train⌋₊ + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds 0) :=
        ((Filter.tendsto_add_atTop_iff_nat ⌊B_train⌋₊).mpr h1).congr fun k ↦ by push_cast; rfl
      have h3 : Filter.Tendsto (fun k : ℕ ↦ 1 - B_train * (1 / (((k + ⌊B_train⌋₊ + 1 : ℕ) : ℝ))))
          Filter.atTop (nhds (1 - B_train * 0)) := tendsto_const_nhds.sub (h2.const_mul B_train)
      have hdiv : Filter.Tendsto
          (fun k : ℕ ↦ U / (1 - B_train * (1 / (((k + ⌊B_train⌋₊ + 1 : ℕ) : ℝ)))))
          Filter.atTop (nhds (U / (1 - B_train * 0))) := tendsto_const_nhds.div h3 (by norm_num)
      rw [mul_zero, sub_zero, div_one] at hdiv
      exact hdiv.congr fun k ↦ by simp only [seq, div_eq_mul_inv, one_mul]
    exact ge_of_tendsto' htend hbound_k

/-- Response-space statistical power upper bound for deterministic algorithms when
$B_{\mathrm{train}} / |\mathcal{Y}| < 1$. -/
theorem thm_limits_evaluate_deter_stat_Y {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {B_train : ℝ} (hB : 0 ≤ B_train) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} (hdet : A.IsDeterministic) {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1) (hcardY : cardRatio B_train Y < 1)
    (hstab : IsAlgStable A P hn ε δ) (hT : IsAssumpFreeValidDeter T n hn ε δ α) (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)) /
        (1 - cardRatio B_train Y) := by
  have ⟨⟨_, y₀⟩⟩ := nonempty_of_isProbabilityMeasure P
  have : Nonempty Y := ⟨y₀⟩
  refine pigeonhole_coord_power_bound hB T A P Prod.snd measurable_snd hcardY fun y ↦ ?_
  have hY := lem_Y_deter T hdet hn hδ hstab hT (N_ℓ := N_ℓ) (N_u := N_u) y
  rwa [show {ω | T.output A ω = true ∧ eventAvoidY T A ω y} = {ω | T.output A ω = true} ∩
    {ω | ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) → ∀ i, (D.2 i).2 ≠ y} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, eventAvoidY_iff]] at hY

/-- Feature-space statistical power upper bound for deterministic algorithms when
$\delta + 1 / n < 1$ and $B_{\mathrm{train}} / |\mathcal{X}| < 1$. -/
theorem thm_limits_evaluate_deter_stat_X {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {B_train : ℝ} (hB : 0 ≤ B_train) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} (hdet : A.IsDeterministic) {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδn : δ + 1 / (n : ℝ) < 1)
    (hcardX : cardRatio B_train X < 1) (hstab : IsAlgStable A P hn ε δ)
    (hT : IsAssumpFreeValidDeter T n hn ε δ α) (N_ℓ N_u : ℕ) :
    testPower T A P N_ℓ N_u ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - (δ + 1 / (n : ℝ)))) ^
        (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) / (1 - cardRatio B_train X) := by
  have ⟨⟨x₀, _⟩⟩ := nonempty_of_isProbabilityMeasure P
  have : Nonempty X := ⟨x₀⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_lt1 : δ < 1 := by linarith [div_pos one_pos hn_pos]
  have hα_nn : 0 ≤ α := alpha_nonneg_of_validDeter T P hn hδ_lt1 hT
  have h1_sub_star_nn : 0 ≤ 1 - instabilityProb A P hn ε :=
    sub_nonneg.mpr (instabilityProb_le_one A P hn ε)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hδ_prod_le : δ * (1 + 1 / (Real.exp 1 * (n : ℝ))) ≤ δ + 1 / (n : ℝ) := by
    have h1 : 1 / (Real.exp 1 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hn_pos (le_mul_of_one_le_left hn_pos.le hexp_ge1)
    have h2 : δ * (1 / (Real.exp 1 * (n : ℝ))) ≤ 1 * (1 / (n : ℝ)) :=
      mul_le_mul hδ_lt1.le h1 (by positivity) zero_le_one
    linarith
  have hδ_prod_lt1 : δ * (1 + 1 / (Real.exp 1 * (n : ℝ))) < 1 := hδ_prod_le.trans_lt hδn
  refine pigeonhole_coord_power_bound hB T A P Prod.fst measurable_fst hcardX fun x ↦ ?_
  have hX := lem_X_deter T hdet hn hδ_prod_lt1 hstab hT (N_ℓ := N_ℓ) (N_u := N_u) x
  rw [show {ω | T.output A ω = true ∧ eventAvoidX T A ω x} = {ω | T.output A ω = true} ∩
    {ω | ∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) → ∀ i, (D.2 i).1 ≠ x} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, eventAvoidX_iff]] at hX
  exact hX.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (div_nonneg h1_sub_star_nn (sub_pos.mpr hδ_prod_lt1).le)
    (div_le_div_of_nonneg_left h1_sub_star_nn (sub_pos.mpr hδn) (by linarith))
    (by positivity)) hα_nn)

/-- Extended-real statistical power upper bound for deterministic algorithms combining the
response-space and feature-space limits across finite and infinite spaces. -/
theorem thm_limits_evaluate_deter_stat {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {B_train : ℝ} (hB : 0 ≤ B_train) (T : BlackBoxTest X Y B_train)
    {A : Algorithm X Y} (hdet : A.IsDeterministic) {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1) (hα : 0 < α)
    (hstab : IsAlgStable A P hn ε δ) (hT : IsAssumpFreeValidDeter T n hn ε δ α) (N_ℓ N_u : ℕ) :
    ENNReal.ofReal (testPower T A P N_ℓ N_u) ≤
      ENNReal.ofReal α * min
        ((ennrealDivOrTop (1 - instabilityProb A P hn ε) (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)) /
          ENNReal.ofReal (1 - min (cardRatio B_train Y) 1))
        ((ennrealDivOrTop (1 - instabilityProb A P hn ε) (1 - min (δ + 1 / (n : ℝ)) 1)) ^
            (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) /
          ENNReal.ofReal (1 - min (cardRatio B_train X) 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_star_le : instabilityProb A P hn ε ≤ δ := (isAlgStable_iff A P hn ε δ).mp hstab |>.2
  have h1_sub_δ_pos : 0 < 1 - δ := sub_pos.mpr hδ
  have h1_sub_star_pos : 0 < 1 - instabilityProb A P hn ε := by linarith
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα
  rw [mul_min_of_nonneg _ _ bot_le]
  refine le_min ?_ ?_
  · have hratio_pos := div_pos h1_sub_star_pos h1_sub_δ_pos
    rcases lt_or_ge (cardRatio B_train Y) 1 with hcardY | hcardY
    · rw [min_eq_left hcardY.le, ennrealDivOrTop_eq_ofReal_div h1_sub_δ_pos,
        ENNReal.ofReal_rpow_of_pos hratio_pos, ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hcardY),
        ← ENNReal.ofReal_mul hα.le, mul_div_assoc']
      exact ENNReal.ofReal_le_ofReal
        (thm_limits_evaluate_deter_stat_Y hB T hdet hn hδ hcardY hstab hT N_ℓ N_u)
    · have hnum_ne0 :
          (ennrealDivOrTop (1 - instabilityProb A P hn ε) (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)) ≠ 0 := by
        rw [ennrealDivOrTop_eq_ofReal_div h1_sub_δ_pos, ENNReal.ofReal_rpow_of_pos hratio_pos]
        exact ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hratio_pos _)
      rw [min_eq_right hcardY, sub_self, ENNReal.ofReal_zero, ENNReal.div_zero hnum_ne0,
        ENNReal.mul_top hα_ne0]; exact le_top
  · rcases lt_or_ge (δ + 1 / (n : ℝ)) 1 with hδn | hδn
    · have h1_sub_δn_pos : 0 < 1 - (δ + 1 / (n : ℝ)) := sub_pos.mpr hδn
      have hratio_pos := div_pos h1_sub_star_pos h1_sub_δn_pos
      rcases lt_or_ge (cardRatio B_train X) 1 with hcardX | hcardX
      · rw [min_eq_left hδn.le, min_eq_left hcardX.le, ennrealDivOrTop_eq_ofReal_div h1_sub_δn_pos,
          ENNReal.ofReal_rpow_of_pos hratio_pos, ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hcardX),
          ← ENNReal.ofReal_mul hα.le, mul_div_assoc']
        exact ENNReal.ofReal_le_ofReal
          (thm_limits_evaluate_deter_stat_X hB T hdet hn hδn hcardX hstab hT N_ℓ N_u)
      · have hnum_ne0 : (ennrealDivOrTop (1 - instabilityProb A P hn ε) (1 - (δ + 1 / (n : ℝ)))) ^
            (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) ≠ 0 := by
          rw [ennrealDivOrTop_eq_ofReal_div h1_sub_δn_pos, ENNReal.ofReal_rpow_of_pos hratio_pos]
          exact ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hratio_pos _)
        rw [min_eq_left hδn.le, min_eq_right hcardX, sub_self, ENNReal.ofReal_zero,
          ENNReal.div_zero hnum_ne0, ENNReal.mul_top hα_ne0]; exact le_top
    · rw [min_eq_right hδn, sub_self, ennrealDivOrTop_eq_top h1_sub_star_pos le_rfl]
      rcases Nat.eq_zero_or_pos (N_ℓ + N_u) with hsum0 | hsum_pos
      · obtain ⟨rfl, rfl⟩ : N_ℓ = 0 ∧ N_u = 0 := ⟨by omega, by omega⟩
        simp only [Nat.add_zero, Nat.cast_zero, zero_div, ENNReal.rpow_zero]
        rcases lt_or_ge (cardRatio B_train X) 1 with hcardX | hcardX
        · have ⟨⟨x₀, _⟩⟩ := nonempty_of_isProbabilityMeasure P
          have : Nonempty X := ⟨x₀⟩
          have hpig := pigeonhole_coord_power_bound (N_ℓ := 0) (N_u := 0)
            hB T A P Prod.fst measurable_fst hcardX fun x ↦ by
              have h0 := lem_X_at_zero_samples_deter T hdet hn hδ hstab hT x
              rwa [show {ω | T.output A ω = true ∧ eventAvoidX T A ω x} =
                {ω | T.output A ω = true} ∩ {ω | ∀ r < T.roundCount A ω, ∀ D ξ,
                  T.queryAt A r ω = some (D, ξ) → ∀ i, (D.2 i).1 ≠ x} by
                ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, eventAvoidX_iff]] at h0
          rw [min_eq_left hcardX.le, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hcardX), ← ENNReal.ofReal_mul hα.le,
            mul_one_div]
          exact ENNReal.ofReal_le_ofReal hpig
        · rw [min_eq_right hcardX, sub_self, ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero,
            ENNReal.mul_top hα_ne0]; exact le_top
      · rw [ENNReal.top_rpow_of_pos (div_pos (Nat.cast_pos.mpr hsum_pos) hn_pos),
          ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, ENNReal.mul_top hα_ne0]; exact le_top

/-- Unified computational and statistical impossibility theorem for black-box testing of
deterministic algorithmic stability:
1. Under $\sup_{z \in \mathcal{X} \times \mathcal{Y}} P(\{z\}) < 1 / 5$, there exists $C > 0$
   such that every deterministically valid black-box test $\hat{T}$ under budget
   $B_{\mathrm{train}}$ and every deterministic $(\epsilon, \delta)$-stable algorithm $\mathcal{A}$
   with $\delta + 1 / n < 1$ obey the computational power bound
   $(\alpha + C / n) ((1 - \delta^*_\epsilon) / (1 - \delta - 1 / n))^{B_{\mathrm{train}} / n}$.
2. Every deterministically valid black-box test $\hat{T}$ at level $\alpha > 0$ and deterministic
   $(\epsilon, \delta)$-stable algorithm $\mathcal{A}$ ($\delta < 1$) obey the response-space and
   feature-space statistical power bound. -/
theorem thm_limits_evaluate_deter {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated (X × Y)] (P : Measure (X × Y)) [IsProbabilityMeasure P] :
    ((⨆ z : X × Y, P.real {z}) < 1 / 5 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {n : ℕ} (hn : 1 ≤ n) {B_train : ℝ}, 0 ≤ B_train → ∀ (T : BlackBoxTest X Y B_train)
          {A : Algorithm X Y}, A.IsDeterministic → ∀ {ε δ α : ℝ},
          δ + 1 / (n : ℝ) < 1 → IsAlgStable A P hn ε δ →
          IsAssumpFreeValidDeter T n hn ε δ α → ∀ (N_ℓ N_u : ℕ),
          testPower T A P N_ℓ N_u ≤
            (α + C / (n : ℝ)) *
              ((1 - instabilityProb A P hn ε) / (1 - δ - 1 / (n : ℝ))) ^ (B_train / (n : ℝ))) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) {B_train : ℝ}, 0 ≤ B_train → ∀ (T : BlackBoxTest X Y B_train)
      {A : Algorithm X Y}, A.IsDeterministic → ∀ {ε δ α : ℝ}, δ < 1 → 0 < α →
      IsAlgStable A P hn ε δ → IsAssumpFreeValidDeter T n hn ε δ α → ∀ (N_ℓ N_u : ℕ),
      ENNReal.ofReal (testPower T A P N_ℓ N_u) ≤
        ENNReal.ofReal α * min
          ((ennrealDivOrTop (1 - instabilityProb A P hn ε) (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)) /
            ENNReal.ofReal (1 - min (cardRatio B_train Y) 1))
          ((ennrealDivOrTop (1 - instabilityProb A P hn ε) (1 - min (δ + 1 / (n : ℝ)) 1)) ^
              (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) /
            ENNReal.ofReal (1 - min (cardRatio B_train X) 1))) := by
  have ⟨⟨x₀, y₀⟩⟩ := nonempty_of_isProbabilityMeasure P
  have : MeasurableSingletonClass (X × Y) :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  have : MeasurableSingletonClass X := ⟨fun x ↦ by
    have hpre : (fun x' : X ↦ (x', y₀)) ⁻¹' {(x, y₀)} = {x} := by ext x'; simp
    exact hpre ▸ (measurable_id.prodMk measurable_const) (measurableSet_singleton _)⟩
  have : MeasurableSingletonClass Y := ⟨fun y ↦ by
    have hpre : (fun y' : Y ↦ (x₀, y')) ⁻¹' {(x₀, y)} = {y} := by ext y'; simp
    exact hpre ▸ (measurable_const.prodMk measurable_id) (measurableSet_singleton _)⟩
  exact ⟨fun hP ↦ thm_limits_evaluate_deter_comp P hP, fun {n} hn {B_train} hB T {A} hdet {ε δ α}
    hδ hα hstab hT N_ℓ N_u ↦ thm_limits_evaluate_deter_stat hB T hdet hn hδ hα hstab hT N_ℓ N_u⟩
end DeterministicStatisticalAndMain
end Papers.arxiv_2405_15107
