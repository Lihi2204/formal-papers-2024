module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.Concentration
public import Papers.arxiv_2405_02625.TiltedThermal

/-!
# Strengthened Laplace Asymptotics and Partition-Function Ratio

Formalizes Section 6 Step 2 (`\label{eq:error'}`, `\label{eq:ratio}`) of Padilla-Garza, Peilen,
and Thoma (`arXiv:2405.02625`):
- `laplace_double_potentialField_asymptotic`: Proposition 2.3 applied at threshold
  `ε = 2 √(k + 1) g(0) k / √M`, yielding an exponentially small tail `exp(-(4k + 3) M β g(0))`
  that dominates `L_θ^k` across all external potentials `V`.
- `integral_pi_prod`, `setIntegral_pi_univ_pi_prod`: Fubini product formulas on `(ℝ^d)^k`.
- `partitionFunction_ratio_asymptotic`: asymptotic ratio
  `Z_{N-k,β}^{Ṽ_{N,k}} / Z_{N,β}^V = R_ratio · (L_{(N-k)β}^{Ṽ_{N,k}})^{-k}` with
  `R_ratio → 1` as `N → ∞`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

/-! ### Strengthened Laplace asymptotic for `exp(-2 M β ∑_{i=1}^k h^{emp_M}(x_i))` -/

section LaplaceDoublePotential

variable {d : ℕ}

private lemma measurable_splitConfig {N k : ℕ} (hk : k ≤ N) :
    Measurable
      (fun q : (Fin k → Space d) × (Fin (N - k) → Space d) ↦ splitConfig hk q.1 q.2) := by
  rw [measurable_pi_iff]
  intro j
  simp_rw [splitConfig_def]
  simp only [Function.comp_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) ((finCongr (Nat.add_sub_of_le hk)).symm j)
  · simp only [Fin.append_left]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [Fin.append_right]
    exact (measurable_pi_apply i).comp measurable_snd

private lemma measurePreserving_splitConfig {N k : ℕ} (hk : k ≤ N) :
    MeasurePreserving
      (fun q : (Fin k → Space d) × (Fin (N - k) → Space d) ↦ splitConfig hk q.1 q.2)
      ((Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d)))).prod
        (Measure.pi (fun _ : Fin (N - k) ↦ (volume : Measure (Space d)))))
      (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))) := by
  refine ⟨measurable_splitConfig hk, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_splitConfig hk) (MeasurableSet.univ_pi hs)]
  let e : Fin k ⊕ Fin (N - k) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have hpre : (fun q : (Fin k → Space d) × (Fin (N - k) → Space d) ↦ splitConfig hk q.1 q.2) ⁻¹'
      (Set.pi Set.univ s) =
      (Set.pi Set.univ fun i : Fin k ↦ s (e (Sum.inl i))) ×ˢ
        (Set.pi Set.univ fun i : Fin (N - k) ↦ s (e (Sum.inr i))) := by
    ext ⟨X, Y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      splitConfig_def, Function.comp_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 := h (finCongr (Nat.add_sub_of_le hk) (Fin.castAdd (N - k) i))
        simpa using h1
      · have h2 := h (finCongr (Nat.add_sub_of_le hk) (Fin.natAdd k i))
        simpa using h2
    · rintro ⟨h1, h2⟩ j
      have hm : finCongr (Nat.add_sub_of_le hk) ((finCongr (Nat.add_sub_of_le hk)).symm j) = j :=
        Equiv.apply_symm_apply _ j
      cases h : (finCongr (Nat.add_sub_of_le hk)).symm j using Fin.addCases with
      | left i =>
        rw [h] at hm
        simp only [Fin.append_left, ← hm]
        exact h1 i
      | right i =>
        rw [h] at hm
        simp only [Fin.append_right, ← hm]
        exact h2 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Fintype.prod_sum_type fun x : Fin k ⊕ Fin (N - k) ↦ (volume : Measure (Space d)) (s (e x)),
    Equiv.prod_comp e fun i : Fin N ↦ (volume : Measure (Space d)) (s i)]

/-- Strengthened Laplace asymptotic for `exp(-2 M β ∑_{i=1}^k h^{emp_M}(x_i))` using
Proposition 2.3 at threshold `ε = 2 √(k + 1) g(0) k / √M`, so the tail error decays like
`exp(-(4k + 3) M β g(0))` and dominates `L_θ^k` across all potentials `V`. -/
lemma laplace_double_potentialField_asymptotic {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) (hθ : α₀ < (M : ℝ) * β)
    {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Space d) :
    let μθ : Measure (Space d) := (thermalEquilibriumMeasure hg hV hθ : Measure (Space d))
    ∃ (C_M E_M : ℝ), 0 < C_M ∧
      (∫ Z : Fin M → Space d,
        Real.exp (-2 * (M : ℝ) * β * ∑ i : Fin k, potentialField g (empiricalMeasure Z) (x i))
        ∂gibbsMeasure g V M β) =
        C_M * Real.exp (-2 * (M : ℝ) * β * ∑ i : Fin k, potentialField g μθ (x i)) + E_M ∧
      |Real.log C_M| ≤ 4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * Real.sqrt (M : ℝ) * β * g 0 ∧
      |E_M| ≤ Real.exp (-((4 * (k : ℝ) + 3) * (M : ℝ) * β * g 0)) *
        (1 + Real.exp (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * Real.sqrt (M : ℝ) * β * g 0)) := by
  dsimp only
  set μθ : Measure (Space d) := (thermalEquilibriumMeasure hg hV hθ : Measure (Space d))
  set P_G : Measure (Fin M → Space d) := gibbsMeasure g V M β
  have _ : IsProbabilityMeasure P_G := isProbabilityMeasure_gibbsMeasure hg hV hβ hθ.le
  have hg0_pos : 0 < g 0 := hg.zero_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set ε : ℝ := 2 * Real.sqrt ((k : ℝ) + 1) * g 0 * (k : ℝ) / Real.sqrt (M : ℝ)
  have hε_pos : 0 < ε := by positivity
  let G : Set (Fin M → Space d) :=
    {Z : Fin M → Space d |
      ε < |∑ i : Fin k, (potentialField g (empiricalMeasure Z) (x i) -
        potentialField g μθ (x i))|}
  have hG_meas : MeasurableSet G := by
    refine measurableSet_lt measurable_const ?_
    have hsum_meas : Measurable (fun Z : Fin M → Space d ↦
        ∑ i : Fin k, (potentialField g (empiricalMeasure Z) (x i) -
          potentialField g μθ (x i))) := by
      refine Finset.measurable_sum (Finset.univ : Finset (Fin k)) fun i _ ↦ ?_
      refine Measurable.sub ?_ measurable_const
      have hpot_eq : (fun Z : Fin M → Space d ↦ potentialField g (empiricalMeasure Z) (x i)) =
          fun Z ↦ ((M : ℝ))⁻¹ * ∑ j : Fin M, g (x i - Z j) :=
        funext fun Z ↦ potentialField_empiricalMeasure g Z (x i)
      rw [hpot_eq]
      exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin M)) fun j _ ↦
        hg.continuous.measurable.comp (measurable_const.sub (measurable_pi_apply j)))
    exact hsum_meas.norm
  have hPG_bound : P_G.real G ≤ Real.exp (-((4 * (k : ℝ) + 3) * (M : ℝ) * β * g 0)) := by
    have hc := concentration_potentialField hg hV hM hβ hθ hε_pos x
    dsimp only at hc
    have hexp_eq : (M : ℝ) * β * g 0 -
        ((M : ℝ) ^ 2 * β * ε ^ 2) / (g 0 * (k : ℝ) ^ 2) =
        -((4 * (k : ℝ) + 3) * (M : ℝ) * β * g 0) := by
      dsimp only [ε]
      rw [div_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), Real.sq_sqrt hM_pos.le]
      field_simp [hM_pos.ne', hg0_pos.ne', hk_pos.ne']
      ring
    rwa [hexp_eq] at hc
  have hPG_lt_one : P_G.real G < 1 := by
    refine lt_of_le_of_lt hPG_bound ?_
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos (mul_pos hM_pos hβ) hg0_pos]
  have hPGc_pos : 0 < P_G.real Gᶜ := by
    rw [measureReal_compl hG_meas, probReal_univ]
    linarith
  set Sθ : ℝ := ∑ i : Fin k, potentialField g μθ (x i)
  set S_emp : (Fin M → Space d) → ℝ :=
    fun Z ↦ ∑ i : Fin k, potentialField g (empiricalMeasure Z) (x i)
  have hS_emp_nonneg : ∀ Z, 0 ≤ S_emp Z := fun Z ↦ Finset.sum_nonneg fun i _ ↦ by
    rw [potentialField_empiricalMeasure g Z (x i)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hg.nonneg _)
  have hSθ_nonneg : 0 ≤ Sθ := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun z ↦ hg.nonneg _
  let f : (Fin M → Space d) → ℝ := fun Z ↦ Real.exp (-2 * (M : ℝ) * β * S_emp Z)
  have hf_meas : Measurable f := by
    refine Measurable.exp (measurable_const.mul
      (Finset.measurable_sum (Finset.univ : Finset (Fin k)) fun i _ ↦ ?_))
    have hpot_eq : (fun Z : Fin M → Space d ↦ potentialField g (empiricalMeasure Z) (x i)) =
        fun Z ↦ ((M : ℝ))⁻¹ * ∑ j : Fin M, g (x i - Z j) :=
      funext fun Z ↦ potentialField_empiricalMeasure g Z (x i)
    rw [hpot_eq]
    exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin M)) fun j _ ↦
      hg.continuous.measurable.comp (measurable_const.sub (measurable_pi_apply j)))
  have hf_int : Integrable f P_G := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun Z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_pos hM_pos hβ, hS_emp_nonneg Z]
  set B : ℝ := 4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * Real.sqrt (M : ℝ) * β * g 0
  have hB_eq : 2 * (M : ℝ) * β * ε = B := by
    have hM_mul : (M : ℝ) * β * ε =
        2 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * Real.sqrt (M : ℝ) * β * g 0 := by
      dsimp only [ε]
      have hM_sq : (M : ℝ) = Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) :=
        (Real.mul_self_sqrt hM_pos.le).symm
      calc (M : ℝ) * β * (2 * Real.sqrt ((k : ℝ) + 1) * g 0 * (k : ℝ) / Real.sqrt (M : ℝ))
          = (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * β *
              (2 * Real.sqrt ((k : ℝ) + 1) * g 0 * (k : ℝ) / Real.sqrt (M : ℝ)) := by
            rw [← hM_sq]
        _ = 2 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * Real.sqrt (M : ℝ) * β * g 0 := by
            field_simp [hM_pos.ne']
    dsimp only [B]
    linarith
  have hGc_bounds : ∀ Z ∈ Gᶜ,
      Real.exp (-B) * Real.exp (-2 * (M : ℝ) * β * Sθ) ≤ f Z ∧
      f Z ≤ Real.exp B * Real.exp (-2 * (M : ℝ) * β * Sθ) := by
    intro Z hZ
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hZ
    have hdiff : |S_emp Z - Sθ| ≤ ε := by
      dsimp only [S_emp, Sθ]
      rwa [← Finset.sum_sub_distrib]
    rw [abs_le] at hdiff
    rw [← Real.exp_add, ← Real.exp_add, ← hB_eq]
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
    · nlinarith [mul_pos hM_pos hβ]
    · nlinarith [mul_pos hM_pos hβ]
  set I_Gc : ℝ := ∫ Z in Gᶜ, f Z ∂P_G
  set I_G : ℝ := ∫ Z in G, f Z ∂P_G
  have hI_split : (∫ Z, f Z ∂P_G) = I_Gc + I_G := by
    rw [← integral_add_compl hG_meas hf_int, add_comm]
  set denom : ℝ := Real.exp (-2 * (M : ℝ) * β * Sθ) * P_G.real Gᶜ
  have hdenom_pos : 0 < denom := mul_pos (Real.exp_pos _) hPGc_pos
  set C_M : ℝ := I_Gc / denom
  have hCM_lower : Real.exp (-B) ≤ C_M := by
    rw [le_div_iff₀ hdenom_pos]
    calc Real.exp (-B) * denom
        = ∫ _ in Gᶜ, Real.exp (-B) * Real.exp (-2 * (M : ℝ) * β * Sθ) ∂P_G := by
          rw [setIntegral_const, smul_eq_mul]; dsimp only [denom]; ring
      _ ≤ I_Gc := setIntegral_mono_on (integrableOn_const (measure_ne_top P_G Gᶜ))
          hf_int.integrableOn hG_meas.compl fun Z hZ ↦ (hGc_bounds Z hZ).1
  have hCM_upper : C_M ≤ Real.exp B := by
    rw [div_le_iff₀ hdenom_pos]
    calc I_Gc
        ≤ ∫ _ in Gᶜ, Real.exp B * Real.exp (-2 * (M : ℝ) * β * Sθ) ∂P_G :=
          setIntegral_mono_on hf_int.integrableOn (integrableOn_const (measure_ne_top P_G Gᶜ))
            hG_meas.compl fun Z hZ ↦ (hGc_bounds Z hZ).2
      _ = Real.exp B * denom := by
          rw [setIntegral_const, smul_eq_mul]; dsimp only [denom]; ring
  have hCM_pos : 0 < C_M := lt_of_lt_of_le (Real.exp_pos _) hCM_lower
  have hlogCM : |Real.log C_M| ≤ B := by
    rw [abs_le]
    constructor
    · have h1 := Real.log_le_log (Real.exp_pos _) hCM_lower
      rwa [Real.log_exp] at h1
    · have h2 := Real.log_le_log hCM_pos hCM_upper
      rwa [Real.log_exp] at h2
  set E_M : ℝ := I_G - C_M * Real.exp (-2 * (M : ℝ) * β * Sθ) * P_G.real G
  have hIG_nonneg : 0 ≤ I_G := setIntegral_nonneg hG_meas fun Z _ ↦ (Real.exp_pos _).le
  have hIG_le : I_G ≤ P_G.real G := by
    calc ∫ Z in G, f Z ∂P_G
        ≤ ∫ _ in G, (1 : ℝ) ∂P_G :=
          setIntegral_mono_on hf_int.integrableOn (integrableOn_const (measure_ne_top P_G G))
            hG_meas fun Z _ ↦ by
              dsimp only [f]
              rw [Real.exp_le_one_iff]
              nlinarith [mul_pos hM_pos hβ, hS_emp_nonneg Z]
      _ = P_G.real G := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hsec_nonneg : 0 ≤ C_M * Real.exp (-2 * (M : ℝ) * β * Sθ) * P_G.real G :=
    mul_nonneg (mul_nonneg hCM_pos.le (Real.exp_pos _).le) measureReal_nonneg
  have hsec_le : C_M * Real.exp (-2 * (M : ℝ) * β * Sθ) * P_G.real G ≤
      Real.exp (-((4 * (k : ℝ) + 3) * (M : ℝ) * β * g 0)) * Real.exp B := by
    have hexpSθ : Real.exp (-2 * (M : ℝ) * β * Sθ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [mul_pos hM_pos hβ, hSθ_nonneg]
    calc C_M * Real.exp (-2 * (M : ℝ) * β * Sθ) * P_G.real G
        ≤ Real.exp B * 1 * Real.exp (-((4 * (k : ℝ) + 3) * (M : ℝ) * β * g 0)) := by gcongr
      _ = Real.exp (-((4 * (k : ℝ) + 3) * (M : ℝ) * β * g 0)) * Real.exp B := by ring
  refine ⟨C_M, E_M, hCM_pos, ?_, hlogCM, ?_⟩
  · rw [hI_split]
    have hIGc_eq : I_Gc = C_M * (Real.exp (-2 * (M : ℝ) * β * Sθ) * P_G.real Gᶜ) := by
      dsimp only [C_M, denom]; exact (div_mul_cancel₀ _ hdenom_pos.ne').symm
    have hprob_sum : P_G.real Gᶜ + P_G.real G = 1 := by
      rw [measureReal_compl hG_meas, probReal_univ]; ring
    dsimp only [E_M]
    rw [hIGc_eq]
    calc C_M * (Real.exp (-2 * (M : ℝ) * β * Sθ) * P_G.real Gᶜ) + I_G
        = C_M * Real.exp (-2 * (M : ℝ) * β * Sθ) * (P_G.real Gᶜ + P_G.real G) +
            (I_G - C_M * Real.exp (-2 * (M : ℝ) * β * Sθ) * P_G.real G) := by ring
      _ = C_M * Real.exp (-2 * (M : ℝ) * β * Sθ) +
            (I_G - C_M * Real.exp (-2 * (M : ℝ) * β * Sθ) * P_G.real G) := by
          rw [hprob_sum, mul_one]
  · rw [abs_le]
    constructor
    · have hpos1 : 0 ≤ Real.exp (-((4 * (k : ℝ) + 3) * (M : ℝ) * β * g 0)) := (Real.exp_pos _).le
      linarith
    · linarith

end LaplaceDoublePotential

/-! ### Section 6 Step 2: Product Fubini helpers and partition-function ratio -/

section PartitionRatio

variable {d : ℕ}

private lemma integrable_pi_prod {k : ℕ} (f : Space d → ℝ) (hf : Integrable f volume) :
    Integrable (fun X : Fin k → Space d ↦ ∏ i : Fin k, f (X i))
      (Measure.pi (fun _ ↦ volume)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ (volume : Measure (Space d))) 0
    rw [← hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove
      (fun _ ↦ Space d) 0).symm.measurableEmbedding]
    have hrew : ((fun X : Fin (k + 1) → Space d ↦ ∏ i, f (X i)) ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ ↦ Space d) 0).symm) =
        fun p : Space d × (Fin k → Space d) ↦ f p.1 * ∏ i : Fin k, f (p.2 i) := by
      ext p
      simp only [Function.comp_apply]
      rw [Fin.prod_univ_succ]
      simp
    rw [hrew]
    exact hf.mul_prod ih

lemma integral_pi_prod {k : ℕ} (f : Space d → ℝ) (_hf : Integrable f volume) :
    (∫ X : Fin k → Space d, ∏ i : Fin k, f (X i) ∂Measure.pi (fun _ ↦ volume)) =
      (∫ x : Space d, f x ∂volume) ^ k := by
  induction k with
  | zero => simp [measureReal_def]
  | succ k ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ (volume : Measure (Space d))) 0
    rw [← hmp.symm.integral_comp' (g := fun X : Fin (k + 1) → Space d ↦ ∏ i, f (X i))]
    have hrew : (fun p : Space d × (Fin k → Space d) ↦
        ∏ i : Fin (k + 1), f ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ Space d) 0).symm p i)) =
        fun p : Space d × (Fin k → Space d) ↦ f p.1 * ∏ i : Fin k, f (p.2 i) := by
      ext p
      rw [Fin.prod_univ_succ]
      simp
    rw [hrew, integral_prod_mul f (fun Y : Fin k → Space d ↦ ∏ i, f (Y i)), ih, pow_succ']

lemma setIntegral_pi_univ_pi_prod {k : ℕ} (K : Set (Space d)) (_hK : MeasurableSet K)
    (f : Space d → ℝ) (_hf : IntegrableOn f K volume) :
    (∫ X : Fin k → Space d in Set.pi Set.univ (fun _ : Fin k ↦ K),
      ∏ i : Fin k, f (X i) ∂Measure.pi (fun _ ↦ volume)) =
      (∫ x : Space d in K, f x ∂volume) ^ k := by
  have hpi_rest : (Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d)))).restrict
      (Set.pi Set.univ (fun _ : Fin k ↦ K)) =
      Measure.pi (fun _ : Fin k ↦ volume.restrict K) := by
    rw [Measure.restrict_pi_pi]
  rw [hpi_rest]
  clear hpi_rest
  induction k with
  | zero => simp [measureReal_def]
  | succ k ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ volume.restrict K) 0
    rw [← hmp.symm.integral_comp' (g := fun X : Fin (k + 1) → Space d ↦ ∏ i, f (X i))]
    have hrew : (fun p : Space d × (Fin k → Space d) ↦
        ∏ i : Fin (k + 1), f ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ Space d) 0).symm p i)) =
        fun p : Space d × (Fin k → Space d) ↦ f p.1 * ∏ i : Fin k, f (p.2 i) := by
      ext p
      rw [Fin.prod_univ_succ]
      simp
    rw [hrew, integral_prod_mul f (fun Y : Fin k → Space d ↦ ∏ i, f (Y i)), ih, pow_succ']

/-- **Section 6 Step 2 (`\label{eq:ratio}`)**: asymptotic ratio of partition functions
`Z_{N-k,β}^{Ṽ_{N,k}} / Z_{N,β}^V` in terms of `(L_{(N-k)β}^{Ṽ_{N,k}})^{-k}` for fixed `k ≥ 1`,
showing the prefactor `R_ratio N` tends to `1` as `N → ∞`. -/
lemma partitionFunction_ratio_asymptotic {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {β : ℕ → ℝ} (hβ_pos : ∀ N, 0 < β N)
    (hNβ_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * β N) atTop atTop)
    (hNβ_half : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * β N) atTop (𝓝 0))
    {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop,
      ∃ (hk_lt : k < N) (hθM : α₀ < ((N - k : ℕ) : ℝ) * β N) (R_ratio : ℝ),
        0 < R_ratio ∧
        partitionFunction g (tiltedPotential V N k) (N - k) (β N) /
          partitionFunction g V N (β N) =
          R_ratio *
            (thermalNormalization hg (isAdmissiblePotential_tiltedPotential hV hk_lt) hθM) ^
              (- (k : ℤ)) ∧
        |R_ratio - 1| ≤ η := by
  have hg0_pos : 0 < g 0 := hg.zero_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hβ_zero : Tendsto β atTop (𝓝 0) := by
    have hrew : ∀ᶠ N : ℕ in atTop, β N = (Real.sqrt (N : ℝ) * β N) * (Real.sqrt (N : ℝ))⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hs : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
      field_simp [hs]
    refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
    have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using hNβ_half.mul hinv
  have hθM_top : Tendsto (fun N : ℕ ↦ ((N - k : ℕ) : ℝ) * β N) atTop atTop := by
    have hge : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) * ((N : ℝ) * β N) ≤ ((N - k : ℕ) : ℝ) * β N := by
      filter_upwards [eventually_ge_atTop (2 * k)] with N hN
      have hsub : (N : ℝ) / 2 ≤ ((N - k : ℕ) : ℝ) := by
        have h1 : (N : ℝ) = ((N - k : ℕ) : ℝ) + (k : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel (by omega : k ≤ N)).symm
        have h2 : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      nlinarith [hβ_pos N]
    exact tendsto_atTop_mono' atTop hge (hNβ_top.const_mul_atTop (by norm_num))
  let B_seq : ℕ → ℝ := fun N ↦
    4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ) * β N * g 0
  have hB_zero : Tendsto B_seq atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hNβ_half.const_mul (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * g 0))
      (fun N ↦ by have := (hβ_pos N).le; have := hg.zero_pos.le; positivity) (fun N ↦ ?_)
    dsimp only [B_seq]
    have hsq : Real.sqrt ((N - k : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le N k))
    have hc : 0 ≤ 4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * β N * g 0 := by
      have := (hβ_pos N).le; positivity
    calc 4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * Real.sqrt ((N - k : ℕ) : ℝ) * β N * g 0
        = (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * β N * g 0) * Real.sqrt ((N - k : ℕ) : ℝ) := by
          ring
      _ ≤ (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * β N * g 0) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_left hsq hc
      _ = 4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * g 0 * (Real.sqrt (N : ℝ) * β N) := by ring
  have hev_M : ∀ᶠ N in atTop,
      2 * k ≤ N ∧ max 1 (2 * α₀) ≤ ((N - k : ℕ) : ℝ) * β N :=
    (eventually_ge_atTop (2 * k)).and (hθM_top.eventually_ge_atTop (max 1 (2 * α₀)))
  let tail_seq : ℕ → ℝ := fun N ↦
    Real.exp (-((2 * (k : ℝ) + 3) * (((N - k : ℕ) : ℝ) * β N) * g 0)) *
      (1 + Real.exp (B_seq N))
  have htail_zero : Tendsto tail_seq atTop (𝓝 0) := by
    have harg : Tendsto (fun N : ℕ ↦
        -((2 * (k : ℝ) + 3) * (((N - k : ℕ) : ℝ) * β N) * g 0)) atTop atBot := by
      have hpos_c : 0 < (2 * (k : ℝ) + 3) * g 0 := by positivity
      have hprod : Tendsto (fun N : ℕ ↦
          ((2 * (k : ℝ) + 3) * g 0) * (((N - k : ℕ) : ℝ) * β N)) atTop atTop :=
        hθM_top.const_mul_atTop hpos_c
      have hrew : (fun N : ℕ ↦ -((2 * (k : ℝ) + 3) * (((N - k : ℕ) : ℝ) * β N) * g 0)) =
          fun N ↦ -(((2 * (k : ℝ) + 3) * g 0) * (((N - k : ℕ) : ℝ) * β N)) := by
        ext N; ring
      rw [hrew]
      exact tendsto_neg_atTop_atBot.comp hprod
    have h1 : Tendsto (fun N ↦
        Real.exp (-((2 * (k : ℝ) + 3) * (((N - k : ℕ) : ℝ) * β N) * g 0))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    have h2 : Tendsto (fun N ↦ 1 + Real.exp (B_seq N)) atTop (𝓝 2) := by
      have := Real.continuous_exp.tendsto 0 |>.comp hB_zero
      rw [Real.exp_zero] at this
      simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add this
    simpa [tail_seq] using h1.mul h2
  let η₁ : ℝ := min η (1 / 2)
  have hη₁_pos : 0 < η₁ := lt_min hη (by norm_num)
  have hη₁_le : η₁ ≤ η := min_le_left _ _
  have hη₁_half : η₁ ≤ 1 / 2 := min_le_right _ _
  have h_small_sum : Tendsto (fun N ↦ B_seq N + (k : ℝ) ^ 2 * β N * g 0) atTop (𝓝 0) := by
    have hrew : (fun N ↦ B_seq N + (k : ℝ) ^ 2 * β N * g 0) =
        fun N ↦ B_seq N + ((k : ℝ) ^ 2 * g 0) * β N := by ext N; ring
    rw [hrew]
    simpa using hB_zero.add (hβ_zero.const_mul ((k : ℝ) ^ 2 * g 0))
  filter_upwards [hev_M,
    (h_small_sum.eventually_le_const (by positivity : (0 : ℝ) < η₁ / 16)),
    (htail_zero.eventually_le_const (by positivity : (0 : ℝ) < η₁ / 16))] with
    N ⟨hNk, hθ_ge⟩ hBk_le htail_le
  have hB_le : B_seq N ≤ η₁ / 16 := by
    have : 0 ≤ (k : ℝ) ^ 2 * β N * g 0 := by have := (hβ_pos N).le; positivity
    linarith
  have hk2_le : (k : ℝ) ^ 2 * β N * g 0 ≤ η₁ / 16 := by
    have : 0 ≤ B_seq N := by dsimp only [B_seq]; have := (hβ_pos N).le; positivity
    linarith
  have hk_lt : k < N := by omega
  have hM : 1 ≤ N - k := by omega
  have hθM : α₀ < ((N - k : ℕ) : ℝ) * β N := by
    have := (le_max_right 1 (2 * α₀)).trans hθ_ge
    linarith [hV.alpha_pos]
  let hV_tilde := isAdmissiblePotential_tiltedPotential hV hk_lt
  let V_tilde : Space d → ℝ := tiltedPotential V N k
  let θ_M : ℝ := ((N - k : ℕ) : ℝ) * β N
  let L_M : ℝ := thermalNormalization hg hV_tilde hθM
  let ρ_M : Space d → ℝ := thermalDensity hg hV_tilde hθM
  let μ_M : ProbabilityMeasure (Space d) := thermalEquilibriumMeasure hg hV_tilde hθM
  have hLM_pos : 0 < L_M := thermalNormalization_pos hg hV_tilde hθM
  have hθ_full : α₀ ≤ (N : ℝ) * β N := hθM.le.trans (by
    have := Nat.cast_le (α := ℝ).mpr (Nat.sub_le N k)
    nlinarith [hβ_pos N])
  have hZN_pos : 0 < partitionFunction g V N (β N) :=
    partitionFunction_pos hg hV (hβ_pos N) hθ_full
  have hZM_pos : 0 < partitionFunction g V_tilde (N - k) (β N) :=
    partitionFunction_pos hg hV_tilde (hβ_pos N) hθM.le
  have h_int_N : Integrable (fun W : Fin N → Space d ↦
      Real.exp (-(β N) * hamiltonian g V W)) (Measure.pi (fun _ ↦ volume)) := by
    by_contra hnot
    have h0 := hZN_pos
    rw [partitionFunction_def, integral_undef hnot] at h0
    exact lt_irrefl 0 h0
  have hmp := measurePreserving_splitConfig (d := d) hk_lt.le
  have h_int_prod : Integrable
      (fun q : (Fin k → Space d) × (Fin (N - k) → Space d) ↦
        Real.exp (-(β N) * hamiltonian g V (splitConfig hk_lt.le q.1 q.2)))
      ((Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d)))).prod
        (Measure.pi (fun _ : Fin (N - k) ↦ (volume : Measure (Space d))))) :=
    (hmp.integrable_comp h_int_N.aestronglyMeasurable).mpr h_int_N
  have hZN_eq : partitionFunction g V N (β N) =
      ∫ X : Fin k → Space d, ∫ Z : Fin (N - k) → Space d,
        Real.exp (-(β N) * hamiltonian g V (splitConfig hk_lt.le X Z))
        ∂Measure.pi (fun _ ↦ volume) ∂Measure.pi (fun _ ↦ volume) := by
    rw [partitionFunction_def, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact h_int_N.aestronglyMeasurable),
      integral_prod]
    exact h_int_prod
  let I_fn : (Fin k → Space d) → ℝ := fun X ↦
    Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
      (N : ℝ) * ∑ i : Fin k, V (X i))) *
    (∫ Z : Fin (N - k) → Space d,
      Real.exp (-2 * θ_M * ∑ i : Fin k, potentialField g (empiricalMeasure Z) (X i))
      ∂gibbsMeasure g V_tilde (N - k) (β N))
  have hI_eq : ∀ X : Fin k → Space d,
      (∫ Z : Fin (N - k) → Space d,
        Real.exp (-(β N) * hamiltonian g V (splitConfig hk_lt.le X Z))
        ∂Measure.pi (fun _ ↦ volume)) =
      partitionFunction g V_tilde (N - k) (β N) * I_fn X := by
    intro X
    dsimp only [I_fn]
    let q : (Fin (N - k) → Space d) → ℝ≥0 := fun Z ↦
      ⟨Real.exp (-(β N) * hamiltonian g V_tilde Z) / partitionFunction g V_tilde (N - k) (β N),
        div_nonneg (Real.exp_pos _).le hZM_pos.le⟩
    have hq_meas : Measurable q :=
      ((Measurable.exp (measurable_const.mul
        (measurable_hamiltonian hg hV_tilde (N - k)))).div_const _).subtype_mk
    have hgb_eq : gibbsMeasure g V_tilde (N - k) (β N) =
        (Measure.pi (fun _ : Fin (N - k) ↦ (volume : Measure (Space d)))).withDensity
          fun Z ↦ (q Z : ℝ≥0∞) := by
      rw [gibbsMeasure_def]
      congr 1 with Z
      exact ENNReal.ofReal_eq_coe_nnreal (q Z).2
    rw [hgb_eq, integral_withDensity_eq_integral_smul hq_meas,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun Z ↦ ?_)
    have hq_val : (q Z : ℝ) =
        Real.exp (-(β N) * hamiltonian g V_tilde Z) / partitionFunction g V_tilde (N - k) (β N) :=
      rfl
    change _ = partitionFunction g V_tilde (N - k) (β N) * (_ * ((q Z : ℝ) * _))
    dsimp only [V_tilde]
    rw [hq_val, hamiltonian_split_prefix hg hk_lt X Z]
    calc Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
            (N : ℝ) * ∑ i, V (X i) + hamiltonian g (tiltedPotential V N k) Z +
            2 * ((N - k : ℕ) : ℝ) * ∑ i, potentialField g (empiricalMeasure Z) (X i)))
        = Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
            (N : ℝ) * ∑ i, V (X i))) *
          Real.exp (-(β N) * hamiltonian g (tiltedPotential V N k) Z) *
          Real.exp (-2 * θ_M * ∑ i, potentialField g (empiricalMeasure Z) (X i)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [θ_M]; ring
      _ = partitionFunction g (tiltedPotential V N k) (N - k) (β N) *
            (Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
              (N : ℝ) * ∑ i, V (X i))) *
              (Real.exp (-(β N) * hamiltonian g (tiltedPotential V N k) Z) /
                partitionFunction g (tiltedPotential V N k) (N - k) (β N) *
                Real.exp (-2 * θ_M * ∑ i, potentialField g (empiricalMeasure Z) (X i)))) := by
            field_simp [hZM_pos.ne']; exact (div_self hZM_pos.ne').symm
  simp_rw [hI_eq, integral_const_mul] at hZN_eq
  have hI_int : Integrable I_fn (Measure.pi (fun _ ↦ volume)) := by
    have h1 := h_int_prod.integral_prod_left
    have hrew : (fun X : Fin k → Space d ↦
        ∫ Z : Fin (N - k) → Space d,
          Real.exp (-(β N) * hamiltonian g V (splitConfig hk_lt.le X Z))
          ∂Measure.pi (fun _ ↦ volume)) =
        fun X ↦ partitionFunction g V_tilde (N - k) (β N) * I_fn X :=
      funext hI_eq
    rw [hrew] at h1
    simpa [hZM_pos.ne'] using h1.const_mul (partitionFunction g V_tilde (N - k) (β N))⁻¹
  have hρ_int : Integrable ρ_M volume := integrable_thermalDensity hg hV_tilde hθM
  have hρ_prob : ∫ x : Space d, ρ_M x ∂volume = 1 := integral_thermalDensity hg hV_tilde hθM
  have hprod_ρ_int : Integrable (fun X : Fin k → Space d ↦ ∏ i : Fin k, ρ_M (X i))
      (Measure.pi (fun _ ↦ volume)) :=
    integrable_pi_prod ρ_M hρ_int
  have h_pt : ∀ X : Fin k → Space d,
      (Real.exp (-(η₁ / 8)) - η₁ / 16) * L_M ^ k * (∏ i : Fin k, ρ_M (X i)) ≤ I_fn X ∧
      I_fn X ≤
        (Real.exp (η₁ / 16) + η₁ / 16) * L_M ^ k * (∏ i : Fin k, ρ_M (X i)) := by
    intro X
    obtain ⟨C_M, E_M, hCM_pos, hlap, hlogCM, hEM⟩ :=
      laplace_double_potentialField_asymptotic hg hV_tilde hM (hβ_pos N) hθM hk X
    have hCM_lo : Real.exp (-(η₁ / 16)) ≤ C_M := by
      have h1 : -(η₁ / 16) ≤ Real.log C_M := by
        linarith [neg_abs_le (Real.log C_M), hlogCM, hB_le]
      calc Real.exp (-(η₁ / 16)) ≤ Real.exp (Real.log C_M) := Real.exp_le_exp.mpr h1
        _ = C_M := Real.exp_log hCM_pos
    have hCM_hi : C_M ≤ Real.exp (η₁ / 16) := by
      have h1 : Real.log C_M ≤ η₁ / 16 := by
        linarith [le_abs_self (Real.log C_M), hlogCM, hB_le]
      simpa [Real.exp_log hCM_pos] using Real.exp_le_exp.mpr h1
    have hθ_tilt_V : ∀ i : Fin k, θ_M * V_tilde (X i) = (N : ℝ) * β N * V (X i) := by
      intro i
      have hM_ne : ((N - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [θ_M, V_tilde]
      rw [tiltedPotential_def]
      field_simp [hM_ne]
    have hprod_ρ : L_M ^ k * (∏ i : Fin k, ρ_M (X i)) =
        Real.exp (-2 * θ_M * ∑ i : Fin k, potentialField g (μ_M : Measure (Space d)) (X i) -
          (N : ℝ) * β N * ∑ i : Fin k, V (X i)) := by
      have h_each : ∀ i : Fin k, L_M * ρ_M (X i) =
          Real.exp (-2 * θ_M * potentialField g (μ_M : Measure (Space d)) (X i) -
            (N : ℝ) * β N * V (X i)) := by
        intro i
        dsimp only [ρ_M, L_M, μ_M]
        rw [thermalDensity_def, ← mul_assoc, mul_inv_cancel₀ hLM_pos.ne', one_mul]
        congr 1
        have ht := hθ_tilt_V i
        linarith
      have hpow_prod : L_M ^ k = ∏ _ : Fin k, L_M := by simp
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      simp_rw [h_each, ← Real.exp_sum]
      congr 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hg_sum_nn : 0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hg.nonneg _
    have hg_sum_hi : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j) ≤ (k : ℝ) ^ 2 * g 0 := by
      calc ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j)
          ≤ ∑ _ : Fin k, ∑ _ : Fin k, g 0 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset _ _) (fun _ _ _ ↦ hg.nonneg _) |>.trans
              (Finset.sum_le_sum fun _ _ ↦ hg.le_zero _)
        _ = (k : ℝ) ^ 2 * g 0 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hEM_term :
        Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
          (N : ℝ) * ∑ i : Fin k, V (X i))) * |E_M| ≤
        (η₁ / 16) * L_M ^ k * (∏ i : Fin k, ρ_M (X i)) := by
      have hexp_V : Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
          (N : ℝ) * ∑ i : Fin k, V (X i))) ≤
          Real.exp (2 * (k : ℝ) * θ_M * g 0) * (L_M ^ k * (∏ i : Fin k, ρ_M (X i))) := by
        rw [hprod_ρ, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hh_le_g0 : ∀ i : Fin k, potentialField g (μ_M : Measure (Space d)) (X i) ≤ g 0 := by
          intro i
          rw [potentialField_def]
          have hint : Integrable (fun y : Space d ↦ g (X i - y)) (μ_M : Measure (Space d)) :=
            Integrable.of_bound
              (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
              (g 0) (ae_of_all _ fun y ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
          calc ∫ y : Space d, g (X i - y) ∂(μ_M : Measure (Space d))
              ≤ ∫ _ : Space d, g 0 ∂(μ_M : Measure (Space d)) :=
                integral_mono hint (integrable_const _) fun y ↦ hg.le_zero _
            _ = g 0 := by simp
        have hh_sum_hi : ∑ i : Fin k, potentialField g (μ_M : Measure (Space d)) (X i) ≤
            (k : ℝ) * g 0 := by
          calc ∑ i : Fin k, potentialField g (μ_M : Measure (Space d)) (X i)
              ≤ ∑ _ : Fin k, g 0 := Finset.sum_le_sum fun i _ ↦ hh_le_g0 i
            _ = (k : ℝ) * g 0 := by simp [nsmul_eq_mul]
        have h_field : 0 ≤ θ_M * (2 * (k : ℝ) * g 0 -
            2 * ∑ i : Fin k, potentialField g (μ_M : Measure (Space d)) (X i)) := by
          have : 0 < θ_M := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (2 * α₀)).trans hθ_ge)
          nlinarith
        nlinarith [hβ_pos N]
      have hEM' : |E_M| ≤
          Real.exp (-((4 * (k : ℝ) + 3) * θ_M * g 0)) * (1 + Real.exp (B_seq N)) := by
        dsimp only [θ_M, B_seq]; simpa [mul_assoc] using hEM
      calc Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
              (N : ℝ) * ∑ i, V (X i))) * |E_M|
          ≤ (Real.exp (2 * (k : ℝ) * θ_M * g 0) * (L_M ^ k * (∏ i, ρ_M (X i)))) *
              (Real.exp (-((4 * (k : ℝ) + 3) * θ_M * g 0)) * (1 + Real.exp (B_seq N))) :=
            mul_le_mul hexp_V hEM' (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg hLM_pos.le _)
                (Finset.prod_nonneg fun i _ ↦ (thermalDensity_pos hg hV_tilde hθM _).le)))
        _ = tail_seq N * (L_M ^ k * (∏ i, ρ_M (X i))) := by
            have hexp_comb :
                Real.exp (2 * (k : ℝ) * θ_M * g 0) *
                  Real.exp (-((4 * (k : ℝ) + 3) * θ_M * g 0)) =
                Real.exp (-((2 * (k : ℝ) + 3) * θ_M * g 0)) := by
              rw [← Real.exp_add]; congr 1; ring
            dsimp only [tail_seq, θ_M] at hexp_comb ⊢
            calc (Real.exp (2 * (k : ℝ) * (((N - k : ℕ) : ℝ) * β N) * g 0) *
                    (L_M ^ k * (∏ i, ρ_M (X i)))) *
                  (Real.exp (-((4 * (k : ℝ) + 3) * (((N - k : ℕ) : ℝ) * β N) * g 0)) *
                    (1 + Real.exp (B_seq N)))
                = (Real.exp (2 * (k : ℝ) * (((N - k : ℕ) : ℝ) * β N) * g 0) *
                    Real.exp (-((4 * (k : ℝ) + 3) * (((N - k : ℕ) : ℝ) * β N) * g 0))) *
                  (1 + Real.exp (B_seq N)) * (L_M ^ k * (∏ i, ρ_M (X i))) := by ring
              _ = _ := by rw [hexp_comb]
        _ ≤ (η₁ / 16) * (L_M ^ k * (∏ i, ρ_M (X i))) :=
            mul_le_mul_of_nonneg_right htail_le
              (mul_nonneg (pow_nonneg hLM_pos.le _)
                (Finset.prod_nonneg fun i _ ↦ (thermalDensity_pos hg hV_tilde hθM _).le))
        _ = (η₁ / 16) * L_M ^ k * (∏ i, ρ_M (X i)) := by ring
    have hIfn_eq : I_fn X =
        Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
          (N : ℝ) * ∑ i, V (X i))) *
        (C_M * Real.exp (-2 * θ_M * ∑ i, potentialField g (μ_M : Measure (Space d)) (X i))) +
        Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
          (N : ℝ) * ∑ i, V (X i))) * E_M := by
      dsimp only [I_fn, V_tilde, θ_M, μ_M]
      simp_rw [← mul_assoc]
      rw [hlap, mul_add]
      ring
    rw [hIfn_eq]
    constructor
    · have hmain_lo :
          Real.exp (-(η₁ / 8)) * L_M ^ k * (∏ i : Fin k, ρ_M (X i)) ≤
          Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
            (N : ℝ) * ∑ i, V (X i))) *
            (C_M * Real.exp (-2 * θ_M *
              ∑ i, potentialField g (μ_M : Measure (Space d)) (X i))) := by
        rw [mul_assoc (Real.exp (-(η₁ / 8))), hprod_ρ, ← Real.exp_add,
          mul_left_comm _ C_M, ← Real.exp_add]
        calc Real.exp (-(η₁ / 8) +
              (-2 * θ_M * ∑ i, potentialField g (μ_M : Measure (Space d)) (X i) -
              (N : ℝ) * β N * ∑ i, V (X i)))
            ≤ Real.exp (-(η₁ / 16)) *
                Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
                  (N : ℝ) * ∑ i, V (X i)) +
                  -2 * θ_M * ∑ i, potentialField g (μ_M : Measure (Space d)) (X i)) := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hg_b : (β N) *
                  ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j) ≤
                  (k : ℝ) ^ 2 * β N * g 0 := by
                nlinarith only [hβ_pos N, hg_sum_hi]
              linarith only [hg_b, hk2_le]
          _ ≤ C_M * Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
                (N : ℝ) * ∑ i, V (X i)) +
                -2 * θ_M * ∑ i, potentialField g (μ_M : Measure (Space d)) (X i)) :=
              mul_le_mul_of_nonneg_right hCM_lo (Real.exp_pos _).le
      have hEM_lo : -((η₁ / 16) * L_M ^ k * (∏ i, ρ_M (X i))) ≤
          Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
            (N : ℝ) * ∑ i, V (X i))) * E_M := by
        have hpos := (Real.exp_pos (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
          (N : ℝ) * ∑ i, V (X i)))).le
        have h1 : Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
            (N : ℝ) * ∑ i, V (X i))) * (-|E_M|) ≤
            Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
              (N : ℝ) * ∑ i, V (X i))) * E_M :=
          mul_le_mul_of_nonneg_left (neg_abs_le E_M) hpos
        linarith only [h1, hEM_term]
      have hlin : (Real.exp (-(η₁ / 8)) - η₁ / 16) * L_M ^ k * (∏ i : Fin k, ρ_M (X i)) =
          Real.exp (-(η₁ / 8)) * L_M ^ k * (∏ i : Fin k, ρ_M (X i)) -
            (η₁ / 16) * L_M ^ k * (∏ i : Fin k, ρ_M (X i)) := by ring
      linarith only [hmain_lo, hEM_lo, hlin]
    · have hmain_hi :
          Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
            (N : ℝ) * ∑ i, V (X i))) *
            (C_M * Real.exp (-2 * θ_M * ∑ i, potentialField g (μ_M : Measure (Space d)) (X i))) ≤
          Real.exp (η₁ / 16) * L_M ^ k * (∏ i : Fin k, ρ_M (X i)) := by
        rw [mul_left_comm _ C_M, ← Real.exp_add]
        calc C_M * Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
              (N : ℝ) * ∑ i, V (X i)) +
              -2 * θ_M * ∑ i, potentialField g (μ_M : Measure (Space d)) (X i))
            ≤ Real.exp (η₁ / 16) * (L_M ^ k * (∏ i, ρ_M (X i))) := by
              refine mul_le_mul hCM_hi ?_ (Real.exp_pos _).le (Real.exp_pos _).le
              rw [hprod_ρ]
              refine Real.exp_le_exp.mpr ?_
              have hg_term : -(β N) *
                  ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X i - X j) ≤ 0 := by
                nlinarith only [hβ_pos N, hg_sum_nn]
              linarith only [hg_term]
          _ = Real.exp (η₁ / 16) * L_M ^ k * (∏ i, ρ_M (X i)) := by ring
      have hEM_hi :
          Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
            (N : ℝ) * ∑ i, V (X i))) * E_M ≤
          (η₁ / 16) * L_M ^ k * (∏ i, ρ_M (X i)) := by
        have hpos := (Real.exp_pos (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
          (N : ℝ) * ∑ i, V (X i)))).le
        have h1 : Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
            (N : ℝ) * ∑ i, V (X i))) * E_M ≤
            Real.exp (-(β N) * ((∑ i, ∑ j ∈ Finset.univ.erase i, g (X i - X j)) +
              (N : ℝ) * ∑ i, V (X i))) * |E_M| :=
          mul_le_mul_of_nonneg_left (le_abs_self E_M) hpos
        linarith only [h1, hEM_term]
      linarith only [hmain_hi, hEM_hi]
  have hint_prod_one :
      (∫ X : Fin k → Space d, ∏ i : Fin k, ρ_M (X i) ∂Measure.pi (fun _ ↦ volume)) = 1 := by
    rw [integral_pi_prod ρ_M hρ_int, hρ_prob, one_pow]
  have hmono_lo : (Real.exp (-(η₁ / 8)) - η₁ / 16) * L_M ^ k ≤
      ∫ X : Fin k → Space d, I_fn X ∂Measure.pi (fun _ ↦ volume) := by
    have h0 := integral_mono (hprod_ρ_int.const_mul ((Real.exp (-(η₁ / 8)) - η₁ / 16) * L_M ^ k))
      hI_int (fun X ↦ by simpa only [mul_assoc] using (h_pt X).1)
    rw [integral_const_mul, hint_prod_one, mul_one] at h0
    exact h0
  have hmono_hi : (∫ X : Fin k → Space d, I_fn X ∂Measure.pi (fun _ ↦ volume)) ≤
      (Real.exp (η₁ / 16) + η₁ / 16) * L_M ^ k := by
    have h0 := integral_mono hI_int
      (hprod_ρ_int.const_mul ((Real.exp (η₁ / 16) + η₁ / 16) * L_M ^ k))
      (fun X ↦ by simpa only [mul_assoc] using (h_pt X).2)
    rw [integral_const_mul, hint_prod_one, mul_one] at h0
    exact h0
  set S_I : ℝ := ∫ X : Fin k → Space d, I_fn X ∂Measure.pi (fun _ ↦ volume)
  have hint_lo : (1 - η₁ / 2) * L_M ^ k ≤ S_I := by
    have hexp_lo : 1 - η₁ / 8 ≤ Real.exp (-(η₁ / 8)) := by
      have := Real.add_one_le_exp (-(η₁ / 8))
      linarith only [this]
    have hpos_L : 0 < L_M ^ k := pow_pos hLM_pos k
    have hmul : (1 - η₁ / 2) * L_M ^ k ≤ (Real.exp (-(η₁ / 8)) - η₁ / 16) * L_M ^ k := by
      nlinarith only [hexp_lo, hpos_L, hη₁_pos]
    linarith only [hmul, hmono_lo]
  have hint_hi : S_I ≤ (1 + η₁ / 4) * L_M ^ k := by
    have hexp_hi : Real.exp (η₁ / 16) ≤ 1 + η₁ / 8 := by
      have h := Real.add_one_le_exp (-(η₁ / 16))
      rw [Real.exp_neg] at h
      have h2 : 1 - η₁ / 16 ≤ (Real.exp (η₁ / 16))⁻¹ := by linarith only [h]
      rw [le_inv_comm₀ (by linarith only [hη₁_half]) (Real.exp_pos _)] at h2
      have hinv : (1 - η₁ / 16)⁻¹ ≤ 1 + η₁ / 8 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith only [hη₁_half])]
        nlinarith only [hη₁_pos, hη₁_half]
      linarith only [h2, hinv]
    have hpos_L : 0 < L_M ^ k := pow_pos hLM_pos k
    have hmul : (Real.exp (η₁ / 16) + η₁ / 16) * L_M ^ k ≤ (1 + η₁ / 4) * L_M ^ k := by
      nlinarith only [hexp_hi, hpos_L, hη₁_pos]
    linarith only [hmul, hmono_hi]
  have hint_I_pos : 0 < S_I := by
    have : 0 < (1 - η₁ / 2) * L_M ^ k :=
      mul_pos (by linarith only [hη₁_half]) (pow_pos hLM_pos k)
    linarith only [this, hint_lo]
  set R_ratio : ℝ := S_I⁻¹ * L_M ^ k
  have hR_pos : 0 < R_ratio := mul_pos (inv_pos.mpr hint_I_pos) (pow_pos hLM_pos k)
  refine ⟨hk_lt, hθM, R_ratio, hR_pos, ?_, ?_⟩
  · have hZ_div :
        partitionFunction g V_tilde (N - k) (β N) / partitionFunction g V N (β N) = S_I⁻¹ := by
      rw [hZN_eq, div_mul_eq_div_div, div_self hZM_pos.ne', one_div]
    rw [hZ_div, zpow_neg, zpow_natCast]
    dsimp only [R_ratio, L_M]
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hLM_pos.ne'), mul_one]
  · have hpos_L : 0 < L_M ^ k := pow_pos hLM_pos k
    have hlo_R : -η ≤ R_ratio - 1 := by
      have hmul : (1 - η₁) * S_I ≤ (1 - η₁) * ((1 + η₁ / 4) * L_M ^ k) :=
        mul_le_mul_of_nonneg_left hint_hi (by linarith only [hη₁_half])
      have hcoef : (1 - η₁) * (1 + η₁ / 4) ≤ 1 := by nlinarith only [hη₁_pos]
      have hmul2 : ((1 - η₁) * (1 + η₁ / 4)) * L_M ^ k ≤ 1 * L_M ^ k :=
        mul_le_mul_of_nonneg_right hcoef hpos_L.le
      have h1 : (1 - η₁) * S_I ≤ L_M ^ k := by linarith only [hmul, hmul2]
      have h2 : 1 - η₁ ≤ R_ratio := by
        dsimp only [R_ratio]
        rw [← div_eq_inv_mul, le_div_iff₀ hint_I_pos]
        exact h1
      linarith only [h2, hη₁_le]
    have hhi_R : R_ratio - 1 ≤ η := by
      have hmul : (1 + η₁) * ((1 - η₁ / 2) * L_M ^ k) ≤ (1 + η₁) * S_I :=
        mul_le_mul_of_nonneg_left hint_lo (by linarith only [hη₁_pos])
      have hcoef : 1 ≤ (1 + η₁) * (1 - η₁ / 2) := by nlinarith only [hη₁_pos, hη₁_half]
      have hmul2 : 1 * L_M ^ k ≤ ((1 + η₁) * (1 - η₁ / 2)) * L_M ^ k :=
        mul_le_mul_of_nonneg_right hcoef hpos_L.le
      have h1 : L_M ^ k ≤ (1 + η₁) * S_I := by linarith only [hmul, hmul2]
      have h2 : R_ratio ≤ 1 + η₁ := by
        dsimp only [R_ratio]
        rw [← div_eq_inv_mul, div_le_iff₀ hint_I_pos]
        exact h1
      linarith only [h2, hη₁_le]
    exact abs_le.mpr ⟨hlo_R, hhi_R⟩

end PartitionRatio

end Papers.arxiv_2405_02625
