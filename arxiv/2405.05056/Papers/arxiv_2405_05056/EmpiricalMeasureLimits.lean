module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.EquilibriumExistence
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Papers.arxiv_2405_05056.ConcentrationSets
import Papers.arxiv_2405_05056.EnsemblePartition
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Empirical Measure Tightness and Energy Bound on `A_{N, η}`

This module formalizes Lemma `lem:measures_for_AN_converge` from Section 3.2 of Khalkhali,
Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled to fermions*
(`arXiv:2405.05056`): any sequence of empirical spectral measures supported on `A_{N, η}` is tight
and admits a weakly convergent subsequence whose limit has multi-trace energy at most `E + η`,
proved under standard Lean axioms.

## Main declarations

* `exists_subseq_empiricalMeasure_aSet_tendsto`: weak subsequential convergence and energy bound
  `multiTraceEnergy β k U ν ≤ E + η` for empirical measures of configurations in `A_{N, η}`.

## Source correspondence

* Lemma `lem:measures_for_AN_converge` (`main.tex`,
  lines 709–745).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section EmpiricalMeasures

private theorem permAvg_one_eq_avg {n : ℕ} (_hn : 1 ≤ n) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    permAvg 1 n (fun z : Fin 1 → ℝ ↦ f (z 0)) x = (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) := by
  rw [permAvg_apply, Nat.descFactorial_one]
  congr 1
  let e : (Fin 1 ↪ Fin n) ≃ Fin n :=
    { toFun := fun ι ↦ ι 0
      invFun := fun i ↦ ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
      left_inv := fun ι ↦ by ext j; rw [Fin.eq_zero j]; rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ rfl

private theorem symmAvg_avg_coord {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (f : ℝ → ℝ)
    (z : Fin N → ℝ) :
    symmAvg k N (fun x : Fin k → ℝ ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, f (x i)) z =
      (N : ℝ)⁻¹ * ∑ r : Fin N, f (z r) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ i : Fin k, symmAvg k N (fun x : Fin k → ℝ ↦ f (x i)) z =
      (N : ℝ)⁻¹ * ∑ r : Fin N, f (z r) := fun i ↦ by
    let σ : Equiv.Perm (Fin k) := Equiv.swap i ⟨0, hk⟩
    have hcomp : (fun x : Fin k → ℝ ↦ f (x i)) =
        (fun x : Fin k → ℝ ↦ f (x ⟨0, hk⟩)) ∘ (fun x ↦ x ∘ σ) := by
      ext x; simp [σ]
    rw [hcomp]
    have hinv : symmAvg k N ((fun x : Fin k → ℝ ↦ f (x ⟨0, hk⟩)) ∘ fun x ↦ x ∘ σ) z =
        symmAvg k N (fun x : Fin k → ℝ ↦ f (x ⟨0, hk⟩)) z := by
      rw [symmAvg_apply, symmAvg_apply]
      congr 1
      let e : (Fin k → Fin N) ≃ (Fin k → Fin N) := Equiv.piCongrLeft' (fun _ ↦ Fin N) σ
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      change f (z (ι (σ.symm (σ ⟨0, hk⟩)))) = f (z (ι ⟨0, hk⟩))
      simp
    rw [hinv]
    exact symmAvg_one_coord hk hN f z
  rw [symmAvg_apply]
  have hswap : ∑ ι : Fin k → Fin N, (k : ℝ)⁻¹ * ∑ i : Fin k, f ((z ∘ ι) i) =
      ∑ i : Fin k, (k : ℝ)⁻¹ * ∑ ι : Fin k → Fin N, f (z (ι i)) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  have hsum : ∑ i : Fin k, ((N : ℝ) ^ k)⁻¹ * ((k : ℝ)⁻¹ * ∑ ι : Fin k → Fin N, f (z (ι i))) =
      ∑ _ : Fin k, (k : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ r : Fin N, f (z r)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_left_comm ((N : ℝ) ^ k)⁻¹]
      congr 1
      have hsi := h1 i
      rw [symmAvg_apply] at hsi
      exact hsi
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hk0, one_mul]

/-- Tightness and asymptotic energy bound for empirical measures of configurations in `A_{N, η}`
(`lem:measures_for_AN_converge`): along any strictly increasing dimension sequence `φ` with
`y j ∈ A_{φ j, η}`, a further subsequence of empirical measures converges weakly to a probability
measure `ν` with `multiTraceEnergy β k U ν ≤ E + η`. -/
theorem exists_subseq_empiricalMeasure_aSet_tendsto {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (η : ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    [∀ j, NeZero (φ j)] {y : ∀ j, Fin (φ j) → ℝ}
    (hy : ∀ j, y j ∈ aSet β k U (minEnergy β k U).toReal η (φ j)) :
    ∃ (ψ : ℕ → ℕ) (ν : ProbabilityMeasure ℝ),
      StrictMono ψ ∧
      Tendsto (fun j ↦ TauCeti.Probability.empiricalMeasureOfFintype (y (ψ j))) atTop (𝓝 ν) ∧
      multiTraceEnergy β k U ν ≤ (((minEnergy β k U).toReal + η : ℝ) : EReal) := by
  let E := (minEnergy β k U).toReal
  let νseq : ℕ → ProbabilityMeasure ℝ := fun j ↦
    TauCeti.Probability.empiricalMeasureOfFintype (y j)
  obtain ⟨b, hb_u⟩ := exists_lower_bound_sub_log h.β_pos.le h.continuous_u h.tendsto_u_sub_log
  have hb_E : ∀ x : Fin k → ℝ, (b : EReal) ≤ energyIntegrand β k U x := fun x ↦ by
    by_cases hx : x ∈ diagonalPairSet k
    · rw [energyIntegrand_of_mem_diagonal h.k_ge_two U hx]; exact le_top
    · rw [energyIntegrand_of_not_mem_diagonal U hx, EReal.coe_le_coe_iff]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.k_ge_two; omega)
      have hsum : (k : ℝ) * b ≤ ∑ i : Fin k, (h.u (x i) - (β / 2) * Real.log (1 + x i ^ 2)) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hb_u (x i)
      have hmul_b :
          b ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, (h.u (x i) - (β / 2) * Real.log (1 + x i ^ 2)) := by
        calc b = (k : ℝ)⁻¹ * ((k : ℝ) * b) := by field_simp [hk0]
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
      exact hmul_b.trans (sub_permAvg_uVdm_ge h.β_pos.le h.k_ge_two h.U_ge_u hx)
  let w : ℝ → ℝ := fun t ↦ h.u t - (β / 2) * Real.log (1 + t ^ 2) - b
  have hw_nn : ∀ t : ℝ, 0 ≤ w t := fun t ↦ sub_nonneg.mpr (hb_u t)
  have hw_cont : Continuous w :=
    (h.continuous_u.sub (continuous_const.mul
      (Continuous.log (by fun_prop) fun _ ↦ by positivity))).sub continuous_const
  have hw_avg : ∀ j : ℕ, ((φ j : ℝ)⁻¹ * ∑ i : Fin (φ j), w (y j i)) ≤ E + η - b := fun j ↦ by
    have hpos : 1 ≤ φ j := Nat.pos_of_ne_zero (NeZero.ne (φ j))
    have hyj := hy j
    by_cases hN2 : φ j < 2
    · have hN1 : φ j = 1 := by omega
      have hle := (mem_aSet_iff.mp hyj).2
      rw [permAvg_of_lt hN2, sub_zero] at hle
      have hge := (symmAvg_ge_avg_u h hpos (y j)).trans hle
      have hl_nn : 0 ≤ ∑ i : Fin (φ j), (β / 2) * Real.log (1 + (y j i) ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [h.β_pos])
          (Real.log_nonneg (by linarith [sq_nonneg (y j i)]))
      dsimp [w]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_sub, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
      linarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (φ j))) hl_nn]
    · push Not at hN2
      have hoff := aSet_subset_compl_diagonalPairSet β k U E η (φ j) hyj
      have hdiff := (sub_le_sub (symmAvg_ge_avg_u h hpos (y j))
        (permAvg_uVdm_le_avg_log h.β_pos.le hN2 hoff)).trans (mem_aSet_iff.mp hyj).2
      rw [← mul_sub, ← Finset.sum_sub_distrib] at hdiff
      dsimp [w]
      rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
      linarith
  have hbEη : b ≤ E + η := by
    have h0 : 0 ≤ (φ 0 : ℝ)⁻¹ * ∑ i : Fin (φ 0), w (y 0 i) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hw_nn _)
    linarith [hw_avg 0]
  have hlint_w : ∀ j : ℕ,
      ∫⁻ t : ℝ, ENNReal.ofReal (w t) ∂(νseq j : Measure ℝ) ≤ ENNReal.ofReal (E + η - b) :=
    fun j ↦ by
      have hpos : 0 < φ j := Nat.pos_of_ne_zero (NeZero.ne (φ j))
      have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ (νseq j : Measure ℝ)) 0
      have heq1 : ∫⁻ t : ℝ, ENNReal.ofReal (w t) ∂(νseq j : Measure ℝ) =
          ∫⁻ z : Fin 1 → ℝ, ENNReal.ofReal (w (z 0))
            ∂(Measure.pi fun _ : Fin 1 ↦ (νseq j : Measure ℝ)) :=
        (hmp.lintegral_comp (f := fun t ↦ ENNReal.ofReal (w t))
          hw_cont.measurable.ennreal_ofReal).symm
      have hlint_pi := lintegral_pi_empiricalMeasureOfFintype 1
        (f := fun z : Fin 1 → ℝ ↦ ENNReal.ofReal (w (z 0)))
        (hw_cont.measurable.comp (measurable_pi_apply 0)).ennreal_ofReal (y j)
      rw [heq1]; change _ ≤ _
      rw [show (Measure.pi fun _ : Fin 1 ↦ (νseq j : Measure ℝ)) =
          Measure.pi fun _ : Fin 1 ↦
            (TauCeti.Probability.empiricalMeasureOfFintype (y j) : Measure ℝ) from rfl,
        hlint_pi, pow_one]
      let e1 : (Fin 1 → Fin (φ j)) ≃ Fin (φ j) := Equiv.funUnique (Fin 1) (Fin (φ j))
      have hsum1 : (∑ ι : Fin 1 → Fin (φ j), ENNReal.ofReal (w ((y j ∘ ι) 0))) =
          ∑ i : Fin (φ j), ENNReal.ofReal (w (y j i)) := by
        rw [← e1.symm.sum_comp]; exact Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hsum1, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn _,
        show ((φ j : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((φ j : ℝ)⁻¹) by
          rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hpos), ENNReal.ofReal_natCast],
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hw_avg j)
  have htight : IsTightMeasureSet {x : Measure ℝ | ∃ μ ∈ Set.range νseq, (μ : Measure ℝ) = x} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ by rw [hε_top]; exact le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      let C₀ : ℝ := E + η - b
      have hC₀_nn : 0 ≤ C₀ := sub_nonneg.mpr hbEη
      let L : ℝ := C₀ / ε.toReal + 1
      have hL_pos : 0 < L := by positivity
      have htend_w : Tendsto w (cocompact ℝ) atTop :=
        (Filter.tendsto_atTop_mono (fun t ↦ by
          nlinarith [Real.log_nonneg (by linarith [sq_nonneg t] : (1 : ℝ) ≤ 1 + t ^ 2),
            le_max_left β 2]) h.tendsto_u_sub_log).atTop_add tendsto_const_nhds
      obtain ⟨R, _, hR⟩ := exists_Icc_of_tendsto_cocompact htend_w L
      refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have hmarkov : ENNReal.ofReal L * (νseq j : Measure ℝ) (Set.Icc (-R) R)ᶜ ≤
          ENNReal.ofReal C₀ := by
        calc ENNReal.ofReal L * (νseq j : Measure ℝ) (Set.Icc (-R) R)ᶜ
            = ∫⁻ _ in (Set.Icc (-R) R)ᶜ, ENNReal.ofReal L ∂(νseq j : Measure ℝ) :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ t in (Set.Icc (-R) R)ᶜ, ENNReal.ofReal (w t) ∂(νseq j : Measure ℝ) :=
              setLIntegral_mono' measurableSet_Icc.compl fun t ht ↦
                ENNReal.ofReal_le_ofReal (hR t ht)
          _ ≤ ∫⁻ t, ENNReal.ofReal (w t) ∂(νseq j : Measure ℝ) := setLIntegral_le_lintegral _ _
          _ ≤ ENNReal.ofReal C₀ := hlint_w j
      have hdiv : (νseq j : Measure ℝ) (Set.Icc (-R) R)ᶜ ≤
          ENNReal.ofReal C₀ / ENNReal.ofReal L :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hL_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
      refine hdiv.trans ?_
      rw [← ENNReal.ofReal_div_of_pos hL_pos, ← ENNReal.ofReal_toReal hε_top]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hL_pos).mpr
        (by have : ε.toReal * L = C₀ + ε.toReal := by dsimp [L]; field_simp [hε_pos.ne']
            linarith))
  obtain ⟨ν, _, ψ, hψ, htend_ν⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
      (x := νseq) (fun j ↦ subset_closure ⟨j, rfl⟩)
  refine ⟨ψ, ν, hψ, htend_ν, ?_⟩
  let l1 : ℝ → ℝ := fun t ↦ (β / 2) * Real.log (1 + t ^ 2)
  have hl1_cont : Continuous l1 :=
    continuous_const.mul (Continuous.log (by fun_prop) fun _ ↦ by positivity)
  let Lk : (Fin k → ℝ) → ℝ := permAvg 1 k (fun z : Fin 1 → ℝ ↦ l1 (z 0))
  have hk1 : 1 ≤ k := by have := h.k_ge_two; omega
  have hLk_eq : ∀ x : Fin k → ℝ, Lk x = (k : ℝ)⁻¹ * ∑ i : Fin k, l1 (x i) :=
    permAvg_one_eq_avg hk1 l1
  have hLk_cont : Continuous Lk := continuous_permAvg (hl1_cont.comp (continuous_apply 0))
  let A_fn : (Fin k → ℝ) → ℝ := fun x ↦ U x - Lk x - b
  have hA_cont : Continuous A_fn := (h.continuous_U.sub hLk_cont).sub continuous_const
  have hA_nn : ∀ x : Fin k → ℝ, 0 ≤ A_fn x := fun x ↦ by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hU_avg : (k : ℝ)⁻¹ * ∑ i : Fin k, h.u (x i) ≤ U x := by
      have : ∑ i : Fin k, h.u (x i) ≤ (k : ℝ) * U x := by
        simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h.U_ge_u i x
      calc (k : ℝ)⁻¹ * ∑ i : Fin k, h.u (x i) ≤ (k : ℝ)⁻¹ * ((k : ℝ) * U x) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = U x := by field_simp [hk0]
    have hw_sum : (k : ℝ) * b ≤ ∑ i : Fin k, (h.u (x i) - l1 (x i)) := by
      simpa [l1, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hb_u (x i)
    have hb_avg : b ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, h.u (x i) - Lk x := by
      rw [hLk_eq x, ← mul_sub, ← Finset.sum_sub_distrib,
        show b = (k : ℝ)⁻¹ * ((k : ℝ) * b) by field_simp [hk0]]
      exact mul_le_mul_of_nonneg_left hw_sum (by positivity)
    dsimp [A_fn]; linarith
  let B_fn : (Fin k → ℝ) → ℝ≥0∞ := fun x ↦
    (energyIntegrand β k Lk x - ((0 : ℝ) : EReal)).toENNReal
  have hB_lsc : LowerSemicontinuous B_fn :=
    lowerSemicontinuous_shiftedEnergyIntegrand h.β_pos h.k_ge_two hLk_cont 0
  have hB_off : ∀ {x : Fin k → ℝ}, x ∉ diagonalPairSet k →
      B_fn x = ENNReal.ofReal (Lk x - permAvg 2 k (uVdm β) x) := fun {x} hx ↦ by
    dsimp [B_fn]
    rw [energyIntegrand_of_not_mem_diagonal Lk hx, sub_zero,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have hsplit_int : ∀ x : Fin k → ℝ,
      (energyIntegrand β k U x - (b : EReal)).toENNReal =
        ENNReal.ofReal (A_fn x) + B_fn x := fun x ↦ by
    by_cases hx : x ∈ diagonalPairSet k
    · dsimp [B_fn]
      rw [energyIntegrand_of_mem_diagonal h.k_ge_two U hx,
        energyIntegrand_of_mem_diagonal h.k_ge_two Lk hx, sub_eq_add_neg, sub_eq_add_neg,
        EReal.top_add_of_ne_bot (by simp), EReal.top_add_of_ne_bot (by simp), EReal.toENNReal_top,
        add_top]
    · have hB_nn : 0 ≤ Lk x - permAvg 2 k (uVdm β) x := by
        rw [hLk_eq x]; exact sub_nonneg.mpr (permAvg_uVdm_le_avg_log h.β_pos.le h.k_ge_two hx)
      rw [energyIntegrand_of_not_mem_diagonal U hx, ← EReal.coe_sub,
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe, hB_off hx,
        ← ENNReal.ofReal_add (hA_nn x) hB_nn]
      congr 1; dsimp [A_fn]; ring
  let H_trunc : ℕ → (Fin k → ℝ) → ℝ≥0∞ := fun M x ↦
    ENNReal.ofReal (A_fn x) + min (M : ℝ≥0∞) (B_fn x)
  have hH_lsc : ∀ M : ℕ, LowerSemicontinuous (H_trunc M) := fun M ↦
    (ENNReal.continuous_ofReal.comp hA_cont).lowerSemicontinuous.add
      (lowerSemicontinuous_const.inf hB_lsc)
  have hH_mono : Monotone H_trunc := fun M₁ M₂ h12 x ↦ by
    dsimp only [H_trunc]
    exact _root_.add_le_add_right (min_le_min_right (B_fn x) (Nat.cast_le.mpr h12)) _
  have hH_sup : ∀ x : Fin k → ℝ,
      (⨆ M : ℕ, H_trunc M x) = (energyIntegrand β k U x - (b : EReal)).toENNReal := fun x ↦ by
    dsimp [H_trunc]
    rw [← ENNReal.add_iSup, hsplit_int x]
    congr 1
    refine le_antisymm (iSup_le fun _ ↦ min_le_right _ _) ?_
    by_cases htop : B_fn x = ⊤
    · rw [htop]; simp_rw [min_top_right]; exact ENNReal.iSup_natCast.ge
    · let M₀ : ℕ := Nat.ceil (B_fn x).toReal
      have hle_M : B_fn x ≤ (M₀ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      exact (min_eq_right hle_M).symm.trans_le (le_iSup (fun M : ℕ ↦ min (M : ℝ≥0∞) (B_fn x)) M₀)
  have hM_bound : ∀ M : ℕ,
      ∫⁻ x : Fin k → ℝ, H_trunc M x ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure ℝ)) ≤
        ENNReal.ofReal (E + η - b) := fun M ↦ by
    let Φ_M : ProbabilityMeasure ℝ → ℝ≥0∞ := fun μ ↦
      ∫⁻ x : Fin k → ℝ, H_trunc M x ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ))
    have hΦ_lsc : LowerSemicontinuous Φ_M := by
      have hl := TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure (hH_lsc M)
      have hc : Continuous fun μ : ProbabilityMeasure ℝ ↦
          ProbabilityMeasure.pi (fun _ : Fin k ↦ μ) :=
        ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ continuous_id)
      have heq_Φ : Φ_M =
          (fun p : ProbabilityMeasure (Fin k → ℝ) ↦
            ∫⁻ x : Fin k → ℝ, H_trunc M x ∂(p : Measure (Fin k → ℝ))) ∘
          (fun μ : ProbabilityMeasure ℝ ↦ ProbabilityMeasure.pi (fun _ : Fin k ↦ μ)) := by
        ext μ; simp [Φ_M, ProbabilityMeasure.toMeasure_pi]
      rw [heq_Φ]; exact hl.comp hc
    have hliminf : Φ_M ν ≤ liminf (fun j ↦ Φ_M (νseq (ψ j))) atTop :=
      (hΦ_lsc.le_liminf ν).trans
        (by simpa [Function.comp_def] using htend_ν.liminf_le_liminf_comp (u := Φ_M))
    let upper_seq : ℕ → ℝ≥0∞ := fun j ↦
      ENNReal.ofReal ((E + η - b) +
        (1 - (Nat.descFactorial (φ (ψ j)) k : ℝ) / (φ (ψ j) : ℝ) ^ k) * (M : ℝ))
    have htend_upper : Tendsto upper_seq atTop (𝓝 (ENNReal.ofReal (E + η - b))) := by
      have h1 : Tendsto (fun j : ℕ ↦ (E + η - b) +
          (1 - (Nat.descFactorial (φ (ψ j)) k : ℝ) / (φ (ψ j) : ℝ) ^ k) * (M : ℝ))
          atTop (𝓝 ((E + η - b) + (1 - 1) * (M : ℝ))) :=
        tendsto_const_nhds.add (((tendsto_const_nhds.sub
          ((tendsto_descFactorial_div_pow_one k).comp (hφ.comp hψ).tendsto_atTop))).mul
          tendsto_const_nhds)
      have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      simpa [upper_seq, Function.comp_def] using h2
    have hev_le : ∀ᶠ j in atTop, Φ_M (νseq (ψ j)) ≤ upper_seq j := by
      filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (eventually_ge_atTop k)] with j hkN
      let N : ℕ := φ (ψ j)
      let z : Fin N → ℝ := y (ψ j)
      have hN2 : 2 ≤ N := h.k_ge_two.trans hkN
      have hNk_pos : 0 < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
      dsimp [Φ_M]
      rw [lintegral_pi_empiricalMeasureOfFintype k (hH_lsc M).measurable z]
      classical
      let Sinj : Finset (Fin k → Fin N) := Finset.univ.filter Function.Injective
      rcases card_filter_injective_fin k N with ⟨_, hcard_compl, hdesc_le⟩
      have hz_inj : Function.Injective z :=
        not_mem_diagonalPairSet_iff_injective.mp
          (aSet_subset_compl_diagonalPairSet β k U E η N (hy (ψ j)))
      let b_real : (Fin k → ℝ) → ℝ := fun x ↦ Lk x - permAvg 2 k (uVdm β) x
      have hb_inj_nn : ∀ ι ∈ Sinj, 0 ≤ b_real (z ∘ ι) := fun ι hι ↦ by
        have hinj_comp : Function.Injective (z ∘ ι) := hz_inj.comp (Finset.mem_filter.mp hι).2
        have hoff : z ∘ ι ∉ diagonalPairSet k :=
          not_mem_diagonalPairSet_iff_injective.mpr hinj_comp
        dsimp [b_real]; rw [hLk_eq]
        exact sub_nonneg.mpr (permAvg_uVdm_le_avg_log h.β_pos.le h.k_ge_two hoff)
      have hsum_le : ∑ ι : Fin k → Fin N, H_trunc M (z ∘ ι) ≤
          ENNReal.ofReal ((∑ ι : Fin k → Fin N, A_fn (z ∘ ι)) +
            (∑ ι ∈ Sinj, b_real (z ∘ ι)) +
            ((N ^ k - Nat.descFactorial N k : ℕ) : ℝ) * (M : ℝ)) := by
        have hA_split : ∑ ι : Fin k → Fin N, A_fn (z ∘ ι) =
            (∑ ι ∈ Finset.univ \ Sinj, A_fn (z ∘ ι)) + ∑ ι ∈ Sinj, A_fn (z ∘ ι) :=
          (Finset.sum_sdiff (Finset.subset_univ Sinj)).symm
        have hinj_sum : ∑ ι ∈ Sinj, min (M : ℝ≥0∞) (B_fn (z ∘ ι)) ≤
            ENNReal.ofReal (∑ ι ∈ Sinj, b_real (z ∘ ι)) := by
          rw [ENNReal.ofReal_sum_of_nonneg hb_inj_nn]
          refine Finset.sum_le_sum fun ι hι ↦ (min_le_right _ _).trans_eq ?_
          have hoff : z ∘ ι ∉ diagonalPairSet k :=
            not_mem_diagonalPairSet_iff_injective.mpr (hz_inj.comp (Finset.mem_filter.mp hι).2)
          exact hB_off hoff
        have hcompl_sum : ∑ ι ∈ Finset.univ \ Sinj, min (M : ℝ≥0∞) (B_fn (z ∘ ι)) ≤
            ENNReal.ofReal (((N ^ k - Nat.descFactorial N k : ℕ) : ℝ) * (M : ℝ)) := by
          refine (Finset.sum_le_sum (g := fun _ ↦ (M : ℝ≥0∞)) fun _ _ ↦ min_le_left _ _).trans_eq ?_
          rw [Finset.sum_const, hcard_compl, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        have hnn1 : 0 ≤ ∑ ι : Fin k → Fin N, A_fn (z ∘ ι) :=
          Finset.sum_nonneg fun ι _ ↦ hA_nn (z ∘ ι)
        have hnn2 : 0 ≤ ∑ ι ∈ Sinj, b_real (z ∘ ι) := Finset.sum_nonneg hb_inj_nn
        have hnn3 : 0 ≤ ((N ^ k - Nat.descFactorial N k : ℕ) : ℝ) * (M : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc ∑ ι : Fin k → Fin N, H_trunc M (z ∘ ι)
            = ENNReal.ofReal (∑ ι : Fin k → Fin N, A_fn (z ∘ ι)) +
                ∑ ι : Fin k → Fin N, min (M : ℝ≥0∞) (B_fn (z ∘ ι)) := by
              rw [Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun ι _ ↦ hA_nn (z ∘ ι)]
          _ = ENNReal.ofReal (∑ ι : Fin k → Fin N, A_fn (z ∘ ι)) +
                ((∑ ι ∈ Finset.univ \ Sinj, min (M : ℝ≥0∞) (B_fn (z ∘ ι))) +
                  ∑ ι ∈ Sinj, min (M : ℝ≥0∞) (B_fn (z ∘ ι))) := by
              rw [Finset.sum_sdiff (Finset.subset_univ Sinj)]
          _ ≤ ENNReal.ofReal ((∑ ι : Fin k → Fin N, A_fn (z ∘ ι)) +
                ((N ^ k - Nat.descFactorial N k : ℕ) : ℝ) * (M : ℝ) +
                ∑ ι ∈ Sinj, b_real (z ∘ ι)) := by
              rw [ENNReal.ofReal_add (add_nonneg hnn1 hnn3) hnn2,
                ENNReal.ofReal_add hnn1 hnn3, add_assoc]
              exact add_le_add le_rfl (add_le_add hcompl_sum hinj_sum)
          _ = ENNReal.ofReal ((∑ ι : Fin k → Fin N, A_fn (z ∘ ι)) +
                (∑ ι ∈ Sinj, b_real (z ∘ ι)) +
                ((N ^ k - Nat.descFactorial N k : ℕ) : ℝ) * (M : ℝ)) := by
              congr 1; ring
      have hNpow_coe : ((N : ℝ≥0∞) ^ k)⁻¹ = ENNReal.ofReal (((N : ℝ) ^ k)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hNk_pos, ENNReal.ofReal_pow (Nat.cast_nonneg N),
          ENNReal.ofReal_natCast]
      refine (mul_le_mul_of_nonneg_left hsum_le zero_le).trans ?_
      rw [hNpow_coe, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hA_symm : ((N : ℝ) ^ k)⁻¹ * ∑ ι : Fin k → Fin N, A_fn (z ∘ ι) =
          symmAvg k N U z - symmAvg k N Lk z - b := by
        rw [← symmAvg_apply]
        have h1 : symmAvg k N A_fn z =
            symmAvg k N (fun x ↦ U x - Lk x) z - symmAvg k N (fun _ ↦ b) z :=
          symmAvg_sub k N (fun x ↦ U x - Lk x) (fun _ ↦ b) z
        rw [h1, symmAvg_sub k N U Lk z, symmAvg_const (Or.inl (by omega : 0 < N))]
      have hdesc_pos : 0 < (Nat.descFactorial N k : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkN)
      have hinv_le : ((N : ℝ) ^ k)⁻¹ ≤ (Nat.descFactorial N k : ℝ)⁻¹ :=
        inv_anti₀ hdesc_pos (by exact_mod_cast hdesc_le)
      let embEquiv : (Fin k ↪ Fin N) ≃ Sinj :=
        { toFun := fun e ↦ ⟨⇑e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩⟩
          invFun := fun ι ↦ ⟨ι.1, (Finset.mem_filter.mp ι.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hSinj_perm : (Nat.descFactorial N k : ℝ)⁻¹ * ∑ ι ∈ Sinj, b_real (z ∘ ι) =
          permAvg k N b_real z := by
        rw [permAvg_apply]
        congr 1
        rw [← Finset.sum_coe_sort Sinj, ← embEquiv.sum_comp]
        rfl
      have hperm_b : permAvg k N b_real z = symmAvg k N Lk z - permAvg 2 N (uVdm β) z := by
        have hperm_vdm : permAvg k N (permAvg 2 k (uVdm β)) z = permAvg 2 N (uVdm β) z :=
          permAvg_permAvg_two h.k_ge_two hkN (uVdm β) z
        rw [permAvg_sub k N Lk (permAvg 2 k (uVdm β)) z,
          show permAvg k N Lk z = permAvg 1 N (fun w : Fin 1 → ℝ ↦ l1 (w 0)) z from
            permAvg_permAvg hk1 hkN _ z,
          hperm_vdm,
          permAvg_one_eq_avg (by omega) l1 z,
          show Lk = fun x : Fin k → ℝ ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, l1 (x i) from funext hLk_eq,
          symmAvg_avg_coord hk1 (by omega) l1 z]
      have hB_inj_le : ((N : ℝ) ^ k)⁻¹ * ∑ ι ∈ Sinj, b_real (z ∘ ι) ≤
          symmAvg k N Lk z - permAvg 2 N (uVdm β) z :=
        (mul_le_mul_of_nonneg_right hinv_le (Finset.sum_nonneg hb_inj_nn)).trans_eq
          (hSinj_perm.trans hperm_b)
      have hcompl_eq : ((N : ℝ) ^ k)⁻¹ * (((N ^ k - Nat.descFactorial N k : ℕ) : ℝ) * (M : ℝ)) =
          (1 - (Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k) * (M : ℝ) := by
        rw [Nat.cast_sub hdesc_le, Nat.cast_pow]; field_simp [hNk_pos.ne']
      have hz_aSet := (mem_aSet_iff.mp (hy (ψ j))).2
      rw [mul_add, mul_add, hA_symm, hcompl_eq]
      linarith
    exact hliminf.trans ((liminf_le_liminf hev_le).trans_eq htend_upper.liminf_eq)
  have hlint_tot : ∫⁻ x : Fin k → ℝ, (energyIntegrand β k U x - (b : EReal)).toENNReal
      ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure ℝ)) ≤ ENNReal.ofReal (E + η - b) := by
    simp_rw [← hH_sup]
    rw [MeasureTheory.lintegral_iSup (fun M ↦ (hH_lsc M).measurable) hH_mono]
    exact iSup_le hM_bound
  rw [multiTraceEnergy_eq_lintegral_sub h.continuous_U.measurable ν hb_E]
  have htop : (∫⁻ x : Fin k → ℝ, (energyIntegrand β k U x - (b : EReal)).toENNReal
      ∂(Measure.pi fun _ : Fin k ↦ (ν : Measure ℝ))) ≠ ⊤ :=
    (hlint_tot.trans_lt ENNReal.ofReal_lt_top).ne
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add]
  rw [EReal.coe_le_coe_iff]
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_tot
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hbEη)] at hr
  linarith

end EmpiricalMeasures

end Papers.arxiv_2405_05056
