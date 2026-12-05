module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Tracking the Mean of
   a Piecewise Stationary Sequence", arXiv:2404.02266, https://arxiv.org/abs/2404.02266.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02266.MainTheorem

import Mathlib.Topology.UnitInterval
import Papers.arxiv_2404_02266.ProductSpace

/-!
# Counterexamples for Unrepaired Statements and Intended-Domain Non-Vacuity Witness

This module provides compiling counterexamples for the two errata documented in
`README.md#formalization-notes`, together with a multi-epoch intended-domain non-vacuity
witness for `Papers.arxiv_2404_02266.thm_seq`:

- `Papers.arxiv_2404_02266.thm_seq_unrepaired_false`: disproves the literal unthresholded
  (`t ≥ 1`) statement of Theorem 1 (`\label{thm_seq}`, eq. `\ref{e_good_est_ax}` in
  `mean_track_sub.tex`, `arXiv:2404.02266v1`, lines 442–448).
- `Papers.arxiv_2404_02266.known_transitions_f_good_unrepaired_false`: disproves the known-
  transition tracking probability lower bound (`\ref{f_good_est}`, `mean_track_sub.tex`,
  `arXiv:2404.02266v1`, lines 418–421) with exponent `\gamma(1 - \beta) - 2b`.
- `Papers.arxiv_2404_02266.thm_seq_intended_domain_witness`: constructs a concrete 3-epoch
  piecewise stationary sequence with distinct epoch means (`1/3` and `2/3`) and heterogeneous
  sampling rates `j ^ (-1/4)` satisfying all hypotheses of `thm_seq`.

## Source correspondence

- `mean_track_sub.tex` (`arXiv:2404.02266v1`):
  - Section 2, eq. `\label{f_good_est}` (lines 418–421).
  - Section 2, Theorem 1 (`\label{thm_seq}`, eq. `\label{e_good_est_ax}`, lines 442–448).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2404_02266

/-! ### Shared Bernoulli Construction Helpers -/

section Helpers

private lemma prob_measureReal_univ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  simp [Measure.real]

private noncomputable def quarterSamplingProb (t : ℕ) : Fin t → unitInterval :=
  fun j ↦
    ⟨((j.1 + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)),
      Real.rpow_nonneg (Nat.cast_nonneg _) _,
      Real.rpow_le_one_of_one_le_of_nonpos
        (Nat.one_le_cast.mpr (by omega)) (by norm_num)⟩

private lemma quarterSamplingProb_val (t : ℕ) (j : Fin t) :
    (quarterSamplingProb t j : ℝ) = ((j.1 + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) :=
  rfl

private lemma sampleZ_prob_quarter (t : ℕ) (pX : Fin t → unitInterval) :
    ∀ j ∈ Finset.Icc 1 t,
      (prodProb t pX (quarterSamplingProb t)).real {ω | sampleZ t j ω = 1} =
        (j : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hj_lt : j - 1 < t := by omega
  have hj_eq : (⟨j - 1, hj_lt⟩ : Fin t).1 + 1 = j := by simp; omega
  have hp := prodProb_real_sampleZ_eq_one t pX (quarterSamplingProb t) ⟨j - 1, hj_lt⟩
  rw [quarterSamplingProb_val, hj_eq] at hp
  exact hp

private lemma sampleX_const_integral (t : ℕ) (p : unitInterval) (pZ : Fin t → unitInterval)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ t) :
    ∫ ω, sampleX t j ω ∂(prodProb t (fun _ ↦ p) pZ) = (p : ℝ) := by
  have hj_lt : j - 1 < t := by omega
  have hj_eq : (⟨j - 1, hj_lt⟩ : Fin t).1 + 1 = j := by simp; omega
  have hint := prodProb_integral_sampleX t (fun _ ↦ p) pZ ⟨j - 1, hj_lt⟩
  rw [hj_eq] at hint
  exact hint

end Helpers

/-! ### Erratum 1: Unthresholded Theorem 1 Counterexample -/

section Erratum1

private lemma three_neg_quarter_gt : (3 / 4 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h1 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 / 3 := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (3 / 4 : ℝ) ≤ ((3 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    calc
      (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
      _ ≤ ((3 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := inv_anti₀ hpos h1
  rwa [← Real.rpow_neg (by norm_num)] at h2

private lemma four_three_quarters_le : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 := by
  rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4),
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Disproof of the literal unthresholded (`t ≥ 1`) statement of Theorem 1 (`\label{thm_seq}`,
eq. `\ref{e_good_est_ax}`, `mean_track_sub.tex`, `arXiv:2404.02266v1`, lines 442–448). At `t = 4`
with `M = 2`, `s 1 = 1 < s 2 = 4`, `γ₀ = 3/4`, `μ₀ = 1/100`, `β = 1/4`, `γ = 1/2`, `δ = 1/8`,
and i.i.d. `X_j ~ Bernoulli(1/100)`, the event `{Z_3 = 1, X_1 = 0, X_2 = 0, X_3 = 0}` has
probability `3^(-1/4) * (99/100)^3 > 1/2`, while on this event `T(l) = 3 ∈ [s 1 + t^γ, s 2)`
and `Y_l = 0`, violating `|Y_l - m(1)| ≤ m(1) / t^b` for every `b > 0`, whereas
`1 - exp(-4^θ) > 1 - exp(-1) > 1/2` for every `θ > 0`. -/
theorem thm_seq_unrepaired_false :
    ∃ γ₀ μ₀ β γ δ : ℝ,
      γ₀ ≤ 1 ∧ 0 < μ₀ ∧ 0 < β ∧ β < γ ∧ γ < γ₀ ∧ 0 < δ ∧ δ < (γ - β) / (1 - β) ∧
      ∀ b : ℝ, 0 < b → ∀ θ : ℝ, 0 < θ →
        ∃ (t : ℕ) (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
          (M : ℕ) (s : ℕ → ℕ) (m : ℕ → ℝ) (X Z : ℕ → Ω → ℝ),
          1 ≤ t ∧ s 1 = 1 ∧
          (∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1)) ∧
          s M = t ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 t, Measurable (X j)) ∧
          (∀ j ∈ Finset.Icc 1 t, Measurable (Z j)) ∧
          iIndepFun
            (Sum.elim (fun j : Fin t ↦ X (j.1 + 1)) (fun j : Fin t ↦ Z (j.1 + 1))) ℙ ∧
          (∀ j ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ X j ω ∧ X j ω ≤ 1) ∧
          (∀ k ∈ Finset.Icc 1 (M - 1), ∀ j, s k ≤ j → j < s (k + 1) → ∫ ω, X j ω ∂ℙ = m k) ∧
          (∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1) ∧
          (∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β)) ∧
          (∀ k ∈ Finset.Icc 1 (M - 1), (t : ℝ) ^ γ₀ ≤ ((s (k + 1) - s k : ℕ) : ℝ)) ∧
          (∀ k ∈ Finset.Icc 1 (M - 1), μ₀ ≤ m k) ∧
          (ℙ : Measure Ω).real
            (trackingGoodEvent t M s m b β γ Z
              (fun l ω ↦ weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l)) <
            1 - Real.exp (-(t : ℝ) ^ θ) := by
  refine ⟨3 / 4, 1 / 100, 1 / 4, 1 / 2, 1 / 8, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, fun b hb θ hθ ↦ ?_⟩
  let t : ℕ := 4
  let Ω : Type := (Fin t ⊕ Fin t) → Bool
  let pX₀ : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  let pX : Fin t → unitInterval := fun _ ↦ pX₀
  let pZ : Fin t → unitInterval := quarterSamplingProb t
  let μ : Measure Ω := prodProb t pX pZ
  have hprob : IsProbabilityMeasure μ := prodProb_isProbabilityMeasure t pX pZ
  let M : ℕ := 2
  let s : ℕ → ℕ := fun k ↦ if k ≤ 1 then 1 else 4
  let m : ℕ → ℝ := fun _ ↦ 1 / 100
  let X : ℕ → Ω → ℝ := sampleX t
  let Z : ℕ → Ω → ℝ := sampleZ t
  have hs1 : s 1 = 1 := rfl
  have hs2 : s 2 = 4 := rfl
  have hs1p1 : s (1 + 1) = 4 := rfl
  refine ⟨t, Ω, ⟨μ⟩, hprob, M, s, m, X, Z, by omega, hs1, ?_, hs2, by omega,
    fun _ hj ↦ sampleX_measurable hj, fun _ hj ↦ sampleZ_measurable hj, sampleXZ_indep t pX pZ,
    fun j _ ω ↦ sampleX_bounds t j ω, ?_, fun j _ ω ↦ sampleZ_bern t j ω,
    sampleZ_prob_quarter t pX, ?_, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : k = 1 := by omega
    subst hk1
    rw [hs1p1]
    omega
  · intro k hk j hsk hj_lt
    rw [Finset.mem_Icc] at hk
    have hk1 : k = 1 := by omega
    subst hk1
    rw [hs1p1] at hj_lt
    exact sampleX_const_integral t pX₀ pZ hsk (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : k = 1 := by omega
    subst hk1
    rw [hs1, hs1p1]
    simpa [t] using four_three_quarters_le
  · intro _ _
    exact le_rfl
  · let G : Set Ω := trackingGoodEvent t M s m b (1 / 4) (1 / 2) Z
      (fun l ω ↦ weightedAvg (1 / 8) (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l)
    let iZ3 : Fin t ⊕ Fin t := Sum.inr ⟨2, by decide⟩
    let iX1 : Fin t ⊕ Fin t := Sum.inl ⟨0, by decide⟩
    let iX2 : Fin t ⊕ Fin t := Sum.inl ⟨1, by decide⟩
    let iX3 : Fin t ⊕ Fin t := Sum.inl ⟨2, by decide⟩
    let A : Finset (Fin t ⊕ Fin t) := {iZ3, iX1, iX2, iX3}
    let target : Fin t ⊕ Fin t → Bool
      | Sum.inl _ => false
      | Sum.inr _ => true
    let Efail : Set Ω := {ω | ∀ i ∈ A, ω i = target i}
    have hEfail_sub : Efail ⊆ Gᶜ := by
      intro ω hω hG
      have hZ3_true : ω iZ3 = true := hω iZ3 (by simp [A])
      have hX1_false : ω iX1 = false := hω iX1 (by simp [A])
      have hX2_false : ω iX2 = false := hω iX2 (by simp [A])
      have hX3_false : ω iX3 = false := hω iX3 (by simp [A])
      have h3_mem : 3 ∈ samplingSet t Z ω := by
        rw [mem_samplingSet]
        refine ⟨by omega, by omega, ?_⟩
        dsimp only [Z]
        rw [sampleZ_apply (by omega) (by omega), hZ3_true]
        norm_num
      let S := samplingSet t Z ω
      let l := (S.filter (· ≤ 3)).card
      have hl1 : 1 ≤ l :=
        Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr ⟨h3_mem, le_rfl⟩⟩
      have hl2 : l ≤ S.card := Finset.card_filter_le _ _
      have hT3 : samplingTime t Z l ω = 3 := by
        rw [samplingTime_def]
        have hle3 : nthElem S l ≤ 3 := (nthElem_le_iff hl1 hl2).mpr le_rfl
        by_contra hne3
        have hlt3 : nthElem S l < 3 := lt_of_le_of_ne hle3 hne3
        have hsub_f : S.filter (· ≤ nthElem S l) ⊆ S.filter (· ≤ 3) := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, hj.2.trans hle3⟩
        have h3_in : 3 ∈ S.filter (· ≤ 3) := Finset.mem_filter.mpr ⟨h3_mem, le_rfl⟩
        have h3_not : 3 ∉ S.filter (· ≤ nthElem S l) := by
          rw [Finset.mem_filter]
          omega
        have hcard_lt : (S.filter (· ≤ nthElem S l)).card < (S.filter (· ≤ 3)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub_f, fun heq ↦ h3_not (heq ▸ h3_in)⟩)
        have hcard_eq : (S.filter (· ≤ nthElem S l)).card = l :=
          card_filter_le_nthElem hl1 hl2
        omega
      have hk1 : 1 ∈ Finset.Icc 1 (M - 1) := by decide
      have hl_mem : l ∈ Finset.Icc 1 S.card := Finset.mem_Icc.mpr ⟨hl1, hl2⟩
      have hge_w : (s 1 : ℝ) + (t : ℝ) ^ (1 / 2 : ℝ) ≤ (samplingTime t Z l ω : ℝ) := by
        rw [hT3, hs1]
        have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        dsimp only [t]
        norm_num [h4half]
      have hlt_s2 : samplingTime t Z l ω < s 2 := by
        rw [hT3, hs2]
        omega
      rw [mem_trackingGoodEvent] at hG
      have herr := hG.2 1 hk1 l hl_mem hge_w hlt_s2
      have hY0 : weightedAvg (1 / 8) (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l = 0 := by
        rw [weightedAvg_eq_sum_weightTheta]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hTj_ge1 : 1 ≤ samplingTime t Z j ω := samplingTime_pos hj.1 (hj.2.trans hl2)
        have hTj_le3 : samplingTime t Z j ω ≤ 3 := by
          calc
            samplingTime t Z j ω ≤ samplingTime t Z l ω := nthElem_mono hj.1 hj.2 hl2
            _ = 3 := hT3
        have hXj0 : X (samplingTime t Z j ω) ω = 0 := by
          rcases (by omega : samplingTime t Z j ω = 1 ∨ samplingTime t Z j ω = 2 ∨
              samplingTime t Z j ω = 3) with h1 | h2 | h3
          · rw [h1]; dsimp only [X]; rw [sampleX_apply (by omega) (by omega), hX1_false]; norm_num
          · rw [h2]; dsimp only [X]; rw [sampleX_apply (by omega) (by omega), hX2_false]; norm_num
          · rw [h3]; dsimp only [X]; rw [sampleX_apply (by omega) (by omega), hX3_false]; norm_num
        rw [hXj0, mul_zero]
      rw [hY0] at herr
      have h4b : (1 : ℝ) < (4 : ℝ) ^ b := Real.one_lt_rpow (by norm_num) hb
      have hdiv_lt : (1 / 100 : ℝ) / (4 : ℝ) ^ b < 1 / 100 :=
        div_lt_self (by norm_num) h4b
      have habs : |0 - m 1| = (1 / 100 : ℝ) := by norm_num [m]
      linarith
    have hEfail_prob : (2910897 / 4000000 : ℝ) ≤ μ.real Efail := by
      have hp_eq := prodProb_real_cylinder t pX pZ A target
      have h12 : iZ3 ∉ ({iX1, iX2, iX3} : Finset (Fin t ⊕ Fin t)) := by decide
      have h23 : iX1 ∉ ({iX2, iX3} : Finset (Fin t ⊕ Fin t)) := by decide
      have h34 : iX2 ∉ ({iX3} : Finset (Fin t ⊕ Fin t)) := by decide
      change μ.real Efail = _ at hp_eq
      rw [hp_eq]
      dsimp only [A]
      rw [Finset.prod_insert h12, Finset.prod_insert h23, Finset.prod_insert h34,
        Finset.prod_singleton]
      change (2910897 / 4000000 : ℝ) ≤
        (pZ ⟨2, by decide⟩ : ℝ) * ((1 - (pX ⟨0, by decide⟩ : ℝ)) *
          ((1 - (pX ⟨1, by decide⟩ : ℝ)) * (1 - (pX ⟨2, by decide⟩ : ℝ))))
      have hpZ3 : (pZ ⟨2, by decide⟩ : ℝ) = (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
        simp [pZ, quarterSamplingProb]
      have hpX0 : (pX ⟨0, by decide⟩ : ℝ) = 1 / 100 := rfl
      rw [hpZ3, hpX0]
      have h34_ge := three_neg_quarter_gt
      linarith
    have hEfail_meas : MeasurableSet Efail := by
      have heq : Efail = ⋂ i ∈ A, (fun ω : Ω ↦ ω i) ⁻¹' {target i} := by
        ext ω
        simp [Efail]
      rw [heq]
      exact MeasurableSet.biInter (Finset.countable_toSet A) fun i _ ↦
        (measurable_pi_apply i) (measurableSet_singleton (target i))
    have hG_le : μ.real G ≤ 1 - μ.real Efail := by
      have hG_sub : G ⊆ Efailᶜ := Set.subset_compl_comm.mp hEfail_sub
      calc
        μ.real G ≤ μ.real Efailᶜ := measureReal_mono hG_sub
        _ = 1 - μ.real Efail := by
            rw [measureReal_compl hEfail_meas, prob_measureReal_univ μ]
    have hexp_lt : Real.exp (-(4 : ℝ) ^ θ) < 1 / 2 := by
      have h4t : (1 : ℝ) < (4 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ
      have h1 : Real.exp (-(4 : ℝ) ^ θ) < Real.exp (-1) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have h3 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (by norm_num) h2
      exact h1.trans h3
    have ht4 : (t : ℝ) = 4 := rfl
    change μ.real G < _
    rw [ht4]
    linarith

end Erratum1

/-! ### Erratum 2: Known-Transition Tracking Bound Counterexample -/

section Erratum2

private lemma pow_thirty_two_rpow_identities (n : ℕ) :
    let t : ℕ := 2 ^ (32 * n)
    (t : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (8 * n) ∧
    (t : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (16 * n) ∧
    (t : ℝ) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (24 * n) ∧
    (t : ℝ) ^ (5 / 32 : ℝ) = (2 : ℝ) ^ (5 * n) ∧
    (t : ℝ) ^ (1 / 16 : ℝ) = (2 : ℝ) ^ (2 * n) ∧
    (t : ℝ) ^ (1 / 32 : ℝ) = (2 : ℝ) ^ n := by
  intro t
  have ht_eq : (t : ℝ) = (2 : ℝ) ^ (32 * n) := by
    dsimp [t]
    push_cast
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((32 * n : ℕ) : ℝ) * (1 / 4 : ℝ) = ((8 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  · rw [ht_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((32 * n : ℕ) : ℝ) * (1 / 2 : ℝ) = ((16 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  · rw [ht_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((32 * n : ℕ) : ℝ) * (3 / 4 : ℝ) = ((24 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  · rw [ht_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((32 * n : ℕ) : ℝ) * (5 / 32 : ℝ) = ((5 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  · rw [ht_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((32 * n : ℕ) : ℝ) * (1 / 16 : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  · rw [ht_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((32 * n : ℕ) : ℝ) * (1 / 32 : ℝ) = (n : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]

private lemma rpow_neg_quarter_ge_of_le_pow {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k ^ 4) :
    (1 : ℝ) / (k : ℝ) ≤ (j : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    omega
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hj_real : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := hj_real.le
  have h1 : (j : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hk_real.le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj_nn]
    have h4 : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
    rw [h4, Real.rpow_one]
    exact_mod_cast hjk
  rw [one_div, Real.rpow_neg hj_nn]
  exact inv_anti₀ (by positivity) h1

private lemma rpow_neg_quarter_le_of_pow_le {j k : ℕ} (hk : 1 ≤ k) (hkj : k ^ 4 ≤ j) :
    (j : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (1 : ℝ) / (k : ℝ) := by
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hj_pos : 0 < j := by
    have : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k hk
    omega
  have hj_real : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := hj_real.le
  have h1 : (k : ℝ) ≤ (j : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hj_nn]
    have h4 : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
    rw [h4, Real.rpow_one]
    exact_mod_cast hkj
  rw [one_div, Real.rpow_neg hj_nn]
  simpa only [one_div] using inv_anti₀ hk_real h1

private lemma erratum2_pointwise_fail {Ω : Type*} (t s2 W n : ℕ) (s : ℕ → ℕ)
    (hs1 : s 1 = 1) (hs2 : s 2 = s2) (hs3 : s 3 = t)
    (hs1p1 : s (1 + 1) = s2) (hs2p1 : s (2 + 1) = t)
    (hs2_gt1 : 1 < s2) (hs2_lt_t : s2 < t) (hs2_2W_lt_t : s2 + 2 * W < t)
    (hr12 : (t : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (16 * n))
    (hr532 : (t : ℝ) ^ (5 / 32 : ℝ) = (2 : ℝ) ^ (5 * n))
    (hW : W = 2 ^ (16 * n)) (hn5 : 5 ≤ n)
    (S : Finset ℕ) (j₀ : ℕ) (hj₀_S : j₀ ∈ S)
    (hj₀_J2 : j₀ ∈ Finset.Icc (s2 + W + 1) (s2 + 2 * W))
    (hE_ge1 : 1 ≤ (S.filter (· ∈ Finset.Icc s2 (s2 + W))).card)
    (hE_le8 : (S.filter (· ∈ Finset.Icc s2 (s2 + W))).card ≤ 4 * 2 ^ (9 * n))
    (X Z : ℕ → Ω → ℝ) :
    let E : Finset ℕ := S.filter (· ∈ Finset.Icc s2 (s2 + W))
    {ω | (E.card : ℝ) / 4 < (2 * (∑ j ∈ E, X j ω) - (E.card : ℝ)) ^ 2} ⊆
      {ω | ¬ samplingSet t Z ω = S} ∪
        (trackingGoodEvent t 3 s (fun _ ↦ (1 / 2 : ℝ)) (5 / 32) (1 / 4) (1 / 2) Z
          (knownEpochAvg t 3 s (1 / 2) Z X))ᶜ := by
  intro E ω hdev
  let l : ℕ := (S.filter (· ≤ j₀)).card
  have hl1 : 1 ≤ l := Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_S, le_rfl⟩⟩
  have hl2 : l ≤ S.card := Finset.card_filter_le _ _
  have hTj0 : nthElem S l = j₀ := by
    have hle_j0 : nthElem S l ≤ j₀ := (nthElem_le_iff hl1 hl2).mpr le_rfl
    by_contra hne_j0
    have hlt_j0 : nthElem S l < j₀ := lt_of_le_of_ne hle_j0 hne_j0
    have hsub_f : S.filter (· ≤ nthElem S l) ⊆ S.filter (· ≤ j₀) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.trans hle_j0⟩
    have hj0_in : j₀ ∈ S.filter (· ≤ j₀) := Finset.mem_filter.mpr ⟨hj₀_S, le_rfl⟩
    have hj0_not : j₀ ∉ S.filter (· ≤ nthElem S l) := by
      rw [Finset.mem_filter]
      omega
    have hcard_lt : (S.filter (· ≤ nthElem S l)).card < (S.filter (· ≤ j₀)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub_f, fun heq ↦ hj0_not (heq ▸ hj0_in)⟩)
    have hcard_eq : (S.filter (· ≤ nthElem S l)).card = l :=
      card_filter_le_nthElem hl1 hl2
    omega
  by_cases hSω : samplingSet t Z ω = S
  · right
    simp only [mem_trackingGoodEvent, Set.mem_compl_iff, not_and, not_forall, not_le]
    intro _
    have hk2 : 2 ∈ Finset.Icc 1 (3 - 1) := by decide
    have hl_mem : l ∈ Finset.Icc 1 (samplingSet t Z ω).card := by
      rw [hSω]
      exact Finset.mem_Icc.mpr ⟨hl1, hl2⟩
    have hTω : samplingTime t Z l ω = j₀ := by
      rw [samplingTime_def, hSω, hTj0]
    have hj0_bounds := Finset.mem_Icc.mp hj₀_J2
    have hge_w : (s 2 : ℝ) + (t : ℝ) ^ (1 / 2 : ℝ) ≤ (samplingTime t Z l ω : ℝ) := by
      rw [hTω, hr12, hs2]
      have hle_nat : s2 + W ≤ j₀ := by omega
      have hcast : ((s2 + W : ℕ) : ℝ) ≤ (j₀ : ℝ) := Nat.cast_le.mpr hle_nat
      rw [Nat.cast_add, hW, Nat.cast_pow, Nat.cast_ofNat] at hcast
      exact hcast
    have hlt_s3 : samplingTime t Z l ω < s 3 := by
      rw [hTω, hs3]
      omega
    refine ⟨2, hk2, l, hl_mem, hge_w, hlt_s3, ?_⟩
    have hEω : epochSamplingSet t (s 2) (1 / 2) Z ω = E := by
      ext j
      rw [epochSamplingSet_def, hSω, hs2, hr12]
      simp only [Finset.mem_filter, E, Finset.mem_Icc]
      constructor
      · rintro ⟨hjS, h1, h2⟩
        have h2_nat : j ≤ s2 + W := by
          have hcast : (j : ℝ) ≤ ((s2 + W : ℕ) : ℝ) := by
            rw [Nat.cast_add, hW, Nat.cast_pow, Nat.cast_ofNat]
            exact h2
          exact Nat.cast_le.mp hcast
        exact ⟨hjS, h1, h2_nat⟩
      · rintro ⟨hjS, h1, h2⟩
        have h2_real : (j : ℝ) ≤ (s2 : ℝ) + (2 : ℝ) ^ (16 * n) := by
          have hcast : (j : ℝ) ≤ ((s2 + W : ℕ) : ℝ) := Nat.cast_le.mpr h2
          rw [Nat.cast_add, hW, Nat.cast_pow, Nat.cast_ofNat] at hcast
          exact hcast
        exact ⟨hjS, h1, h2_real⟩
    have hs_mono : ∀ k' ∈ Finset.Icc 1 (3 - 1), s k' < s (k' + 1) := by
      intro k' hk'
      rw [Finset.mem_Icc] at hk'
      rcases (by omega : k' = 1 ∨ k' = 2) with rfl | rfl
      · rw [hs1, hs1p1]; exact hs2_gt1
      · rw [hs2, hs2p1]; exact hs2_lt_t
    have hR_eq : knownEpochAvg t 3 s (1 / 2) Z X l ω = (∑ j ∈ E, X j ω) / (E.card : ℝ) := by
      rw [knownEpochAvg_eq_of_mem hs_mono hk2 hge_w (by positivity) hlt_s3, hEω]
    rw [hR_eq]
    simp only [Set.mem_ofPred_eq] at hdev
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_ge1
    have hdiff_sq : (1 / (16 * (E.card : ℝ))) <
        ((∑ j ∈ E, X j ω) / (E.card : ℝ) - 1 / 2) ^ 2 := by
      have h4 : (2 * (∑ j ∈ E, X j ω) - (E.card : ℝ)) ^ 2 =
          4 * (E.card : ℝ) ^ 2 * ((∑ j ∈ E, X j ω) / (E.card : ℝ) - 1 / 2) ^ 2 := by
        field_simp
        ring
      rw [h4] at hdev
      have h4E2 : (0 : ℝ) < 4 * (E.card : ℝ) ^ 2 := by positivity
      calc
        (1 / (16 * (E.card : ℝ)))
          = ((E.card : ℝ) / 4) / (4 * (E.card : ℝ) ^ 2) := by
            field_simp
            ring
        _ < ((∑ j ∈ E, X j ω) / (E.card : ℝ) - 1 / 2) ^ 2 := (div_lt_iff₀' h4E2).mpr hdev
    have htb_sq : ((1 / 2 : ℝ) / (t : ℝ) ^ (5 / 32 : ℝ)) ^ 2 < 1 / (16 * (E.card : ℝ)) := by
      rw [hr532]
      have hE_le_real : (E.card : ℝ) ≤ 4 * (2 : ℝ) ^ (9 * n) := by exact_mod_cast hE_le8
      have h2n_gt : (16 : ℝ) < (2 : ℝ) ^ n := by
        have h1 : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn5
        have h2 : 16 < 2 ^ n := by omega
        exact_mod_cast h2
      have hpow10 : (2 : ℝ) ^ (10 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ (9 * n) := by
        rw [← pow_add]
        congr 1
        omega
      have hden_lt : 16 * (E.card : ℝ) < 4 * ((2 : ℝ) ^ (5 * n)) ^ 2 := by
        have hsq5 : ((2 : ℝ) ^ (5 * n)) ^ 2 = (2 : ℝ) ^ (10 * n) := by
          rw [← pow_mul]
          congr 1
          omega
        rw [hsq5, hpow10]
        have h9n_pos : (0 : ℝ) < (2 : ℝ) ^ (9 * n) := by positivity
        have hmul_gt : (16 : ℝ) * (2 : ℝ) ^ (9 * n) < (2 : ℝ) ^ n * (2 : ℝ) ^ (9 * n) :=
          mul_lt_mul_of_pos_right h2n_gt h9n_pos
        have h16 : 16 * (E.card : ℝ) ≤ 64 * (2 : ℝ) ^ (9 * n) := by linarith
        have h4 : 64 * (2 : ℝ) ^ (9 * n) < 4 * ((2 : ℝ) ^ n * (2 : ℝ) ^ (9 * n)) := by
          linarith
        exact lt_of_le_of_lt h16 h4
      calc
        ((1 / 2 : ℝ) / (2 : ℝ) ^ (5 * n)) ^ 2
          = 1 / (4 * ((2 : ℝ) ^ (5 * n)) ^ 2) := by ring
        _ < 1 / (16 * (E.card : ℝ)) := one_div_lt_one_div_of_lt (by positivity) hden_lt
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) / (t : ℝ) ^ (5 / 32 : ℝ) := by positivity
    exact (abs_of_nonneg hnn).symm.trans_lt (sq_lt_sq.mp (lt_trans htb_sq hdiff_sq))
  · exact Or.inl hSω

private lemma measureReal_biUnion_inter_samplingSet_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (t : ℕ) (Z : ℕ → Ω → ℝ)
    (hZ : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    {F : Set Ω} (hF : MeasurableSet F) (ℱ : Finset (Finset ℕ)) :
    μ.real (⋃ S ∈ ℱ, (F ∩ {ω | samplingSet t Z ω = S})) =
      ∑ S ∈ ℱ, μ.real (F ∩ {ω | samplingSet t Z ω = S}) := by
  classical
  induction ℱ using Finset.induction_on with
  | empty => simp
  | insert S ℱ' hS ih =>
    have hU_meas : MeasurableSet (⋃ S' ∈ ℱ', (F ∩ {ω | samplingSet t Z ω = S'})) :=
      MeasurableSet.biUnion (Finset.countable_toSet ℱ') fun S' _ ↦
        hF.inter (measurableSet_samplingSet_eq t hZ S')
    have hdisj : Disjoint (F ∩ {ω | samplingSet t Z ω = S})
        (⋃ S' ∈ ℱ', (F ∩ {ω | samplingSet t Z ω = S'})) := by
      rw [Set.disjoint_iUnion₂_right]
      intro S' hS'
      rw [Set.disjoint_left]
      rintro ω ⟨_, h1⟩ ⟨_, h2⟩
      exact hS ((h1.symm.trans h2) ▸ hS')
    rw [Finset.set_biUnion_insert, Finset.sum_insert hS,
      measureReal_union hdisj hU_meas (measure_ne_top _ _) (measure_ne_top _ _), ih]

private lemma finset_prod_le_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (hnn : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ ∏ _i ∈ s, c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hnn i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hnn i (Finset.mem_insert_of_mem hi))
      (by linarith [hnn a (Finset.mem_insert_self a s), hle a (Finset.mem_insert_self a s)])

/-- Disproof of the known-transition tracking lower bound (`\ref{f_good_est}`,
`mean_track_sub.tex`, `arXiv:2404.02266v1`, lines 418–421). Taking `β = 1/4`, `γ = 1/2`,
`γ₀ = 3/4`, `μ₀ = 1/2`, and `b = 5/32 ∈ ((γ - β)/2, γ(1 - β)/2) = (1/8, 3/16)`, for any
positive constants `C₁, C₂, C₃, C₄ > 0` and any threshold `t₀`, taking `t = 2 ^ (32 * n)` with
`M = 3`, `s 1 = 1`, `s 2 = 2 ^ (28 * n)`, `s 3 = t`, and i.i.d. `X_j ~ Bernoulli(1/2)` gives
`ℙ(F_good) ≤ 29 / 32`, whereas the claimed lower bound with exponent `γ(1 - β) - 2b = 1/16 > 0`
exceeds `10 / 11 > 29 / 32` for all sufficiently large `n`. -/
theorem known_transitions_f_good_unrepaired_false :
    ∃ γ₀ μ₀ β γ b : ℝ,
      0 < γ₀ ∧ γ₀ ≤ 1 ∧ 0 < μ₀ ∧ 0 < β ∧ β < 1 ∧ 0 < γ ∧ γ < γ₀ ∧
      0 < b ∧ b < γ * (1 - β) / 2 ∧
      ∀ C₁ C₂ C₃ C₄ : ℝ, 0 < C₁ → 0 < C₂ → 0 < C₃ → 0 < C₄ →
        ∀ t₀ : ℕ, ∃ (t : ℕ) (_ : t₀ ≤ t) (Ω : Type) (_ : MeasureSpace Ω)
          (_ : IsProbabilityMeasure (ℙ : Measure Ω))
          (M : ℕ) (s : ℕ → ℕ) (m : ℕ → ℝ) (X Z : ℕ → Ω → ℝ),
          1 ≤ t ∧ s 1 = 1 ∧
          (∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1)) ∧
          s M = t ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 t, Measurable (X j)) ∧
          (∀ j ∈ Finset.Icc 1 t, Measurable (Z j)) ∧
          iIndepFun
            (Sum.elim (fun j : Fin t ↦ X (j.1 + 1)) (fun j : Fin t ↦ Z (j.1 + 1))) ℙ ∧
          (∀ j ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ X j ω ∧ X j ω ≤ 1) ∧
          (∀ k ∈ Finset.Icc 1 (M - 1), ∀ j, s k ≤ j → j < s (k + 1) → ∫ ω, X j ω ∂ℙ = m k) ∧
          (∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1) ∧
          (∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β)) ∧
          (∀ k ∈ Finset.Icc 1 (M - 1), (t : ℝ) ^ γ₀ ≤ ((s (k + 1) - s k : ℕ) : ℝ)) ∧
          (∀ k ∈ Finset.Icc 1 (M - 1), μ₀ ≤ m k) ∧
          (ℙ : Measure Ω).real
            (trackingGoodEvent t M s m b β γ Z (knownEpochAvg t M s γ Z X)) <
            1 - (t : ℝ) * Real.exp (-C₂ * (t : ℝ) ^ (γ - β)) -
              Real.exp (-C₃ * (t : ℝ) ^ (1 - β)) -
              2 * (t : ℝ) * Real.exp (-C₄ * C₁ * (t : ℝ) ^ (γ * (1 - β) - 2 * b)) := by
  refine ⟨3 / 4, 1 / 2, 1 / 4, 1 / 2, 5 / 32, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun C₁ C₂ C₃ C₄ hC₁ hC₂ hC₃ hC₄ t₀ ↦ ?_⟩
  obtain ⟨t₁, ht₁, hdom₁⟩ := four_mul_nat_mul_exp_neg_rpow_le hC₂ (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨t₂, ht₂, hdom₂⟩ := four_mul_nat_mul_exp_neg_rpow_le hC₃ (by norm_num : (0 : ℝ) < 3 / 4)
  obtain ⟨t₃, ht₃, hdom₃⟩ :=
    four_mul_nat_mul_exp_neg_rpow_le (mul_pos hC₄ hC₁) (by norm_num : (0 : ℝ) < 1 / 16)
  set n : ℕ := max 5 (max t₀ (max t₁ (max t₂ t₃)))
  have hn5 : 5 ≤ n := le_max_left _ _
  have hnt0 : t₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hnt1 : t₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hnt2 : t₂ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_max_right _ _)
  have hnt3 : t₃ ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_max_right _ _)
  let t : ℕ := 2 ^ (32 * n)
  have hn_le_t : n ≤ t := by
    have h1 : n < 2 ^ n := Nat.lt_pow_self (by omega : 1 < 2)
    have h2 : 2 ^ n ≤ 2 ^ (32 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have htt0 : t₀ ≤ t := hnt0.trans hn_le_t
  have htt1 : t₁ ≤ t := hnt1.trans hn_le_t
  have htt2 : t₂ ≤ t := hnt2.trans hn_le_t
  have htt3 : t₃ ≤ t := hnt3.trans hn_le_t
  have ht_pos : 1 ≤ t := by omega
  obtain ⟨_hr14, hr12, hr34, hr532, _hr116, _hr132⟩ := pow_thirty_two_rpow_identities n
  let Ω : Type := (Fin t ⊕ Fin t) → Bool
  let pX₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let pX : Fin t → unitInterval := fun _ ↦ pX₀
  let pZ : Fin t → unitInterval := quarterSamplingProb t
  let μ : Measure Ω := prodProb t pX pZ
  have hprob : IsProbabilityMeasure μ := prodProb_isProbabilityMeasure t pX pZ
  let M : ℕ := 3
  let s2 : ℕ := 2 ^ (28 * n)
  let s : ℕ → ℕ := fun k ↦ if k ≤ 1 then 1 else if k = 2 then s2 else t
  let m : ℕ → ℝ := fun _ ↦ 1 / 2
  let X : ℕ → Ω → ℝ := sampleX t
  let Z : ℕ → Ω → ℝ := sampleZ t
  have hs1 : s 1 = 1 := rfl
  have hs2 : s 2 = s2 := rfl
  have hs3 : s 3 = t := rfl
  have hs1p1 : s (1 + 1) = s2 := rfl
  have hs2p1 : s (2 + 1) = t := rfl
  have hs2_gt1 : 1 < s2 := by
    have h1 : 2 ^ 1 ≤ 2 ^ (28 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [s2]
    omega
  have hs2_lt_t : s2 < t := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
  refine ⟨t, htt0, Ω, ⟨μ⟩, hprob, M, s, m, X, Z, ht_pos, hs1, ?_, hs3, by omega,
    fun _ hj ↦ sampleX_measurable hj, fun _ hj ↦ sampleZ_measurable hj, sampleXZ_indep t pX pZ,
    fun j _ ω ↦ sampleX_bounds t j ω, ?_, fun j _ ω ↦ sampleZ_bern t j ω,
    sampleZ_prob_quarter t pX, ?_, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [hs1p1]; exact hs2_gt1
    · rw [hs2, hs2p1]; exact hs2_lt_t
  · intro k hk j hsk hj_lt
    rw [Finset.mem_Icc] at hk
    have hj_ge1 : 1 ≤ j := by
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · exact hsk
      · rw [hs2] at hsk; omega
    have hj_le_t : j ≤ t := by
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · rw [hs1p1] at hj_lt; omega
      · rw [hs2p1] at hj_lt; omega
    exact sampleX_const_integral t pX₀ pZ hj_ge1 hj_le_t
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [hr34]
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [hs1p1]
      have hpow : 2 ^ (24 * n) + 1 ≤ 2 ^ (28 * n) := by
        have h1 : 2 ^ (24 * n) + 2 ^ (24 * n) ≤ 2 ^ (25 * n) := by
          have : 2 ^ (24 * n) + 2 ^ (24 * n) = 2 ^ (24 * n + 1) := by ring
          rw [this]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (25 * n) ≤ 2 ^ (28 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : 1 ≤ 2 ^ (24 * n) := Nat.one_le_pow (24 * n) 2 (by omega)
        omega
      have hle : 2 ^ (24 * n) ≤ s2 - 1 := by dsimp [s2]; omega
      exact_mod_cast hle
    · rw [hs2, hs2p1]
      have hpow : 2 ^ (24 * n) + 2 ^ (28 * n) ≤ 2 ^ (32 * n) := by
        have h1 : 2 ^ (24 * n) ≤ 2 ^ (28 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (28 * n) + 2 ^ (28 * n) = 2 ^ (28 * n + 1) := by ring
        have h3 : 2 ^ (28 * n + 1) ≤ 2 ^ (32 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hle : 2 ^ (24 * n) ≤ t - s2 := by dsimp [t, s2]; omega
      exact_mod_cast hle
  · intro _ _
    exact le_rfl
  · let Fgood :=
      trackingGoodEvent t M s m (5 / 32) (1 / 4) (1 / 2) Z (knownEpochAvg t M s (1 / 2) Z X)
    let W : ℕ := 2 ^ (16 * n)
    let I2 : Finset ℕ := Finset.Icc s2 (s2 + W)
    let J2 : Finset ℕ := Finset.Icc (s2 + W + 1) (s2 + 2 * W)
    have hW_lt_s2 : 2 * W < s2 := by
      have h1 : 2 * W = 2 ^ (16 * n + 1) := by dsimp [W]; ring
      rw [h1]
      exact Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    have hs2_2W_lt_t : s2 + 2 * W < t := by
      have h1 : s2 ≤ 2 ^ (31 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (31 * n) + 2 ^ (31 * n) = 2 ^ (31 * n + 1) := by ring
      have h3 : 2 ^ (31 * n + 1) < 2 ^ (32 * n) :=
        Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
      dsimp [t] at h3 ⊢
      omega
    have hI2_sub : I2 ⊆ Finset.Icc 1 t := by
      intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    have hJ2_sub : J2 ⊆ Finset.Icc 1 t := by
      intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    have hI2_mean : (2 : ℝ) ^ (8 * n) ≤ ∫ ω, ∑ j ∈ I2, Z j ω ∂μ ∧
        ∫ ω, ∑ j ∈ I2, Z j ω ∂μ ≤ 2 * (2 : ℝ) ^ (9 * n) := by
      have hfin : IsFiniteMeasure μ := inferInstance
      have hsum_int : ∫ ω, ∑ j ∈ I2, Z j ω ∂μ = ∑ j ∈ I2, μ.real {ω | Z j ω = 1} :=
        @integral_sum_eq_of_zero_or_one Ω ⟨μ⟩ hfin I2 Z
          (fun j hj ↦ sampleZ_measurable (hI2_sub hj)) (fun j hj ω ↦ sampleZ_bern t j ω)
      rw [hsum_int]
      have hsum_eq : ∑ j ∈ I2, μ.real {ω | Z j ω = 1} =
          ∑ j ∈ I2, (j : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Finset.sum_congr rfl fun j hj ↦ sampleZ_prob_quarter t pX j (hI2_sub hj)
      rw [hsum_eq]
      have hcard_I2 : I2.card = W + 1 := by
        dsimp [I2]
        rw [Nat.card_Icc]
        omega
      have hterm_lb : ∀ j ∈ I2, (1 : ℝ) / (2 : ℝ) ^ (8 * n) ≤ (j : ℝ) ^ (-(1 / 4 : ℝ)) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hjk : j ≤ (2 ^ (8 * n)) ^ 4 := by
          have hpow4 : (2 ^ (8 * n)) ^ 4 = t := by dsimp [t]; ring
          omega
        have h1 := rpow_neg_quarter_ge_of_le_pow (by omega : 1 ≤ j) hjk
        push_cast at h1
        exact h1
      have hterm_ub : ∀ j ∈ I2, (j : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (1 : ℝ) / (2 : ℝ) ^ (7 * n) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hk_pos : 1 ≤ 2 ^ (7 * n) := Nat.one_le_pow _ 2 (by omega)
        have hkj : (2 ^ (7 * n)) ^ 4 ≤ j := by
          have hpow4 : (2 ^ (7 * n)) ^ 4 = s2 := by dsimp [s2]; ring
          omega
        have h1 := rpow_neg_quarter_le_of_pow_le hk_pos hkj
        push_cast at h1
        exact h1
      constructor
      · calc
          (2 : ℝ) ^ (8 * n)
            = (2 : ℝ) ^ (16 * n) * (1 / (2 : ℝ) ^ (8 * n)) := by
              have hpow : (2 : ℝ) ^ (16 * n) = (2 : ℝ) ^ (8 * n) * (2 : ℝ) ^ (8 * n) := by
                rw [← pow_add]
                congr 1
                omega
              rw [hpow]
              field_simp
          _ ≤ (I2.card : ℝ) * (1 / (2 : ℝ) ^ (8 * n)) := by
              have hW_le : (2 : ℝ) ^ (16 * n) ≤ (I2.card : ℝ) := by
                rw [hcard_I2]
                dsimp [W]
                push_cast
                linarith
              gcongr
          _ = ∑ _j ∈ I2, (1 : ℝ) / (2 : ℝ) ^ (8 * n) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ I2, (j : ℝ) ^ (-(1 / 4 : ℝ)) := Finset.sum_le_sum hterm_lb
      · calc
          ∑ j ∈ I2, (j : ℝ) ^ (-(1 / 4 : ℝ))
            ≤ ∑ _j ∈ I2, (1 : ℝ) / (2 : ℝ) ^ (7 * n) := Finset.sum_le_sum hterm_ub
          _ = (I2.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (7 * n)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (2 : ℝ) ^ (16 * n)) * ((1 : ℝ) / (2 : ℝ) ^ (7 * n)) := by
              have hI2_le : (I2.card : ℝ) ≤ 2 * (2 : ℝ) ^ (16 * n) := by
                rw [hcard_I2]
                dsimp [W]
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (16 * n) :=
                  by exact_mod_cast (Nat.one_le_pow _ 2 (by omega))
                push_cast
                linarith
              gcongr
          _ = 2 * (2 : ℝ) ^ (9 * n) := by
              have hpow : (2 : ℝ) ^ (16 * n) = (2 : ℝ) ^ (9 * n) * (2 : ℝ) ^ (7 * n) := by
                rw [← pow_add]
                congr 1
                omega
              rw [hpow]
              field_simp
    let NiceS : Finset ℕ → Prop := fun S ↦
      1 ≤ (S.filter (· ∈ I2)).card ∧ (S.filter (· ∈ I2)).card ≤ 4 * 2 ^ (9 * n) ∧
        (S.filter (· ∈ J2)).Nonempty
    have h_not_nice : μ.real {ω | ¬ NiceS (samplingSet t Z ω)} ≤ 1 / 2 := by
      let B_count : Set Ω := {ω | (1 / 2 : ℝ) * (∫ ω', ∑ j ∈ I2, Z j ω' ∂μ) ≤
        |(∑ j ∈ I2, Z j ω) - (∫ ω', ∑ j ∈ I2, Z j ω' ∂μ)|}
      let B_empty : Set Ω := {ω | ∀ j ∈ J2, Z j ω = 0}
      have hsub_bad : {ω | ¬ NiceS (samplingSet t Z ω)} ⊆ B_count ∪ B_empty := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, NiceS, not_and, Finset.not_nonempty_iff_eq_empty] at hω
        have hfilter_I2 : ((samplingSet t Z ω).filter (· ∈ I2)).card =
            (I2.filter (fun j ↦ Z j ω = 1)).card := by
          congr 1
          ext j
          simp only [Finset.mem_filter, mem_samplingSet]
          exact ⟨fun ⟨⟨_, _, hZ⟩, hj⟩ ↦ ⟨hj, hZ⟩, fun ⟨hj, hZ⟩ ↦
            ⟨⟨(Finset.mem_Icc.mp (hI2_sub hj)).1, (Finset.mem_Icc.mp (hI2_sub hj)).2, hZ⟩, hj⟩⟩
        have hsum_I2_eq : ∑ j ∈ I2, Z j ω = (((samplingSet t Z ω).filter (· ∈ I2)).card : ℝ) := by
          rw [hfilter_I2, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases sampleZ_bern t j ω with h0 | h1
          · simp [Z, h0]
          · simp [Z, h1]
        by_cases hcnt : 1 ≤ ((samplingSet t Z ω).filter (· ∈ I2)).card ∧
            ((samplingSet t Z ω).filter (· ∈ I2)).card ≤ 4 * 2 ^ (9 * n)
        · right
          have hemp := hω hcnt.1 hcnt.2
          intro j hj
          have hj_not : j ∉ (samplingSet t Z ω).filter (· ∈ J2) := by
            rw [hemp]
            simp
          rw [Finset.mem_filter, mem_samplingSet] at hj_not
          rcases sampleZ_bern t j ω with h0 | h1
          · exact h0
          · exact False.elim (hj_not ⟨⟨(Finset.mem_Icc.mp (hJ2_sub hj)).1,
              (Finset.mem_Icc.mp (hJ2_sub hj)).2, h1⟩, hj⟩)
        · left
          simp only [B_count, Set.mem_ofPred_eq]
          rw [hsum_I2_eq]
          have h28_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (8 * n) := by positivity
          have h29_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (9 * n) := by positivity
          rcases not_and_or.mp hcnt with hlt1 | hgt8
          · have hle0 : ((samplingSet t Z ω).filter (· ∈ I2)).card = 0 := by omega
            rw [hle0, Nat.cast_zero]
            have hhalf : (1 / 2 : ℝ) * (∫ ω', ∑ j ∈ I2, Z j ω' ∂μ) ≤
                ∫ ω', ∑ j ∈ I2, Z j ω' ∂μ := by linarith [hI2_mean.1, h28_nn]
            have habs : (∫ ω', ∑ j ∈ I2, Z j ω' ∂μ) ≤
                |0 - ∫ ω', ∑ j ∈ I2, Z j ω' ∂μ| := by
              rw [zero_sub, abs_neg]
              exact le_abs_self _
            linarith
          · have hgt_nat : 4 * 2 ^ (9 * n) < ((samplingSet t Z ω).filter (· ∈ I2)).card := by omega
            have hgt_real : (4 : ℝ) * (2 : ℝ) ^ (9 * n) <
                (((samplingSet t Z ω).filter (· ∈ I2)).card : ℝ) := by exact_mod_cast hgt_nat
            have h32 : (3 / 2 : ℝ) * (∫ ω', ∑ j ∈ I2, Z j ω' ∂μ) ≤
                (((samplingSet t Z ω).filter (· ∈ I2)).card : ℝ) := by
              linarith [hI2_mean.2, h29_nn]
            have habs : (((samplingSet t Z ω).filter (· ∈ I2)).card : ℝ) -
                (∫ ω', ∑ j ∈ I2, Z j ω' ∂μ) ≤
                |(((samplingSet t Z ω).filter (· ∈ I2)).card : ℝ) -
                  (∫ ω', ∑ j ∈ I2, Z j ω' ∂μ)| := le_abs_self _
            linarith [hI2_mean.1, h28_nn]
      have hB_count : μ.real B_count ≤ 2 * Real.exp (-10) := by
        let f : I2 → Fin t := fun j ↦ ⟨j.1 - 1, by
          have hj := Finset.mem_Icc.mp (hI2_sub j.2)
          omega⟩
        have hf_inj : Function.Injective f := by
          intro j₁ j₂ heq
          have h1 := Finset.mem_Icc.mp (hI2_sub j₁.2)
          have h2 := Finset.mem_Icc.mp (hI2_sub j₂.2)
          have hval : j₁.1 - 1 = j₂.1 - 1 := Fin.mk.inj_iff.mp heq
          exact Subtype.ext (by omega)
        have hcomp : (fun j : Fin t ↦ Z (j.1 + 1)) ∘ f = fun j : I2 ↦ Z j.1 := by
          ext j
          have hj := Finset.mem_Icc.mp (hI2_sub j.2)
          simp only [Function.comp_apply, f]
          congr 1
          omega
        have hindep_I2 : iIndepFun (fun j : I2 ↦ Z j.1) μ := by
          rw [← hcomp]
          exact iIndepFun.precomp (g := f) hf_inj
            (iIndepFun.precomp (g := Sum.inr) Sum.inr_injective (sampleXZ_indep t pX pZ))
        have hchern := @lemma1a_finset Ω ⟨μ⟩ hprob I2 Z
          (fun j hj ↦ sampleZ_measurable (hI2_sub hj)) hindep_I2
          (fun j _ ω ↦ sampleZ_bern t j ω) (1 / 2) (by norm_num) le_rfl
        have h2_8n : (160 : ℝ) ≤ (2 : ℝ) ^ (8 * n) := by
          have h1 : 2 ^ 8 ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 160 ≤ 2 ^ (8 * n) := by omega
          exact_mod_cast h2
        have hrate : -((1 / 2 : ℝ) ^ 2 / 4) * (∫ ω', ∑ j ∈ I2, Z j ω' ∂μ) ≤ -10 := by
          linarith [hI2_mean.1]
        calc
          μ.real B_count
            ≤ 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * (∫ ω', ∑ j ∈ I2, Z j ω' ∂μ)) := hchern
          _ ≤ 2 * Real.exp (-10) := by gcongr
      have hB_empty : μ.real B_empty ≤ Real.exp (-10) := by
        let A_J2 : Finset (Fin t ⊕ Fin t) :=
          J2.attach.image (fun j ↦ Sum.inr ⟨j.1 - 1, by
            have hj := Finset.mem_Icc.mp (hJ2_sub j.2)
            omega⟩)
        have hB_eq : B_empty = {ω : Ω | ∀ i ∈ A_J2, ω i = false} := by
          ext ω
          simp only [B_empty, Set.mem_ofPred_eq, A_J2, Finset.mem_image, Finset.mem_attach,
            true_and, Subtype.exists]
          constructor
          · rintro h i ⟨j, hj, rfl⟩
            have hj_mem := Finset.mem_Icc.mp (hJ2_sub hj)
            have hjZ := h j hj
            dsimp only [Z] at hjZ
            rw [sampleZ_apply hj_mem.1 hj_mem.2] at hjZ
            cases hval : ω (Sum.inr ⟨j - 1, by omega⟩)
            · rfl
            · rw [hval] at hjZ
              norm_num at hjZ
          · intro h j hj
            have hj_mem := Finset.mem_Icc.mp (hJ2_sub hj)
            have hfal := h (Sum.inr ⟨j - 1, by omega⟩) ⟨j, hj, rfl⟩
            dsimp only [Z]
            rw [sampleZ_apply hj_mem.1 hj_mem.2, hfal]
            norm_num
        rw [hB_eq, prodProb_real_cylinder]
        have hcard_J2 : A_J2.card = W := by
          have hinj : Function.Injective (fun j : J2 ↦
              (Sum.inr ⟨j.1 - 1, by have hj := Finset.mem_Icc.mp (hJ2_sub j.2); omega⟩ :
                Fin t ⊕ Fin t)) := by
            intro j₁ j₂ heq
            have h1 := Finset.mem_Icc.mp (hJ2_sub j₁.2)
            have h2 := Finset.mem_Icc.mp (hJ2_sub j₂.2)
            have hval : j₁.1 - 1 = j₂.1 - 1 := Fin.mk.inj_iff.mp (Sum.inr.inj heq)
            exact Subtype.ext (by omega)
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
          dsimp [J2]
          rw [Nat.card_Icc]
          omega
        have hterm_le : ∀ i ∈ A_J2,
            Sum.elim (fun _ ↦ 1 - (pX₀ : ℝ)) (fun j ↦ 1 - (pZ j : ℝ)) i ≤
              1 - (2 : ℝ) ^ (-8 * (n : ℝ)) := by
          intro i hi
          rw [Finset.mem_image] at hi
          rcases hi with ⟨⟨j, hj⟩, _, rfl⟩
          simp only [Sum.elim_inr]
          have hj_mem := Finset.mem_Icc.mp (hJ2_sub hj)
          have hj_eq : (⟨j - 1, by omega⟩ : Fin t).1 + 1 = j := by simp; omega
          have hpZ_val : (pZ ⟨j - 1, by omega⟩ : ℝ) = (j : ℝ) ^ (-(1 / 4 : ℝ)) := by
            simp [pZ, quarterSamplingProb, hj_eq]
          rw [hpZ_val]
          have hj_le_t : j ≤ (2 ^ (8 * n)) ^ 4 := by
            have hpow4 : (2 ^ (8 * n)) ^ 4 = t := by dsimp [t]; ring
            omega
          have hge := rpow_neg_quarter_ge_of_le_pow hj_mem.1 hj_le_t
          have hinv_eq : (1 : ℝ) / ((2 ^ (8 * n) : ℕ) : ℝ) = (2 : ℝ) ^ (-8 * (n : ℝ)) := by
            rw [one_div, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
              ← Real.rpow_neg (by norm_num)]
            congr 1
            push_cast
            ring
          linarith
        have hterm_nn : ∀ i ∈ A_J2,
            0 ≤ Sum.elim (fun _ ↦ 1 - (pX₀ : ℝ)) (fun j ↦ 1 - (pZ j : ℝ)) i := by
          intro i _
          rcases i with j | j
          · simp only [Sum.elim_inl, sub_nonneg]
            exact pX₀.2.2
          · simp only [Sum.elim_inr, sub_nonneg]
            exact (pZ j).2.2
        have hprod1 :
            (∏ i ∈ A_J2, Sum.elim (fun _ ↦ 1 - (pX₀ : ℝ)) (fun j ↦ 1 - (pZ j : ℝ)) i) ≤
              ∏ _i ∈ A_J2, (1 - (2 : ℝ) ^ (-8 * (n : ℝ))) :=
          finset_prod_le_const A_J2 _ (1 - (2 : ℝ) ^ (-8 * (n : ℝ))) hterm_nn hterm_le
        have hprod_le :
            (∏ i ∈ A_J2, Sum.elim (fun _ ↦ 1 - (pX₀ : ℝ)) (fun j ↦ 1 - (pZ j : ℝ)) i) ≤
              (1 - (2 : ℝ) ^ (-8 * (n : ℝ))) ^ W := by
          calc
            (∏ i ∈ A_J2, Sum.elim (fun _ ↦ 1 - (pX₀ : ℝ)) (fun j ↦ 1 - (pZ j : ℝ)) i)
              ≤ ∏ _i ∈ A_J2, (1 - (2 : ℝ) ^ (-8 * (n : ℝ))) := hprod1
            _ = (1 - (2 : ℝ) ^ (-8 * (n : ℝ))) ^ A_J2.card := Finset.prod_const _
            _ = (1 - (2 : ℝ) ^ (-8 * (n : ℝ))) ^ W := by rw [hcard_J2]
        have h1sub_nn : 0 ≤ 1 - (2 : ℝ) ^ (-8 * (n : ℝ)) := by
          have hexp_nonpos : -8 * (n : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hle1 : (2 : ℝ) ^ (-8 * (n : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp_nonpos
          linarith
        have hexp_one : 1 - (2 : ℝ) ^ (-8 * (n : ℝ)) ≤ Real.exp (-(2 : ℝ) ^ (-8 * (n : ℝ))) := by
          linarith [Real.add_one_le_exp (-(2 : ℝ) ^ (-8 * (n : ℝ)))]
        have hpow_exp : (1 - (2 : ℝ) ^ (-8 * (n : ℝ))) ^ W ≤ Real.exp (-(2 : ℝ) ^ (8 * n)) := by
          calc
            (1 - (2 : ℝ) ^ (-8 * (n : ℝ))) ^ W
              ≤ (Real.exp (-(2 : ℝ) ^ (-8 * (n : ℝ)))) ^ W :=
                pow_le_pow_left₀ h1sub_nn hexp_one W
            _ = Real.exp ((W : ℝ) * -(2 : ℝ) ^ (-8 * (n : ℝ))) :=
                (Real.exp_nat_mul _ _).symm
            _ = Real.exp (-(2 : ℝ) ^ (8 * n)) := by
                congr 1
                have hW_eq : (W : ℝ) = (2 : ℝ) ^ (16 * (n : ℝ)) := by
                  dsimp [W]
                  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
                  congr 1
                  push_cast
                  ring
                rw [hW_eq, mul_neg, ← Real.rpow_add (by norm_num)]
                have hexp : 16 * (n : ℝ) + -8 * (n : ℝ) = ((8 * n : ℕ) : ℝ) := by
                  push_cast
                  ring
                rw [hexp, Real.rpow_natCast]
        have h2_8n : (10 : ℝ) ≤ (2 : ℝ) ^ (8 * n) := by
          have h1 : 2 ^ 4 ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 10 ≤ 2 ^ (8 * n) := by omega
          exact_mod_cast h2
        simpa using hprod_le.trans (hpow_exp.trans (Real.exp_le_exp.mpr (by linarith)))
      have hexp10 : Real.exp (-10) < 1 / 6 := by
        have h1 : (11 : ℝ) < Real.exp 10 := by
          linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0)]
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (by norm_num) (by linarith)
      calc
        μ.real {ω | ¬ NiceS (samplingSet t Z ω)}
          ≤ μ.real (B_count ∪ B_empty) := measureReal_mono hsub_bad
        _ ≤ μ.real B_count + μ.real B_empty := measureReal_union_le _ _
        _ ≤ 2 * Real.exp (-10) + Real.exp (-10) := add_le_add hB_count hB_empty
        _ = 3 * Real.exp (-10) := by ring
        _ ≤ 1 / 2 := by linarith
    let ℱ : Finset (Finset ℕ) := (Finset.Icc 1 t).powerset.filter NiceS
    have hℱ_prob : (1 / 2 : ℝ) ≤ ∑ S ∈ ℱ, μ.real {ω | samplingSet t Z ω = S} := by
      have huniv : (Set.univ : Set Ω) ⊆
          {ω | ¬ NiceS (samplingSet t Z ω)} ∪ ⋃ S ∈ ℱ, {ω | samplingSet t Z ω = S} := by
        intro ω _
        by_cases hN : NiceS (samplingSet t Z ω)
        · right
          refine Set.mem_biUnion ?_ rfl
          dsimp [ℱ]
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨samplingSet_subset, hN⟩
        · left
          exact hN
      have hbi : μ.real (⋃ S ∈ ℱ, {ω | samplingSet t Z ω = S}) ≤
          ∑ S ∈ ℱ, μ.real {ω | samplingSet t Z ω = S} := by
        classical
        induction ℱ using Finset.induction_on with
        | empty => simp
        | insert S ℱ' hS ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert hS]
          exact (measureReal_union_le _ _).trans (add_le_add_right ih _)
      have h1 : (1 : ℝ) ≤ μ.real {ω | ¬ NiceS (samplingSet t Z ω)} +
          μ.real (⋃ S ∈ ℱ, {ω | samplingSet t Z ω = S}) := by
        calc
          (1 : ℝ) = μ.real Set.univ := (prob_measureReal_univ μ).symm
          _ ≤ μ.real
                ({ω | ¬ NiceS (samplingSet t Z ω)} ∪ ⋃ S ∈ ℱ, {ω | samplingSet t Z ω = S}) :=
              measureReal_mono huniv
          _ ≤ μ.real {ω | ¬ NiceS (samplingSet t Z ω)} +
                μ.real (⋃ S ∈ ℱ, {ω | samplingSet t Z ω = S}) :=
              measureReal_union_le _ _
      linarith
    have hcond_fail : ∀ S ∈ ℱ,
        (3 / 16 : ℝ) * μ.real {ω | samplingSet t Z ω = S} ≤
          μ.real (Fgoodᶜ ∩ {ω | samplingSet t Z ω = S}) := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨hS_sub, hE_ge1, hE_le8, j₀, hj₀⟩
      rw [Finset.mem_filter] at hj₀
      rcases hj₀ with ⟨hj₀_S, hj₀_J2⟩
      by_cases hA0 : μ {ω | samplingSet t Z ω = S} = 0
      · have h0 : μ.real {ω | samplingSet t Z ω = S} = 0 := by simp [Measure.real, hA0]
        rw [h0, mul_zero]
        exact measureReal_nonneg
      · let A : Set Ω := {ω | samplingSet t Z ω = S}
        let μS : Measure Ω := μ[|A]
        obtain ⟨hprob_S, hX_indep_S, hX_int_S, hS_ae⟩ :=
          @cond_samplingSet_spec Ω ⟨μ⟩ hprob t X Z
            (fun _ hj ↦ sampleX_measurable hj) (fun _ hj ↦ sampleZ_measurable hj)
            (sampleXZ_indep t pX pZ) S hA0
        let E : Finset ℕ := S.filter (· ∈ I2)
        have hE_sub_S : E ⊆ S := Finset.filter_subset _ _
        have hE_sub_t : E ⊆ Finset.Icc 1 t := hE_sub_S.trans hS_sub
        let f : E → Fin t := fun j ↦ ⟨j.1 - 1, by
          have hj := Finset.mem_Icc.mp (hE_sub_t j.2)
          omega⟩
        have hf_inj : Function.Injective f := by
          intro j₁ j₂ heq
          have h1 := Finset.mem_Icc.mp (hE_sub_t j₁.2)
          have h2 := Finset.mem_Icc.mp (hE_sub_t j₂.2)
          have hval : j₁.1 - 1 = j₂.1 - 1 := Fin.mk.inj_iff.mp heq
          exact Subtype.ext (by omega)
        have hcomp : (fun j : Fin t ↦ X (j.1 + 1)) ∘ f = fun j : E ↦ X j.1 := by
          ext j
          have hj := Finset.mem_Icc.mp (hE_sub_t j.2)
          simp only [Function.comp_apply, f]
          congr 1
          omega
        have hindep_E : iIndepFun (fun j : E ↦ X j.1) μS := by
          rw [← hcomp]
          exact iIndepFun.precomp (g := f) hf_inj hX_indep_S
        have hmean_E : ∀ j ∈ E, ∫ ω, X j ω ∂μS = 1 / 2 := by
          intro j hj
          have hj_t := hE_sub_t hj
          have hint_j := hX_int_S j hj_t
          change ∫ ω, X j ω ∂μS = ∫ ω, X j ω ∂μ at hint_j
          rw [hint_j]
          have hj_mem := Finset.mem_Icc.mp hj_t
          exact sampleX_const_integral t pX₀ pZ hj_mem.1 hj_mem.2
        have hpz := @paley_zygmund_rademacher Ω inferInstance μS hprob_S E hE_ge1 X
          (fun j hj ↦ sampleX_measurable (hE_sub_t hj)) hindep_E
          (fun j _ ω ↦ sampleX_zero_or_one t j ω) hmean_E
        have hsub_ev : {ω | (E.card : ℝ) / 4 < (2 * (∑ j ∈ E, X j ω) - (E.card : ℝ)) ^ 2} ⊆
            {ω | ¬ samplingSet t Z ω = S} ∪ Fgoodᶜ :=
          erratum2_pointwise_fail t s2 W n s hs1 hs2 hs3 hs1p1 hs2p1 hs2_gt1 hs2_lt_t
            hs2_2W_lt_t hr12 hr532 rfl hn5 S j₀ hj₀_S hj₀_J2 hE_ge1 hE_le8 X Z
        have hnull : μS.real {ω | ¬ samplingSet t Z ω = S} = 0 := by
          have h0 : μS {ω | ¬ samplingSet t Z ω = S} = 0 := ae_iff.mp hS_ae
          simp [Measure.real, h0]
        have hμS_Fgood : (3 / 16 : ℝ) ≤ μS.real Fgoodᶜ := by
          calc
            (3 / 16 : ℝ)
              ≤ μS.real {ω | (E.card : ℝ) / 4 < (2 * (∑ j ∈ E, X j ω) - (E.card : ℝ)) ^ 2} :=
                hpz
            _ ≤ μS.real ({ω | ¬ samplingSet t Z ω = S} ∪ Fgoodᶜ) := measureReal_mono hsub_ev
            _ ≤ μS.real {ω | ¬ samplingSet t Z ω = S} + μS.real Fgoodᶜ :=
                measureReal_union_le _ _
            _ = μS.real Fgoodᶜ := by rw [hnull, zero_add]
        have hA_meas : MeasurableSet A :=
          measurableSet_samplingSet_eq t (fun _ hj ↦ sampleZ_measurable hj) S
        have hA_pos_real : 0 < μ.real A :=
          ENNReal.toReal_pos hA0 (measure_ne_top μ A)
        have hcond_eq : μS.real Fgoodᶜ =
            (μ.real A)⁻¹ * μ.real (Fgoodᶜ ∩ A) := by
          rw [Measure.real, cond_apply hA_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
            Set.inter_comm]
          rfl
        rw [hcond_eq] at hμS_Fgood
        calc
          (3 / 16 : ℝ) * μ.real A
            ≤ ((μ.real A)⁻¹ * μ.real (Fgoodᶜ ∩ A)) * μ.real A := by gcongr
          _ = μ.real (Fgoodᶜ ∩ A) := by
              field_simp [hA_pos_real.ne']
    have hF_meas : MeasurableSet Fgood :=
      measurableSet_trackingGoodEvent_knownEpochAvg
        (fun _ hj ↦ sampleX_measurable hj) (fun _ hj ↦ sampleZ_measurable hj)
        (fun j _ ω ↦ sampleZ_bern t j ω)
    have hdisj_union : μ.real (⋃ S ∈ ℱ, (Fgoodᶜ ∩ {ω | samplingSet t Z ω = S})) =
        ∑ S ∈ ℱ, μ.real (Fgoodᶜ ∩ {ω | samplingSet t Z ω = S}) :=
      measureReal_biUnion_inter_samplingSet_eq μ t Z
        (fun _ hj ↦ sampleZ_measurable hj) hF_meas.compl ℱ
    have hFgood_compl_ge : (3 / 32 : ℝ) ≤ μ.real Fgoodᶜ := by
      have hunion_sub : (⋃ S ∈ ℱ, (Fgoodᶜ ∩ {ω | samplingSet t Z ω = S})) ⊆ Fgoodᶜ := by
        intro ω hω
        rw [Set.mem_iUnion₂] at hω
        rcases hω with ⟨_, _, h1, _⟩
        exact h1
      calc
        (3 / 32 : ℝ) = (3 / 16 : ℝ) * (1 / 2 : ℝ) := by norm_num
        _ ≤ (3 / 16 : ℝ) * ∑ S ∈ ℱ, μ.real {ω | samplingSet t Z ω = S} := by
            gcongr
        _ = ∑ S ∈ ℱ, (3 / 16 : ℝ) * μ.real {ω | samplingSet t Z ω = S} :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ S ∈ ℱ, μ.real (Fgoodᶜ ∩ {ω | samplingSet t Z ω = S}) :=
            Finset.sum_le_sum hcond_fail
        _ = μ.real (⋃ S ∈ ℱ, (Fgoodᶜ ∩ {ω | samplingSet t Z ω = S})) :=
            hdisj_union.symm
        _ ≤ μ.real Fgoodᶜ := measureReal_mono hunion_sub
    have hFgood_le : μ.real Fgood ≤ 29 / 32 := by
      have h1 : μ.real Fgood + μ.real Fgoodᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hF_meas.compl (measure_ne_top _ _)
          (measure_ne_top _ _), Set.union_compl_self, prob_measureReal_univ μ]
      linarith
    have hexp_32 : Real.exp (-32) < 1 / 33 := by
      have h1 : (33 : ℝ) < Real.exp 32 := by
        linarith [Real.add_one_lt_exp (by norm_num : (32 : ℝ) ≠ 0)]
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) (by linarith)
    have h2_32 : (32 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn5
      have h2 : 32 ≤ 2 ^ n := by omega
      exact_mod_cast h2
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht_pos
    have hterm1 : (t : ℝ) * Real.exp (-C₂ * (t : ℝ) ^ (1 / 2 - 1 / 4 : ℝ)) ≤ 1 / 33 := by
      have hexp_eq : (1 / 2 - 1 / 4 : ℝ) = 1 / 4 := by norm_num
      rw [hexp_eq]
      have h4 : (t : ℝ) * Real.exp (-C₂ * (t : ℝ) ^ (1 / 4 : ℝ)) ≤
          4 * (t : ℝ) * Real.exp (-C₂ * (t : ℝ) ^ (1 / 4 : ℝ)) := by
        have h1 : (t : ℝ) ≤ 4 * (t : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have hpow_ge : (32 : ℝ) ≤ (t : ℝ) ^ ((1 / 4 : ℝ) / 2) := by
        have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (4 * n) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (t : ℝ) ^ ((1 / 4 : ℝ) / 2) = (2 : ℝ) ^ (4 * n) := by
          have ht_eq : (t : ℝ) = (2 : ℝ) ^ (32 * n) := by dsimp [t]; push_cast; rfl
          rw [ht_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have hexp : ((32 * n : ℕ) : ℝ) * ((1 / 4 : ℝ) / 2) = ((4 * n : ℕ) : ℝ) := by
            push_cast; ring
          rw [hexp, Real.rpow_natCast]
        linarith
      calc
        (t : ℝ) * Real.exp (-C₂ * (t : ℝ) ^ (1 / 4 : ℝ))
          ≤ 4 * (t : ℝ) * Real.exp (-C₂ * (t : ℝ) ^ (1 / 4 : ℝ)) := h4
        _ ≤ Real.exp (-(t : ℝ) ^ ((1 / 4 : ℝ) / 2)) := hdom₁ t htt1
        _ ≤ Real.exp (-32) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 33 := hexp_32.le
    have hterm2 : Real.exp (-C₃ * (t : ℝ) ^ (1 - 1 / 4 : ℝ)) ≤ 1 / 33 := by
      have hexp_eq : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
      rw [hexp_eq]
      have h4 : Real.exp (-C₃ * (t : ℝ) ^ (3 / 4 : ℝ)) ≤
          4 * (t : ℝ) * Real.exp (-C₃ * (t : ℝ) ^ (3 / 4 : ℝ)) := by
        have h1 : (1 : ℝ) ≤ 4 * (t : ℝ) := by linarith
        simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have hpow_ge : (32 : ℝ) ≤ (t : ℝ) ^ ((3 / 4 : ℝ) / 2) := by
        have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (12 * n) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (t : ℝ) ^ ((3 / 4 : ℝ) / 2) = (2 : ℝ) ^ (12 * n) := by
          have ht_eq : (t : ℝ) = (2 : ℝ) ^ (32 * n) := by dsimp [t]; push_cast; rfl
          rw [ht_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have hexp : ((32 * n : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2) = ((12 * n : ℕ) : ℝ) := by
            push_cast; ring
          rw [hexp, Real.rpow_natCast]
        linarith
      calc
        Real.exp (-C₃ * (t : ℝ) ^ (3 / 4 : ℝ))
          ≤ 4 * (t : ℝ) * Real.exp (-C₃ * (t : ℝ) ^ (3 / 4 : ℝ)) := h4
        _ ≤ Real.exp (-(t : ℝ) ^ ((3 / 4 : ℝ) / 2)) := hdom₂ t htt2
        _ ≤ Real.exp (-32) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 33 := hexp_32.le
    have hterm3 :
        2 * (t : ℝ) * Real.exp (-C₄ * C₁ * (t : ℝ) ^ ((1 / 2 : ℝ) * (1 - 1 / 4) - 2 * (5 / 32))) ≤
          1 / 33 := by
      have hexp_eq : ((1 / 2 : ℝ) * (1 - 1 / 4) - 2 * (5 / 32)) = 1 / 16 := by norm_num
      rw [hexp_eq]
      have hneg_eq : -C₄ * C₁ * (t : ℝ) ^ (1 / 16 : ℝ) = -(C₄ * C₁) * (t : ℝ) ^ (1 / 16 : ℝ) := by
        ring
      rw [hneg_eq]
      have h4 : 2 * (t : ℝ) * Real.exp (-(C₄ * C₁) * (t : ℝ) ^ (1 / 16 : ℝ)) ≤
          4 * (t : ℝ) * Real.exp (-(C₄ * C₁) * (t : ℝ) ^ (1 / 16 : ℝ)) := by
        have h1 : 2 * (t : ℝ) ≤ 4 * (t : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have hpow_ge : (32 : ℝ) ≤ (t : ℝ) ^ ((1 / 16 : ℝ) / 2) := by
        have h2 : (t : ℝ) ^ ((1 / 16 : ℝ) / 2) = (2 : ℝ) ^ n := by
          have ht_eq : (t : ℝ) = (2 : ℝ) ^ (32 * n) := by dsimp [t]; push_cast; rfl
          rw [ht_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have hexp : ((32 * n : ℕ) : ℝ) * ((1 / 16 : ℝ) / 2) = (n : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_natCast]
        linarith
      calc
        2 * (t : ℝ) * Real.exp (-(C₄ * C₁) * (t : ℝ) ^ (1 / 16 : ℝ))
          ≤ 4 * (t : ℝ) * Real.exp (-(C₄ * C₁) * (t : ℝ) ^ (1 / 16 : ℝ)) := h4
        _ ≤ Real.exp (-(t : ℝ) ^ ((1 / 16 : ℝ) / 2)) := hdom₃ t htt3
        _ ≤ Real.exp (-32) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 33 := hexp_32.le
    change μ.real Fgood < _
    linarith

end Erratum2

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness for `thm_seq`: constructs a concrete 3-epoch
piecewise stationary sequence with distinct epoch means (`m 1 = 1/3` and `m 2 = 2/3`),
`γ₀ = 3/4`, `μ₀ = 1/4`, `β = 1/4`, `γ = 1/2`, `δ = 1/8`, and heterogeneous Bernoulli sampling
rates `j ^ (-1/4)`, verifying that all hypotheses of `thm_seq` hold simultaneously on a
non-degenerate multi-epoch process and yield the `1 - exp(-t^θ)` tracking guarantee. -/
theorem thm_seq_intended_domain_witness :
    ∃ b : ℝ, 0 < b ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ (t : ℕ) (Ω : Type)
      (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (M : ℕ) (s : ℕ → ℕ) (m : ℕ → ℝ) (X Z : ℕ → Ω → ℝ),
      2 ≤ M ∧ m 1 ≠ m 2 ∧
      1 ≤ t ∧ s 1 = 1 ∧
      (∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1)) ∧
      s M = t ∧
      (∀ j ∈ Finset.Icc 1 t, Measurable (X j)) ∧
      (∀ j ∈ Finset.Icc 1 t, Measurable (Z j)) ∧
      iIndepFun
        (Sum.elim (fun j : Fin t ↦ X (j.1 + 1)) (fun j : Fin t ↦ Z (j.1 + 1))) ℙ ∧
      (∀ j ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ X j ω ∧ X j ω ≤ 1) ∧
      (∀ k ∈ Finset.Icc 1 (M - 1), ∀ j, s k ≤ j → j < s (k + 1) → ∫ ω, X j ω ∂ℙ = m k) ∧
      (∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1) ∧
      (∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-(1 / 4 : ℝ))) ∧
      (∀ k ∈ Finset.Icc 1 (M - 1), (t : ℝ) ^ (3 / 4 : ℝ) ≤ ((s (k + 1) - s k : ℕ) : ℝ)) ∧
      (∀ k ∈ Finset.Icc 1 (M - 1), (1 / 4 : ℝ) ≤ m k) ∧
      1 - Real.exp (-(t : ℝ) ^ θ) ≤
        (ℙ : Measure Ω).real
          (trackingGoodEvent t M s m b (1 / 4) (1 / 2) Z
            (fun l ω ↦ weightedAvg (1 / 8) (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l)) := by
  obtain ⟨b, hb, θ, hθ, t₀, _ht₀, hthm⟩ := thm_seq
    (γ₀ := 3 / 4) (μ₀ := 1 / 4) (β := 1 / 4) (γ := 1 / 2) (δ := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let r : ℕ := max 4 t₀
  have hr4 : 4 ≤ r := le_max_left _ _
  have hrt0 : t₀ ≤ r := le_max_right _ _
  let t : ℕ := r ^ 4
  have hrt : t₀ ≤ t := by
    have h1 : r ≤ r ^ 4 := Nat.le_self_pow (by omega : 4 ≠ 0) r
    omega
  have ht256 : 256 ≤ t := by
    have h1 : 4 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hr4 4
    dsimp [t]
    omega
  let Ω : Type := (Fin t ⊕ Fin t) → Bool
  let M : ℕ := 3
  let s2 : ℕ := t / 2
  let s : ℕ → ℕ := fun k ↦ if k ≤ 1 then 1 else if k = 2 then s2 else t
  let m : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 / 3 else 2 / 3
  let pX : Fin t → unitInterval := fun j ↦
    if j.1 + 1 < s2 then ⟨1 / 3, by norm_num, by norm_num⟩
    else ⟨2 / 3, by norm_num, by norm_num⟩
  let pZ : Fin t → unitInterval := quarterSamplingProb t
  let μ : Measure Ω := prodProb t pX pZ
  have hprob : IsProbabilityMeasure μ := prodProb_isProbabilityMeasure t pX pZ
  let X : ℕ → Ω → ℝ := sampleX t
  let Z : ℕ → Ω → ℝ := sampleZ t
  have hs1 : s 1 = 1 := rfl
  have hs2 : s 2 = s2 := rfl
  have hs3 : s 3 = t := rfl
  have hs1p1 : s (1 + 1) = s2 := rfl
  have hs2p1 : s (2 + 1) = t := rfl
  have hs_mono : ∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [hs1p1]; omega
    · rw [hs2, hs2p1]; omega
  have hs_top : s M = t := rfl
  have hM : 1 ≤ M := by omega
  have hX_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (X j) := fun _ hj ↦ sampleX_measurable hj
  have hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j) := fun _ hj ↦ sampleZ_measurable hj
  have hXZ_indep : iIndepFun
      (Sum.elim (fun j : Fin t ↦ X (j.1 + 1)) (fun j : Fin t ↦ Z (j.1 + 1))) μ :=
    sampleXZ_indep t pX pZ
  have hX_bounds : ∀ j ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ X j ω ∧ X j ω ≤ 1 :=
    fun j _ ω ↦ sampleX_bounds t j ω
  have hpiece : ∀ k ∈ Finset.Icc 1 (M - 1), ∀ j, s k ≤ j → j < s (k + 1) →
      ∫ ω, X j ω ∂μ = m k := by
    intro k hk j hsk hj_lt
    rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [hs1p1] at hj_lt
      have hj_lt_t : j - 1 < t := by omega
      have hj_eq : (⟨j - 1, hj_lt_t⟩ : Fin t).1 + 1 = j := by simp; omega
      have hint := prodProb_integral_sampleX t pX pZ ⟨j - 1, hj_lt_t⟩
      change ∫ ω, X ((⟨j - 1, hj_lt_t⟩ : Fin t).1 + 1) ω ∂μ = (pX ⟨j - 1, hj_lt_t⟩ : ℝ) at hint
      rw [hj_eq] at hint
      have hpX_eq : (pX ⟨j - 1, hj_lt_t⟩ : ℝ) = 1 / 3 := by
        dsimp [pX]
        split_ifs
        · rfl
        · omega
      rw [hint, hpX_eq]
      norm_num [m]
    · rw [hs2] at hsk
      rw [hs2p1] at hj_lt
      have hj_lt_t : j - 1 < t := by omega
      have hj_eq : (⟨j - 1, hj_lt_t⟩ : Fin t).1 + 1 = j := by simp; omega
      have hint := prodProb_integral_sampleX t pX pZ ⟨j - 1, hj_lt_t⟩
      change ∫ ω, X ((⟨j - 1, hj_lt_t⟩ : Fin t).1 + 1) ω ∂μ = (pX ⟨j - 1, hj_lt_t⟩ : ℝ) at hint
      rw [hj_eq] at hint
      have hpX_eq : (pX ⟨j - 1, hj_lt_t⟩ : ℝ) = 2 / 3 := by
        dsimp [pX]
        split_ifs
        · omega
        · rfl
      rw [hint, hpX_eq]
      norm_num [m]
  have hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1 :=
    fun j _ ω ↦ sampleZ_bern t j ω
  have hZ_prob : ∀ j ∈ Finset.Icc 1 t, μ.real {ω | Z j ω = 1} =
      (j : ℝ) ^ (-(1 / 4 : ℝ)) :=
    sampleZ_prob_quarter t pX
  have hs_gap : ∀ k ∈ Finset.Icc 1 (M - 1),
      (t : ℝ) ^ (3 / 4 : ℝ) ≤ ((s (k + 1) - s k : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hr3_eq : (t : ℝ) ^ (3 / 4 : ℝ) = ((r ^ 3 : ℕ) : ℝ) := by
      have ht_eq : (t : ℝ) = (r : ℝ) ^ (4 : ℕ) := by dsimp [t]; push_cast; rfl
      rw [ht_eq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r)]
      have hexp : ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      push_cast
      rfl
    rw [hr3_eq]
    have h4r3 : 4 * r ^ 3 ≤ r ^ 4 := by
      have h1 : 4 * r ^ 3 ≤ r * r ^ 3 := Nat.mul_le_mul_right (r ^ 3) hr4
      have h2 : r * r ^ 3 = r ^ 4 := by ring
      omega
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [hs1p1]
      have hle : r ^ 3 ≤ s2 - 1 := by dsimp [s2, t]; omega
      exact_mod_cast hle
    · rw [hs2, hs2p1]
      have hle : r ^ 3 ≤ t - s2 := by dsimp [s2, t]; omega
      exact_mod_cast hle
  have hm_ge : ∀ k ∈ Finset.Icc 1 (M - 1), (1 / 4 : ℝ) ≤ m k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> norm_num [m]
  have hm_ne : m 1 ≠ m 2 := by norm_num [m]
  exact ⟨b, hb, θ, hθ, t, Ω, ⟨μ⟩, hprob, M, s, m, X, Z, by omega, hm_ne,
    by omega, hs1, hs_mono, hs_top, hX_meas, hZ_meas, hXZ_indep, hX_bounds, hpiece,
    hZ_bern, hZ_prob, hs_gap, hm_ge,
    @hthm t hrt Ω ⟨μ⟩ hprob M s m X Z hs1 hs_mono hs_top hM hX_meas hZ_meas hXZ_indep
      hX_bounds hpiece hZ_bern hZ_prob hs_gap hm_ge⟩

end NonVacuity

end Papers.arxiv_2404_02266
