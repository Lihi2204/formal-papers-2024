module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.MixingCovariance
public import PaperLib.Statistics.TimeSeries.MixingMoments

import PaperLib.Probability.Concentration.Bennett

/-!
# Bernstein Concentration for Geometrically α-Mixing Processes

This module establishes the exponential Bernstein concentration inequality for geometrically
$\alpha$-mixing strictly stationary processes (Lemma 2, `\label{lem2}`) via alternating block
decomposition, stopped moment-generating-function decoupling, and the Ibragimov–Davydov bounded
covariance inequality (`ProbabilityTheory.abs_covariance_le_four_mul_alphaMixing`).

## Main declarations

- `Papers.«arxiv-2403.13410».bernstein_geom_alpha_mixing_real` and
  `Papers.«arxiv-2403.13410».bernstein_geom_alpha_mixing_complex`: exponential Bernstein tail bounds
  for real and complex bounded measurable functions of a strictly stationary geometrically
  $\alpha$-mixing process (`\label{lem2}`).

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 5.2 (Lemma 2,
  `\label{lem2}`).

## Formalization notes

- In Lemma 2 (`\label{lem2}`), big-block / small-block coupling for a geometrically
  $\alpha$-mixing sequence ($\alpha(k) \le a\rho^k$) introduces a logarithmic block-length factor
  $\log(n + 2)$ in the Bernstein denominator together with an algebraic mixing-lag remainder
  $O((n + 2)^{-3})$; see `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal

/-! ### Block Partition and Stopped-MGF Decoupling (`lem2`) -/

private def blockSet (n q r : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun j ↦ r * q ≤ j ∧ j < (r + 1) * q

private lemma card_blockSet_le (n q r : ℕ) : (blockSet n q r).card ≤ q :=
  (Finset.card_le_card fun _ hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2).trans
    (by simp [Nat.add_mul])

private lemma sum_range_eq_sum_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n q : ℕ)
    (hq : 1 ≤ q) :
    (∑ j ∈ Finset.range n, f j) =
      ∑ r ∈ Finset.range ((n + q - 1) / q), ∑ j ∈ blockSet n q r, f j := by
  set K := (n + q - 1) / q
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) (blockSet n q) := by
    intro r₁ _ r₂ _ hne; change Disjoint (blockSet n q r₁) (blockSet n q r₂)
    rw [Finset.disjoint_left]; intro j hj₁ hj₂
    have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one] at this; omega
    · have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_eq_add_one] at this; omega
  have hunion : (Finset.range K).biUnion (blockSet n q) = Finset.range n := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_range, blockSet, Finset.mem_filter]
    refine ⟨by rintro ⟨_, _, hjn, _, _⟩; exact hjn, fun hjn ↦ ⟨j / q, ?_, hjn,
      Nat.div_mul_le_self j q, ?_⟩⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hdiv : n + q - 1 < K * q + q := Nat.lt_div_mul_add (a := n + q - 1) (by omega : 0 < q)
      omega
    · have hmod := Nat.div_add_mod j q; have hlt := Nat.mod_lt j (by omega : 0 < q)
      have hcomm : q * (j / q) = (j / q) * q := Nat.mul_comm _ _
      rw [Nat.add_mul, Nat.one_mul]; omega
  rw [← hunion, Finset.sum_biUnion hdisj]

private lemma sum_range_even_odd {α : Type*} [AddCommMonoid α] (g : ℕ → α) (K : ℕ) :
    (∑ r ∈ Finset.range K, g r) =
      (∑ s ∈ Finset.range ((K + 1) / 2), g (2 * s)) +
        ∑ s ∈ Finset.range (K / 2), g (2 * s + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m + 1) / 2 = m by omega, show (m + m + 1 + 1) / 2 = m + 1 by omega,
        show (m + m) / 2 = m by omega, Finset.sum_range_succ (fun s ↦ g (2 * s)),
        show m + m = m * 2 by omega]; ac_rfl
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1) / 2 = m by omega, Finset.sum_range_succ (fun s ↦ g (2 * s)),
        Finset.sum_range_succ (fun s ↦ g (2 * s + 1)), show 2 * m + 1 = 1 + m * 2 by omega]; ac_rfl

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexpand : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [← Finset.mul_sum]; ring
  linarith

private noncomputable def stoppedMGF {Ω : Type*} (U : ℕ → Ω → ℝ) (lam t : ℝ) (s : ℕ) (ω : Ω) :
    ℝ :=
  if ∀ r ≤ s, ∑ i ∈ Finset.range r, U i ω < t then
    Real.exp (lam * ∑ i ∈ Finset.range s, U i ω)
  else Real.exp (lam * t)

private lemma stoppedMGF_nonneg {Ω : Type*} (U : ℕ → Ω → ℝ) (lam t : ℝ) (s : ℕ) (ω : Ω) :
    0 ≤ stoppedMGF U lam t s ω := by
  dsimp only [stoppedMGF]; split_ifs <;> positivity

private lemma stoppedMGF_le_exp {Ω : Type*} (U : ℕ → Ω → ℝ) {lam t : ℝ} (hlam : 0 ≤ lam)
    (s : ℕ) (ω : Ω) : stoppedMGF U lam t s ω ≤ Real.exp (lam * t) := by
  dsimp only [stoppedMGF]; split_ifs with h
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h s le_rfl).le hlam)
  · exact le_rfl

private lemma integrable_of_measurable_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact hb ω)

private lemma measurableSet_stoppedMGF_cond {Ω : Type*} {m : MeasurableSpace Ω}
    {U : ℕ → Ω → ℝ} {s : ℕ} (hU : ∀ i < s, Measurable[m] (U i)) (t : ℝ) :
    MeasurableSet[m] {ω | ∀ r ≤ s, ∑ i ∈ Finset.range r, U i ω < t} := by
  rw [show {ω | ∀ r ≤ s, ∑ i ∈ Finset.range r, U i ω < t} =
    ⋂ r ∈ Finset.Iic s, {ω | ∑ i ∈ Finset.range r, U i ω < t} by ext ω; simp]
  exact Finset.measurableSet_biInter (Finset.Iic s) fun r hr ↦
    measurableSet_lt (Finset.measurable_sum _ fun i hi ↦
      hU i ((Finset.mem_range.mp hi).trans_le (Finset.mem_Iic.mp hr))) measurable_const

private lemma measurable_stoppedMGF_prefix {Ω : Type*} {m : MeasurableSpace Ω}
    {U : ℕ → Ω → ℝ} {s : ℕ} (hU : ∀ i < s, Measurable[m] (U i)) (lam t : ℝ) :
    Measurable[m] (fun ω ↦ if ∀ r ≤ s, ∑ i ∈ Finset.range r, U i ω < t then
      Real.exp (lam * ∑ i ∈ Finset.range s, U i ω) else 0) :=
  Measurable.ite (measurableSet_stoppedMGF_cond hU t)
    (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun i hi ↦ hU i (Finset.mem_range.mp hi)))) measurable_const

private lemma measurable_stoppedMGF {Ω : Type*} [MeasurableSpace Ω] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, Measurable (U i)) (lam t : ℝ) (s : ℕ) :
    Measurable (stoppedMGF U lam t s) :=
  Measurable.ite (measurableSet_stoppedMGF_cond (fun i _ ↦ hU i) t)
    (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hU i)))
    measurable_const

private lemma tail_bound_separated_blocks {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → β}
    (hY_meas : ∀ j, Measurable (Y j)) {U : ℕ → Ω → ℝ} (hU_meas : ∀ s, Measurable (U s))
    {m q : ℕ} {M t lam θ : ℝ}
    (hsep : ∀ s, 1 ≤ s → s < m → ∃ τ : ℕ,
      (∀ i < s, Measurable[natPastSigma Y τ] (U i)) ∧
      Measurable[natFutureSigma Y (τ + q)] (U s))
    (hU_le : ∀ s < m, ∀ ω, U s ω ≤ M)
    (hmgf : ∀ s < m, ∫ ω, Real.exp (lam * U s ω) ∂P ≤ θ)
    (hlam : 0 ≤ lam) (hlamM : lam * M ≤ 3) (hθ : 1 ≤ θ)
    (hθ_pow_le : θ ^ m ≤ Real.exp (lam * t)) (ht : 0 < t) :
    P.real {ω | t ≤ ∑ i ∈ Finset.range m, U i ω} ≤
      Real.exp (-lam * t) * θ ^ m +
        4 * (m : ℝ) * Real.exp 3 * Real.exp (lam * t) * natProcessAlphaMixing Y P q := by
  have hSm_int_all : ∀ k, Integrable (stoppedMGF U lam t k) P := fun k ↦
    integrable_of_measurable_of_bounded (measurable_stoppedMGF hU_meas lam t k) fun ω ↦ by
      rw [abs_of_nonneg (stoppedMGF_nonneg U lam t k ω)]; exact stoppedMGF_le_exp U hlam k ω
  have hexp_bound : ∀ s ≤ m, ∫ ω, stoppedMGF U lam t s ω ∂P ≤
      θ ^ s *
        (1 + 4 * (s : ℝ) * Real.exp 3 * Real.exp (lam * t) * natProcessAlphaMixing Y P q) := by
    intro s hs
    induction s with
    | zero =>
      have h0 : stoppedMGF U lam t 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [stoppedMGF, ht]
      rw [h0, integral_const, probReal_univ, one_smul]; simp
    | succ s ih =>
      have hsm : s < m := Nat.lt_of_succ_le hs
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · have h1 : ∫ ω, stoppedMGF U lam t 1 ω ∂P ≤ ∫ ω, Real.exp (lam * U 0 ω) ∂P := by
          refine integral_mono (hSm_int_all 1) (integrable_of_measurable_of_bounded
            (Real.measurable_exp.comp (measurable_const.mul (hU_meas 0))) fun ω ↦ by
              rw [abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_exp.mpr
                ((mul_le_mul_of_nonneg_left (hU_le 0 hsm ω) hlam).trans hlamM)) fun ω ↦ ?_
          dsimp only [stoppedMGF]; split_ifs with hcond
          · simp
          · push Not at hcond; rcases hcond with ⟨r, hr, hrt⟩
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
            · simp only [Finset.range_zero, Finset.sum_empty] at hrt; linarith
            · simp only [Finset.range_one, Finset.sum_singleton] at hrt
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrt hlam)
        have hα_nn := natProcessAlphaMixing_nonneg Y P q
        calc ∫ ω, stoppedMGF U lam t 1 ω ∂P ≤ θ := h1.trans (hmgf 0 hsm)
          _ ≤ θ ^ 1 * (1 + 4 * ((1 : ℕ) : ℝ) * Real.exp 3 * Real.exp (lam * t) *
                natProcessAlphaMixing Y P q) := by
              push_cast; nlinarith [show 0 ≤ θ * (4 * (1 : ℝ) * Real.exp 3 * Real.exp (lam * t) *
                natProcessAlphaMixing Y P q) by positivity]
      obtain ⟨τ, hpast, hfut⟩ := hsep s hs_pos hsm
      let Atil : Ω → ℝ := fun ω ↦ if ∀ r ≤ s, ∑ i ∈ Finset.range r, U i ω < t then
        Real.exp (lam * ∑ i ∈ Finset.range s, U i ω) else 0
      let B : Ω → ℝ := fun ω ↦ Real.exp (lam * U s ω)
      have hAtil_meas_τ : Measurable[natPastSigma Y τ] Atil :=
        measurable_stoppedMGF_prefix hpast lam t
      have hAtil_meas : Measurable Atil := hAtil_meas_τ.mono (natPastSigma_le hY_meas τ) le_rfl
      have hB_meas_τq : Measurable[natFutureSigma Y (τ + q)] B :=
        Real.measurable_exp.comp (measurable_const.mul hfut)
      have hB_meas : Measurable B := hB_meas_τq.mono (natFutureSigma_le hY_meas (τ + q)) le_rfl
      have hAtil_bdd : ∀ ω, |Atil ω| ≤ Real.exp (lam * t) := fun ω ↦ by
        dsimp only [Atil]; split_ifs with h
        · rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h s le_rfl).le hlam)
        · rw [abs_zero]; positivity
      have hB_bdd : ∀ ω, |B ω| ≤ Real.exp 3 := fun ω ↦ by
        dsimp only [B]; rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (hU_le s hsm ω) hlam).trans hlamM)
      have hstep_pt : ∀ ω, stoppedMGF U lam t (s + 1) ω ≤
          Atil ω * B ω + (stoppedMGF U lam t s ω - Atil ω) := by
        intro ω; by_cases hcond : ∀ r ≤ s, ∑ i ∈ Finset.range r, U i ω < t
        · have hA_eq : Atil ω = stoppedMGF U lam t s ω := by
            dsimp only [Atil, stoppedMGF]; split_ifs; rfl
          rw [hA_eq, sub_self, add_zero, show stoppedMGF U lam t s ω * B ω =
              Real.exp (lam * ∑ i ∈ Finset.range (s + 1), U i ω) by
            dsimp only [stoppedMGF, B]; split_ifs
            rw [← Real.exp_add, Finset.sum_range_succ]; ring_nf]
          dsimp only [stoppedMGF]; split_ifs with hcond'
          · exact le_rfl
          · push Not at hcond'; rcases hcond' with ⟨r, hr, hrt⟩
            have hrs1 : r = s + 1 := by
              by_contra hne; linarith [hcond r (Nat.lt_succ_iff.mp (lt_of_le_of_ne hr hne))]
            subst hrs1; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrt hlam)
        · have hA0 : Atil ω = 0 := by dsimp only [Atil]; split_ifs; rfl
          have hcond' : ¬ ∀ r ≤ s + 1, ∑ i ∈ Finset.range r, U i ω < t := fun h' ↦
            hcond fun r hr ↦ h' r (Nat.le_succ_of_le hr)
          dsimp only [stoppedMGF]; split_ifs; simp [hA0]
      have hAtil_int := integrable_of_measurable_of_bounded (P := P) hAtil_meas hAtil_bdd
      have hB_int := integrable_of_measurable_of_bounded (P := P) hB_meas hB_bdd
      have hAB_int : Integrable (fun ω ↦ Atil ω * B ω) P :=
        integrable_of_measurable_of_bounded (hAtil_meas.mul hB_meas) fun ω ↦ by
          rw [abs_mul]; exact mul_le_mul (hAtil_bdd ω) (hB_bdd ω) (abs_nonneg _) (by positivity)
      have hcov_eq : cov[Atil, B; P] =
          (∫ ω, Atil ω * B ω ∂P) - (∫ ω, Atil ω ∂P) * (∫ ω, B ω ∂P) := by
        rw [covariance, show (fun ω ↦ (Atil ω - P[Atil]) * (B ω - P[B])) =
          fun ω ↦ (Atil ω * B ω - Atil ω * P[B]) - (P[Atil] * B ω - P[Atil] * P[B]) by ext ω; ring,
          integral_sub (f := fun ω ↦ Atil ω * B ω - Atil ω * P[B])
            (g := fun ω ↦ P[Atil] * B ω - P[Atil] * P[B])
            (hAB_int.sub (hAtil_int.mul_const _)) ((hB_int.const_mul _).sub (integrable_const _)),
          integral_sub (f := fun ω ↦ Atil ω * B ω) (g := fun ω ↦ Atil ω * P[B])
            hAB_int (hAtil_int.mul_const _), integral_mul_const,
          integral_sub (f := fun ω ↦ P[Atil] * B ω) (g := fun _ ↦ P[Atil] * P[B])
            (hB_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]; ring
      have hAtil_nn : 0 ≤ ∫ ω, Atil ω ∂P := integral_nonneg fun ω ↦ by
        dsimp only [Atil]; split_ifs <;> positivity
      have hAtil_le_S : ∫ ω, Atil ω ∂P ≤ ∫ ω, stoppedMGF U lam t s ω ∂P :=
        integral_mono hAtil_int (hSm_int_all s) fun ω ↦ by
          dsimp only [Atil, stoppedMGF]
          split_ifs
          · exact le_rfl
          · positivity
      have hα_le := alphaMixing_natPastSigma_natFutureSigma_le Y P τ q
      have hcov : |cov[Atil, B; P]| ≤
          4 * natProcessAlphaMixing Y P q * Real.exp (lam * t) * Real.exp 3 :=
        (abs_covariance_le_four_mul_alphaMixing (μ := P)
          (natPastSigma_le hY_meas τ) (natFutureSigma_le hY_meas (τ + q))
          hAtil_meas_τ.stronglyMeasurable hB_meas_τq.stronglyMeasurable
          (.of_forall hAtil_bdd) (.of_forall hB_bdd)).trans (by gcongr)
      have hAB_le : ∫ ω, Atil ω * B ω ∂P ≤ (∫ ω, Atil ω ∂P) * θ +
          4 * natProcessAlphaMixing Y P q * Real.exp (lam * t) * Real.exp 3 := by
        have h1 : (∫ ω, Atil ω * B ω ∂P) - (∫ ω, Atil ω ∂P) * (∫ ω, B ω ∂P) ≤ |cov[Atil, B; P]| :=
          hcov_eq ▸ le_abs_self cov[Atil, B; P]
        have h2 : (∫ ω, Atil ω * B ω ∂P) - (∫ ω, Atil ω ∂P) * (∫ ω, B ω ∂P) ≤
            4 * natProcessAlphaMixing Y P q * Real.exp (lam * t) * Real.exp 3 := h1.trans hcov
        have h3 : (∫ ω, Atil ω ∂P) * (∫ ω, B ω ∂P) ≤ (∫ ω, Atil ω ∂P) * θ :=
          mul_le_mul_of_nonneg_left (hmgf s hsm) hAtil_nn
        linarith
      have hstep_int : ∫ ω, stoppedMGF U lam t (s + 1) ω ∂P ≤
          (∫ ω, Atil ω * B ω ∂P) + ((∫ ω, stoppedMGF U lam t s ω ∂P) - ∫ ω, Atil ω ∂P) := by
        rw [← integral_sub (f := stoppedMGF U lam t s) (g := Atil) (hSm_int_all s) hAtil_int,
          ← integral_add (f := fun ω ↦ Atil ω * B ω)
            (g := fun ω ↦ stoppedMGF U lam t s ω - Atil ω)
            hAB_int ((hSm_int_all s).sub hAtil_int)]
        exact integral_mono (hSm_int_all (s + 1))
          (hAB_int.add ((hSm_int_all s).sub hAtil_int)) hstep_pt
      have hmul_ih := mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hs)) (by positivity : 0 ≤ θ)
      have hθs1 : 1 ≤ θ ^ (s + 1) := one_le_pow₀ hθ
      have hα_nn := natProcessAlphaMixing_nonneg Y P q
      have hrem_le : 4 * natProcessAlphaMixing Y P q * Real.exp (lam * t) * Real.exp 3 ≤
          θ ^ (s + 1) * (4 * Real.exp 3 * Real.exp (lam * t) * natProcessAlphaMixing Y P q) := by
        nlinarith [show 0 ≤ 4 * Real.exp 3 * Real.exp (lam * t) * natProcessAlphaMixing Y P q by
          positivity]
      have heq : θ ^ (s + 1) *
          (1 + 4 * ((s + 1 : ℕ) : ℝ) * Real.exp 3 * Real.exp (lam * t) *
            natProcessAlphaMixing Y P q) =
          θ ^ s * (1 + 4 * (s : ℝ) * Real.exp 3 * Real.exp (lam * t) *
            natProcessAlphaMixing Y P q) * θ +
          θ ^ (s + 1) * (4 * Real.exp 3 * Real.exp (lam * t) * natProcessAlphaMixing Y P q) := by
        push_cast; rw [pow_succ]; ring
      nlinarith
  set E : Set Ω := {ω | t ≤ ∑ i ∈ Finset.range m, U i ω}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ hU_meas i)
  have hmarkov : Real.exp (lam * t) * P.real E ≤ ∫ ω, stoppedMGF U lam t m ω ∂P :=
    calc Real.exp (lam * t) * P.real E = ∫ _ in E, Real.exp (lam * t) ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ ω in E, stoppedMGF U lam t m ω ∂P :=
          setIntegral_congr_fun hE_meas fun ω hω ↦ by
            have hnot : ¬ ∀ r ≤ m, ∑ i ∈ Finset.range r, U i ω < t :=
              fun h ↦ not_lt.mpr hω (h m le_rfl)
            dsimp only [stoppedMGF]; split_ifs; rfl
      _ ≤ ∫ ω, stoppedMGF U lam t m ω ∂P :=
          setIntegral_le_integral (hSm_int_all m) (.of_forall fun ω ↦ stoppedMGF_nonneg U lam t m ω)
  have hdiv := mul_le_mul_of_nonneg_left (hmarkov.trans (hexp_bound m le_rfl))
    (Real.exp_pos (-lam * t)).le
  have hmul_exp : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero]
  have hα_nn := natProcessAlphaMixing_nonneg Y P q
  have hsecond_le : θ ^ m * (4 * (m : ℝ) * Real.exp 3 * natProcessAlphaMixing Y P q) ≤
      4 * (m : ℝ) * Real.exp 3 * Real.exp (lam * t) * natProcessAlphaMixing Y P q := by
    nlinarith [show 0 ≤ 4 * (m : ℝ) * Real.exp 3 * natProcessAlphaMixing Y P q by positivity]
  rw [← mul_assoc, hmul_exp, one_mul,
    show Real.exp (-lam * t) * (θ ^ m * (1 + 4 * (m : ℝ) * Real.exp 3 * Real.exp (lam * t) *
      natProcessAlphaMixing Y P q)) = Real.exp (-lam * t) * θ ^ m +
      (Real.exp (-lam * t) * Real.exp (lam * t)) *
        (θ ^ m * (4 * (m : ℝ) * Real.exp 3 * natProcessAlphaMixing Y P q)) by ring,
    hmul_exp, one_mul] at hdiv
  linarith

private lemma bennettPhi_le_bernstein_quad {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x < 3) :
    bennettPhi x ≤ x ^ 2 / (2 * (1 - x / 3)) := by
  let g : ℝ → ℝ := fun y ↦ y ^ 2 / (2 * (1 - y / 3)) - bennettPhi y
  let g1 : ℝ → ℝ := fun y ↦ (y - y ^ 2 / 6) / (1 - y / 3) ^ 2 - (Real.exp y - 1)
  have hsq_d : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := fun y ↦ by
    change HasDerivAt (id ^ 2) (2 * y) y; simpa using (hasDerivAt_id y).pow 2
  have hbase_d : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ 1 - z / 3) (0 - 1 / 3) y := fun y ↦
    (hasDerivAt_const y 1).sub ((hasDerivAt_id y).div_const 3)
  have hg_deriv : ∀ y ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (g1 y) y := fun y hy ↦ by
    have hy3 : y < 3 := hy.2.trans_lt hx3
    have hden : (1 - y / 3 : ℝ) ≠ 0 := by linarith
    have hden2 : (2 * (1 - y / 3) : ℝ) ≠ 0 := by linarith
    have hphi : HasDerivAt bennettPhi (Real.exp y - 1) y := by
      rw [funext bennettPhi_def]; exact ((Real.hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id y)
    convert ((hsq_d y).div ((hbase_d y).const_mul 2) hden2).sub hphi using 1
    dsimp only [g1]; field_simp [hden, hden2]; ring
  have hg1_deriv : ∀ y ∈ Set.Icc (0 : ℝ) x, HasDerivAt g1 ((1 - y / 3)⁻¹ ^ 3 - Real.exp y) y :=
    fun y hy ↦ by
      have hy3 : y < 3 := hy.2.trans_lt hx3
      have hden : (1 - y / 3 : ℝ) ≠ 0 := by linarith
      have hnum : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 6) (1 - 2 * y / 6) y :=
        (hasDerivAt_id y).sub ((hsq_d y).div_const 6)
      have hden_pow : HasDerivAt (fun z : ℝ ↦ (1 - z / 3) ^ 2)
          (2 * (1 - y / 3) * (0 - 1 / 3)) y := by
        simp_rw [sq]
        exact ((hbase_d y).mul (hbase_d y)).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun z : ℝ ↦ (z - z ^ 2 / 6) / (1 - z / 3) ^ 2)
          ((1 - y / 3)⁻¹ ^ 3) y :=
        (hnum.div hden_pow (pow_ne_zero 2 hden)).congr_deriv (by field_simp [hden]; ring)
      exact hd1.sub ((Real.hasDerivAt_exp y).sub_const 1)
  have hg1_mono : MonotoneOn g1 (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y hy ↦ (hg1_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hg1_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy; have hy' := interior_subset hy; have hy3 : y < 3 := hy'.2.trans_lt hx3
    rw [(hg1_deriv y hy').deriv, sub_nonneg]
    have h1y : 0 < 1 - y / 3 := by linarith
    have hexp_le : 1 - y / 3 ≤ Real.exp (-y / 3) := by linarith [Real.add_one_le_exp (-y / 3)]
    have hpow : (1 - y / 3) ^ 3 ≤ Real.exp (-y) :=
      (pow_le_pow_left₀ h1y.le hexp_le 3).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
    rwa [inv_pow, le_inv_comm₀ (Real.exp_pos y) (pow_pos h1y 3), ← Real.exp_neg]
  have hg_mono : MonotoneOn g (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y hy ↦ (hg_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hg_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [(hg_deriv y (interior_subset hy)).deriv, ← (show g1 0 = 0 by simp [g1])]
        exact hg1_mono ⟨le_rfl, hx0⟩ (interior_subset hy) (interior_subset hy).1
  have hle := hg_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [show g 0 = 0 by simp [g]] at hle; dsimp only [g] at hle; linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
  calc Real.exp 1 = Real.exp (1 / 10 : ℝ) ^ 10 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    _ ≤ (10 / 9 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 10
    _ < 3 := by norm_num

private lemma subblock_bernstein_bound {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → β}
    (hY_meas : ∀ j : ℕ, Measurable (Y j)) {a : ℝ} (ha : 0 < a)
    {blk : ℕ → Ω → ℝ} (hblk_meas : ∀ r, Measurable (blk r))
    (hblk_mean : ∀ r, ∫ ω, blk r ω ∂P = 0)
    {q m n : ℕ} {Cq d v ε : ℝ} (hq_pos : 0 < (q : ℝ)) (hCq : 0 < Cq)
    (hd : 0 < d) (hv : 0 < v) (hn1 : (1 : ℝ) ≤ (n : ℝ)) (hε : 0 < ε)
    (hq_le : (q : ℝ) ≤ Cq * Real.log ((n : ℝ) + 2))
    (hm_le_n : (m : ℝ) ≤ (n : ℝ)) (hmq_le : (m : ℝ) * (q : ℝ) ≤ (1 + 2 * Cq) * (n : ℝ))
    (hα_q : natProcessAlphaMixing Y P q ≤ a * ((n : ℝ) + 2) ^ (-10 : ℝ))
    (hblk_bdd : ∀ r ω, |blk r ω| ≤ (q : ℝ) * d)
    (hblk_var : ∀ r, ∫ ω, (blk r ω) ^ 2 ∂P ≤ (q : ℝ) ^ 2 * v) (idx : ℕ → ℕ)
    (hsep : ∀ s, 1 ≤ s → s < m → ∃ τ : ℕ,
      (∀ i < s, Measurable[natPastSigma Y τ] (blk (idx i))) ∧
      Measurable[natFutureSigma Y (τ + q)] (blk (idx s))) :
    P.real {ω | (n : ℝ) * ε / 2 ≤ ∑ s ∈ Finset.range m, blk (idx s) ω} ≤
      Real.exp (-(1 / (8 * Cq * (1 + 2 * Cq))) * ε ^ 2 * (n : ℝ) /
        (Real.log ((n : ℝ) + 2) * (v + ε * d))) +
        (1 + 4 * Real.exp 3 * a) * ((n : ℝ) + 2) ^ (-3 : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : {ω | (n : ℝ) * ε / 2 ≤ ∑ s ∈ Finset.range 0, blk (idx s) ω} = ∅ := by
      ext ω
      simp only [Finset.range_zero, Finset.sum_empty, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_le]
      positivity
    rw [hemp, measureReal_empty]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hlog_gt1 : 1 < Real.log ((n : ℝ) + 2) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [exp_one_lt_three])
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := zero_lt_one.trans hlog_gt1
  set M : ℝ := (q : ℝ) * d; set Vblk : ℝ := (q : ℝ) ^ 2 * v; set V : ℝ := (m : ℝ) * Vblk
  set t : ℝ := (n : ℝ) * ε / 2; set L : ℝ := 6 * Real.log ((n : ℝ) + 2)
  have hM_pos : 0 < M := mul_pos hq_pos hd
  have hV_pos : 0 < V := mul_pos hm_pos (mul_pos (sq_pos_of_pos hq_pos) hv)
  have ht_pos : 0 < t := by positivity
  have hL_pos : 0 < L := by positivity
  have hden_pos : 0 < V + M * t / 3 := by positivity
  set lam0 : ℝ := t / (V + M * t / 3); set lam : ℝ := min lam0 (L / t)
  have hlam_pos : 0 < lam := lt_min (div_pos ht_pos hden_pos) (div_pos hL_pos ht_pos)
  have hlam_le0 : lam ≤ lam0 := min_le_left _ _; have hlam_leL : lam ≤ L / t := min_le_right _ _
  have hlamM_lt3 : lam * M < 3 :=
    (mul_le_mul_of_nonneg_right hlam_le0 hM_pos.le).trans_lt (by
      dsimp only [lam0]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]; linarith)
  set θ : ℝ := Real.exp (bennettPhi (lam * M) / M ^ 2 * Vblk)
  have hθ_ge1 : 1 ≤ θ := Real.one_le_exp (by have := bennettPhi_nonneg (lam * M); positivity)
  have hlog_theta_bound : (m : ℝ) * (bennettPhi (lam * M) / M ^ 2 * Vblk) ≤
      lam ^ 2 * (V + M * t / 3) / 2 := by
    have hphi := bennettPhi_le_bernstein_quad (mul_nonneg hlam_pos.le hM_pos.le) hlamM_lt3
    have h1_sub_ge : V / (V + M * t / 3) ≤ 1 - lam * M / 3 := by
      have h0 : 1 - lam0 * M / 3 = V / (V + M * t / 3) := by
        dsimp only [lam0]; field_simp [hden_pos.ne']; ring
      linarith [mul_le_mul_of_nonneg_right hlam_le0 hM_pos.le]
    have h1_sub_pos : 0 < 1 - lam * M / 3 := lt_of_lt_of_le (div_pos hV_pos hden_pos) h1_sub_ge
    have hinv_le : (1 - lam * M / 3)⁻¹ ≤ (V + M * t / 3) / V := by
      rw [inv_le_iff_one_le_mul₀ h1_sub_pos]
      calc (1 : ℝ) = ((V + M * t / 3) / V) * (V / (V + M * t / 3)) := by
            field_simp [hV_pos.ne', hden_pos.ne']
        _ ≤ ((V + M * t / 3) / V) * (1 - lam * M / 3) :=
            mul_le_mul_of_nonneg_left h1_sub_ge (by positivity)
    calc (m : ℝ) * (bennettPhi (lam * M) / M ^ 2 * Vblk)
        = V / M ^ 2 * bennettPhi (lam * M) := by dsimp only [V]; ring
      _ ≤ V / M ^ 2 * ((lam * M) ^ 2 / (2 * (1 - lam * M / 3))) :=
          mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = (lam ^ 2 * V / 2) * (1 - lam * M / 3)⁻¹ := by
          field_simp [hM_pos.ne', h1_sub_pos.ne']
      _ ≤ (lam ^ 2 * V / 2) * ((V + M * t / 3) / V) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = lam ^ 2 * (V + M * t / 3) / 2 := by field_simp [hV_pos.ne']
  have hlam_prod : lam * (V + M * t / 3) ≤ t :=
    (mul_le_mul_of_nonneg_right hlam_le0 hden_pos.le).trans_eq (div_mul_cancel₀ t hden_pos.ne')
  have hlam_t_le_L : lam * t ≤ L :=
    (mul_le_mul_of_nonneg_right hlam_leL ht_pos.le).trans_eq (div_mul_cancel₀ L ht_pos.ne')
  have hθ_pow_le : θ ^ m ≤ Real.exp (lam * t) := by
    dsimp only [θ]; rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlam_prod hlam_pos.le, mul_pos hlam_pos ht_pos]
  have hmgf : ∀ s < m, ∫ ω, Real.exp (lam * blk (idx s) ω) ∂P ≤ θ := fun s _ ↦ by
    set kB : ℝ := bennettPhi (lam * M) / M ^ 2
    have hint_exp : Integrable (fun ω ↦ Real.exp (lam * blk (idx s) ω)) P :=
      integrable_of_measurable_of_bounded
        (Real.measurable_exp.comp (measurable_const.mul (hblk_meas (idx s)))) fun ω ↦ by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hblk_bdd (idx s) ω)) hlam_pos.le)
    have hint_lin : Integrable (fun ω ↦ lam * blk (idx s) ω) P :=
      (integrable_of_measurable_of_bounded (hblk_meas (idx s)) (hblk_bdd (idx s))).const_mul lam
    have hint2 : Integrable (fun ω ↦ (blk (idx s) ω) ^ 2) P :=
      integrable_of_measurable_of_bounded ((hblk_meas (idx s)).pow_const 2) fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hblk_bdd (idx s) ω) 2
    have hlin_int : ∫ ω, Real.exp (lam * blk (idx s) ω) ∂P ≤ 1 + kB * Vblk := by
      calc ∫ ω, Real.exp (lam * blk (idx s) ω) ∂P
          ≤ ∫ ω, (1 + lam * blk (idx s) ω + kB * (blk (idx s) ω) ^ 2) ∂P :=
            integral_mono hint_exp (((integrable_const 1).add hint_lin).add (hint2.const_mul kB))
              fun ω ↦ exp_mul_le_one_add_mul_add_bennettPhi
                hM_pos hlam_pos.le ((le_abs_self _).trans (hblk_bdd (idx s) ω))
        _ = 1 + kB * ∫ ω, (blk (idx s) ω) ^ 2 ∂P := by
            rw [integral_add (f := fun ω ↦ 1 + lam * blk (idx s) ω)
                (g := fun ω ↦ kB * (blk (idx s) ω) ^ 2)
                ((integrable_const 1).add hint_lin) (hint2.const_mul kB),
              integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ lam * blk (idx s) ω)
                (integrable_const 1) hint_lin,
              integral_const_mul, integral_const_mul, hblk_mean (idx s)]; simp
        _ ≤ 1 + kB * Vblk := add_le_add_right (mul_le_mul_of_nonneg_left (hblk_var (idx s))
            (div_nonneg (bennettPhi_nonneg _) (sq_nonneg M))) 1
    exact hlin_int.trans (by have := Real.add_one_le_exp (kB * Vblk); dsimp only [θ, kB]; linarith)
  have htail := tail_bound_separated_blocks hY_meas (fun s ↦ hblk_meas (idx s)) hsep
    (fun s _ ω ↦ (le_abs_self _).trans (hblk_bdd (idx s) ω))
    hmgf hlam_pos.le hlamM_lt3.le hθ_ge1 hθ_pow_le ht_pos
  have hlog_theta : Real.exp (-lam * t) * θ ^ m ≤
      Real.exp (-lam * t + lam ^ 2 * (V + M * t / 3) / 2) := by
    dsimp only [θ]; rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  set c0 : ℝ := 1 / (8 * Cq * (1 + 2 * Cq))
  have hc0 : 0 < c0 := by positivity
  have hexp_le : Real.exp (-lam * t) * θ ^ m ≤
      Real.exp (-c0 * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) +
        ((n : ℝ) + 2) ^ (-3 : ℝ) := by
    rcases le_total lam0 (L / t) with hcase | hcase
    · have hquad : -lam * t + lam ^ 2 * (V + M * t / 3) / 2 =
          -t ^ 2 / (2 * (V + M * t / 3)) := by
        dsimp only [lam]; rw [min_eq_left hcase]; dsimp only [lam0]; field_simp [hden_pos.ne']; ring
      have hV_bound : V ≤ Cq * (1 + 2 * Cq) * (n : ℝ) * Real.log ((n : ℝ) + 2) * v := by
        have h1 := mul_le_mul hmq_le hq_le hq_pos.le (by positivity)
        calc V = ((m : ℝ) * (q : ℝ)) * (q : ℝ) * v := by dsimp only [V, Vblk]; ring
          _ ≤ ((1 + 2 * Cq) * (n : ℝ)) * (Cq * Real.log ((n : ℝ) + 2)) * v :=
              mul_le_mul_of_nonneg_right h1 hv.le
          _ = _ := by ring
      have hMt_bound : M * t / 3 ≤
          Cq * (1 + 2 * Cq) * (n : ℝ) * Real.log ((n : ℝ) + 2) * (ε * d) := by
        have hq2 : (q : ℝ) ≤ Cq * (1 + 2 * Cq) * Real.log ((n : ℝ) + 2) := by
          nlinarith [sq_nonneg Cq]
        have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq2 hn_pos.le)
          (by positivity : 0 ≤ ε * d)
        dsimp only [M, t]; linarith [show 0 ≤ (q : ℝ) * (n : ℝ) * (ε * d) by positivity]
      have hden_bound : 2 * (V + M * t / 3) ≤
          2 * Cq * (1 + 2 * Cq) * (n : ℝ) * Real.log ((n : ℝ) + 2) * (v + ε * d) := by linarith
      have hratio : c0 * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d)) ≤
          t ^ 2 / (2 * (V + M * t / 3)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),
          show t ^ 2 = (n : ℝ) ^ 2 * ε ^ 2 / 4 by dsimp only [t]; ring]
        have hc0_eq : c0 * (2 * Cq * (1 + 2 * Cq)) = 1 / 4 := by
          dsimp only [c0]; field_simp [hCq.ne', show 1 + 2 * Cq ≠ 0 by positivity]; norm_num
        calc c0 * ε ^ 2 * (n : ℝ) * (2 * (V + M * t / 3))
            ≤ c0 * ε ^ 2 * (n : ℝ) *
                (2 * Cq * (1 + 2 * Cq) * (n : ℝ) * Real.log ((n : ℝ) + 2) * (v + ε * d)) :=
              mul_le_mul_of_nonneg_left hden_bound (by positivity)
          _ = (c0 * (2 * Cq * (1 + 2 * Cq))) * ((n : ℝ) ^ 2 * ε ^ 2) *
                (Real.log ((n : ℝ) + 2) * (v + ε * d)) := by ring
          _ = _ := by rw [hc0_eq]; ring
      refine (hlog_theta.trans (Real.exp_le_exp.mpr ?_)).trans
        (le_add_of_nonneg_right (by positivity))
      rw [hquad, show -t ^ 2 / (2 * (V + M * t / 3)) = -(t ^ 2 / (2 * (V + M * t / 3))) by ring,
        show -c0 * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d)) =
          -(c0 * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) by ring]
      linarith
    · have hlam_t : lam * t = L :=
        (by dsimp only [lam]; rw [min_eq_right hcase] : lam = L / t) ▸ div_mul_cancel₀ L ht_pos.ne'
      have hquad_le : lam ^ 2 * (V + M * t / 3) / 2 ≤ lam * t / 2 := by
        linarith [mul_le_mul_of_nonneg_left hlam_prod hlam_pos.le]
      have halg : Real.exp (-lam * t) * θ ^ m ≤ ((n : ℝ) + 2) ^ (-3 : ℝ) := by
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        dsimp only [L] at hlam_t; exact hlog_theta.trans (Real.exp_le_exp.mpr (by linarith))
      exact halg.trans (le_add_of_nonneg_left (by positivity))
  have hmix_le : 4 * (m : ℝ) * Real.exp 3 * Real.exp (lam * t) * natProcessAlphaMixing Y P q ≤
      4 * Real.exp 3 * a * ((n : ℝ) + 2) ^ (-3 : ℝ) := by
    have hexp_lam_le : Real.exp (lam * t) ≤ ((n : ℝ) + 2) ^ (6 : ℝ) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      apply Real.exp_le_exp.mpr; dsimp only [L] at hlam_t_le_L; linarith
    have h1 : 4 * (m : ℝ) * Real.exp 3 ≤ 4 * ((n : ℝ) + 2) * Real.exp 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
        (Real.exp_pos 3).le
    calc 4 * (m : ℝ) * Real.exp 3 * Real.exp (lam * t) * natProcessAlphaMixing Y P q
        ≤ (4 * ((n : ℝ) + 2) * Real.exp 3 * ((n : ℝ) + 2) ^ (6 : ℝ)) *
            (a * ((n : ℝ) + 2) ^ (-10 : ℝ)) :=
          mul_le_mul (mul_le_mul h1 hexp_lam_le (Real.exp_pos _).le (by positivity))
            hα_q (natProcessAlphaMixing_nonneg Y P q) (by positivity)
      _ = 4 * Real.exp 3 * a *
            (((n : ℝ) + 2) ^ (1 : ℝ) * ((n : ℝ) + 2) ^ (6 : ℝ) * ((n : ℝ) + 2) ^ (-10 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 4 * Real.exp 3 * a * ((n : ℝ) + 2) ^ (-3 : ℝ) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; norm_num
  linarith

private lemma single_sided_geom_alpha_mixing_bound {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → β}
    (hY_stat : IsStationaryProcess Y P) (hY_meas : ∀ j : ℕ, Measurable (Y j))
    {a ρ : ℝ} (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hmix : ∀ k : ℕ, natProcessAlphaMixing Y P k ≤ a * ρ ^ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ψ : β → ℝ}, Measurable ψ → ∀ {d v : ℝ}, 0 < d → 0 < v →
        (∫ ω, ψ (Y 0 ω) ∂P = 0) → (∀ j : ℕ, ∀ ω : Ω, |ψ (Y j ω)| ≤ d) →
        (∫ ω, (ψ (Y 0 ω)) ^ 2 ∂P ≤ v) →
        ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
          P.real {ω | ε ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ψ (Y j ω)} ≤
            C * Real.exp (-c * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) +
              C * ((n : ℝ) + 2) ^ (-3 : ℝ) := by
  let Lρ : ℝ := -Real.log ρ
  have hLρ : 0 < Lρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  let Cq : ℝ := 10 / Lρ + 2
  have hCq : 0 < Cq := by positivity
  refine ⟨max 4 (16 * Real.exp 3 * a), 1 / (8 * Cq * (1 + 2 * Cq)),
    by positivity, by positivity, ?_⟩
  intro ψ hψ_meas d v hd hv hmean hbdd hvar n ε hn hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog_gt1 : 1 < Real.log ((n : ℝ) + 2) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [exp_one_lt_three])
  have hlog_le_2n : Real.log ((n : ℝ) + 2) ≤ 2 * (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]
  let q : ℕ := Nat.ceil (10 * Real.log ((n : ℝ) + 2) / Lρ) + 1
  have hq_ge2 : 2 ≤ q := by
    have : 1 ≤ Nat.ceil (10 * Real.log ((n : ℝ) + 2) / Lρ) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_le : (q : ℝ) ≤ Cq * Real.log ((n : ℝ) + 2) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 10 * Real.log ((n : ℝ) + 2) / Lρ by positivity)
    have hq_cast : (q : ℝ) = (Nat.ceil (10 * Real.log ((n : ℝ) + 2) / Lρ) : ℝ) + 1 := by simp [q]
    dsimp only [Cq]
    nlinarith [mul_le_mul_of_nonneg_left hlog_gt1.le (by norm_num : (0 : ℝ) ≤ 2),
      show 10 * Real.log ((n : ℝ) + 2) / Lρ = 10 / Lρ * Real.log ((n : ℝ) + 2) by ring]
  have hq_le_2Cqn : (q : ℝ) ≤ 2 * Cq * (n : ℝ) :=
    hq_le.trans (by nlinarith [mul_le_mul_of_nonneg_left hlog_le_2n hCq.le])
  have hρq : ρ ^ q ≤ ((n : ℝ) + 2) ^ (-10 : ℝ) := by
    have hq_cast : (q : ℝ) = (Nat.ceil (10 * Real.log ((n : ℝ) + 2) / Lρ) : ℝ) + 1 := by simp [q]
    have hceil_ge : 10 * Real.log ((n : ℝ) + 2) / Lρ ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by linarith)
    have hmul : 10 * Real.log ((n : ℝ) + 2) ≤ (q : ℝ) * Lρ := (div_le_iff₀ hLρ).mp hceil_ge
    rw [← Real.rpow_natCast ρ q, Real.rpow_def_of_pos hρ0, Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr; dsimp only [Lρ] at hmul; linarith
  have hα_q : natProcessAlphaMixing Y P q ≤ a * ((n : ℝ) + 2) ^ (-10 : ℝ) :=
    (hmix q).trans (mul_le_mul_of_nonneg_left hρq ha.le)
  let W : ℕ → Ω → ℝ := fun j ω ↦ ψ (Y j ω)
  have hW_meas : ∀ j, Measurable (W j) := fun j ↦ hψ_meas.comp (hY_meas j)
  have hW_mean : ∀ j, ∫ ω, W j ω ∂P = 0 := fun j ↦ by
    rw [show W j = fun ω ↦ ψ (Y j ω) from rfl,
      (hY_stat.comp_measurable hψ_meas).integral_eq j, hmean]
  have hW_sq : ∀ j, ∫ ω, (W j ω) ^ 2 ∂P ≤ v := fun j ↦ by
    rw [show (fun ω ↦ (W j ω) ^ 2) = (fun x ↦ ψ x ^ 2) ∘ Y j from rfl,
      ((hY_stat.identDistrib_coord j).comp (hψ_meas.pow_const 2)).integral_eq]; exact hvar
  let blk : ℕ → Ω → ℝ := fun r ω ↦ ∑ j ∈ blockSet n q r, W j ω
  have hblk_meas : ∀ r, Measurable (blk r) := fun r ↦ Finset.measurable_sum _ fun j _ ↦ hW_meas j
  have hblk_mean : ∀ r, ∫ ω, blk r ω ∂P = 0 := fun r ↦ by
    dsimp only [blk]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
      integrable_of_measurable_of_bounded (hW_meas j) (hbdd j)]
    simp [hW_mean]
  have hblk_bdd : ∀ r ω, |blk r ω| ≤ (q : ℝ) * d := fun r ω ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hbdd j ω).trans (by
      simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_blockSet_le n q r)) hd.le))
  have hblk_var : ∀ r, ∫ ω, (blk r ω) ^ 2 ∂P ≤ (q : ℝ) ^ 2 * v := fun r ↦ by
    have hWsq_int : ∀ j, Integrable (fun ω ↦ (W j ω) ^ 2) P := fun j ↦
      integrable_of_measurable_of_bounded ((hW_meas j).pow_const 2) fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbdd j ω) 2
    have hint1 : Integrable (fun ω ↦ (blk r ω) ^ 2) P :=
      integrable_of_measurable_of_bounded ((hblk_meas r).pow_const 2) fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hblk_bdd r ω) 2
    have hint2 : Integrable (fun ω ↦ (q : ℝ) * ∑ j ∈ blockSet n q r, (W j ω) ^ 2) P :=
      integrable_of_measurable_of_bounded (measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦ (hW_meas j).pow_const 2)) fun ω ↦ by
          rw [abs_of_nonneg (mul_nonneg hq_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
          calc (q : ℝ) * ∑ j ∈ blockSet n q r, (W j ω) ^ 2
              ≤ (q : ℝ) * ∑ _ ∈ blockSet n q r, d ^ 2 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd j ω) 2) hq_pos.le
            _ ≤ (q : ℝ) * ((q : ℝ) * d ^ 2) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (card_blockSet_le n q r)) (sq_nonneg d)) hq_pos.le
    calc ∫ ω, (blk r ω) ^ 2 ∂P
        ≤ ∫ ω, (q : ℝ) * ∑ j ∈ blockSet n q r, (W j ω) ^ 2 ∂P :=
          integral_mono hint1 hint2 fun ω ↦
            (sq_sum_le_card_mul_sum_sq _ _).trans (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (card_blockSet_le n q r)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = (q : ℝ) * ∑ j ∈ blockSet n q r, ∫ ω, (W j ω) ^ 2 ∂P := by
          rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun j _ ↦ hWsq_int j]
      _ ≤ (q : ℝ) * ((q : ℝ) * v) := by
          refine mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun j _ ↦ hW_sq j).trans ?_) hq_pos.le
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_blockSet_le n q r)) hv.le
      _ = (q : ℝ) ^ 2 * v := by ring
  let K : ℕ := (n + q - 1) / q
  have hK_le : K ≤ n := by
    have hqn : n ≤ q * n := by simpa using Nat.mul_le_mul_right n (by omega : 1 ≤ q)
    have hsucc : q * Nat.succ n = q * n + q := Nat.mul_succ q n
    dsimp only [K]; exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
  have hKq_le : K * q ≤ n + q := (Nat.div_mul_le_self (n + q - 1) q).trans (by omega)
  let m₀ : ℕ := (K + 1) / 2; let m₁ : ℕ := K / 2
  have hm₀_K : m₀ ≤ K := Nat.div_le_of_le_mul (by
    have hpos : 1 ≤ (n + q - 1) / q := Nat.div_pos (by omega) (by omega); dsimp only [m₀, K]; omega)
  have hm₁_K : m₁ ≤ K := Nat.div_le_self K 2
  have hmq_K : ∀ r ≤ K, (r : ℝ) * (q : ℝ) ≤ (1 + 2 * Cq) * (n : ℝ) := fun r hr ↦ by
    have : (r : ℝ) * (q : ℝ) ≤ (n : ℝ) + (q : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right q hr).trans hKq_le
    linarith
  have hblk_past : ∀ r, Measurable[natPastSigma Y ((r + 1) * q - 1)] (blk r) := fun r ↦
    Finset.measurable_sum _ fun j hj ↦ hψ_meas.comp (measurable_natPastSigma_of_le Y
      (by have := (Finset.mem_filter.mp hj).2.2; omega))
  have hblk_fut : ∀ r, Measurable[natFutureSigma Y (r * q)] (blk r) := fun r ↦
    Finset.measurable_sum _ fun j hj ↦
      hψ_meas.comp (measurable_natFutureSigma_of_le Y (Finset.mem_filter.mp hj).2.1)
  have heven_bound := subblock_bernstein_bound hY_meas ha hblk_meas hblk_mean hq_pos hCq hd hv hn1
    hε hq_le (Nat.cast_le.mpr (hm₀_K.trans hK_le)) (hmq_K m₀ hm₀_K)
    hα_q hblk_bdd hblk_var (fun s ↦ 2 * s) fun s hs _ ↦
      ⟨(2 * s - 1) * q, fun i hi ↦ (hblk_past (2 * i)).mono (natPastSigma_mono Y (by
        have := Nat.mul_le_mul_right q (show 2 * i + 1 ≤ 2 * s - 1 by omega); omega)) le_rfl,
        by rw [show (2 * s - 1) * q + q = 2 * s * q by rw [← Nat.succ_mul]; congr 1; omega]
           exact hblk_fut (2 * s)⟩
  have hodd_bound := subblock_bernstein_bound hY_meas ha hblk_meas hblk_mean hq_pos hCq hd hv hn1
    hε hq_le (Nat.cast_le.mpr (hm₁_K.trans hK_le)) (hmq_K m₁ hm₁_K)
    hα_q hblk_bdd hblk_var (fun s ↦ 2 * s + 1) fun s hs _ ↦
      ⟨2 * s * q, fun i hi ↦ (hblk_past (2 * i + 1)).mono (natPastSigma_mono Y (by
        have := Nat.mul_le_mul_right q (show 2 * i + 1 + 1 ≤ 2 * s by omega); omega)) le_rfl,
        by rw [show 2 * s * q + q = (2 * s + 1) * q by ring]; exact hblk_fut (2 * s + 1)⟩
  have hsplit_set : {ω | ε ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, W j ω} ⊆
      {ω | (n : ℝ) * ε / 2 ≤ ∑ s ∈ Finset.range m₀, blk (2 * s) ω} ∪
        {ω | (n : ℝ) * ε / 2 ≤ ∑ s ∈ Finset.range m₁, blk (2 * s + 1) ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hmul : (n : ℝ) * ε ≤ ∑ j ∈ Finset.range n, W j ω := by rwa [le_inv_mul_iff₀ hn_pos] at hω
    rw [sum_range_eq_sum_blocks (fun j ↦ W j ω) n q (by omega),
      sum_range_even_odd (blk · ω) K] at hmul
    by_contra! hboth; linarith [hboth.1, hboth.2]
  have hunion := (measureReal_mono (μ := P) hsplit_set).trans (measureReal_union_le _ _)
  have hC1 : (2 : ℝ) ≤ max 4 (16 * Real.exp 3 * a) :=
    (by norm_num : (2 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hC2 : 2 + 8 * Real.exp 3 * a ≤ max 4 (16 * Real.exp 3 * a) := by
    linarith [(le_max_left 4 (16 * Real.exp 3 * a)), (le_max_right 4 (16 * Real.exp 3 * a))]
  calc P.real {ω | ε ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ψ (Y j ω)}
      ≤ P.real {ω | (n : ℝ) * ε / 2 ≤ ∑ s ∈ Finset.range m₀, blk (2 * s) ω} +
          P.real {ω | (n : ℝ) * ε / 2 ≤ ∑ s ∈ Finset.range m₁, blk (2 * s + 1) ω} := hunion
    _ ≤ 2 * Real.exp (-(1 / (8 * Cq * (1 + 2 * Cq))) * ε ^ 2 * (n : ℝ) /
            (Real.log ((n : ℝ) + 2) * (v + ε * d))) +
          (2 + 8 * Real.exp 3 * a) * ((n : ℝ) + 2) ^ (-3 : ℝ) := by linarith
    _ ≤ max 4 (16 * Real.exp 3 * a) *
          Real.exp (-(1 / (8 * Cq * (1 + 2 * Cq))) * ε ^ 2 * (n : ℝ) /
            (Real.log ((n : ℝ) + 2) * (v + ε * d))) +
        max 4 (16 * Real.exp 3 * a) * ((n : ℝ) + 2) ^ (-3 : ℝ) := by gcongr

private lemma log_add_two_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.log ((n : ℝ) + 2) := by
  have h3 : Real.exp 1 < (n : ℝ) + 2 := by
    linarith [exp_one_lt_three, (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n)]
  exact lt_of_lt_of_le zero_lt_one ((Real.log_exp 1) ▸ (Real.log_lt_log (Real.exp_pos 1) h3).le)

/-- **Bernstein concentration inequality for real functions of a geometrically $\alpha$-mixing
process** (`\label{lem2}`, real component): if $(Y_j)$ is strictly stationary with mixing
coefficients $\alpha_Y(k) \le a\rho^k$ ($a > 0, 0 < \rho < 1$), there exist constants $C, c > 0$
(depending only on $a, \rho$) such that for every measurable $\psi$ with
$\mathbb{E}[\psi(Y_0)] = 0$, $|\psi(Y_j)| \le d$, and $\mathbb{E}[\psi(Y_0)^2] \le v$, and all
$n \ge 1, \varepsilon > 0$,
$$\mathbb{P}\left\{\frac{1}{n}\left|\sum_{j=0}^{n-1} \psi(Y_j)\right| \ge \varepsilon\right\}
\le C \exp\left(-\frac{c\,\varepsilon^2 n}{\log(n + 2)\,(v + \varepsilon d)}\right)
+ C(n + 2)^{-3}.$$ -/
theorem bernstein_geom_alpha_mixing_real {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → β}
    (hY_stat : IsStationaryProcess Y P) (hY_meas : ∀ j : ℕ, Measurable (Y j))
    {a ρ : ℝ} (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hmix : ∀ k : ℕ, natProcessAlphaMixing Y P k ≤ a * ρ ^ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ψ : β → ℝ}, Measurable ψ → ∀ {d v : ℝ},
        (∫ ω, ψ (Y 0 ω) ∂P = 0) → (∀ j : ℕ, ∀ ω : Ω, |ψ (Y j ω)| ≤ d) →
        (∫ ω, (ψ (Y 0 ω)) ^ 2 ∂P ≤ v) →
        ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
          P.real {ω | ε ≤ (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, ψ (Y j ω)|} ≤
            C * Real.exp (-c * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) +
              C * ((n : ℝ) + 2) ^ (-3 : ℝ) := by
  obtain ⟨C, c, hC, hc, hsingle⟩ := single_sided_geom_alpha_mixing_bound hY_stat hY_meas
    ha hρ0 hρ1 hmix
  refine ⟨max 1 (2 * C), min 1 c, by positivity, lt_min zero_lt_one hc, ?_⟩
  intro ψ hψ_meas d v hmean hbdd hvar n ε hn hε
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hbdd 0 (nonempty_of_isProbabilityMeasure P).some)
  have hv0 : 0 ≤ v := (integral_nonneg fun _ ↦ sq_nonneg _).trans hvar
  rcases hd0.eq_or_lt with rfl | hd_pos
  · have hemp : {ω | ε ≤ (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, ψ (Y j ω)|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [Finset.sum_eq_zero fun j _ ↦ abs_nonpos_iff.mp (hbdd j ω), abs_zero, mul_zero]; exact hε
    rw [hemp, measureReal_empty]; positivity
  rcases hv0.eq_or_lt with rfl | hv_pos
  · have hsq_int : Integrable (fun ω ↦ (ψ (Y 0 ω)) ^ 2) P :=
      integrable_of_measurable_of_bounded ((hψ_meas.comp (hY_meas 0)).pow_const 2) fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbdd 0 ω) 2
    have hae0 : ∀ᵐ ω ∂P, ψ (Y 0 ω) = 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp
        (le_antisymm hvar (integral_nonneg fun _ ↦ sq_nonneg _))]
        with ω hω using sq_eq_zero_iff.mp hω
    have hae_all : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, ψ (Y j ω) = 0 := by
      have hset : ∀ᵐ ω ∂P, ∀ j ∈ (Finset.range n : Set ℕ), ψ (Y j ω) = 0 := by
        rw [ae_ball_iff (Finset.countable_toSet _)]; intro j _
        rw [ae_iff]; change P ((ψ ∘ Y j) ⁻¹' {y : ℝ | y ≠ 0}) = 0
        rw [← Measure.map_apply (hψ_meas.comp (hY_meas j)) isOpen_ne.measurableSet,
          ((hY_stat.identDistrib_coord j).comp hψ_meas).map_eq,
          Measure.map_apply (hψ_meas.comp (hY_meas 0)) isOpen_ne.measurableSet]
        exact ae_iff.mp hae0
      filter_upwards [hset] with ω hω j hj using hω j (Finset.mem_coe.mpr hj)
    have hnull : P.real {ω | ε ≤ (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, ψ (Y j ω)|} = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff]; left
      refine measure_mono_null
        (t := {ω | ¬ ∀ j ∈ Finset.range n, ψ (Y j ω) = 0}) (fun ω hω hnot ↦ ?_) hae_all
      simp only [Set.mem_ofPred_eq] at hω
      rw [Finset.sum_eq_zero hnot, abs_zero, mul_zero] at hω; linarith
    rw [hnull]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos := log_add_two_pos hn
  have hsplit : {ω | ε ≤ (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, ψ (Y j ω)|} ⊆
      {ω | ε ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ψ (Y j ω)} ∪
        {ω | ε ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (-ψ) (Y j ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, Finset.sum_neg_distrib] at hω ⊢
    rcases le_total 0 (∑ j ∈ Finset.range n, ψ (Y j ω)) with h | h
    · left; rwa [abs_of_nonneg h] at hω
    · right; rwa [abs_of_nonpos h] at hω
  have hunion := (measureReal_mono (μ := P) hsplit).trans (measureReal_union_le _ _)
  have hp1 := hsingle hψ_meas hd_pos hv_pos hmean hbdd hvar n ε hn hε
  have hp2 := hsingle hψ_meas.neg hd_pos hv_pos
    (by simp only [Pi.neg_apply, integral_neg, hmean, neg_zero])
    (fun j ω ↦ by simpa only [Pi.neg_apply, abs_neg] using hbdd j ω)
    (by simpa only [Pi.neg_apply, neg_sq] using hvar) n ε hn hε
  have hexp_le : Real.exp (-c * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) ≤
      Real.exp (-min 1 c * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith [min_le_right (1 : ℝ) c, mul_nonneg (sq_nonneg ε) hn_pos.le]
  have hC_le : 2 * C ≤ max 1 (2 * C) := le_max_right _ _
  calc P.real {ω | ε ≤ (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, ψ (Y j ω)|}
      ≤ (2 * C) * Real.exp (-c * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) +
          (2 * C) * ((n : ℝ) + 2) ^ (-3 : ℝ) := by linarith
    _ ≤ max 1 (2 * C) *
          Real.exp (-min 1 c * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) +
        max 1 (2 * C) * ((n : ℝ) + 2) ^ (-3 : ℝ) := by gcongr

/-- **Bernstein concentration inequality for complex functions of a geometrically $\alpha$-mixing
process** (`\label{lem2}`): for a strictly stationary process $(Y_j)$ with $\alpha_Y(k) \le
a\rho^k$, there exist constants $C, c > 0$ (depending only on $a, \rho$) such that for all
measurable $Z_j = \psi_1(Y_j) + i\psi_2(Y_j)$ with $\mathbb{E}[Z_0] = 0$, $\|Z_j\| \le d$, and
$\mathbb{E}\|Z_0\|^2 \le v$, and all $n \ge 1$ and $\varepsilon > 0$,
$$\mathbb{P}\left\{\frac{1}{n}\left\|\sum_{j=0}^{n-1} Z_j\right\| \ge \varepsilon\right\}
\le C \exp\left(-\frac{c\,\varepsilon^2 n}{\log(n + 2)\,(v + \varepsilon d)}\right)
+ C(n + 2)^{-3}.$$ -/
theorem bernstein_geom_alpha_mixing_complex {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → β}
    (hY_stat : IsStationaryProcess Y P) (hY_meas : ∀ j : ℕ, Measurable (Y j))
    {a ρ : ℝ} (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hmix : ∀ k : ℕ, natProcessAlphaMixing Y P k ≤ a * ρ ^ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ψ₁ ψ₂ : β → ℝ}, Measurable ψ₁ → Measurable ψ₂ → ∀ {d v : ℝ},
        (∫ ω, ((ψ₁ (Y 0 ω) : ℂ) + (ψ₂ (Y 0 ω) : ℂ) * I) ∂P = 0) →
        (∀ j : ℕ, ∀ ω : Ω, ‖(ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I‖ ≤ d) →
        (∫ ω, ‖(ψ₁ (Y 0 ω) : ℂ) + (ψ₂ (Y 0 ω) : ℂ) * I‖ ^ 2 ∂P ≤ v) →
        ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
          P.real {ω | ε ≤ (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n,
              ((ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I)‖} ≤
            C * Real.exp (-c * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) +
              C * ((n : ℝ) + 2) ^ (-3 : ℝ) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hreal⟩ := bernstein_geom_alpha_mixing_real hY_stat hY_meas
    ha hρ0 hρ1 hmix
  refine ⟨max 1 (2 * C₁), c₁ / 4, by positivity, by positivity, ?_⟩
  intro ψ₁ ψ₂ hψ₁_meas hψ₂_meas d v hmean hbdd hvar n ε hn hε
  have hd_nn : 0 ≤ d := (norm_nonneg _).trans (hbdd 0 (nonempty_of_isProbabilityMeasure P).some)
  rcases hd_nn.eq_or_lt with rfl | hd_pos
  · have hemp : {ω | ε ≤ (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n,
        ((ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I)‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [Finset.sum_eq_zero fun j _ ↦ norm_le_zero_iff.mp (hbdd j ω), norm_zero, mul_zero]
      exact hε
    rw [hemp, measureReal_empty]; positivity
  let Z0 : Ω → ℂ := fun ω ↦ (ψ₁ (Y 0 ω) : ℂ) + (ψ₂ (Y 0 ω) : ℂ) * I
  have hZ0_meas : Measurable Z0 :=
    (Complex.measurable_ofReal.comp (hψ₁_meas.comp (hY_meas 0))).add
      ((Complex.measurable_ofReal.comp (hψ₂_meas.comp (hY_meas 0))).mul measurable_const)
  have hZ0_int : Integrable Z0 P :=
    Integrable.of_bound hZ0_meas.aestronglyMeasurable d (.of_forall (hbdd 0))
  have hZ0_sq_int : Integrable (fun ω ↦ ‖Z0 ω‖ ^ 2) P :=
    integrable_of_measurable_of_bounded (hZ0_meas.norm.pow_const 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbdd 0 ω) 2
  have hmean1 : ∫ ω, ψ₁ (Y 0 ω) ∂P = 0 := by
    have hre := congrArg Complex.re hmean
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hZ0_int] at hre
    simpa [Z0] using hre
  have hmean2 : ∫ ω, ψ₂ (Y 0 ω) ∂P = 0 := by
    have him := congrArg Complex.im hmean
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hZ0_int] at him
    simpa [Z0] using him
  have hbdd1 : ∀ j ω, |ψ₁ (Y j ω)| ≤ d := fun j ω ↦
    (show |ψ₁ (Y j ω)| = |((ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I).re| by simp) ▸
      (Complex.abs_re_le_norm _).trans (hbdd j ω)
  have hbdd2 : ∀ j ω, |ψ₂ (Y j ω)| ≤ d := fun j ω ↦
    (show |ψ₂ (Y j ω)| = |((ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I).im| by simp) ▸
      (Complex.abs_im_le_norm _).trans (hbdd j ω)
  have hvar_comp : ∀ (f : β → ℝ), Measurable f → (∀ j ω, |f (Y j ω)| ≤ d) →
      (∀ ω, |f (Y 0 ω)| ≤ ‖Z0 ω‖) → ∫ ω, (f (Y 0 ω)) ^ 2 ∂P ≤ v := fun f hf hfb hfz ↦
    (integral_mono (integrable_of_measurable_of_bounded ((hf.comp (hY_meas 0)).pow_const 2) fun ω ↦
      by dsimp only [Function.comp_apply]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
         exact pow_le_pow_left₀ (abs_nonneg _) (hfb 0 ω) 2) hZ0_sq_int fun ω ↦ by
      dsimp only [Function.comp_apply]; rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfz ω) 2).trans hvar
  have hvar1 := hvar_comp ψ₁ hψ₁_meas hbdd1 fun ω ↦
    (show |ψ₁ (Y 0 ω)| = |(Z0 ω).re| by simp [Z0]) ▸ Complex.abs_re_le_norm _
  have hvar2 := hvar_comp ψ₂ hψ₂_meas hbdd2 fun ω ↦
    (show |ψ₂ (Y 0 ω)| = |(Z0 ω).im| by simp [Z0]) ▸ Complex.abs_im_le_norm _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos := log_add_two_pos hn
  have hv_nn : 0 ≤ v := (integral_nonneg fun _ ↦ sq_nonneg _).trans hvar1
  have hsplit : {ω | ε ≤ (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n,
      ((ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I)‖} ⊆
      {ω | ε / 2 ≤ (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, ψ₁ (Y j ω)|} ∪
        {ω | ε / 2 ≤ (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, ψ₂ (Y j ω)|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    set S : ℂ := ∑ j ∈ Finset.range n, ((ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I)
    have hnorm := Complex.norm_le_abs_re_add_abs_im S
    rw [show S.re = ∑ j ∈ Finset.range n, ψ₁ (Y j ω) by simp [S],
      show S.im = ∑ j ∈ Finset.range n, ψ₂ (Y j ω) by simp [S]] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hn_pos.le)
    rw [mul_add] at hmul; by_contra! hboth; linarith [hboth.1, hboth.2]
  have hunion := (measureReal_mono (μ := P) hsplit).trans (measureReal_union_le _ _)
  have hexp_cmp :
      Real.exp (-c₁ * (ε / 2) ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + (ε / 2) * d))) ≤
        Real.exp (-(c₁ / 4) * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) := by
    apply Real.exp_le_exp.mpr
    rw [show -c₁ * (ε / 2) ^ 2 * (n : ℝ) = -((c₁ / 4) * ε ^ 2 * (n : ℝ)) by ring,
      show -(c₁ / 4) * ε ^ 2 * (n : ℝ) = -((c₁ / 4) * ε ^ 2 * (n : ℝ)) by ring,
      neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos hlog_pos (by linarith [mul_pos hε hd_pos]))
      (mul_le_mul_of_nonneg_left (by linarith [mul_pos hε hd_pos]) hlog_pos.le)
  have hp1 := hreal hψ₁_meas hmean1 hbdd1 hvar1 n (ε / 2) hn (by positivity)
  have hp2 := hreal hψ₂_meas hmean2 hbdd2 hvar2 n (ε / 2) hn (by positivity)
  have hC_le : 2 * C₁ ≤ max 1 (2 * C₁) := le_max_right _ _
  calc P.real {ω | ε ≤ (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n,
        ((ψ₁ (Y j ω) : ℂ) + (ψ₂ (Y j ω) : ℂ) * I)‖}
      ≤ (2 * C₁) * Real.exp (-c₁ * (ε / 2) ^ 2 * (n : ℝ) /
            (Real.log ((n : ℝ) + 2) * (v + (ε / 2) * d))) +
          (2 * C₁) * ((n : ℝ) + 2) ^ (-3 : ℝ) := by linarith
    _ ≤ max 1 (2 * C₁) *
          Real.exp (-(c₁ / 4) * ε ^ 2 * (n : ℝ) / (Real.log ((n : ℝ) + 2) * (v + ε * d))) +
        max 1 (2 * C₁) * ((n : ℝ) + 2) ^ (-3 : ℝ) := by gcongr

end Papers.arxiv_2403_13410
