module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18362.CoxLaplaceTransform

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Renewal Integral Equation for the Shifted Cox Laplace Functional (Section 4.2)

This module iterates the one-step expansion `coxShiftedLaplace_oneStep` and takes the `N → ∞`
limit under `ENNReal.tendsto_nat_tsum` to prove `coxShiftedLaplace_renewal_eq`: the shifted Cox
Laplace functional `coxShiftedLaplace lam k G g t` satisfies the exact renewal equation governed by
`randomFailureLaw lam k G`.

## Main declarations

* `Papers.arxiv_2409_18362.coxShiftedLaplace_renewal_eq`

## Source correspondence

* Section 4.2 of `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma lintegral_sum_add_const_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (N : ℕ) (c : ℕ → ℝ≥0∞) (F : ℕ → α → β → ℝ≥0∞)
    (hF : ∀ n ∈ Finset.range N, Measurable (Function.uncurry (F n)))
    (d : ℝ≥0∞) (R : α → β → ℝ≥0∞) (hR : Measurable (Function.uncurry R)) :
    (∫⁻ x : α, ∫⁻ v : β, ((∑ n ∈ Finset.range N, c n * F n x v) + d * R x v) ∂ν ∂μ) =
    (∑ n ∈ Finset.range N, c n * ∫⁻ x : α, ∫⁻ v : β, F n x v ∂ν ∂μ) +
      d * ∫⁻ x : α, ∫⁻ v : β, R x v ∂ν ∂μ := by
  have hm_v : ∀ n ∈ Finset.range N, ∀ x : α, Measurable fun v : β ↦ F n x v :=
    fun n hn x ↦ (hF n hn).comp (measurable_const.prodMk measurable_id)
  have hm_Rv : ∀ x : α, Measurable fun v : β ↦ R x v :=
    fun x ↦ hR.comp (measurable_const.prodMk measurable_id)
  have h_inner : ∀ x : α,
      (∫⁻ v : β, ((∑ n ∈ Finset.range N, c n * F n x v) + d * R x v) ∂ν) =
      (∑ n ∈ Finset.range N, c n * ∫⁻ v : β, F n x v ∂ν) + d * ∫⁻ v : β, R x v ∂ν := by
    intro x
    rw [lintegral_add_left (f := fun v ↦ ∑ n ∈ Finset.range N, c n * F n x v)
      (Finset.measurable_sum _ fun n hn ↦ (hm_v n hn x).const_mul _),
      lintegral_finset_sum_meas _ _ _ fun n hn ↦ (hm_v n hn x).const_mul _]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ lintegral_const_mul _ (hm_v n hn x)
    · exact lintegral_const_mul _ (hm_Rv x)
  simp_rw [h_inner]
  have hm_x : ∀ n ∈ Finset.range N, Measurable fun x : α ↦ ∫⁻ v : β, F n x v ∂ν :=
    fun n hn ↦ (hF n hn).lintegral_prod_right'
  have hm_Rx : Measurable fun x : α ↦ ∫⁻ v : β, R x v ∂ν :=
    hR.lintegral_prod_right'
  rw [lintegral_add_left (f := fun x ↦ ∑ n ∈ Finset.range N, c n * ∫⁻ v : β, F n x v ∂ν)
    (Finset.measurable_sum _ fun n hn ↦ (hm_x n hn).const_mul _),
    lintegral_finset_sum_meas _ _ _ fun n hn ↦ (hm_x n hn).const_mul _]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ lintegral_const_mul _ (hm_x n hn)
  · exact lintegral_const_mul _ hm_Rx

namespace Papers.arxiv_2409_18362

section CoxRenewalEquationProof

/-- Renewal equation for `coxShiftedLaplace`: for every `t : ℝ≥0`, `coxShiftedLaplace lam k G g t`
equals the expectation of `ENNReal.expNeg (g (t + W)) * coxShiftedLaplace lam k G g (t + W)` under
`W ~ randomFailureLaw lam k G`. -/
theorem coxShiftedLaplace_renewal_eq {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0) :
    coxShiftedLaplace lam k G g t =
      ∫⁻ w : ℝ≥0, ENNReal.expNeg (g (t + w)) * coxShiftedLaplace lam k G g (t + w)
        ∂(randomFailureLaw lam k G) := by
  let μX := TauCeti.Probability.nnrealExpMeasure (lam + k)
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (add_pos hlam hk)
  let _ := isProbabilityMeasure_randomFailureLaw hlam hk G
  let P_X := Measure.infinitePi fun _ : ℕ ↦ μX
  let P_Y := Measure.infinitePi fun _ : ℕ ↦ G
  let p : unitInterval := ⟨lam / (lam + k),
    ⟨div_nonneg hlam.le (add_pos hlam hk).le,
     div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩⟩
  let Φ (s : ℝ≥0) : ℝ≥0∞ := ENNReal.expNeg (g s) * coxShiftedLaplace lam k G g s
  have hΦ_meas : Measurable Φ := by
    have hM_meas := measurable_coxShiftedLaplace hk lam G hg
    fun_prop
  have hM_meas := measurable_coxShiftedLaplace hk lam G hg
  have h1_sub : 1 - (p : ℝ) = k / (lam + k) := by
    change 1 - lam / (lam + k) = k / (lam + k)
    have hlk : lam + k ≠ 0 := (add_pos hlam hk).ne'
    field_simp; ring
  let sh : (ℕ → ℝ≥0) → ℝ≥0 × (ℕ → ℝ≥0) := fun x ↦ (x 0, fun m ↦ x (m + 1))
  have hsh_meas : Measurable sh :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1))
  have hmp_X : MeasurePreserving sh P_X (μX.prod P_X) :=
    ⟨hsh_meas, infinitePi_map_head_tail μX⟩
  have hmp_Y : MeasurePreserving sh P_Y (G.prod P_Y) :=
    ⟨hsh_meas, infinitePi_map_head_tail G⟩
  have hiter : ∀ N : ℕ, ∀ s : ℝ≥0,
      coxShiftedLaplace lam k G g s =
        (∑ n ∈ Finset.range N,
          ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ n) *
            ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
              Φ (s + z.1.1 + ∑ i ∈ Finset.range n, (z.1.2 i + z.2 i))
              ∂((μX.prod P_X).prod P_Y)) +
        ENNReal.ofReal ((1 - (p : ℝ)) ^ N) *
          ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
            coxShiftedLaplace lam k G g
              (s + ∑ i ∈ Finset.range N, (z.1.2 i + z.2 i))
            ∂((μX.prod P_X).prod P_Y) := by
    intro N
    induction N with
    | zero =>
      intro s
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, ENNReal.ofReal_one, one_mul,
        add_zero, lintegral_const, measure_univ, mul_one, zero_add]
    | succ N ih =>
      intro s
      rw [coxShiftedLaplace_oneStep hlam hk G hg s, ← h1_sub]
      have hsub_ih :
          (∫⁻ x : ℝ≥0, ∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (s + x + v) ∂G ∂μX) =
          ∫⁻ x : ℝ≥0, ∫⁻ v : ℝ≥0,
            (∑ n ∈ Finset.range N,
              ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ n) *
                ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                  Φ (s + x + v + z.1.1 + ∑ i ∈ Finset.range n, (z.1.2 i + z.2 i))
                  ∂((μX.prod P_X).prod P_Y) +
            ENNReal.ofReal ((1 - (p : ℝ)) ^ N) *
              ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                coxShiftedLaplace lam k G g
                  (s + x + v + ∑ i ∈ Finset.range N, (z.1.2 i + z.2 i))
                ∂((μX.prod P_X).prod P_Y)) ∂G ∂μX :=
        lintegral_congr fun x ↦ lintegral_congr fun v ↦ ih (s + x + v)
      rw [hsub_ih]
      have hterm0 :
          ENNReal.ofReal (p : ℝ) * (∫⁻ w : ℝ≥0, Φ (s + w) ∂μX) =
          ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ 0) *
            ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
              Φ (s + z.1.1 + ∑ i ∈ Finset.range 0, (z.1.2 i + z.2 i))
              ∂((μX.prod P_X).prod P_Y) := by
        simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
        congr 1
        rw [lintegral_prod _ (by fun_prop)]
        simp_rw [lintegral_const, measure_univ, mul_one]
        rw [lintegral_prod _ (by fun_prop)]
        simp_rw [lintegral_const, measure_univ, mul_one]
      have hrecomb_phi : ∀ n : ℕ,
          (∫⁻ x : ℝ≥0, ∫⁻ v : ℝ≥0,
            ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
              Φ (s + x + v + z.1.1 + ∑ i ∈ Finset.range n, (z.1.2 i + z.2 i))
              ∂((μX.prod P_X).prod P_Y) ∂G ∂μX) =
          ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
            Φ (s + z.1.1 + ∑ i ∈ Finset.range (n + 1), (z.1.2 i + z.2 i))
            ∂((μX.prod P_X).prod P_Y) := by
        intro n
        have hstep1 : ∀ x v : ℝ≥0,
            (∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
              Φ (s + x + v + z.1.1 + ∑ i ∈ Finset.range n, (z.1.2 i + z.2 i))
              ∂((μX.prod P_X).prod P_Y)) =
            ∫⁻ x₀ : ℝ≥0, ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + x₀ + ((x + v) + ∑ i ∈ Finset.range n, (x' i + y' i)))
              ∂P_Y ∂P_X ∂μX := by
          intro x v
          have hm1 : Measurable fun p : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦
              Φ (s + x + v + p.1.1 + ∑ i ∈ Finset.range n, (p.1.2 i + p.2 i)) := by
            fun_prop
          rw [lintegral_prod _ hm1.aemeasurable,
            lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable]
          refine lintegral_congr fun x₀ ↦ lintegral_congr fun x' ↦ lintegral_congr fun y' ↦ ?_
          congr 1; ring
        simp_rw [hstep1]
        have hswap_inner : ∀ x x₀ : ℝ≥0,
            (∫⁻ v : ℝ≥0, ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + x₀ + ((x + v) + ∑ i ∈ Finset.range n, (x' i + y' i)))
              ∂P_Y ∂P_X ∂G) =
            ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ v : ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + x₀ + ((x + v) + ∑ i ∈ Finset.range n, (x' i + y' i)))
              ∂P_Y ∂G ∂P_X := fun x x₀ ↦ by
          have hm_pair : Measurable fun a : (ℕ → ℝ≥0) × ℝ≥0 ↦
              ∫⁻ y' : ℕ → ℝ≥0,
                Φ (s + x₀ + ((x + a.2) + ∑ i ∈ Finset.range n, (a.1 i + y' i))) ∂P_Y := by
            have hm_q : Measurable fun q : ((ℕ → ℝ≥0) × ℝ≥0) × (ℕ → ℝ≥0) ↦
                Φ (s + x₀ + ((x + q.1.2) + ∑ i ∈ Finset.range n, (q.1.1 i + q.2 i))) := by
              fun_prop
            exact hm_q.lintegral_prod_right'
          exact (lintegral_prod_symm _ hm_pair.aemeasurable).symm.trans
            (lintegral_prod _ hm_pair.aemeasurable)
        have hswap_vx0 : ∀ x : ℝ≥0,
            (∫⁻ v : ℝ≥0, ∫⁻ x₀ : ℝ≥0, ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + x₀ + ((x + v) + ∑ i ∈ Finset.range n, (x' i + y' i)))
              ∂P_Y ∂P_X ∂μX ∂G) =
            ∫⁻ x₀ : ℝ≥0, ∫⁻ v : ℝ≥0, ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + x₀ + ((x + v) + ∑ i ∈ Finset.range n, (x' i + y' i)))
              ∂P_Y ∂P_X ∂G ∂μX := fun x ↦ by
          have hm_pair : Measurable fun a : ℝ≥0 × ℝ≥0 ↦
              ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
                Φ (s + a.2 + ((x + a.1) + ∑ i ∈ Finset.range n, (x' i + y' i))) ∂P_Y ∂P_X := by
            have hm_q : Measurable fun q : ((ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦
                Φ (s + q.1.1.2 + ((x + q.1.1.1) + ∑ i ∈ Finset.range n, (q.1.2 i + q.2 i))) := by
              fun_prop
            exact hm_q.lintegral_prod_right'.lintegral_prod_right'
          exact lintegral_lintegral_swap
            (f := fun v x₀ ↦ ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + x₀ + ((x + v) + ∑ i ∈ Finset.range n, (x' i + y' i))) ∂P_Y ∂P_X)
            hm_pair.aemeasurable
        have hm_outer : Measurable fun u : ℝ≥0 × ℝ≥0 ↦
            ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ v : ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + u.2 + ((u.1 + v) + ∑ i ∈ Finset.range n, (x' i + y' i)))
              ∂P_Y ∂G ∂P_X := by
          have hm_q : Measurable fun q : (((ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0)) × ℝ≥0) × (ℕ → ℝ≥0) ↦
              Φ (s + q.1.1.1.2 +
                ((q.1.1.1.1 + q.1.2) + ∑ i ∈ Finset.range n, (q.1.1.2 i + q.2 i))) := by
            fun_prop
          exact hm_q.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'
        have hswap_xx0 :
            (∫⁻ x : ℝ≥0, ∫⁻ x₀ : ℝ≥0, ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ v : ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + x₀ + ((x + v) + ∑ i ∈ Finset.range n, (x' i + y' i)))
              ∂P_Y ∂G ∂P_X ∂μX ∂μX) =
            ∫⁻ x₀ : ℝ≥0, ∫⁻ x : ℝ≥0, ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ v : ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + x₀ + ((x + v) + ∑ i ∈ Finset.range n, (x' i + y' i)))
              ∂P_Y ∂G ∂P_X ∂μX ∂μX :=
          lintegral_lintegral_swap
            (f := fun x x₀ ↦ ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ v : ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + x₀ + ((x + v) + ∑ i ∈ Finset.range n, (x' i + y' i))) ∂P_Y ∂G ∂P_X)
            hm_outer.aemeasurable
        rw [lintegral_congr hswap_vx0,
          lintegral_congr fun x ↦ lintegral_congr fun x₀ ↦ hswap_inner x x₀,
          hswap_xx0]
        symm
        have hm_rhs : Measurable fun p : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦
            Φ (s + p.1.1 + ∑ i ∈ Finset.range (n + 1), (p.1.2 i + p.2 i)) := by
          fun_prop
        rw [lintegral_prod _ hm_rhs.aemeasurable,
          lintegral_prod _ hm_rhs.lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun x₀ ↦ ?_
        have h1 :
            (∫⁻ x_full : ℕ → ℝ≥0, ∫⁻ y_full : ℕ → ℝ≥0,
              Φ (s + x₀ + ∑ i ∈ Finset.range (n + 1), (x_full i + y_full i))
              ∂P_Y ∂P_X) =
            ∫⁻ x : ℝ≥0, ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ v : ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              Φ (s + x₀ + ((x + v) + ∑ i ∈ Finset.range n, (x' i + y' i)))
              ∂P_Y ∂G ∂P_X ∂μX := by
          have hm_qX : Measurable fun q : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦
              Φ (s + x₀ + ∑ i ∈ Finset.range (n + 1),
                ((Nat.casesOn i q.1.1 q.1.2) + q.2 i)) := by
            refine hΦ_meas.comp (measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_))
            cases i <;> simp only [Nat.rec_zero] <;> fun_prop
          have h_shift_X :
              (∫⁻ x_full : ℕ → ℝ≥0, ∫⁻ y_full : ℕ → ℝ≥0,
                Φ (s + x₀ + ∑ i ∈ Finset.range (n + 1), (x_full i + y_full i)) ∂P_Y ∂P_X) =
              ∫⁻ x_full : ℕ → ℝ≥0,
                (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ ∫⁻ y_full : ℕ → ℝ≥0,
                  Φ (s + x₀ + ∑ i ∈ Finset.range (n + 1),
                    ((Nat.casesOn i p.1 p.2) + y_full i)) ∂P_Y) (sh x_full) ∂P_X := by
            refine lintegral_congr fun x_full ↦ lintegral_congr fun y_full ↦ ?_
            congr 1; refine congrArg (s + x₀ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
            cases i <;> rfl
          rw [h_shift_X, hmp_X.lintegral_comp (hm_qX.lintegral_prod_right' (ν := P_Y)),
            lintegral_prod _ hm_qX.lintegral_prod_right'.aemeasurable]
          refine lintegral_congr fun x ↦ lintegral_congr fun x' ↦ ?_
          have hm_qY : Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦
              Φ (s + x₀ + ∑ i ∈ Finset.range (n + 1),
                ((Nat.casesOn · x x') i + Nat.casesOn i q.1 q.2)) := by
            refine hΦ_meas.comp (measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_))
            cases i <;> simp only [Nat.rec_zero] <;> fun_prop
          have h_shift_Y :
              (∫⁻ y_full : ℕ → ℝ≥0,
                Φ (s + x₀ + ∑ i ∈ Finset.range (n + 1),
                  ((Nat.casesOn · x x') i + y_full i)) ∂P_Y) =
              ∫⁻ y_full : ℕ → ℝ≥0,
                (fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦
                  Φ (s + x₀ + ∑ i ∈ Finset.range (n + 1),
                    ((Nat.casesOn · x x') i + Nat.casesOn i q.1 q.2))) (sh y_full) ∂P_Y := by
            refine lintegral_congr fun y_full ↦ ?_
            congr 1; refine congrArg (s + x₀ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
            cases i <;> rfl
          rw [h_shift_Y, hmp_Y.lintegral_comp hm_qY, lintegral_prod _ hm_qY.aemeasurable]
          refine lintegral_congr fun v ↦ lintegral_congr fun y' ↦ ?_
          dsimp only [Function.comp_apply, sh]
          rw [Finset.sum_range_succ']
          congr 1; dsimp only; abel
        exact h1
      have hrecomb_rem :
          (∫⁻ x : ℝ≥0, ∫⁻ v : ℝ≥0,
            ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
              coxShiftedLaplace lam k G g
                (s + x + v + ∑ i ∈ Finset.range N, (z.1.2 i + z.2 i))
              ∂((μX.prod P_X).prod P_Y) ∂G ∂μX) =
          ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
            coxShiftedLaplace lam k G g
              (s + ∑ i ∈ Finset.range (N + 1), (z.1.2 i + z.2 i))
            ∂((μX.prod P_X).prod P_Y) := by
        have hstep1 : ∀ x v : ℝ≥0,
            (∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
              coxShiftedLaplace lam k G g
                (s + x + v + ∑ i ∈ Finset.range N, (z.1.2 i + z.2 i))
              ∂((μX.prod P_X).prod P_Y)) =
            ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              coxShiftedLaplace lam k G g
                (s + ((x + v) + ∑ i ∈ Finset.range N, (x' i + y' i)))
              ∂P_Y ∂P_X := by
          intro x v
          have hm1 : Measurable fun p : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦
              coxShiftedLaplace lam k G g
                (s + x + v + ∑ i ∈ Finset.range N, (p.1.2 i + p.2 i)) := by
            fun_prop
          rw [lintegral_prod _ hm1.aemeasurable,
            lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable]
          dsimp only
          rw [lintegral_const, measure_univ, mul_one]
          refine lintegral_congr fun x' ↦ lintegral_congr fun y' ↦ ?_
          congr 1; ring
        simp_rw [hstep1]
        have hswap_inner : ∀ x : ℝ≥0,
            (∫⁻ v : ℝ≥0, ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              coxShiftedLaplace lam k G g
                (s + ((x + v) + ∑ i ∈ Finset.range N, (x' i + y' i)))
              ∂P_Y ∂P_X ∂G) =
            ∫⁻ x' : ℕ → ℝ≥0, ∫⁻ v : ℝ≥0, ∫⁻ y' : ℕ → ℝ≥0,
              coxShiftedLaplace lam k G g
                (s + ((x + v) + ∑ i ∈ Finset.range N, (x' i + y' i)))
              ∂P_Y ∂G ∂P_X := fun x ↦ by
          have hm_pair : Measurable fun a : (ℕ → ℝ≥0) × ℝ≥0 ↦
              ∫⁻ y' : ℕ → ℝ≥0,
                coxShiftedLaplace lam k G g
                  (s + ((x + a.2) + ∑ i ∈ Finset.range N, (a.1 i + y' i))) ∂P_Y := by
            have hm_q : Measurable fun q : ((ℕ → ℝ≥0) × ℝ≥0) × (ℕ → ℝ≥0) ↦
                coxShiftedLaplace lam k G g
                  (s + ((x + q.1.2) + ∑ i ∈ Finset.range N, (q.1.1 i + q.2 i))) := by
              fun_prop
            exact hm_q.lintegral_prod_right'
          exact (lintegral_prod_symm _ hm_pair.aemeasurable).symm.trans
            (lintegral_prod _ hm_pair.aemeasurable)
        rw [lintegral_congr hswap_inner]
        symm
        have hm_rhs : Measurable fun p : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦
            coxShiftedLaplace lam k G g
              (s + ∑ i ∈ Finset.range (N + 1), (p.1.2 i + p.2 i)) := by
          fun_prop
        rw [lintegral_prod _ hm_rhs.aemeasurable,
          lintegral_prod _ hm_rhs.lintegral_prod_right'.aemeasurable]
        dsimp only
        rw [lintegral_const, measure_univ, mul_one]
        have hm_qX : Measurable fun q : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦
            coxShiftedLaplace lam k G g
              (s + ∑ i ∈ Finset.range (N + 1), ((Nat.casesOn i q.1.1 q.1.2) + q.2 i)) := by
          refine hM_meas.comp (measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_))
          cases i <;> simp only [Nat.rec_zero] <;> fun_prop
        have h_shift_X :
            (∫⁻ y : ℕ → ℝ≥0, ∫⁻ y_1 : ℕ → ℝ≥0,
              coxShiftedLaplace lam k G g
                (s + ∑ i ∈ Finset.range (N + 1), (y i + y_1 i)) ∂P_Y ∂P_X) =
            ∫⁻ y : ℕ → ℝ≥0,
              (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ ∫⁻ y_1 : ℕ → ℝ≥0,
                coxShiftedLaplace lam k G g
                  (s + ∑ i ∈ Finset.range (N + 1),
                    ((Nat.casesOn i p.1 p.2) + y_1 i)) ∂P_Y) (sh y) ∂P_X := by
          refine lintegral_congr fun y ↦ lintegral_congr fun y_1 ↦ ?_
          congr 1; refine congrArg (s + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          cases i <;> rfl
        rw [h_shift_X, hmp_X.lintegral_comp (hm_qX.lintegral_prod_right' (ν := P_Y)),
          lintegral_prod _ hm_qX.lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun x ↦ lintegral_congr fun x' ↦ ?_
        have hm_qY : Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦
            coxShiftedLaplace lam k G g
              (s + ∑ i ∈ Finset.range (N + 1),
                ((Nat.casesOn · x x') i + Nat.casesOn i q.1 q.2)) := by
          refine hM_meas.comp (measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_))
          cases i <;> simp only [Nat.rec_zero] <;> fun_prop
        have h_shift_Y :
            (∫⁻ y_full : ℕ → ℝ≥0,
              coxShiftedLaplace lam k G g
                (s + ∑ i ∈ Finset.range (N + 1), ((Nat.casesOn · x x') i + y_full i)) ∂P_Y) =
            ∫⁻ y_full : ℕ → ℝ≥0,
              (fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦
                coxShiftedLaplace lam k G g
                  (s + ∑ i ∈ Finset.range (N + 1),
                    ((Nat.casesOn · x x') i + Nat.casesOn i q.1 q.2))) (sh y_full) ∂P_Y := by
          refine lintegral_congr fun y_full ↦ ?_
          congr 1; refine congrArg (s + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          cases i <;> rfl
        rw [h_shift_Y, hmp_Y.lintegral_comp hm_qY, lintegral_prod _ hm_qY.aemeasurable]
        refine lintegral_congr fun v ↦ lintegral_congr fun y' ↦ ?_
        dsimp only [Function.comp_apply, sh]
        rw [Finset.sum_range_succ']
        congr 1; dsimp only; abel
      have hinner_eval :
          (∫⁻ x : ℝ≥0, ∫⁻ v : ℝ≥0,
            ((∑ n ∈ Finset.range N,
              ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ n) *
                ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                  Φ (s + x + v + z.1.1 + ∑ i ∈ Finset.range n, (z.1.2 i + z.2 i))
                  ∂((μX.prod P_X).prod P_Y)) +
             ENNReal.ofReal ((1 - (p : ℝ)) ^ N) *
               ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                 coxShiftedLaplace lam k G g
                   (s + x + v + ∑ i ∈ Finset.range N, (z.1.2 i + z.2 i))
                 ∂((μX.prod P_X).prod P_Y)) ∂G ∂μX) =
          (∑ n ∈ Finset.range N,
            ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ n) *
              ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                Φ (s + z.1.1 + ∑ i ∈ Finset.range (n + 1), (z.1.2 i + z.2 i))
                ∂((μX.prod P_X).prod P_Y)) +
          ENNReal.ofReal ((1 - (p : ℝ)) ^ N) *
            ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
              coxShiftedLaplace lam k G g
                (s + ∑ i ∈ Finset.range (N + 1), (z.1.2 i + z.2 i))
              ∂((μX.prod P_X).prod P_Y) := by
        have hm_F : ∀ n ∈ Finset.range N, Measurable (Function.uncurry fun x v : ℝ≥0 ↦
            ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
              Φ (s + x + v + z.1.1 + ∑ i ∈ Finset.range n, (z.1.2 i + z.2 i))
              ∂((μX.prod P_X).prod P_Y)) := by
          intro n _
          have hm_q : Measurable fun z : (ℝ≥0 × ℝ≥0) × ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0)) ↦
              Φ (s + z.1.1 + z.1.2 + z.2.1.1 + ∑ i ∈ Finset.range n, (z.2.1.2 i + z.2.2 i)) := by
            fun_prop
          exact hm_q.lintegral_prod_right'
        have hm_R : Measurable (Function.uncurry fun x v : ℝ≥0 ↦
            ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
              coxShiftedLaplace lam k G g
                (s + x + v + ∑ i ∈ Finset.range N, (z.1.2 i + z.2 i))
              ∂((μX.prod P_X).prod P_Y)) := by
          have hm_q : Measurable fun z : (ℝ≥0 × ℝ≥0) × ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0)) ↦
              coxShiftedLaplace lam k G g
                (s + z.1.1 + z.1.2 + ∑ i ∈ Finset.range N, (z.2.1.2 i + z.2.2 i)) := by
            fun_prop
          exact hm_q.lintegral_prod_right'
        rw [lintegral_sum_add_const_mul μX G N _ _ hm_F _ _ hm_R]
        simp_rw [hrecomb_phi, hrecomb_rem]
      calc ENNReal.ofReal (p : ℝ) * (∫⁻ w : ℝ≥0, Φ (s + w) ∂μX) +
            ENNReal.ofReal (1 - (p : ℝ)) *
              (∫⁻ x : ℝ≥0, ∫⁻ v : ℝ≥0,
                ((∑ n ∈ Finset.range N,
                  ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ n) *
                    ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                      Φ (s + x + v + z.1.1 + ∑ i ∈ Finset.range n, (z.1.2 i + z.2 i))
                      ∂((μX.prod P_X).prod P_Y)) +
                 ENNReal.ofReal ((1 - (p : ℝ)) ^ N) *
                   ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                     coxShiftedLaplace lam k G g
                       (s + x + v + ∑ i ∈ Finset.range N, (z.1.2 i + z.2 i))
                     ∂((μX.prod P_X).prod P_Y)) ∂G ∂μX)
          = ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ 0) *
              ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                Φ (s + z.1.1 + ∑ i ∈ Finset.range 0, (z.1.2 i + z.2 i))
                ∂((μX.prod P_X).prod P_Y) +
            ENNReal.ofReal (1 - (p : ℝ)) *
              ((∑ n ∈ Finset.range N,
                ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ n) *
                  ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                    Φ (s + z.1.1 + ∑ i ∈ Finset.range (n + 1), (z.1.2 i + z.2 i))
                    ∂((μX.prod P_X).prod P_Y)) +
              ENNReal.ofReal ((1 - (p : ℝ)) ^ N) *
                ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                  coxShiftedLaplace lam k G g
                    (s + ∑ i ∈ Finset.range (N + 1), (z.1.2 i + z.2 i))
                  ∂((μX.prod P_X).prod P_Y)) := by
            rw [hterm0, hinner_eval]
        _ = (∑ n ∈ Finset.range (N + 1),
              ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ n) *
                ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                  Φ (s + z.1.1 + ∑ i ∈ Finset.range n, (z.1.2 i + z.2 i))
                  ∂((μX.prod P_X).prod P_Y)) +
            ENNReal.ofReal ((1 - (p : ℝ)) ^ (N + 1)) *
              ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
                coxShiftedLaplace lam k G g
                  (s + ∑ i ∈ Finset.range (N + 1), (z.1.2 i + z.2 i))
                ∂((μX.prod P_X).prod P_Y) := by
            rw [mul_add, Finset.mul_sum, ← add_assoc, Finset.sum_range_succ']
            congr 1
            · rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2)]
              congr 2; rw [pow_succ']; ring
            · rw [← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2), ← pow_succ']
  let a : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ n) *
      ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
        Φ (t + z.1.1 + ∑ i ∈ Finset.range n, (z.1.2 i + z.2 i)) ∂((μX.prod P_X).prod P_Y)
  let r : ℕ → ℝ≥0∞ := fun N ↦
    ENNReal.ofReal ((1 - (p : ℝ)) ^ N) *
      ∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
        coxShiftedLaplace lam k G g (t + ∑ i ∈ Finset.range N, (z.1.2 i + z.2 i))
          ∂((μX.prod P_X).prod P_Y)
  have hr_tendsto : Tendsto r atTop (nhds 0) := by
    have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hq_lt : 1 - (p : ℝ) < 1 := by
      have hp_pos : 0 < (p : ℝ) := div_pos hlam (add_pos hlam hk); linarith
    have hpow0 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 - (p : ℝ)) ^ N)) atTop (nhds 0) := by
      have h1 : Tendsto (ENNReal.ofReal ∘ fun N : ℕ ↦ (1 - (p : ℝ)) ^ N) atTop
          (nhds (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt)
      rwa [ENNReal.ofReal_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
      (fun _ ↦ bot_le) (fun N ↦ ?_)
    have hle1 : (∫⁻ z : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0),
        coxShiftedLaplace lam k G g (t + ∑ i ∈ Finset.range N, (z.1.2 i + z.2 i))
          ∂((μX.prod P_X).prod P_Y)) ≤ 1 := by
      calc _ ≤ ∫⁻ _ : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0), (1 : ℝ≥0∞) ∂((μX.prod P_X).prod P_Y) :=
            lintegral_mono fun _ ↦ coxShiftedLaplace_le_one hk lam G g _
        _ ≤ 1 := by rw [lintegral_const, measure_univ, mul_one]
    calc r N ≤ ENNReal.ofReal ((1 - (p : ℝ)) ^ N) * 1 := mul_le_mul_of_nonneg_left hle1 bot_le
      _ = ENNReal.ofReal ((1 - (p : ℝ)) ^ N) := mul_one _
  have htot_tendsto : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) + r N) atTop
      (nhds ((∑' n : ℕ, a n) + 0)) := (ENNReal.tendsto_nat_tsum a).add hr_tendsto
  have hconst_tendsto : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) + r N) atTop
      (nhds (coxShiftedLaplace lam k G g t)) := by
    have heq : (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) + r N) =
        fun _ ↦ coxShiftedLaplace lam k G g t := by ext N; exact (hiter N t).symm
    rw [heq]; exact tendsto_const_nhds
  have hcox_tsum : coxShiftedLaplace lam k G g t = ∑' n : ℕ, a n := by
    rw [tendsto_nhds_unique hconst_tendsto htot_tendsto, add_zero]
  rw [hcox_tsum, randomFailureLaw_def hlam hk G]
  have hmap_eq :
      (∫⁻ w : ℝ≥0, Φ (t + w)
        ∂((((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (lam + k)).prod
          (Measure.infinitePi fun _ : ℕ ↦ G)).prod (geometricMeasure p)).map
          (randomFailureSum (fun n (ω : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ) ↦ ω.1.1 n)
            (fun n (ω : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ) ↦ ω.1.2 n) (fun ω ↦ ω.2)))) =
      ∫⁻ ω : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ,
        Φ (t + randomFailureSum (fun n (z : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ) ↦ z.1.1 n)
          (fun n (z : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ) ↦ z.1.2 n) (fun z ↦ z.2) ω)
        ∂((P_X.prod P_Y).prod (geometricMeasure p)) :=
    lintegral_map (hΦ_meas.comp (measurable_const_add t))
      (measurable_randomFailureSum (fun n ↦ by fun_prop) (fun n ↦ by fun_prop) (by fun_prop))
  rw [hmap_eq, lintegral_prod_symm _ (by fun_prop)]
  have hp_ne : p ≠ 0 := by
    intro h0; have hp0 : (p : ℝ) = 0 := by simp [h0]
    have hp_pos : 0 < (p : ℝ) := div_pos hlam (add_pos hlam hk); linarith
  rw [geometricMeasure_eq hp_ne, lintegral_sum_measure]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
  dsimp only [a]; congr 1
  · congr 1; ring
  · symm
    have hm_qX2 : Measurable fun q : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℕ → ℝ≥0) ↦
        Φ (t + q.1.1 + ∑ i ∈ Finset.range n, (q.1.2 i + q.2 i)) := by fun_prop
    have h_shift2 :
        (∫⁻ x : ℕ → ℝ≥0, ∫⁻ y : ℕ → ℝ≥0,
          Φ (t + randomFailureSum (fun m (z : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ) ↦ z.1.1 m)
            (fun m (z : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ) ↦ z.1.2 m)
            (fun z ↦ z.2) ((x, y), n)) ∂P_Y ∂P_X) =
        ∫⁻ x : ℕ → ℝ≥0,
          (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ ∫⁻ y : ℕ → ℝ≥0,
            Φ (t + p.1 + ∑ i ∈ Finset.range n, (p.2 i + y i)) ∂P_Y) (sh x) ∂P_X := by
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      rw [randomFailureSum_def]; simp only [sh]; congr 1; ring
    rw [lintegral_prod _ (by fun_prop), h_shift2,
      hmp_X.lintegral_comp (hm_qX2.lintegral_prod_right' (ν := P_Y)),
      lintegral_prod _ hm_qX2.lintegral_prod_right'.aemeasurable,
      ← lintegral_prod _ hm_qX2.lintegral_prod_right'.aemeasurable,
      ← lintegral_prod _ hm_qX2.aemeasurable]

end CoxRenewalEquationProof

end Papers.arxiv_2409_18362

end

end
