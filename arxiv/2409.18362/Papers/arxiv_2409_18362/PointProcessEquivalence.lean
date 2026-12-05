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

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import PaperLib.Probability.RandomMeasure.CoxProcess
public import Papers.arxiv_2409_18362.CoxRenewalEquation

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.Probability.Renewal.ArrivalMeasure

/-!
# Point-Process Distributional Equivalence of Alternating DSPP and Renewal Arrivals (Theorem 3.1)

This module completes the Section 4.2 Laplace-functional proof of `Theorem \ref{mainthm}` in
Xinlong Du and Harsha Honnappa, *Renewal Processes Represented as Doubly Stochastic Poisson
Processes* (`arXiv:2409.18362v1`):

* `cox_alternating_eq_of_isCoxProcess`: any directed Cox process
  `ProbabilityTheory.IsCoxProcess P N Λ` on `ℝ≥0` whose directing intensity `Λ` has the law of the
  alternating two-state semi-Markov intensity `altDirectingMeasure lam U V` (with i.i.d. `Exp(k)`
  on-sojourns `U` and independent i.i.d. `G` off-sojourns `V`) has the exact same point-process
  distribution on `Measure ℝ≥0` as the renewal arrival point process
  `TauCeti.Probability.renewalArrivalMeasure W` with i.i.d. inter-arrival times
  `W_n ~ randomFailureLaw lam k G`.
* `cox_alternating_restrict_Iic_eq_renewalArrivalMeasure`: bounded-horizon restriction on `[0, T]`
  matching the finite-intensity Cox realization of `exists_alternating_dspp_and_renewal`.

## Main declarations

* `Papers.arxiv_2409_18362.cox_alternating_eq_of_isCoxProcess`
* `Papers.arxiv_2409_18362.cox_alternating_restrict_Iic_eq_renewalArrivalMeasure`

## Source correspondence

* Section 3 (`Theorem \ref{mainthm}`) and Section 4.2 of
  `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

/-! ### Renewal-process Laplace functional, contraction uniqueness, and point-process equivalence -/

section PointProcessBridge

private lemma ennreal_tsum_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, f m = f 0 + ∑' m : ℕ, f (m + 1) := by
  simp only [tsum_eq_iSup_sum]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun s ↦ ?_
    let t := s.preimage Nat.succ Nat.succ_injective.injOn
    have himg : ∑ m ∈ t, f (m + 1) = ∑ k ∈ t.image Nat.succ, f k :=
      (Finset.sum_image Nat.succ_injective.injOn).symm
    have hsub : ∑ m ∈ s, f m ≤ f 0 + ∑ m ∈ t, f (m + 1) := by
      by_cases h0 : 0 ∈ s
      · rw [← Finset.add_sum_erase s f h0, himg]
        refine add_le_add_right (Finset.sum_le_sum_of_subset fun x hx ↦ ?_) _
        have hxne : x ≠ 0 := (Finset.mem_erase.mp hx).1
        refine Finset.mem_image.mpr ⟨x - 1, Finset.mem_preimage.mpr ?_,
          Nat.succ_pred_eq_of_ne_zero hxne⟩
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hxne)]
        exact (Finset.mem_erase.mp hx).2
      · refine le_add_of_nonneg_of_le bot_le ?_
        rw [himg]
        refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
        have hxne : x ≠ 0 := by rintro rfl; exact h0 hx
        refine Finset.mem_image.mpr ⟨x - 1, Finset.mem_preimage.mpr ?_,
          Nat.succ_pred_eq_of_ne_zero hxne⟩
        rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hxne)]
    exact hsub.trans (add_le_add_right (le_iSup (fun u : Finset ℕ ↦ ∑ m ∈ u, f (m + 1)) t) _)
  · rw [ENNReal.add_iSup]
    refine iSup_le fun t ↦ ?_
    calc f 0 + ∑ m ∈ t, f (m + 1)
        = ∑ m ∈ insert 0 (t.image Nat.succ), f m := by
            rw [Finset.sum_insert (by simp), Finset.sum_image Nat.succ_injective.injOn]
      _ ≤ ⨆ s : Finset ℕ, ∑ m ∈ s, f m := le_iSup (fun s : Finset ℕ ↦ ∑ m ∈ s, f m) _

private def renewalShiftedLaplace (lam k : ℝ) (G : Measure ℝ≥0) (g : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ w : ℕ → ℝ≥0,
    ENNReal.expNeg
      (∑' m : ℕ, g (t + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w))
    ∂(Measure.infinitePi fun _ : ℕ ↦ randomFailureLaw lam k G)

private lemma measurable_renewalShiftedLaplace {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    Measurable (renewalShiftedLaplace lam k G g) := by
  let _ := isProbabilityMeasure_randomFailureLaw hlam hk G
  have harr : ∀ m : ℕ,
      Measurable (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1)) :=
    fun m ↦ TauCeti.Probability.measurable_arrival (fun j ↦ measurable_pi_apply j) (m + 1)
  have hsum : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
      ∑' m : ℕ, g (p.1 + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) p.2) :=
    Measurable.tsum fun m ↦ hg.comp (measurable_fst.add ((harr m).comp measurable_snd))
  have hexp : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
      (ENNReal.expNeg (∑' m : ℕ, g (p.1 +
        TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) p.2)) : ℝ≥0∞) := by
    fun_prop
  exact hexp.lintegral_prod_right'

private lemma renewalShiftedLaplace_le_one {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (g : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    renewalShiftedLaplace lam k G g t ≤ 1 := by
  let _ := isProbabilityMeasure_randomFailureLaw hlam hk G
  unfold renewalShiftedLaplace
  calc ∫⁻ w : ℕ → ℝ≥0,
        (ENNReal.expNeg
          (∑' m : ℕ, g (t + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w)) :
          ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ ↦ randomFailureLaw lam k G)
      ≤ ∫⁻ _ : ℕ → ℝ≥0, (1 : ℝ≥0∞)
          ∂(Measure.infinitePi fun _ : ℕ ↦ randomFailureLaw lam k G) :=
        lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
    _ ≤ 1 := by rw [lintegral_const, measure_univ, mul_one]

private lemma renewalShiftedLaplace_renewal_eq {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0) :
    renewalShiftedLaplace lam k G g t =
      ∫⁻ w : ℝ≥0, ENNReal.expNeg (g (t + w)) * renewalShiftedLaplace lam k G g (t + w)
        ∂(randomFailureLaw lam k G) := by
  let F := randomFailureLaw lam k G
  let _ := isProbabilityMeasure_randomFailureLaw hlam hk G
  let P_W := Measure.infinitePi fun _ : ℕ ↦ F
  let sh : (ℕ → ℝ≥0) → ℝ≥0 × (ℕ → ℝ≥0) := fun w ↦ (w 0, fun m ↦ w (m + 1))
  have hsh_meas : Measurable sh :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1))
  have hmp_W : MeasurePreserving sh P_W (F.prod P_W) :=
    ⟨hsh_meas, infinitePi_map_head_tail F⟩
  have hsplit : ∀ w : ℕ → ℝ≥0,
      (ENNReal.expNeg
        (∑' m : ℕ, g (t + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w)) :
        ℝ≥0∞) =
      (ENNReal.expNeg (g (t + w 0)) : ℝ≥0∞) *
        (ENNReal.expNeg
          (∑' m : ℕ, g (t + w 0 +
            TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z (j + 1)) (m + 1) w)) :
          ℝ≥0∞) := by
    intro w
    let seq : ℕ → ℝ≥0∞ := fun m ↦
      g (t + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w)
    have harr_shift : ∀ m : ℕ,
        TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w =
        w 0 + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z (j + 1)) m w := by
      intro m
      induction m with
      | zero =>
          simp only [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero,
            zero_add, add_zero]
      | succ m ih =>
          rw [TauCeti.Probability.arrival_succ, ih,
            TauCeti.Probability.arrival_succ, add_assoc]
    change (ENNReal.expNeg (∑' m : ℕ, seq m) : ℝ≥0∞) = _
    rw [ennreal_tsum_zero_add seq, ENNReal.expNeg_add, ENNReal.coe_mul]
    simp only [seq, harr_shift, TauCeti.Probability.arrival_zero, add_zero, add_assoc]
  unfold renewalShiftedLaplace
  simp_rw [hsplit]
  have harr : ∀ m : ℕ,
      Measurable (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1)) :=
    fun m ↦ TauCeti.Probability.measurable_arrival (fun j ↦ measurable_pi_apply j) (m + 1)
  have hm_prod : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
      (ENNReal.expNeg (g (t + p.1)) : ℝ≥0∞) *
        (ENNReal.expNeg
          (∑' m : ℕ, g (t + p.1 +
            TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) p.2)) :
          ℝ≥0∞) := by
    have h1 : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
        (ENNReal.expNeg (g (t + p.1)) : ℝ≥0∞) := by
      have hg' : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ g (t + p.1) :=
        hg.comp (measurable_const.add measurable_fst)
      fun_prop
    have h2 : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
        (ENNReal.expNeg
          (∑' m : ℕ, g (t + p.1 +
            TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) p.2)) :
          ℝ≥0∞) := by
      have hsum : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
          ∑' m : ℕ, g (t + p.1 +
            TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) p.2) :=
        Measurable.tsum fun m ↦
          hg.comp ((measurable_const.add measurable_fst).add ((harr m).comp measurable_snd))
      fun_prop
    exact h1.mul h2
  have hcomp :
      (∫⁻ w : ℕ → ℝ≥0,
        (ENNReal.expNeg (g (t + w 0)) : ℝ≥0∞) *
          (ENNReal.expNeg
            (∑' m : ℕ, g (t + w 0 +
              TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z (j + 1)) (m + 1) w)) :
            ℝ≥0∞) ∂P_W) =
      ∫⁻ p : ℝ≥0 × (ℕ → ℝ≥0),
        (ENNReal.expNeg (g (t + p.1)) : ℝ≥0∞) *
          (ENNReal.expNeg
            (∑' m : ℕ, g (t + p.1 +
              TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) p.2)) :
            ℝ≥0∞) ∂(F.prod P_W) := by
    rw [← hmp_W.lintegral_comp hm_prod]
    refine lintegral_congr fun w ↦ ?_
    have harr_eq : ∀ k : ℕ,
        TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z (j + 1)) k w =
        TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) k (fun n ↦ w (n + 1)) := by
      intro k
      induction k with
      | zero => simp [TauCeti.Probability.arrival_zero]
      | succ k ih => simp [TauCeti.Probability.arrival_succ, ih]
    simp only [sh, harr_eq]
  change ∫⁻ w : ℕ → ℝ≥0,
      (ENNReal.expNeg (g (t + w 0)) : ℝ≥0∞) *
        (ENNReal.expNeg
          (∑' m : ℕ, g (t + w 0 +
            TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z (j + 1)) (m + 1) w)) :
          ℝ≥0∞) ∂P_W = _
  rw [hcomp, lintegral_prod _ hm_prod.aemeasurable]
  refine lintegral_congr fun w₀ ↦ ?_
  have hinner_meas : Measurable fun z : ℕ → ℝ≥0 ↦
      (ENNReal.expNeg
        (∑' m : ℕ, g (t + w₀ +
          TauCeti.Probability.arrival (fun j (y : ℕ → ℝ≥0) ↦ y j) (m + 1) z)) :
        ℝ≥0∞) := by
    have hsum : Measurable fun z : ℕ → ℝ≥0 ↦
        ∑' m : ℕ, g (t + w₀ +
          TauCeti.Probability.arrival (fun j (y : ℕ → ℝ≥0) ↦ y j) (m + 1) z) :=
      Measurable.tsum fun m ↦ hg.comp (measurable_const_add (t + w₀) |>.comp (harr m))
    fun_prop
  rw [lintegral_const_mul (ENNReal.expNeg (g (t + w₀)) : ℝ≥0∞) hinner_meas]

private lemma randomFailureLaw_Ioi_pos {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (T : ℝ≥0) :
    0 < (randomFailureLaw lam k G).real (Set.Ioi T) := by
  let F := randomFailureLaw lam k G
  let _ : IsProbabilityMeasure F := isProbabilityMeasure_randomFailureLaw hlam hk G
  let μX := TauCeti.Probability.nnrealExpMeasure (lam + k)
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (add_pos hlam hk)
  let P_X := Measure.infinitePi fun _ : ℕ ↦ μX
  let P_Y := Measure.infinitePi fun _ : ℕ ↦ G
  let p : unitInterval := ⟨lam / (lam + k),
    ⟨div_nonneg hlam.le (add_pos hlam hk).le,
     div_le_one_of_le₀ (le_add_of_nonneg_right hk.le) (add_pos hlam hk).le⟩⟩
  let M_can := (P_X.prod P_Y).prod (geometricMeasure p)
  let S_can : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ → ℝ≥0 :=
    randomFailureSum (fun n ω ↦ ω.1.1 n) (fun n ω ↦ ω.1.2 n) (fun ω ↦ ω.2)
  have hS_meas : Measurable S_can :=
    measurable_randomFailureSum (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (by fun_prop)
  have hsub : {ω : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ | T < ω.1.1 0} ⊆ S_can ⁻¹' Set.Ioi T := by
    intro ω hω
    change T < ω.1.1 0 at hω
    change T < randomFailureSum (fun n z ↦ z.1.1 n) (fun n z ↦ z.1.2 n) (fun z ↦ z.2) ω
    rw [randomFailureSum_def]
    exact lt_of_lt_of_le hω le_self_add
  have hlow : ENNReal.ofReal (Real.exp (-(lam + k) * (T : ℝ))) ≤ F (Set.Ioi T) := by
    have hF_eq : F (Set.Ioi T) = M_can (S_can ⁻¹' Set.Ioi T) := by
      dsimp only [F, M_can]
      rw [randomFailureLaw_def hlam hk G, Measure.map_apply hS_meas measurableSet_Ioi]
    rw [hF_eq]
    calc ENNReal.ofReal (Real.exp (-(lam + k) * (T : ℝ)))
        = μX (Set.Ioi T) := by
            dsimp only [μX]
            rw [TauCeti.Probability.nnrealExpMeasure_def,
              Measure.map_apply measurable_real_toNNReal measurableSet_Ioi]
            have hpre : Real.toNNReal ⁻¹' Set.Ioi T = Set.Ioi (T : ℝ) := by
              ext x; simp [Real.lt_toNNReal_iff_coe_lt]
            rw [hpre, TauCeti.Probability.measure_Ioi_expMeasure (add_pos hlam hk) (T : ℝ),
              ite_eq_left T.coe_nonneg]
            congr 2
            ring
      _ = M_can {ω : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ | T < ω.1.1 0} := by
            have hlaw0 : HasLaw (fun ω : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℕ ↦ ω.1.1 0) μX M_can :=
              ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μX) 0).comp
                (measurePreserving_fst.comp measurePreserving_fst)).hasLaw
            rw [← hlaw0.map_eq, Measure.map_apply (by fun_prop) measurableSet_Ioi]
            rfl
      _ ≤ M_can (S_can ⁻¹' Set.Ioi T) := measure_mono hsub
  have hpos_enn : 0 < F (Set.Ioi T) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hlow
  exact ENNReal.toReal_pos hpos_enn.ne' (measure_ne_top F _)

private lemma coxShiftedLaplace_eq_renewalShiftedLaplace_zero_of_Iic {lam k : ℝ}
    (hlam : 0 < lam) (hk : 0 < k) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (T : ℝ≥0) :
    coxShiftedLaplace lam k G ((Set.Iic T).indicator g) 0 =
      renewalShiftedLaplace lam k G ((Set.Iic T).indicator g) 0 := by
  let F := randomFailureLaw lam k G
  let _ : IsProbabilityMeasure F := isProbabilityMeasure_randomFailureLaw hlam hk G
  let gT : ℝ≥0 → ℝ≥0∞ := (Set.Iic T).indicator g
  have hgT : Measurable gT := hg.indicator measurableSet_Iic
  have hC_fun_meas : Measurable (coxShiftedLaplace lam k G gT) :=
    measurable_coxShiftedLaplace hk lam G hgT
  have hR_fun_meas : Measurable (renewalShiftedLaplace lam k G gT) :=
    measurable_renewalShiftedLaplace hlam hk G hgT
  let C : ℝ≥0 → ℝ := fun t ↦ (coxShiftedLaplace lam k G gT t).toReal
  let R : ℝ≥0 → ℝ := fun t ↦ (renewalShiftedLaplace lam k G gT t).toReal
  let D : ℝ≥0 → ℝ := fun t ↦ |C t - R t|
  have hC_meas : Measurable C := hC_fun_meas.ennreal_toReal
  have hR_meas : Measurable R := hR_fun_meas.ennreal_toReal
  have hD_meas : Measurable D := (hC_meas.sub hR_meas).norm
  have hC_bounds : ∀ t : ℝ≥0, 0 ≤ C t ∧ C t ≤ 1 := fun t ↦
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using coxShiftedLaplace_le_one hk lam G gT t)⟩
  have hR_bounds : ∀ t : ℝ≥0, 0 ≤ R t ∧ R t ≤ 1 := fun t ↦
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using renewalShiftedLaplace_le_one hlam hk G gT t)⟩
  have hD_bounds : ∀ t : ℝ≥0, 0 ≤ D t ∧ D t ≤ 1 := fun t ↦ by
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [(hC_bounds t).1, (hR_bounds t).2]
    · linarith [(hC_bounds t).2, (hR_bounds t).1]
  have hD_gt_T : ∀ t : ℝ≥0, T < t → D t = 0 := by
    intro t ht
    have hgT_zero : ∀ s : ℝ≥0, gT (t + s) = 0 := fun s ↦
      Set.indicator_of_notMem (not_le.mpr (lt_of_lt_of_le ht le_self_add)) _
    have hC1 : coxShiftedLaplace lam k G gT t = 1 :=
      coxShiftedLaplace_eq_one_of_forall_eq_zero hk G hgT_zero
    have hR1 : renewalShiftedLaplace lam k G gT t = 1 := by
      unfold renewalShiftedLaplace
      have hinner : ∀ w : ℕ → ℝ≥0,
          (ENNReal.expNeg (∑' m : ℕ, gT (t +
            TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w)) : ℝ≥0∞) = 1 :=
        fun w ↦ by simp [hgT_zero]
      simp_rw [hinner]
      rw [lintegral_const, measure_univ, mul_one]
    simp [D, C, R, hC1, hR1]
  have hF_Iic_lt_one : F.real (Set.Iic T) < 1 := by
    have hunion : Set.Iic T ∪ Set.Ioi T = Set.univ := Set.Iic_union_Ioi
    have hdisj : Disjoint (Set.Iic T) (Set.Ioi T) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1 hx2
    have hsum : F.real (Set.Iic T) + F.real (Set.Ioi T) = 1 := by
      rw [← measureReal_union hdisj measurableSet_Ioi, hunion, probReal_univ]
    linarith [randomFailureLaw_Ioi_pos hlam hk G T]
  have hD_step : ∀ t : ℝ≥0, D t ≤ ∫ w : ℝ≥0, D (t + w) ∂F := by
    intro t
    have hexp_meas : Measurable fun w : ℝ≥0 ↦ (ENNReal.expNeg (gT (t + w)) : ℝ≥0∞) := by
      have hg' : Measurable fun w : ℝ≥0 ↦ gT (t + w) := hgT.comp (measurable_const_add t)
      fun_prop
    let a : ℝ≥0 → ℝ := fun w ↦ ((ENNReal.expNeg (gT (t + w)) : ℝ≥0∞)).toReal
    have ha_meas : Measurable a := hexp_meas.ennreal_toReal
    have ha_bounds : ∀ w : ℝ≥0, 0 ≤ a w ∧ a w ≤ 1 := fun w ↦
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using ENNReal.expNeg_le_one (gT (t + w)))⟩
    have hC_prod_meas : Measurable fun w : ℝ≥0 ↦
        (ENNReal.expNeg (gT (t + w)) : ℝ≥0∞) * coxShiftedLaplace lam k G gT (t + w) :=
      hexp_meas.mul (hC_fun_meas.comp (measurable_const_add t))
    have hR_prod_meas : Measurable fun w : ℝ≥0 ↦
        (ENNReal.expNeg (gT (t + w)) : ℝ≥0∞) * renewalShiftedLaplace lam k G gT (t + w) :=
      hexp_meas.mul (hR_fun_meas.comp (measurable_const_add t))
    have hC_eq : C t = ∫ w : ℝ≥0, a w * C (t + w) ∂F := by
      dsimp only [C]
      rw [coxShiftedLaplace_renewal_eq hlam hk G hgT t,
        ← integral_toReal hC_prod_meas.aemeasurable (ae_of_all _ fun w ↦ ?_)]
      · refine MeasureTheory.integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        dsimp only [a]
        rw [ENNReal.toReal_mul]
      · calc (ENNReal.expNeg (gT (t + w)) : ℝ≥0∞) * coxShiftedLaplace lam k G gT (t + w)
            ≤ 1 * 1 := mul_le_mul' (by exact_mod_cast ENNReal.expNeg_le_one _)
              (coxShiftedLaplace_le_one hk lam G gT _)
          _ < ∞ := by simp
    have hR_eq : R t = ∫ w : ℝ≥0, a w * R (t + w) ∂F := by
      dsimp only [R]
      rw [renewalShiftedLaplace_renewal_eq hlam hk G hgT t,
        ← integral_toReal hR_prod_meas.aemeasurable (ae_of_all _ fun w ↦ ?_)]
      · refine MeasureTheory.integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        dsimp only [a]
        rw [ENNReal.toReal_mul]
      · calc (ENNReal.expNeg (gT (t + w)) : ℝ≥0∞) * renewalShiftedLaplace lam k G gT (t + w)
            ≤ 1 * 1 := mul_le_mul' (by exact_mod_cast ENNReal.expNeg_le_one _)
              (renewalShiftedLaplace_le_one hlam hk G gT _)
          _ < ∞ := by simp
    have hint1 : Integrable (fun w : ℝ≥0 ↦ a w * C (t + w)) F :=
      Integrable.of_bound (ha_meas.mul (hC_meas.comp (measurable_const_add t))).aestronglyMeasurable
        1 (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (ha_bounds w).1 (hC_bounds _).1)]
          nlinarith [(ha_bounds w).1, (ha_bounds w).2,
            (hC_bounds (t + w)).1, (hC_bounds (t + w)).2])
    have hint2 : Integrable (fun w : ℝ≥0 ↦ a w * R (t + w)) F :=
      Integrable.of_bound (ha_meas.mul (hR_meas.comp (measurable_const_add t))).aestronglyMeasurable
        1 (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (ha_bounds w).1 (hR_bounds _).1)]
          nlinarith [(ha_bounds w).1, (ha_bounds w).2,
            (hR_bounds (t + w)).1, (hR_bounds (t + w)).2])
    have hintD : Integrable (fun w : ℝ≥0 ↦ D (t + w)) F :=
      Integrable.of_bound (hD_meas.comp (measurable_const_add t)).aestronglyMeasurable 1
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (hD_bounds _).1]
          exact (hD_bounds _).2)
    dsimp only [D]
    rw [hC_eq, hR_eq, ← integral_sub hint1 hint2]
    calc |∫ w : ℝ≥0, (a w * C (t + w) - a w * R (t + w)) ∂F|
        ≤ ∫ w : ℝ≥0, ‖a w * C (t + w) - a w * R (t + w)‖ ∂F := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun w : ℝ≥0 ↦ a w * C (t + w) - a w * R (t + w))
      _ ≤ ∫ w : ℝ≥0, D (t + w) ∂F := by
          refine integral_mono (hint1.sub hint2).norm hintD fun w ↦ ?_
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (ha_bounds w).1]
          nlinarith [(ha_bounds w).1, (ha_bounds w).2, abs_nonneg (C (t + w) - R (t + w))]
  let M_T : ℝ := sSup (Set.range D)
  have hM_bdd : BddAbove (Set.range D) := ⟨1, by rintro _ ⟨t, rfl⟩; exact (hD_bounds t).2⟩
  have hM_nonneg : 0 ≤ M_T := le_trans (hD_bounds 0).1 (le_csSup hM_bdd ⟨0, rfl⟩)
  have hM_le : M_T ≤ M_T * F.real (Set.Iic T) := by
    refine csSup_le (Set.range_nonempty D) ?_
    rintro _ ⟨t, rfl⟩
    have hdom : ∀ w : ℝ≥0, D (t + w) ≤ (Set.Iic T).indicator (fun _ ↦ M_T) w := by
      intro w
      by_cases hw : w ∈ Set.Iic T
      · rw [Set.indicator_of_mem hw]
        exact le_csSup hM_bdd ⟨t + w, rfl⟩
      · rw [Set.indicator_of_notMem hw]
        have hlt : T < t + w := lt_of_lt_of_le (not_le.mp hw) le_add_self
        rw [hD_gt_T (t + w) hlt]
    have hintD : Integrable (fun w : ℝ≥0 ↦ D (t + w)) F :=
      Integrable.of_bound (hD_meas.comp (measurable_const_add t)).aestronglyMeasurable 1
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (hD_bounds _).1]
          exact (hD_bounds _).2)
    have hintI : Integrable ((Set.Iic T).indicator (fun _ ↦ M_T)) F :=
      (integrable_const M_T).indicator measurableSet_Iic
    calc D t ≤ ∫ w : ℝ≥0, D (t + w) ∂F := hD_step t
      _ ≤ ∫ w : ℝ≥0, (Set.Iic T).indicator (fun _ ↦ M_T) w ∂F := integral_mono hintD hintI hdom
      _ = M_T * F.real (Set.Iic T) := by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
  have hM_zero : M_T = 0 := by nlinarith
  have hD0 : D 0 = 0 := le_antisymm (hM_zero ▸ le_csSup hM_bdd ⟨0, rfl⟩) (hD_bounds 0).1
  have hCR0 : C 0 = R 0 := sub_eq_zero.mp (abs_eq_zero.mp hD0)
  have hC_ne_top : coxShiftedLaplace lam k G gT 0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (coxShiftedLaplace_le_one hk lam G gT 0)
  have hR_ne_top : renewalShiftedLaplace lam k G gT 0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (renewalShiftedLaplace_le_one hlam hk G gT 0)
  exact (ENNReal.toReal_eq_toReal_iff' hC_ne_top hR_ne_top).mp hCR0

private lemma coxShiftedLaplace_toReal_zero {lam k : ℝ} (hk : 0 < k)
    (G : Measure ℝ≥0) {h : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) :
    (coxShiftedLaplace lam k G h 0).toReal =
      ∫ ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
        (ENNReal.expNeg (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (h s) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
          ∂TauCeti.nnvolume) : ℝ≥0∞).toReal
      ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
        (Measure.infinitePi fun _ : ℕ ↦ G)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  have hI_meas : Measurable fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦
      ENNReal.ofReal (altIntensityPath lam (fun m ↦ p.2.1 m) (fun m ↦ p.2.2 m) p.1) := by
    have h1 := measurable_altIntensityPath lam
      (U := fun m (q : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ q.1 m)
      (V := fun m (q : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ q.2 m)
      (fun m ↦ (measurable_pi_apply m).comp measurable_fst)
      (fun m ↦ (measurable_pi_apply m).comp measurable_snd)
    exact ENNReal.measurable_ofReal.comp h1
  have hprod_meas : Measurable fun p : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℝ≥0 ↦
      (1 - (ENNReal.expNeg (h p.2) : ℝ≥0∞)) *
        ENNReal.ofReal (altIntensityPath lam (fun m ↦ p.1.1 m) (fun m ↦ p.1.2 m) p.2) :=
    (measurable_const.sub (by fun_prop)).mul (hI_meas.comp (measurable_snd.prodMk measurable_fst))
  have hexp_meas : Measurable fun ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
      (ENNReal.expNeg (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (h s) : ℝ≥0∞)) *
        ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
        ∂TauCeti.nnvolume) : ℝ≥0∞) := by
    have hlint := hprod_meas.lintegral_prod_right' (ν := TauCeti.nnvolume)
    fun_prop
  rw [coxShiftedLaplace_zero_eq_lintegral_altDirectingMeasure lam k G hh]
  have heq_in :
      (∫⁻ p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
        (ENNReal.expNeg (∫⁻ x : ℝ≥0, 1 - (ENNReal.expNeg (h x) : ℝ≥0∞)
          ∂(altDirectingMeasure lam p.1 p.2)) : ℝ≥0∞)
        ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
          (Measure.infinitePi fun _ : ℕ ↦ G))) =
      ∫⁻ ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
        (ENNReal.expNeg (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (h s) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
          ∂TauCeti.nnvolume) : ℝ≥0∞)
        ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
          (Measure.infinitePi fun _ : ℕ ↦ G)) := by
    refine lintegral_congr fun ω ↦ ?_
    congr 1
    have hdens : Measurable fun s : ℝ≥0 ↦ ENNReal.ofReal (altIntensityPath lam ω.1 ω.2 s) :=
      ENNReal.measurable_ofReal.comp ((measurable_altIntensityPath lam
        (U := fun m (_ : ℝ≥0) ↦ ω.1 m) (V := fun m (_ : ℝ≥0) ↦ ω.2 m)
        (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)).comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℝ≥0)))))
    rw [altDirectingMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hdens (by fun_prop)]
    congr 1
    refine lintegral_congr fun s ↦ ?_
    simp only [Pi.mul_apply]
    exact mul_comm _ _
  rw [heq_in]
  exact (integral_toReal hexp_meas.aemeasurable (ae_of_all _ fun _ ↦
    lt_of_le_of_lt (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)) ENNReal.one_lt_top)).symm

private lemma renewalShiftedLaplace_toReal_zero {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] {h : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) :
    (renewalShiftedLaplace lam k G h 0).toReal =
      ∫ w : ℕ → ℝ≥0,
        (ENNReal.expNeg
          (∑' m : ℕ, h (TauCeti.Probability.arrival
            (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w)) : ℝ≥0∞).toReal
      ∂(Measure.infinitePi fun _ : ℕ ↦ randomFailureLaw lam k G) := by
  let _ := isProbabilityMeasure_randomFailureLaw hlam hk G
  have harr : ∀ m : ℕ,
      Measurable (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1)) :=
    fun m ↦ TauCeti.Probability.measurable_arrival (fun j ↦ measurable_pi_apply j) (m + 1)
  have hexp_meas : Measurable fun w : ℕ → ℝ≥0 ↦
      (ENNReal.expNeg
        (∑' m : ℕ, h (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w)) :
        ℝ≥0∞) := by
    have hsum : Measurable fun w : ℕ → ℝ≥0 ↦
        ∑' m : ℕ, h (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w) :=
      Measurable.tsum fun m ↦ hh.comp (harr m)
    fun_prop
  unfold renewalShiftedLaplace
  simp only [zero_add]
  exact (integral_toReal hexp_meas.aemeasurable (ae_of_all _ fun _ ↦
    lt_of_le_of_lt (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)) ENNReal.one_lt_top)).symm

private lemma coxShiftedLaplace_eq_renewalShiftedLaplace_zero {lam k : ℝ}
    (hlam : 0 < lam) (hk : 0 < k) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    coxShiftedLaplace lam k G g 0 = renewalShiftedLaplace lam k G g 0 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  let _ := isProbabilityMeasure_randomFailureLaw hlam hk G
  let gn : ℕ → ℝ≥0 → ℝ≥0∞ := fun n ↦ (Set.Iic (n : ℝ≥0)).indicator g
  have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦ hg.indicator measurableSet_Iic
  have hgn_mono : Monotone gn := by
    intro m n hmn x
    by_cases hx : x ≤ (m : ℝ≥0)
    · have hx' : x ≤ (n : ℝ≥0) := hx.trans (Nat.cast_le.mpr hmn)
      simp [gn, hx, hx']
    · by_cases hx' : x ≤ (n : ℝ≥0) <;> simp [gn, hx, hx']
  have hgn_iSup : ∀ x : ℝ≥0, ⨆ n : ℕ, gn n x = g x := by
    intro x
    refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ x) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    calc g x = gn n x := (Set.indicator_of_mem hn g).symm
      _ ≤ ⨆ m : ℕ, gn m x := le_iSup (fun m ↦ gn m x) n
  have hgn_tendsto : ∀ x : ℝ≥0, Tendsto (fun n ↦ gn n x) atTop (nhds (g x)) := fun x ↦ by
    rw [← hgn_iSup x]
    exact tendsto_atTop_iSup fun m n hmn ↦ hgn_mono hmn x
  have hI_meas : Measurable fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦
      ENNReal.ofReal (altIntensityPath lam (fun m ↦ p.2.1 m) (fun m ↦ p.2.2 m) p.1) := by
    have h1 := measurable_altIntensityPath lam
      (U := fun m (q : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ q.1 m)
      (V := fun m (q : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ q.2 m)
      (fun m ↦ (measurable_pi_apply m).comp measurable_fst)
      (fun m ↦ (measurable_pi_apply m).comp measurable_snd)
    exact ENNReal.measurable_ofReal.comp h1
  have hcox_tendsto :
      Tendsto (fun n : ℕ ↦ (coxShiftedLaplace lam k G (gn n) 0).toReal) atTop
        (nhds (coxShiftedLaplace lam k G g 0).toReal) := by
    have hrew : (fun n : ℕ ↦ (coxShiftedLaplace lam k G (gn n) 0).toReal) =
        fun n : ℕ ↦ ∫ ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
          (ENNReal.expNeg (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (gn n s) : ℝ≥0∞)) *
            ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
            ∂TauCeti.nnvolume) : ℝ≥0∞).toReal
          ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
            (Measure.infinitePi fun _ : ℕ ↦ G)) :=
      funext fun n ↦ coxShiftedLaplace_toReal_zero hk G (hgn_meas n)
    rw [coxShiftedLaplace_toReal_zero hk G hg, hrew]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ by
        have hprod_meas : Measurable fun p : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℝ≥0 ↦
            (1 - (ENNReal.expNeg (gn n p.2) : ℝ≥0∞)) *
              ENNReal.ofReal (altIntensityPath lam (fun m ↦ p.1.1 m) (fun m ↦ p.1.2 m) p.2) :=
          (measurable_const.sub (by fun_prop)).mul
            (hI_meas.comp (measurable_snd.prodMk measurable_fst))
        have hlint := hprod_meas.lintegral_prod_right' (ν := TauCeti.nnvolume)
        exact (ENNReal.measurable_toReal.comp
          (ENNReal.continuous_coe.measurable.comp
            (ENNReal.measurable_expNeg.comp hlint))).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using ENNReal.expNeg_le_one _))
      (ae_of_all _ fun ω ↦ ?_)
    have hinner_iSup :
        (⨆ n : ℕ, ∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (gn n s) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
          ∂TauCeti.nnvolume) =
        ∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g s) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
          ∂TauCeti.nnvolume := by
      rw [← lintegral_iSup (μ := TauCeti.nnvolume)]
      · refine lintegral_congr fun s ↦ ?_
        have h1_iSup : (⨆ n : ℕ, (1 - (ENNReal.expNeg (gn n s) : ℝ≥0∞))) =
            1 - (ENNReal.expNeg (g s) : ℝ≥0∞) := by
          have ht1 : Tendsto (fun n : ℕ ↦ 1 - (ENNReal.expNeg (gn n s) : ℝ≥0∞)) atTop
              (nhds (1 - (ENNReal.expNeg (g s) : ℝ≥0∞))) :=
            ENNReal.Tendsto.sub tendsto_const_nhds
              ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
                (hgn_tendsto s)) (Or.inl ENNReal.one_ne_top)
          have ht2 : Tendsto (fun n : ℕ ↦ 1 - (ENNReal.expNeg (gn n s) : ℝ≥0∞)) atTop
              (nhds (⨆ n : ℕ, (1 - (ENNReal.expNeg (gn n s) : ℝ≥0∞)))) :=
            tendsto_atTop_iSup fun m n hmn ↦
              ENNReal.monotone_one_sub_expNeg (hgn_mono hmn s)
          exact tendsto_nhds_unique ht2 ht1
        rw [← h1_iSup, ENNReal.iSup_mul]
      · intro n
        have hsub_meas : Measurable fun s : ℝ≥0 ↦ 1 - (ENNReal.expNeg (gn n s) : ℝ≥0∞) :=
          measurable_const.sub
            (ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp (hgn_meas n)))
        exact hsub_meas.mul (hI_meas.comp (measurable_id.prodMk measurable_const))
      · intro m n hmn s
        exact mul_le_mul_left (ENNReal.monotone_one_sub_expNeg (hgn_mono hmn s)) _
    have hinner_tendsto :
        Tendsto (fun n : ℕ ↦ ∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (gn n s) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
          ∂TauCeti.nnvolume) atTop
          (nhds (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g s) : ℝ≥0∞)) *
            ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
            ∂TauCeti.nnvolume)) := by
      rw [← hinner_iSup]
      refine tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono fun s ↦ ?_
      exact mul_le_mul_left (ENNReal.monotone_one_sub_expNeg (hgn_mono hmn s)) _
    exact (ENNReal.continuousAt_toReal (by simp)).tendsto.comp
      ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
        hinner_tendsto)
  have hren_tendsto :
      Tendsto (fun n : ℕ ↦ (renewalShiftedLaplace lam k G (gn n) 0).toReal) atTop
        (nhds (renewalShiftedLaplace lam k G g 0).toReal) := by
    have hrew : (fun n : ℕ ↦ (renewalShiftedLaplace lam k G (gn n) 0).toReal) =
        fun n : ℕ ↦ ∫ w : ℕ → ℝ≥0,
          (ENNReal.expNeg
            (∑' m : ℕ, gn n (TauCeti.Probability.arrival
              (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w)) : ℝ≥0∞).toReal
        ∂(Measure.infinitePi fun _ : ℕ ↦ randomFailureLaw lam k G) :=
      funext fun n ↦ renewalShiftedLaplace_toReal_zero hlam hk G (hgn_meas n)
    rw [renewalShiftedLaplace_toReal_zero hlam hk G hg, hrew]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ by
        have harr : ∀ m : ℕ, Measurable (TauCeti.Probability.arrival
            (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1)) :=
          fun m ↦ TauCeti.Probability.measurable_arrival (fun j ↦ measurable_pi_apply j) (m + 1)
        have hsum : Measurable fun w : ℕ → ℝ≥0 ↦
            ∑' m : ℕ, gn n (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w) :=
          Measurable.tsum fun m ↦ (hgn_meas n).comp (harr m)
        exact (ENNReal.measurable_toReal.comp
          (ENNReal.continuous_coe.measurable.comp
            (ENNReal.measurable_expNeg.comp hsum))).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using ENNReal.expNeg_le_one _))
      (ae_of_all _ fun w ↦ ?_)
    have hsum_iSup :
        (⨆ n : ℕ, ∑' m : ℕ, gn n
          (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w)) =
        ∑' m : ℕ, g (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w) := by
      simp_rw [← lintegral_count]
      rw [← lintegral_iSup (μ := Measure.count)
        (f := fun n (m : ℕ) ↦ gn n (TauCeti.Probability.arrival
          (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w))
        (fun _ ↦ Measurable.of_discrete)
        (fun m n hmn k' ↦ hgn_mono hmn _)]
      refine lintegral_congr fun m ↦ hgn_iSup _
    have hsum_tendsto :
        Tendsto (fun n : ℕ ↦ ∑' m : ℕ, gn n
          (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w)) atTop
          (nhds (∑' m : ℕ, g
            (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) w))) := by
      rw [← hsum_iSup]
      refine tendsto_atTop_iSup fun m n hmn ↦ ?_
      simp_rw [← lintegral_count]
      exact lintegral_mono fun j ↦ hgn_mono hmn _
    exact (ENNReal.continuousAt_toReal (by simp)).tendsto.comp
      ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
        hsum_tendsto)
  have hcongr_n :
      (fun n : ℕ ↦ (coxShiftedLaplace lam k G (gn n) 0).toReal) =
      fun n : ℕ ↦ (renewalShiftedLaplace lam k G (gn n) 0).toReal := by
    ext n
    exact congrArg ENNReal.toReal
      (coxShiftedLaplace_eq_renewalShiftedLaplace_zero_of_Iic hlam hk G hg (n : ℝ≥0))
  rw [hcongr_n] at hcox_tendsto
  have hCR0 : (coxShiftedLaplace lam k G g 0).toReal = (renewalShiftedLaplace lam k G g 0).toReal :=
    tendsto_nhds_unique hcox_tendsto hren_tendsto
  have hC_ne_top : coxShiftedLaplace lam k G g 0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (coxShiftedLaplace_le_one hk lam G g 0)
  have hR_ne_top : renewalShiftedLaplace lam k G g 0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (renewalShiftedLaplace_le_one hlam hk G g 0)
  exact (ENNReal.toReal_eq_toReal_iff' hC_ne_top hR_ne_top).mp hCR0

private lemma map_altDirectingMeasure_eq_canonical {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {lam k : ℝ}
    {G : Measure ℝ≥0} {U V : ℕ → Ω₀ → ℝ≥0}
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P₀)
    (hU_law : ∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure k) P₀)
    (hV_meas : ∀ n, Measurable (V n)) (hV_indep : iIndepFun V P₀)
    (hV_law : ∀ n, HasLaw (V n) G P₀)
    (hUV : IndepFun (fun ω n ↦ U n ω) (fun ω n ↦ V n ω) P₀) :
    P₀.map (fun ω ↦ altDirectingMeasure lam (fun n ↦ U n ω) (fun n ↦ V n ω)) =
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
        (Measure.infinitePi fun _ : ℕ ↦ G)).map
        (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ altDirectingMeasure lam p.1 p.2) := by
  have hU_nn : ∀ n, HasLaw (U n) (TauCeti.Probability.nnrealExpMeasure k) P₀ := fun n ↦ by
    have hmap := (hasLaw_map (P := expMeasure k) (X := Real.toNNReal)
      measurable_real_toNNReal.aemeasurable).fun_comp (hU_law n)
    have hcoe : (fun ω ↦ Real.toNNReal (U n ω : ℝ)) = U n :=
      funext fun _ ↦ Real.toNNReal_coe
    rwa [hcoe, ← TauCeti.Probability.nnrealExpMeasure_def] at hmap
  have hmap_U : P₀.map (fun ω n ↦ U n ω) =
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k := by
    rw [hU_indep.map_fun_eq_infinitePi_map hU_meas]
    exact congrArg Measure.infinitePi (funext fun n ↦ (hU_nn n).map_eq)
  have hmap_V : P₀.map (fun ω n ↦ V n ω) = Measure.infinitePi fun _ : ℕ ↦ G := by
    rw [hV_indep.map_fun_eq_infinitePi_map hV_meas]
    exact congrArg Measure.infinitePi (funext fun n ↦ (hV_law n).map_eq)
  have hmap_pair : P₀.map (fun ω ↦ (fun n ↦ U n ω, fun n ↦ V n ω)) =
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
        (Measure.infinitePi fun _ : ℕ ↦ G) := by
    rw [hUV.map_prod_eq_prod_map_map (measurable_pi_iff.mpr hU_meas).aemeasurable
      (measurable_pi_iff.mpr hV_meas).aemeasurable, hmap_U, hmap_V]
  have hm_alt : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ altDirectingMeasure lam p.1 p.2 :=
    measurable_altDirectingMeasure lam (fun n ↦ (measurable_pi_apply n).comp measurable_fst)
      (fun n ↦ (measurable_pi_apply n).comp measurable_snd)
  have hm_pair : Measurable fun ω ↦ (fun n ↦ U n ω, fun n ↦ V n ω) :=
    (measurable_pi_iff.mpr hU_meas).prodMk (measurable_pi_iff.mpr hV_meas)
  have hcomp : (fun ω ↦ altDirectingMeasure lam (fun n ↦ U n ω) (fun n ↦ V n ω)) =
      (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ altDirectingMeasure lam p.1 p.2) ∘
        (fun ω ↦ (fun n ↦ U n ω, fun n ↦ V n ω)) := rfl
  rw [hcomp, ← Measure.map_map hm_alt hm_pair, hmap_pair]

private lemma lintegral_altDirectingMeasure_expNeg (lam k : ℝ) (G : Measure ℝ≥0)
    {h : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
      (ENNReal.expNeg (∫⁻ x : ℝ≥0, 1 - (ENNReal.expNeg (h x) : ℝ≥0∞)
        ∂(altDirectingMeasure lam p.1 p.2)) : ℝ≥0∞)
      ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
        (Measure.infinitePi fun _ : ℕ ↦ G)) =
    coxShiftedLaplace lam k G h 0 :=
  (coxShiftedLaplace_zero_eq_lintegral_altDirectingMeasure lam k G hh).symm

/-- Point-process distributional equivalence (`Theorem \ref{mainthm}`): any directed Cox process
`ProbabilityTheory.IsCoxProcess P N Λ` on `ℝ≥0` whose directing intensity `Λ` has the law of the
alternating two-state intensity `altDirectingMeasure lam U V` (with i.i.d. `Exp(k)` on-sojourns `U`
and independent i.i.d. `G` off-sojourns `V`) has the exact same point-process distribution as the
renewal arrival process `TauCeti.Probability.renewalArrivalMeasure W` with i.i.d. inter-arrival
times `W_n ~ randomFailureLaw lam k G`. -/
theorem cox_alternating_eq_of_isCoxProcess {Ω Ω₀ Ω₁ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P₁ : Measure Ω₁}
    {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    {N Λ : Ω → Measure ℝ≥0} (hCox : IsCoxProcess P N Λ)
    {U V : ℕ → Ω₀ → ℝ≥0}
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P₀)
    (hU_law : ∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure k) P₀)
    (hV_meas : ∀ n, Measurable (V n)) (hV_indep : iIndepFun V P₀)
    (hV_law : ∀ n, HasLaw (V n) G P₀)
    (hUV : IndepFun (fun ω n ↦ U n ω) (fun ω n ↦ V n ω) P₀)
    (hΛ_law : P.map Λ = P₀.map (fun ω ↦ altDirectingMeasure lam (fun n ↦ U n ω) (fun n ↦ V n ω)))
    {W : ℕ → Ω₁ → ℝ≥0}
    (hW_meas : ∀ n, Measurable (W n)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ n, HasLaw (W n) (randomFailureLaw lam k G) P₁) :
    P.map N = P₁.map (TauCeti.Probability.renewalArrivalMeasure W) := by
  let _ := hCox.isProbabilityMeasure
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  let _ := isProbabilityMeasure_randomFailureLaw hlam hk G
  refine Measure.map_eq_of_laplaceFunctional_eq hCox.measurable_left.aemeasurable
    (TauCeti.Probability.measurable_renewalArrivalMeasure hW_meas).aemeasurable fun g hg ↦ ?_
  have hm_alt : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ altDirectingMeasure lam p.1 p.2 :=
    measurable_altDirectingMeasure lam (fun n ↦ (measurable_pi_apply n).comp measurable_fst)
      (fun n ↦ (measurable_pi_apply n).comp measurable_snd)
  have hcox_lhs : P.laplaceFunctional N g = coxShiftedLaplace lam k G g 0 := by
    rw [hCox.laplaceFunctional_eq hg]
    have hm_test : Measurable fun μ : Measure ℝ≥0 ↦
        (ENNReal.expNeg (∫⁻ x : ℝ≥0, 1 - (ENNReal.expNeg (g x) : ℝ≥0∞) ∂μ) : ℝ≥0∞) :=
      Measure.measurable_expNeg_lintegral (N := fun μ : Measure ℝ≥0 ↦ μ) measurable_id
        (f := fun x ↦ 1 - (ENNReal.expNeg (g x) : ℝ≥0∞)) (by fun_prop)
    rw [← lintegral_map hm_test hCox.measurable_right, hΛ_law,
      map_altDirectingMeasure_eq_canonical hU_meas hU_indep hU_law hV_meas hV_indep hV_law hUV,
      lintegral_map hm_test hm_alt]
    exact lintegral_altDirectingMeasure_expNeg lam k G hg
  have hren_rhs : P₁.laplaceFunctional (TauCeti.Probability.renewalArrivalMeasure W) g =
      renewalShiftedLaplace lam k G g 0 := by
    rw [Measure.laplaceFunctional_def,
      ← lintegral_map (Measure.measurable_expNeg_lintegral (N := fun ξ : Measure ℝ≥0 ↦ ξ)
        measurable_id hg) (TauCeti.Probability.measurable_renewalArrivalMeasure hW_meas),
      TauCeti.Probability.map_renewalArrivalMeasure_eq_infinitePi_map hW_meas hW_indep
        (fun n ↦ (hW_law n).identDistrib (hW_law 0)),
      (hW_law 0).map_eq,
      lintegral_map (Measure.measurable_expNeg_lintegral (N := fun ξ : Measure ℝ≥0 ↦ ξ)
        measurable_id hg) (TauCeti.Probability.measurable_renewalArrivalMeasure
          (fun n ↦ measurable_pi_apply n))]
    unfold renewalShiftedLaplace
    refine lintegral_congr fun w ↦ ?_
    simp only [zero_add, TauCeti.Probability.lintegral_renewalArrivalMeasure]
  rw [hcox_lhs, hren_rhs, coxShiftedLaplace_eq_renewalShiftedLaplace_zero hlam hk G hg]

/-- Bounded-horizon point-process distributional equivalence (`Theorem \ref{mainthm}` on `[0, T]`):
for every `T : ℝ≥0`, a directed Cox process
`IsCoxProcess P_T N_T (fun ω ↦ (Λ_full ω).restrict (Set.Iic T))` whose full directing intensity
`Λ_full` has the law of `altDirectingMeasure lam U V` has the exact same point-process distribution
on `ℝ≥0` as `(TauCeti.Probability.renewalArrivalMeasure W).restrict (Set.Iic T)`. -/
theorem cox_alternating_restrict_Iic_eq_renewalArrivalMeasure {Ω_T Ω₀ Ω₁ : Type*}
    [MeasurableSpace Ω_T] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {P_T : Measure Ω_T} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {P₁ : Measure Ω₁}
    {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (T : ℝ≥0) {N_T Λ_full : Ω_T → Measure ℝ≥0}
    (hΛ_full_meas : Measurable Λ_full)
    (hCox : IsCoxProcess P_T N_T (fun ω ↦ (Λ_full ω).restrict (Set.Iic T)))
    {U V : ℕ → Ω₀ → ℝ≥0}
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P₀)
    (hU_law : ∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure k) P₀)
    (hV_meas : ∀ n, Measurable (V n)) (hV_indep : iIndepFun V P₀)
    (hV_law : ∀ n, HasLaw (V n) G P₀)
    (hUV : IndepFun (fun ω n ↦ U n ω) (fun ω n ↦ V n ω) P₀)
    (hΛ_law : P_T.map Λ_full =
      P₀.map (fun ω ↦ altDirectingMeasure lam (fun n ↦ U n ω) (fun n ↦ V n ω)))
    {W : ℕ → Ω₁ → ℝ≥0}
    (hW_meas : ∀ n, Measurable (W n)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ n, HasLaw (W n) (randomFailureLaw lam k G) P₁) :
    P_T.map N_T =
      P₁.map (fun ω ↦ (TauCeti.Probability.renewalArrivalMeasure W ω).restrict (Set.Iic T)) := by
  let _ := hCox.isProbabilityMeasure
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  let _ := isProbabilityMeasure_randomFailureLaw hlam hk G
  have hres_ren_meas : Measurable fun ω ↦
      (TauCeti.Probability.renewalArrivalMeasure W ω).restrict (Set.Iic T) :=
    (Measure.measurable_restrict_const measurableSet_Iic).comp
      (TauCeti.Probability.measurable_renewalArrivalMeasure hW_meas)
  refine Measure.map_eq_of_laplaceFunctional_eq hCox.measurable_left.aemeasurable
    hres_ren_meas.aemeasurable fun g hg ↦ ?_
  let gT : ℝ≥0 → ℝ≥0∞ := (Set.Iic T).indicator g
  have hgT : Measurable gT := hg.indicator measurableSet_Iic
  have hm_alt : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ altDirectingMeasure lam p.1 p.2 :=
    measurable_altDirectingMeasure lam (fun n ↦ (measurable_pi_apply n).comp measurable_fst)
      (fun n ↦ (measurable_pi_apply n).comp measurable_snd)
  have hcox_lhs : P_T.laplaceFunctional N_T g = coxShiftedLaplace lam k G gT 0 := by
    rw [hCox.laplaceFunctional_eq hg]
    have hres_eq : ∀ ω : Ω_T,
        (∫⁻ x : ℝ≥0, 1 - (ENNReal.expNeg (g x) : ℝ≥0∞) ∂((Λ_full ω).restrict (Set.Iic T))) =
        ∫⁻ x : ℝ≥0, 1 - (ENNReal.expNeg (gT x) : ℝ≥0∞) ∂(Λ_full ω) := by
      intro ω
      rw [← lintegral_indicator measurableSet_Iic]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Set.Iic T <;> simp [gT, hx]
    simp_rw [hres_eq]
    have hm_test : Measurable fun μ : Measure ℝ≥0 ↦
        (ENNReal.expNeg (∫⁻ x : ℝ≥0, 1 - (ENNReal.expNeg (gT x) : ℝ≥0∞) ∂μ) : ℝ≥0∞) :=
      Measure.measurable_expNeg_lintegral (N := fun μ : Measure ℝ≥0 ↦ μ) measurable_id
        (f := fun x ↦ 1 - (ENNReal.expNeg (gT x) : ℝ≥0∞)) (by fun_prop)
    rw [← lintegral_map hm_test hΛ_full_meas, hΛ_law,
      map_altDirectingMeasure_eq_canonical hU_meas hU_indep hU_law hV_meas hV_indep hV_law hUV,
      lintegral_map hm_test hm_alt]
    exact lintegral_altDirectingMeasure_expNeg lam k G hgT
  have hren_rhs :
      P₁.laplaceFunctional
        (fun ω ↦ (TauCeti.Probability.renewalArrivalMeasure W ω).restrict (Set.Iic T)) g =
      renewalShiftedLaplace lam k G gT 0 := by
    rw [Measure.laplaceFunctional_def]
    have hres_eq : ∀ ω : Ω₁,
        (∫⁻ x : ℝ≥0, g x ∂((TauCeti.Probability.renewalArrivalMeasure W ω).restrict (Set.Iic T))) =
        ∫⁻ x : ℝ≥0, gT x ∂(TauCeti.Probability.renewalArrivalMeasure W ω) := by
      intro ω
      rw [← lintegral_indicator measurableSet_Iic]
    simp_rw [hres_eq]
    rw [← lintegral_map (Measure.measurable_expNeg_lintegral (N := fun ξ : Measure ℝ≥0 ↦ ξ)
        measurable_id hgT) (TauCeti.Probability.measurable_renewalArrivalMeasure hW_meas),
      TauCeti.Probability.map_renewalArrivalMeasure_eq_infinitePi_map hW_meas hW_indep
        (fun n ↦ (hW_law n).identDistrib (hW_law 0)),
      (hW_law 0).map_eq,
      lintegral_map (Measure.measurable_expNeg_lintegral (N := fun ξ : Measure ℝ≥0 ↦ ξ)
        measurable_id hgT) (TauCeti.Probability.measurable_renewalArrivalMeasure
          (fun n ↦ measurable_pi_apply n))]
    unfold renewalShiftedLaplace
    refine lintegral_congr fun w ↦ ?_
    simp only [zero_add, TauCeti.Probability.lintegral_renewalArrivalMeasure]
  rw [hcox_lhs, hren_rhs, coxShiftedLaplace_eq_renewalShiftedLaplace_zero hlam hk G hgT]

end PointProcessBridge

end Papers.arxiv_2409_18362

end

end
