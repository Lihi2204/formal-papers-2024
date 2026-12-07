module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.PdmpProcessMeas
public import Papers.arxiv_2406_12493.PoissonTightness

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.ProductMeasure
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.ProductMeasure

/-!
# Tail Probability Bounds for Unconditional PDMP Exponential Tightness

Single-coordinate two-point causality and exponential tail probability bounds for the coupled
PDMP (`arXiv:2406.12493v1`, Section 4):

1. **Single-coordinate two-point causality (`setPoissonCoord`, `pdmpJumpState_two_point_diam`)**:
   bounds the diameter of the $1$-D coordinate slice of inter-arrival times producing two closely
   spaced jump times.
2. **Good events and exponential tail bounds (`goodEvent1`, `goodEvent2`, `badEvent3T`,
   `goodEvent`, `poissonProductMeasure_goodEvent_compl_le`)**: Poisson Chernoff bounds for global
   flux growth and asymptotic modulus, together with single-coordinate Fubini disintegration for
   fixed-$N$ jump-gap separation, plus the pathwise consequences used for relative compactness in
   `PdmpTightness.lean`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Interval Uniformity

namespace Papers.arxiv_2406_12493

/-! ### 1. Single-Coordinate Two-Point Causality Lemma -/

section TwoPointCausality

/-- Single-coordinate update of a multi-channel exponential inter-arrival realization
`ω : PoissonOmega M` at channel `α` and jump index `j`. -/
@[expose]
def setPoissonCoord {M : ℕ} (ω : PoissonOmega M) (α : Fin M) (j : ℕ) (x : ℝ≥0) :
    PoissonOmega M :=
  Function.update ω α (Function.update (ω α) j x)

/-- Evaluating `setPoissonCoord ω α j x` at the updated channel `α`. -/
@[simp]
theorem setPoissonCoord_self {M : ℕ} (ω : PoissonOmega M) (α : Fin M) (j : ℕ) (x : ℝ≥0) :
    setPoissonCoord ω α j x α = Function.update (ω α) j x :=
  Function.update_self α _ ω

/-- Evaluating `setPoissonCoord ω α j x` at any channel `β ≠ α`. -/
@[simp]
theorem setPoissonCoord_of_ne {M : ℕ} (ω : PoissonOmega M) {α β : Fin M} (h : β ≠ α)
    (j : ℕ) (x : ℝ≥0) : setPoissonCoord ω α j x β = ω β :=
  Function.update_of_ne h _ ω

private lemma chanArrival_eq_sum {ω : PoissonChannelOmega} {n : ℕ} :
    chanArrival ω n = ∑ i ∈ Finset.range n, ω i := by
  induction n with
  | zero => simp [chanArrival_def]
  | succ n ih => rw [chanArrival_def, arrival_succ, Finset.sum_range_succ, ← ih]; rfl

private lemma chanArrival_setPoissonCoord_of_le {M : ℕ} (ω : PoissonOmega M) (α : Fin M)
    (j : ℕ) (x : ℝ≥0) {c : ℕ} (hc : c ≤ j) :
    chanArrival (setPoissonCoord ω α j x α) c = chanArrival (ω α) c := by
  rw [chanArrival_eq_sum, chanArrival_eq_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    simp [Function.update_of_ne (ne_of_lt ((Finset.mem_range.mp hi).trans_le hc))]

private lemma chanArrival_setPoissonCoord_succ {M : ℕ} (ω : PoissonOmega M) (α : Fin M)
    (j : ℕ) (x : ℝ≥0) :
    chanArrival (setPoissonCoord ω α j x α) (j + 1) = chanArrival (ω α) j + x := by
  rw [chanArrival_def, arrival_succ, ← chanArrival_setPoissonCoord_of_le ω α j x le_rfl]
  simp [chanArrival_def]

/-- **Single-coordinate two-point causality lemma**: if updating the $j$-th exponential
inter-arrival time of channel $\alpha$ from $x_1$ to $x_2 \ge x_1$ preserves the first $n$ jump
states up to step $n$ (where channel $\alpha$ has count $j$) and triggers jump $j + 1$ of
channel $\alpha$ at step $n + 1$ within time gap $\tau_{n+1} - \tau_n \le 2\delta$, then
$x_2 - x_1 \le 2 N K \delta$. -/
theorem pdmpJumpState_two_point_diam {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) (ω : PoissonOmega M) (α : Fin M) (j n : ℕ) {δ : ℝ}
    {x₁ x₂ : ℝ≥0} (h12 : x₁ ≤ x₂)
    (hg₁ : isGoodPoissonOmega (setPoissonCoord ω α j x₁))
    (hg₂ : isGoodPoissonOmega (setPoissonCoord ω α j x₂))
    (hc₁ : (pdmpJumpState sys N (setPoissonCoord ω α j x₁) n).count α = j)
    (hwin₂ : (pdmpJumpState sys N (setPoissonCoord ω α j x₂) (n + 1)).count α = j + 1)
    (ht₁ : (pdmpJumpState sys N (setPoissonCoord ω α j x₁) n).time ≠ ⊤)
    (ht₂ : (pdmpJumpState sys N (setPoissonCoord ω α j x₂) (n + 1)).time ≠ ⊤)
    {htn₂ : (pdmpJumpState sys N (setPoissonCoord ω α j x₂) n).time ≠ ⊤}
    (hgap₂ : ((pdmpJumpState sys N (setPoissonCoord ω α j x₂) (n + 1)).time.untop ht₂ : ℝ) -
      ((pdmpJumpState sys N (setPoissonCoord ω α j x₂) n).time.untop htn₂ : ℝ) ≤ 2 * δ) :
    (x₂ : ℝ) - (x₁ : ℝ) ≤ 2 * (N : ℝ) * sys.rateBound * δ := by
  let ω₁ := setPoissonCoord ω α j x₁; let ω₂ := setPoissonCoord ω α j x₂
  have hprefix : ∀ k ≤ n, pdmpJumpState sys N ω₁ k = pdmpJumpState sys N ω₂ k := by
    intro k; induction k with
    | zero => intro _; simp [ω₁, ω₂]
    | succ k ih =>
      intro hk_le; have hk_lt : k < n := hk_le
      have hst_eq := ih hk_lt.le; set st := pdmpJumpState sys N ω₁ k
      have hcount_le : st.count α ≤ j := hc₁ ▸ pdmpJumpState_count_mono sys N ω₁ hk_lt.le α
      have hst_ne : st.time ≠ ⊤ := fun htop ↦ ht₁
        (top_unique (htop ▸ pdmpJumpState_time_mono sys N ω₁ hk_lt.le))
      obtain ⟨τ₀, hτ₀⟩ := WithTop.ne_top_iff_exists.mp hst_ne
      have hstep1 := pdmpJumpState_succ sys N ω₁ k; have hstep2 := pdmpJumpState_succ sys N ω₂ k
      have hchan_congr : ∀ ω₁' ω₂' β,
          jumpThresh N ω₁' β (st.count β) = jumpThresh N ω₂' β (st.count β) →
          jumpWaitChan sys N ω₁' st β = jumpWaitChan sys N ω₂' st β := by
        intro ω₁' ω₂' β hth
        exact congrArg (fun th : ℝ≥0 ↦ by
          classical
          exact if ∃ s : ℝ≥0, th ≤ jumpCumulAlong sys N st β s
            then ((sInf {s : ℝ≥0 | th ≤ jumpCumulAlong sys N st β s} : ℝ≥0) : WithTop ℝ≥0)
            else ⊤) hth
      have hother : ∀ β : Fin M, β ≠ α →
          jumpWaitChan sys N ω₁ st β = jumpWaitChan sys N ω₂ st β := fun β hβ ↦
        hchan_congr ω₁ ω₂ β (by simp only [jumpThresh_def, ω₁, ω₂, setPoissonCoord_of_ne ω hβ])
      rcases lt_or_eq_of_le hcount_le with hlt_j | heq_j
      · have hwchan : jumpWaitChan sys N ω₁ st = jumpWaitChan sys N ω₂ st := by
          ext β; by_cases hβ : β = α
          · rw [hβ]; refine hchan_congr ω₁ ω₂ α ?_
            rw [jumpThresh_def, jumpThresh_def]; dsimp only [ω₁, ω₂]
            rw [chanArrival_setPoissonCoord_of_le ω α j x₁ hlt_j,
              chanArrival_setPoissonCoord_of_le ω α j x₂ hlt_j]
          · exact hother β hβ
        rw [hstep1, hstep2, ← hst_eq]
        cases hw1 : jumpWaitMin sys N ω₁ st using WithTop.recTopCoe with
        | top =>
          have hw2 : jumpWaitMin sys N ω₂ st = ⊤ := by
            rw [jumpWaitMin_def, ← hwchan]; exact hw1
          rw [pdmpJumpStep_of_waitMin_top sys N ω₁ hτ₀.symm hw1,
            pdmpJumpStep_of_waitMin_top sys N ω₂ hτ₀.symm hw2]
        | coe Δ =>
          have hw2 : jumpWaitMin sys N ω₂ st = (Δ : WithTop ℝ≥0) := by
            rw [jumpWaitMin_def, ← hwchan]; exact hw1
          rw [pdmpJumpStep_of_waitMin_coe sys N ω₁ hτ₀.symm hw1,
            pdmpJumpStep_of_waitMin_coe sys N ω₂ hτ₀.symm hw2, hwchan]
      · have hk1_ne : (pdmpJumpState sys N ω₁ (k + 1)).time ≠ ⊤ := fun htop ↦ ht₁
          (top_unique (htop ▸ pdmpJumpState_time_mono sys N ω₁ hk_le))
        have hw1_ne : jumpWaitMin sys N ω₁ st ≠ ⊤ := fun htop ↦ by
          rw [hstep1, pdmpJumpStep_of_waitMin_top sys N ω₁ hτ₀.symm htop] at hk1_ne
          exact hk1_ne rfl
        obtain ⟨Δ, hΔ⟩ := WithTop.ne_top_iff_exists.mp hw1_ne
        have hk1_count : (pdmpJumpState sys N ω₁ (k + 1)).count α = j := le_antisymm
          (hc₁ ▸ pdmpJumpState_count_mono sys N ω₁ hk_le α)
          (heq_j ▸ pdmpJumpState_count_mono sys N ω₁ (Nat.le_succ k) α)
        have hα_lose1 : jumpWaitChan sys N ω₁ st α ≠ (Δ : WithTop ℝ≥0) := fun hwin ↦ by
          have hstep_c : (pdmpJumpState sys N ω₁ (k + 1)).count α = st.count α + 1 := by
            rw [hstep1, pdmpJumpStep_of_waitMin_coe sys N ω₁ hτ₀.symm hΔ.symm]
            exact ite_eq_left_iff.mpr fun h ↦ (h hwin).elim
          omega
        have hα_gt1 : (Δ : WithTop ℝ≥0) < jumpWaitChan sys N ω₁ st α :=
          lt_of_le_of_ne (hΔ ▸ Finset.inf_le (Finset.mem_univ α)) (Ne.symm hα_lose1)
        have hα_le : jumpWaitChan sys N ω₁ st α ≤ jumpWaitChan sys N ω₂ st α := by
          by_contra! hlt
          cases hw2 : jumpWaitChan sys N ω₂ st α using WithTop.recTopCoe with
          | top => rw [hw2] at hlt; exact not_lt_of_ge le_top hlt
          | coe q =>
            have hq : (q : WithTop ℝ≥0) < jumpWaitChan sys N ω₁ st α := hw2 ▸ hlt
            have hth12 : jumpThresh N ω₁ α (st.count α) ≤ jumpThresh N ω₂ α (st.count α) := by
              rw [heq_j]; refine div_le_div_of_nonneg_right ?_ zero_le
              dsimp only [ω₁, ω₂]; rw [chanArrival_setPoissonCoord_succ,
                chanArrival_setPoissonCoord_succ]
              exact add_le_add_right h12 (chanArrival (ω α) j)
            exact not_lt_of_ge ((jumpWaitChan_le_coe_iff sys N ω₁ st α q).mpr
              (hth12.trans ((jumpWaitChan_le_coe_iff sys N ω₂ st α q).mp hw2.le))) hq
        have hα_gt2 := hα_gt1.trans_le hα_le
        obtain ⟨β₀, hβ₀⟩ := exists_min_chan_of_waitMin_coe sys N ω₁ st hΔ.symm
        have hwmin2 : jumpWaitMin sys N ω₂ st = (Δ : WithTop ℝ≥0) := le_antisymm
          (Finset.inf_le_of_le (Finset.mem_univ β₀)
            ((hother β₀ (fun h ↦ hα_lose1 (h ▸ hβ₀))).symm.trans hβ₀).le)
          (Finset.le_inf fun β _ ↦ by
            by_cases hβ : β = α
            · exact hβ ▸ hα_gt2.le
            · rw [← hother β hβ]; exact hΔ ▸ Finset.inf_le (Finset.mem_univ β))
        rw [hstep1, hstep2, ← hst_eq, pdmpJumpStep_of_waitMin_coe sys N ω₁ hτ₀.symm hΔ.symm,
          pdmpJumpStep_of_waitMin_coe sys N ω₂ hτ₀.symm hwmin2]
        ext γ
        · rfl
        · dsimp only; by_cases hγ : γ = α
          · rw [hγ, ite_eq_right_iff.mpr fun h ↦ (hα_lose1 h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hα_gt2.ne' h).elim]
          · rw [hother γ hγ]
        · rfl
        · rfl
  have hst_n := hprefix n le_rfl; set st := pdmpJumpState sys N ω₂ n
  have hst_lt := pdmpJumpState_time_strictMono_of_ne_top sys hN hg₂ ht₂
  let τ_n := (pdmpJumpState sys N ω₂ n).time.untop htn₂
  let τ_n1 := (pdmpJumpState sys N ω₂ (n + 1)).time.untop ht₂
  have hτ_lt : τ_n < τ_n1 := by
    rw [← WithTop.coe_lt_coe, WithTop.coe_untop, WithTop.coe_untop]; exact hst_lt
  let Δ := τ_n1 - τ_n
  have hτ_n_eq : st.time = (τ_n : WithTop ℝ≥0) := (WithTop.coe_untop _ htn₂).symm
  have hstep2 := pdmpJumpState_succ sys N ω₂ n
  have hw2_ne : jumpWaitMin sys N ω₂ st ≠ ⊤ := fun htop ↦
    ht₂ (by rw [hstep2.trans (pdmpJumpStep_of_waitMin_top sys N ω₂ hτ_n_eq htop)])
  obtain ⟨Δ', hΔ'⟩ := WithTop.ne_top_iff_exists.mp hw2_ne
  have hΔ_eq : Δ = Δ' := by
    have htime1 : (pdmpJumpState sys N ω₂ (n + 1)).time = ((τ_n + Δ' : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hstep2, pdmpJumpStep_of_waitMin_coe sys N ω₂ hτ_n_eq hΔ'.symm]
    dsimp only [Δ, τ_n1, τ_n]
    rw [WithTop.coe_inj.mp ((WithTop.coe_untop _ ht₂).trans htime1), add_tsub_cancel_left]
  have hcum_n1 : (pdmpJumpState sys N ω₂ (n + 1)).cumul α = jumpCumulAlong sys N st α Δ := by
    rw [hstep2, pdmpJumpStep_of_waitMin_coe sys N ω₂ hτ_n_eq hΔ'.symm, hΔ_eq]
  have harr2 := pdmpJumpState_arrival_le_mul_cumul sys hN hg₂ (n + 1) ht₂ α
  rw [hwin₂, hcum_n1] at harr2
  have harr1_lt := pdmpJumpState_mul_cumul_lt_arrival sys hN hg₁ n ht₁ α
  rw [hc₁, hst_n] at harr1_lt
  have hint_le : (∫ r in (0 : ℝ)..(Δ : ℝ), sys.rate α (jumpConc sys N st.count)
      (odeFlow sys (jumpConc sys N st.count) st.slow r.toNNReal)) ≤ sys.rateBound * (Δ : ℝ) := by
    have h1 := integral_rateAlong_sub_le sys (jumpConc sys N st.count) st.slow α
      (zero_le (a := Δ))
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, sub_zero] at h1
    exact h1
  have hint_nn :
      0 ≤ ∫ r in (0 : ℝ)..(Δ : ℝ), sys.rate α (jumpConc sys N st.count)
        (odeFlow sys (jumpConc sys N st.count) st.slow r.toNNReal) :=
    intervalIntegral.integral_nonneg Δ.coe_nonneg fun _ _ ↦ sys.rate_nonneg α _ _
  have hlow2 : (chanArrival (ω α) j : ℝ) + (x₂ : ℝ) ≤
      (N : ℝ) * (st.cumul α : ℝ) + (N : ℝ) * (sys.rateBound * (Δ : ℝ)) := by
    change chanArrival (ω₂ α) (j + 1) ≤ _ at harr2; rw [chanArrival_setPoissonCoord_succ] at harr2
    have h2' := NNReal.coe_le_coe.mpr harr2; rw [jumpCumulAlong_def] at h2'
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
      Real.coe_toNNReal _ hint_nn, mul_add] at h2'
    exact h2'.trans (add_le_add_right (mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg N)) _)
  have hup1 : (N : ℝ) * (st.cumul α : ℝ) < (chanArrival (ω α) j : ℝ) + (x₁ : ℝ) := by
    change _ < chanArrival (ω₁ α) (j + 1) at harr1_lt
    rw [chanArrival_setPoissonCoord_succ] at harr1_lt
    have h1' := NNReal.coe_lt_coe.mpr harr1_lt; rwa [NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_natCast] at h1'
  have hΔ_coe : (Δ : ℝ) ≤ 2 * δ := by
    dsimp only [Δ, τ_n1, τ_n]; rw [NNReal.coe_sub hτ_lt.le]; exact hgap₂
  have hNK_pos : 0 < (N : ℝ) * sys.rateBound := mul_pos (Nat.cast_pos.mpr hN) sys.rateBound_pos
  calc (x₂ : ℝ) - (x₁ : ℝ)
      = ((chanArrival (ω α) j : ℝ) + (x₂ : ℝ)) - ((chanArrival (ω α) j : ℝ) + (x₁ : ℝ)) := by ring
    _ ≤ ((N : ℝ) * (st.cumul α : ℝ) + (N : ℝ) * (sys.rateBound * (Δ : ℝ))) -
          ((N : ℝ) * (st.cumul α : ℝ)) := sub_le_sub hlow2 hup1.le
    _ = ((N : ℝ) * sys.rateBound) * (Δ : ℝ) := by ring
    _ ≤ ((N : ℝ) * sys.rateBound) * (2 * δ) := mul_le_mul_of_nonneg_left hΔ_coe hNK_pos.le
    _ = 2 * (N : ℝ) * sys.rateBound * δ := by ring

end TwoPointCausality

/-! ### 2. Good Events, Poisson Chernoff Bounds, and Single-Coordinate Fubini Bound -/

section TailBounds

private lemma poissonMeasure_ge_le_chernoff (r : ℝ≥0) {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) :
    ProbabilityTheory.poissonMeasure r {k : ℕ | a ≤ (k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-θ * a + (r : ℝ) * (Real.exp θ - 1))) := by
  have hsum : HasSum (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
      Real.exp (θ * (k : ℝ))) (Real.exp ((Real.exp θ - 1) * (r : ℝ))) := by
    have h1 := hasSum_pow_poissonMeasure r (Real.exp θ)
    have hfun : (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
        (Real.exp θ) ^ k) =
        fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
          Real.exp (θ * (k : ℝ)) := by
      funext k; rw [← Real.exp_nat_mul, mul_comm (k : ℝ) θ]
    rwa [← hfun]
  have hlint : ∫⁻ k, ENNReal.ofReal (Real.exp (θ * (k : ℝ))) ∂ProbabilityTheory.poissonMeasure r =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp θ - 1))) := by
    rw [lintegral_ofReal_poissonMeasure (fun k ↦ (Real.exp_pos _).le) r hsum, mul_comm]
  have hsub : {k : ℕ | a ≤ (k : ℝ)} ⊆
      {k : ℕ | ENNReal.ofReal (Real.exp (θ * a)) ≤ ENNReal.ofReal (Real.exp (θ * (k : ℝ)))} :=
    fun k hk ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hθ))
  have hmarkov : ENNReal.ofReal (Real.exp (θ * a)) *
      ProbabilityTheory.poissonMeasure r {k : ℕ | a ≤ (k : ℝ)} ≤
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp θ - 1))) := by
    calc ENNReal.ofReal (Real.exp (θ * a)) *
          ProbabilityTheory.poissonMeasure r {k : ℕ | a ≤ (k : ℝ)}
        ≤ ENNReal.ofReal (Real.exp (θ * a)) *
          ProbabilityTheory.poissonMeasure r
            {k : ℕ | ENNReal.ofReal (Real.exp (θ * a)) ≤ ENNReal.ofReal (Real.exp (θ * (k : ℝ)))} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ∫⁻ k, ENNReal.ofReal (Real.exp (θ * (k : ℝ))) ∂ProbabilityTheory.poissonMeasure r :=
          mul_meas_ge_le_lintegral₀ measurable_from_top.aemeasurable _
      _ = ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp θ - 1))) := hlint
  have hmul := mul_le_mul_of_nonneg_left hmarkov
    (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-θ * a)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -θ * a + θ * a = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hmul
  exact hmul

private lemma scaledPoissonPathOne_increment_ge_le {N : ℕ} (hN : 0 < N) {s t : ℝ≥0}
    (hst : s ≤ t) (a : ℝ) :
    poissonChannelMeasure {ω : PoissonChannelOmega |
        a ≤ scaledPoissonPathOne N ω t - scaledPoissonPathOne N ω s} ≤
      ProbabilityTheory.poissonMeasure ((N : ℝ≥0) * (t - s))
        {k : ℕ | (N : ℝ) * a ≤ (k : ℝ)} := by
  have hm_fun : Measurable (fun ω : PoissonChannelOmega ↦
      scaledPoissonPathOne N ω t - scaledPoissonPathOne N ω s) :=
    ((measurable_monotoneCadlagHalfLine_eval t).comp (measurable_scaledPoissonPathOne N)).sub
      ((measurable_monotoneCadlagHalfLine_eval s).comp (measurable_scaledPoissonPathOne N))
  have hm_inc : Measurable (fun ω : PoissonChannelOmega ↦
      unitPoissonPath ω ((N : ℝ≥0) * t) - unitPoissonPath ω ((N : ℝ≥0) * s)) :=
    ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath).sub
      ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath)
  have hm_mul : Measurable (fun x : ℝ ↦ (N : ℝ)⁻¹ * x) := measurable_const_mul _
  have hcomp : (fun ω : PoissonChannelOmega ↦
      scaledPoissonPathOne N ω t - scaledPoissonPathOne N ω s) =
      (fun x : ℝ ↦ (N : ℝ)⁻¹ * x) ∘ (fun ω : PoissonChannelOmega ↦
        unitPoissonPath ω ((N : ℝ≥0) * t) - unitPoissonPath ω ((N : ℝ≥0) * s)) := by
    funext ω; simp only [Function.comp_apply, scaledPoissonPathOne_apply_of_pos hN, mul_sub]
  have hmap : poissonChannelMeasure.map (fun ω ↦
      scaledPoissonPathOne N ω t - scaledPoissonPathOne N ω s) =
      (ProbabilityTheory.poissonMeasure ((N : ℝ≥0) * (t - s))).map
        (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ)) := by
    rw [hcomp, ← Measure.map_map hm_mul hm_inc,
      (hasLaw_unitPoissonPath_sub (mul_le_mul_of_nonneg_left hst zero_le)).map_eq, ← mul_tsub,
      Measure.map_map hm_mul measurable_from_top]; rfl
  have heq : {ω : PoissonChannelOmega |
      a ≤ scaledPoissonPathOne N ω t - scaledPoissonPathOne N ω s} =
      (fun ω ↦ scaledPoissonPathOne N ω t - scaledPoissonPathOne N ω s) ⁻¹' Set.Ici a := rfl
  have hm_cast : Measurable (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ)) :=
    hm_mul.comp measurable_from_top
  rw [heq, ← Measure.map_apply hm_fun measurableSet_Ici, hmap,
    Measure.map_apply hm_cast measurableSet_Ici]
  refine measure_mono fun k hk ↦ ?_
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq] at hk ⊢
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [inv_mul_eq_div, le_div_iff₀' hN_pos] at hk
  linarith

private lemma poissonProductMeasure_coord_disintegrate {M : ℕ} (α : Fin M) (j : ℕ)
    {E : Set (PoissonOmega M)} (hE : MeasurableSet E)
    {C : ℝ≥0∞} (hslice : ∀ ω : PoissonOmega M,
      ((ProbabilityTheory.expMeasure 1).map Real.toNNReal)
        {x : ℝ≥0 | setPoissonCoord ω α j x ∈ E} ≤ C) :
    poissonProductMeasure M E ≤ C := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let μ₀ : Measure ℝ≥0 := (ProbabilityTheory.expMeasure 1).map Real.toNNReal
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff continuous_real_toNNReal.measurable.aemeasurable).mpr
      this
  let e_chan : Option {b : Fin M // b ≠ α} ≃ Fin M := Equiv.optionSubtypeNe α
  let e_nat : Option {k : ℕ // k ≠ j} ≃ ℕ := Equiv.optionSubtypeNe j
  let Φ₁ : (PoissonChannelOmega × ({b : Fin M // b ≠ α} → PoissonChannelOmega)) →
      PoissonOmega M := fun p β ↦
    match e_chan.symm β with
    | none => p.1
    | some b => p.2 b
  let Φ₂ : (ℝ≥0 × ({k : ℕ // k ≠ j} → ℝ≥0)) → PoissonChannelOmega := fun q k ↦
    match e_nat.symm k with
    | none => q.1
    | some k' => q.2 k'
  have hm₁ : Measurable Φ₁ := by
    rw [measurable_pi_iff]; intro β
    cases hβ : e_chan.symm β with
    | none => simp only [Φ₁, hβ]; exact measurable_fst
    | some b => simp only [Φ₁, hβ]; exact (measurable_pi_apply b).comp measurable_snd
  have hm₂ : Measurable Φ₂ := by
    rw [measurable_pi_iff]; intro k
    cases hk : e_nat.symm k with
    | none => simp only [Φ₂, hk]; exact measurable_fst
    | some k' => simp only [Φ₂, hk]; exact (measurable_pi_apply k').comp measurable_snd
  have hmap₁ : ((poissonChannelMeasure).prod
      (Measure.pi fun _ : {b : Fin M // b ≠ α} ↦ poissonChannelMeasure)).map Φ₁ =
      poissonProductMeasure M := by
    rw [poissonProductMeasure_def]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hm₁ (MeasurableSet.univ_pi hs)]
    have hpre : Φ₁ ⁻¹' Set.univ.pi s =
        s α ×ˢ Set.univ.pi (fun b : {b : Fin M // b ≠ α} ↦ s b.1) := by
      ext ⟨η, ψ⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h
        refine ⟨?_, fun b ↦ ?_⟩
        · simpa [Φ₁, e_chan, Equiv.optionSubtypeNe_symm_self] using h α
        · have hb := h b.1
          dsimp only [Φ₁, e_chan] at hb
          rw [Equiv.optionSubtypeNe_symm_apply] at hb
          simpa [b.2] using hb
      · rintro ⟨hα, hoth⟩ β
        dsimp only [Φ₁, e_chan]
        rw [Equiv.optionSubtypeNe_symm_apply]
        split_ifs with hβ
        · exact hβ ▸ hα
        · exact hoth ⟨β, hβ⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    have hprod : ∏ β : Fin M, poissonChannelMeasure (s β) =
        ∏ o : Option {b : Fin M // b ≠ α}, poissonChannelMeasure (s (e_chan o)) :=
      (Fintype.prod_equiv e_chan _ _ fun _ ↦ rfl).symm
    rw [hprod, Fintype.prod_option]
    rfl
  have hmap₂ : (μ₀.prod (Measure.infinitePi fun _ : {k : ℕ // k ≠ j} ↦ μ₀)).map Φ₂ =
      poissonChannelMeasure := by
    have hinf_none := TauCeti.MeasureTheory.Measure.infinitePi_map_none_some
      (fun _ : Option {k : ℕ // k ≠ j} ↦ μ₀)
    let f_split : (Option {k : ℕ // k ≠ j} → ℝ≥0) → ℝ≥0 × ({k : ℕ // k ≠ j} → ℝ≥0) :=
      fun x ↦ (x none, fun i ↦ x (some i))
    have hf_meas : Measurable f_split :=
      (measurable_pi_apply none).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
    let e_to_opt : (Option {k : ℕ // k ≠ j} → ℝ≥0) → PoissonChannelOmega :=
      ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ≥0) e_nat)
    have hcomp2 : Φ₂ ∘ f_split = e_to_opt := by
      funext x k
      change Φ₂ (x none, fun i ↦ x (some i)) k = Equiv.piCongrLeft (fun _ ↦ ℝ≥0) e_nat x k
      rw [Equiv.piCongrLeft_apply]
      dsimp only [Φ₂]
      simp only [eqRec_eq_cast, cast_eq]
      cases e_nat.symm k <;> rfl
    calc (μ₀.prod (Measure.infinitePi fun _ : {k : ℕ // k ≠ j} ↦ μ₀)).map Φ₂
        = ((Measure.infinitePi fun _ : Option {k : ℕ // k ≠ j} ↦ μ₀).map f_split).map Φ₂ := by
          rw [hinf_none]
      _ = (Measure.infinitePi fun _ : Option {k : ℕ // k ≠ j} ↦ μ₀).map (Φ₂ ∘ f_split) :=
          Measure.map_map hm₂ hf_meas
      _ = (Measure.infinitePi fun _ : Option {k : ℕ // k ≠ j} ↦ μ₀).map e_to_opt := by
          rw [hcomp2]
      _ = poissonChannelMeasure := by
          rw [poissonChannelMeasure_def]
          exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ μ₀) e_nat
  have hprod_eq : poissonProductMeasure M =
      (μ₀.prod ((Measure.infinitePi fun _ : {k : ℕ // k ≠ j} ↦ μ₀).prod
        (Measure.pi fun _ : {b : Fin M // b ≠ α} ↦ poissonChannelMeasure))).map
        (fun t ↦ Φ₁ (Φ₂ (t.1, t.2.1), t.2.2)) := by
    let ν_rest := Measure.infinitePi fun _ : {k : ℕ // k ≠ j} ↦ μ₀
    let ν_chan := Measure.pi fun _ : {b : Fin M // b ≠ α} ↦ poissonChannelMeasure
    have hassoc : (μ₀.prod (ν_rest.prod ν_chan)).map
        (⇑(MeasurableEquiv.prodAssoc :
          (ℝ≥0 × ({k : ℕ // k ≠ j} → ℝ≥0)) × ({b : Fin M // b ≠ α} →
            PoissonChannelOmega) ≃ᵐ _).symm) =
        (μ₀.prod ν_rest).prod ν_chan := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      have hm_assoc : Measurable (⇑(MeasurableEquiv.prodAssoc :
          (ℝ≥0 × ({k : ℕ // k ≠ j} → ℝ≥0)) ×
            ({b : Fin M // b ≠ α} → PoissonChannelOmega) ≃ᵐ _).symm) :=
        MeasurableEquiv.prodAssoc.symm.measurable
      rw [Measure.map_apply hm_assoc (hs.prod ht),
        Measure.prod_apply (hm_assoc (hs.prod ht)), Measure.prod_apply hs]
      have hint_eq : (fun x : ℝ≥0 ↦ (ν_rest.prod ν_chan) (Prod.mk x ⁻¹'
          (⇑(MeasurableEquiv.prodAssoc :
            (ℝ≥0 × ({k : ℕ // k ≠ j} → ℝ≥0)) ×
              ({b : Fin M // b ≠ α} → PoissonChannelOmega) ≃ᵐ _).symm ⁻¹' (s ×ˢ t)))) =
          fun x ↦ ν_rest (Prod.mk x ⁻¹' s) * ν_chan t := by
        funext x
        have hpre_x : Prod.mk x ⁻¹'
            (⇑(MeasurableEquiv.prodAssoc :
              (ℝ≥0 × ({k : ℕ // k ≠ j} → ℝ≥0)) ×
                ({b : Fin M // b ≠ α} → PoissonChannelOmega) ≃ᵐ _).symm ⁻¹' (s ×ˢ t)) =
            (Prod.mk x ⁻¹' s) ×ˢ t := by
          ext q; rfl
        rw [hpre_x, Measure.prod_prod]
      simp_rw [hint_eq, lintegral_mul_const _ (measurable_measure_prodMk_left hs)]
    have hm_left : Measurable (Prod.map Φ₂ (id : ({b : Fin M // b ≠ α} → PoissonChannelOmega) →
      _)) :=
      hm₂.prodMap measurable_id
    calc poissonProductMeasure M
        = (poissonChannelMeasure.prod ν_chan).map Φ₁ := hmap₁.symm
      _ = (((μ₀.prod ν_rest).map Φ₂).prod (ν_chan.map id)).map Φ₁ := by
          rw [hmap₂, Measure.map_id]
      _ = (((μ₀.prod ν_rest).prod ν_chan).map (Prod.map Φ₂ id)).map Φ₁ := by
          rw [Measure.map_prod_map _ _ hm₂ measurable_id]
      _ = (((μ₀.prod (ν_rest.prod ν_chan)).map
            (⇑(MeasurableEquiv.prodAssoc :
              (ℝ≥0 × ({k : ℕ // k ≠ j} → ℝ≥0)) ×
                ({b : Fin M // b ≠ α} → PoissonChannelOmega) ≃ᵐ _).symm)).map
            (Prod.map Φ₂ id)).map Φ₁ := by
          rw [hassoc]
      _ = (μ₀.prod (ν_rest.prod ν_chan)).map
            (fun t ↦ Φ₁ (Φ₂ (t.1, t.2.1), t.2.2)) := by
          rw [Measure.map_map hm_left MeasurableEquiv.prodAssoc.symm.measurable,
            Measure.map_map hm₁ (hm_left.comp MeasurableEquiv.prodAssoc.symm.measurable)]
          rfl
  have hΦ : ∀ (x : ℝ≥0) (η : {k : ℕ // k ≠ j} → ℝ≥0)
      (ψ : {b : Fin M // b ≠ α} → PoissonChannelOmega),
      Φ₁ (Φ₂ (x, η), ψ) = setPoissonCoord (Φ₁ (Φ₂ (0, η), ψ)) α j x := by
    intro x η ψ; ext β k
    by_cases hβ : β = α
    · subst hβ
      have hev : ∀ y : ℝ≥0, Φ₁ (Φ₂ (y, η), ψ) β k =
          if h : k = j then y else η ⟨k, h⟩ := fun y ↦ by
        dsimp only [Φ₁]; rw [Equiv.optionSubtypeNe_symm_self]
        dsimp only [Φ₂]; rw [Equiv.optionSubtypeNe_symm_apply]
        split_ifs <;> rfl
      rw [hev x, setPoissonCoord_self]
      by_cases hk : k = j
      · subst hk; simp [Function.update_self]
      · simp [hev 0, hk]
    · have h1 : Φ₁ (Φ₂ (x, η), ψ) β k = ψ ⟨β, hβ⟩ k := by
        dsimp only [Φ₁]; rw [Equiv.optionSubtypeNe_symm_apply]; simp [hβ]
      have h0 : Φ₁ (Φ₂ (0, η), ψ) β k = ψ ⟨β, hβ⟩ k := by
        dsimp only [Φ₁]; rw [Equiv.optionSubtypeNe_symm_apply]; simp [hβ]
      rw [setPoissonCoord_of_ne _ hβ, h1, h0]
  let ν_rest := Measure.infinitePi fun _ : {k : ℕ // k ≠ j} ↦ μ₀
  let ν_chan := Measure.pi fun _ : {b : Fin M // b ≠ α} ↦ poissonChannelMeasure
  let Φ : (ℝ≥0 × (({k : ℕ // k ≠ j} → ℝ≥0) × ({b : Fin M // b ≠ α} → PoissonChannelOmega))) →
      PoissonOmega M := fun t ↦ Φ₁ (Φ₂ (t.1, t.2.1), t.2.2)
  have hm_Φ : Measurable Φ :=
    hm₁.comp ((hm₂.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  rw [hprod_eq, Measure.map_apply hm_Φ hE, Measure.prod_apply_symm (hm_Φ hE)]
  calc ∫⁻ p : ({k : ℕ // k ≠ j} → ℝ≥0) × ({b : Fin M // b ≠ α} → PoissonChannelOmega),
        μ₀ ((fun x : ℝ≥0 ↦ (x, p)) ⁻¹' (Φ ⁻¹' E)) ∂(ν_rest.prod ν_chan)
      ≤ ∫⁻ _ : ({k : ℕ // k ≠ j} → ℝ≥0) × ({b : Fin M // b ≠ α} → PoissonChannelOmega),
          C ∂(ν_rest.prod ν_chan) := by
        refine lintegral_mono fun p ↦ ?_
        have hpre : (fun x : ℝ≥0 ↦ (x, p)) ⁻¹' (Φ ⁻¹' E) =
            {x : ℝ≥0 | setPoissonCoord (Φ₁ (Φ₂ (0, p.1), p.2)) α j x ∈ E} := by
          ext x
          change Φ₁ (Φ₂ (x, p.1), p.2) ∈ E ↔ _
          rw [hΦ x p.1 p.2]; rfl
        rw [hpre]; exact hslice (Φ₁ (Φ₂ (0, p.1), p.2))
    _ = C * (ν_rest.prod ν_chan) Set.univ := lintegral_const C
    _ = C := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]

private lemma expMeasure_toNNReal_Icc_le {a D : ℝ} (hD : 0 ≤ D) :
    ((ProbabilityTheory.expMeasure 1).map Real.toNNReal)
      {x : ℝ≥0 | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + D} ≤ ENNReal.ofReal D := by
  have hm : MeasurableSet {x : ℝ≥0 | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + D} :=
    (measurableSet_le measurable_const measurable_coe_nnreal_real).inter
      (measurableSet_le measurable_coe_nnreal_real measurable_const)
  rw [Measure.map_apply continuous_real_toNNReal.measurable hm]
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hnull0 : ProbabilityTheory.expMeasure 1 {r : ℝ | r ≤ 0} = 0 := by
    have hpos := ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)
    convert hpos using 2; ext r; simp
  rcases le_or_gt (a + D) 0 with had | had
  · have hsub : Real.toNNReal ⁻¹' {x : ℝ≥0 | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + D} ⊆
        {r : ℝ | r ≤ 0} := fun r hr ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr ⊢
      by_contra! hr_pos
      rw [Real.coe_toNNReal r hr_pos.le] at hr
      linarith
    exact (measure_mono hsub).trans (hnull0.le.trans zero_le)
  · rcases lt_or_ge a 0 with ha | ha
    · have hsub : Real.toNNReal ⁻¹' {x : ℝ≥0 | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + D} ⊆
          Set.Iic (a + D) := fun r hr ↦ by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr
        exact (Real.le_coe_toNNReal r).trans hr.2
      have hc : Set.Iic (a + D) = (Set.Ioi (a + D))ᶜ := by ext r; simp
      refine (measure_mono hsub).trans ?_
      rw [hc, prob_compl_eq_one_sub measurableSet_Ioi,
        TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one (a + D),
        ite_eq_left_iff.mpr fun h ↦ (h had.le).elim, one_mul, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [Real.add_one_le_exp (-(a + D))]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let b : ℝ := max 0 (a - (ε : ℝ))
      have hb0 : 0 ≤ b := le_max_left _ _
      have hb_le : b ≤ a + D := max_le had.le (by linarith [NNReal.coe_nonneg ε])
      have hsub : Real.toNNReal ⁻¹' {x : ℝ≥0 | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + D} ⊆
          {r : ℝ | r ≤ 0} ∪ (Set.Ioi b \ Set.Ioi (a + D)) := by
        intro r hr
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, Set.mem_Ioi,
          not_lt] at hr ⊢
        rcases le_or_gt r 0 with hr0 | hr_pos
        · exact Or.inl hr0
        · refine Or.inr ⟨?_, ?_⟩
          · rw [Real.coe_toNNReal r hr_pos.le] at hr
            exact max_lt hr_pos (by linarith [NNReal.coe_pos.mpr hε])
          · exact (Real.coe_toNNReal r hr_pos.le ▸ hr).2
      have hdiff : ProbabilityTheory.expMeasure 1 (Set.Ioi b \ Set.Ioi (a + D)) =
          ENNReal.ofReal (Real.exp (-b) - Real.exp (-(a + D))) := by
        rw [measure_sdiff (Set.Ioi_subset_Ioi hb_le) measurableSet_Ioi.nullMeasurableSet
          (measure_ne_top _ _),
          TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one b,
          TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one (a + D),
          ite_eq_left_iff.mpr fun h ↦ (h hb0).elim,
          ite_eq_left_iff.mpr fun h ↦ (h had.le).elim, one_mul, one_mul,
          ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      calc ProbabilityTheory.expMeasure 1
            (Real.toNNReal ⁻¹' {x : ℝ≥0 | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + D})
          ≤ ProbabilityTheory.expMeasure 1 ({r : ℝ | r ≤ 0} ∪ (Set.Ioi b \ Set.Ioi (a + D))) :=
            measure_mono hsub
        _ ≤ ProbabilityTheory.expMeasure 1 {r : ℝ | r ≤ 0} +
              ProbabilityTheory.expMeasure 1 (Set.Ioi b \ Set.Ioi (a + D)) :=
            measure_union_le _ _
        _ = ENNReal.ofReal (Real.exp (-b) - Real.exp (-(a + D))) := by
            rw [hnull0, zero_add, hdiff]
        _ ≤ ENNReal.ofReal (D + (ε : ℝ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp1 : 1 - ((a + D) - b) ≤ Real.exp (-((a + D) - b)) := by
              linarith [Real.add_one_le_exp (-((a + D) - b))]
            have hmv : Real.exp (-b) - Real.exp (-(a + D)) =
                Real.exp (-b) * (1 - Real.exp (-((a + D) - b))) := by
              rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
            have hle1 : Real.exp (-b) * (1 - Real.exp (-((a + D) - b))) ≤
                1 * ((a + D) - b) :=
              mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb0)) (by linarith)
                (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hb_le))))
                zero_le_one
            have hle2 : (a + D) - b ≤ D + (ε : ℝ) := by
              have : a - (ε : ℝ) ≤ b := le_max_right _ _
              linarith
            linarith
        _ = ENNReal.ofReal D + ↑ε := by
            rw [ENNReal.ofReal_add hD (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

private lemma tsum_half_pow_succ :
    ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have hterm : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [pow_succ, mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma half_pow_eq_exp (n : ℕ) :
    (1 / 2 : ℝ) ^ n = Real.exp (-(n : ℝ) * Real.log 2) := by
  rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div], ← Real.exp_nat_mul]
  congr 1; ring

private lemma poissonProductMeasure_eval_preimage {M : ℕ} (α : Fin M)
    {A : Set PoissonChannelOmega} (hA : MeasurableSet A) :
    poissonProductMeasure M (Function.eval α ⁻¹' A) = poissonChannelMeasure A := by
  rw [poissonProductMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin M ↦ poissonChannelMeasure)
    α).measure_preimage hA.nullMeasurableSet

/-- Global flux growth upper bound $R_T$ for the good event $G_1$. -/
def fluxGrowthBound {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (T : ℕ) : ℝ :=
  sys.rateBound * ((T : ℝ) + 1) * (Real.exp 1 - 1) + L +
    Real.log (4 * (max M 1 : ℝ)) + ((T : ℝ) + 1) * Real.log 2

/-- Positivity of `fluxGrowthBound` for $L > 0$. -/
theorem fluxGrowthBound_pos {M d m : ℕ} (sys : PdmpSystem M d m) {L : ℝ} (hL : 0 < L) (T : ℕ) :
    0 < fluxGrowthBound sys L T := by
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have h1 : 0 < sys.rateBound * ((T : ℝ) + 1) * (Real.exp 1 - 1) :=
    mul_pos (mul_pos sys.rateBound_pos (by positivity)) he
  have hM1 : (1 : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast le_max_right M 1
  have hlogM : 0 ≤ Real.log (4 * (max M 1 : ℝ)) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ ((T : ℝ) + 1) * Real.log 2 :=
    mul_nonneg (by positivity) (Real.log_nonneg one_le_two)
  dsimp only [fluxGrowthBound]
  linarith

/-- Modulus grid spacing $\delta_2(k)$ for the good event $G_2$. -/
def modStep {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (k : ℕ) : ℝ :=
  1 / (2 * sys.rateBound * (Real.exp ((2 * L + 2) * ((k : ℝ) + 1)) - 1))

/-- Positivity of `modStep` for $L > 0$. -/
theorem modStep_pos {M d m : ℕ} (sys : PdmpSystem M d m) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    0 < modStep sys L k := by
  have hθ : 0 < (2 * L + 2) * ((k : ℝ) + 1) := by positivity
  have he : 0 < Real.exp ((2 * L + 2) * ((k : ℝ) + 1)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hθ)
  dsimp only [modStep]
  have hK := sys.rateBound_pos
  positivity

/-- Number of grid cells $Q(T, k)$ covering $[0, T + 1]$ at step size `modStep`. -/
def modGridSize {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (T k : ℕ) : ℕ :=
  Nat.ceil (((T : ℝ) + 1) / modStep sys L k) + 1

/-- Threshold $N_0(T, k) \ge 1$ above which the asymptotic modulus event $G_2$ is enforced. -/
def modThreshold {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (T k : ℕ) : ℕ :=
  Nat.ceil (Real.log (4 * (max M 1 : ℝ) * (modGridSize sys L T k : ℝ) *
    (2 : ℝ) ^ (T + 1) * (2 : ℝ) ^ (k + 1)) / (L + 1)) + 1

@[simp]
theorem fluxGrowthBound_withInit {M d m : ℕ} (sys : PdmpSystem M d m) (x₀ : Fin d → ℝ)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (u₀ : Fin m → ℝ) (L : ℝ) (T : ℕ) :
    fluxGrowthBound (sys.withInit x₀ hx₀ u₀) L T = fluxGrowthBound sys L T := by
  dsimp only [fluxGrowthBound]
  simp only [PdmpSystem.withInit_rateBound]

@[simp]
theorem modStep_withInit {M d m : ℕ} (sys : PdmpSystem M d m) (x₀ : Fin d → ℝ)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (u₀ : Fin m → ℝ) (L : ℝ) (k : ℕ) :
    modStep (sys.withInit x₀ hx₀ u₀) L k = modStep sys L k := by
  dsimp only [modStep]
  simp only [PdmpSystem.withInit_rateBound]

@[simp]
theorem modGridSize_withInit {M d m : ℕ} (sys : PdmpSystem M d m) (x₀ : Fin d → ℝ)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (u₀ : Fin m → ℝ) (L : ℝ) (T k : ℕ) :
    modGridSize (sys.withInit x₀ hx₀ u₀) L T k = modGridSize sys L T k := by
  let _ := sys.rateBound
  dsimp only [modGridSize]
  rw [modStep_withInit]

@[simp]
theorem modThreshold_withInit {M d m : ℕ} (sys : PdmpSystem M d m) (x₀ : Fin d → ℝ)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (u₀ : Fin m → ℝ) (L : ℝ) (T k : ℕ) :
    modThreshold (sys.withInit x₀ hx₀ u₀) L T k = modThreshold sys L T k := by
  let _ := sys.rateBound
  dsimp only [modThreshold]
  rw [modGridSize_withInit]

/-- Per-channel jump count cap $J(N, T)$ on $[0, T + 1]$ under $G_1$. -/
def jumpCountCap {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (N T : ℕ) : ℕ :=
  Nat.floor ((N : ℝ) * fluxGrowthBound sys L T) + 1

/-- Total jump step cap $n_{\max}(N, T) = M \cdot J(N, T)$ on $[0, T + 1]$ under $G_1$. -/
def jumpStepCap {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (N T : ℕ) : ℕ :=
  M * jumpCountCap sys L N T

/-- Minimum inter-jump gap half-radius $\eta(N, T) > 0$ for the separation event $G_3$. -/
def jumpGapRadius {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (N T : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (T + 1) * Real.exp (-(N : ℝ) * L) /
    (((jumpStepCap sys L N T + 1 : ℕ) : ℝ) * (max M 1 : ℝ) *
      ((jumpCountCap sys L N T + 1 : ℕ) : ℝ) * (2 * (N : ℝ) * sys.rateBound))

/-- Positivity of `jumpGapRadius` for $N \ge 1$. -/
theorem jumpGapRadius_pos {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (T : ℕ) : 0 < jumpGapRadius sys L N T := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM1 : (0 : ℝ) < (max M 1 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
  have hK := sys.rateBound_pos
  dsimp only [jumpGapRadius]
  positivity

/-- Good event $G_1(N)$: global upper bound on every scaled Poisson channel at $K(T + 1)$. -/
def goodEvent1 {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (N : ℕ) : Set (PoissonOmega M) :=
  ⋂ (T : ℕ) (α : Fin M),
    {ω | scaledPoissonPathOne N (ω α) (Real.toNNReal (sys.rateBound * ((T : ℝ) + 1))) ≤
      fluxGrowthBound sys L T}

/-- Good event $G_2(N)$: asymptotic uniform modulus bound across all scales $(T, k)$ with
$N \ge N_0(T, k)$. -/
def goodEvent2 {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (N : ℕ) : Set (PoissonOmega M) :=
  ⋂ (T : ℕ) (k : ℕ) (_ : modThreshold sys L T k ≤ N) (α : Fin M)
    (j : Fin (modGridSize sys L T k)),
    {ω | scaledPoissonPathOne N (ω α)
        (Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * modStep sys L k)) -
      scaledPoissonPathOne N (ω α)
        (Real.toNNReal ((j.1 : ℝ) * sys.rateBound * modStep sys L k)) <
      1 / ((k : ℝ) + 1)}

private def badPiece3 {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (N T : ℕ)
    (n : Fin (jumpStepCap sys L N T + 1)) (α : Fin M)
    (j : Fin (jumpCountCap sys L N T + 1)) : Set (PoissonOmega M) :=
  {ω | isGoodPoissonOmega ω ∧
    (pdmpJumpState sys N ω n.1).count α = j.1 ∧
    (pdmpJumpState sys N ω (n.1 + 1)).count α = j.1 + 1 ∧
    (pdmpJumpState sys N ω n.1).time ≠ ⊤ ∧
    (pdmpJumpState sys N ω (n.1 + 1)).time ≠ ⊤ ∧
    (((pdmpJumpState sys N ω (n.1 + 1)).time.untopD 0 : ℝ≥0) : ℝ) -
      (((pdmpJumpState sys N ω n.1).time.untopD 0 : ℝ≥0) : ℝ) ≤
      2 * jumpGapRadius sys L N T}

/-- Bad event $B_3(N, T)$: some jump pair up to step $n_{\max}(N, T)$ occurs within gap
$2 \eta(N, T)$. -/
def badEvent3T {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (N T : ℕ) : Set (PoissonOmega M) :=
  ⋃ (n : Fin (jumpStepCap sys L N T + 1)) (α : Fin M)
    (j : Fin (jumpCountCap sys L N T + 1)), badPiece3 sys L N T n α j

/-- Combined good event $G(N)$ on `PoissonOmega M`. -/
def goodEvent {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (N : ℕ) : Set (PoissonOmega M) :=
  {ω | isGoodPoissonOmega ω} ∩ goodEvent1 sys L N ∩ goodEvent2 sys L N ∩
    (⋃ T : ℕ, badEvent3T sys L N T)ᶜ

private lemma poissonProductMeasure_goodEvent1_compl_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (L : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    poissonProductMeasure M (goodEvent1 sys L N)ᶜ ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := by
  have hN_pos : 0 < N := hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM_le : (M : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast le_max_left M 1
  have hM1_ge1 : (1 : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast le_max_right M 1
  have hM1_pos : (0 : ℝ) < (max M 1 : ℝ) := by linarith
  have hcompl : (goodEvent1 sys L N)ᶜ = ⋃ (T : ℕ) (α : Fin M),
      {ω : PoissonOmega M | fluxGrowthBound sys L T <
        scaledPoissonPathOne N (ω α) (Real.toNNReal (sys.rateBound * ((T : ℝ) + 1)))} := by
    ext ω; simp only [goodEvent1, mem_compl_iff, mem_iInter, mem_iUnion, mem_ofPred_eq,
      not_forall, not_le]
  rw [hcompl]
  have hterm : ∀ (T : ℕ) (α : Fin M),
      poissonProductMeasure M {ω : PoissonOmega M | fluxGrowthBound sys L T <
        scaledPoissonPathOne N (ω α) (Real.toNNReal (sys.rateBound * ((T : ℝ) + 1)))} ≤
      ENNReal.ofReal ((1 / (4 * (max M 1 : ℝ))) * (1 / 2 : ℝ) ^ (T + 1) *
        Real.exp (-(N : ℝ) * L)) := fun T α ↦ by
    let r : ℝ≥0 := Real.toNNReal (sys.rateBound * ((T : ℝ) + 1))
    let A : Set PoissonChannelOmega :=
      {η | fluxGrowthBound sys L T ≤
        scaledPoissonPathOne N η r - scaledPoissonPathOne N η 0}
    have hmA : MeasurableSet A :=
      measurableSet_le measurable_const
        (((measurable_monotoneCadlagHalfLine_eval r).comp (measurable_scaledPoissonPathOne N)).sub
          ((measurable_monotoneCadlagHalfLine_eval 0).comp (measurable_scaledPoissonPathOne N)))
    have hsub : {ω : PoissonOmega M |
        fluxGrowthBound sys L T < scaledPoissonPathOne N (ω α) r} ⊆
        Function.eval α ⁻¹' A := fun ω hω ↦ by
      simp only [mem_preimage, mem_ofPred_eq, A, MonotoneCadlagHalfLine.map_zero, sub_zero]
      exact le_of_lt hω
    calc poissonProductMeasure M
          {ω : PoissonOmega M | fluxGrowthBound sys L T < scaledPoissonPathOne N (ω α) r}
        ≤ poissonProductMeasure M (Function.eval α ⁻¹' A) := measure_mono hsub
      _ = poissonChannelMeasure A := poissonProductMeasure_eval_preimage α hmA
      _ ≤ ProbabilityTheory.poissonMeasure ((N : ℝ≥0) * (r - 0))
            {k : ℕ | (N : ℝ) * fluxGrowthBound sys L T ≤ (k : ℝ)} :=
          scaledPoissonPathOne_increment_ge_le hN_pos zero_le (fluxGrowthBound sys L T)
      _ ≤ ENNReal.ofReal (Real.exp (-1 * ((N : ℝ) * fluxGrowthBound sys L T) +
            (((N : ℝ≥0) * (r - 0) : ℝ≥0) : ℝ) * (Real.exp 1 - 1))) :=
          poissonMeasure_ge_le_chernoff _ zero_le_one _
      _ ≤ ENNReal.ofReal ((1 / (4 * (max M 1 : ℝ))) * (1 / 2 : ℝ) ^ (T + 1) *
            Real.exp (-(N : ℝ) * L)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (1 / (4 * (max M 1 : ℝ))) = Real.exp (-Real.log (4 * (max M 1 : ℝ))) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
          rw [h1, half_pow_eq_exp, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hr_coe : (((N : ℝ≥0) * (r - 0) : ℝ≥0) : ℝ) =
              (N : ℝ) * (sys.rateBound * ((T : ℝ) + 1)) := by
            rw [tsub_zero, NNReal.coe_mul, NNReal.coe_natCast,
              Real.coe_toNNReal _ (mul_nonneg sys.rateBound_pos.le (by positivity))]
          rw [hr_coe]
          have hlogM : 0 ≤ Real.log (4 * (max M 1 : ℝ)) := Real.log_nonneg (by linarith)
          have hlog2 : 0 ≤ ((T : ℝ) + 1) * Real.log 2 :=
            mul_nonneg (by positivity) (Real.log_nonneg one_le_two)
          dsimp only [fluxGrowthBound]; push_cast
          nlinarith
  calc poissonProductMeasure M (⋃ (T : ℕ) (α : Fin M),
          {ω : PoissonOmega M | fluxGrowthBound sys L T <
            scaledPoissonPathOne N (ω α) (Real.toNNReal (sys.rateBound * ((T : ℝ) + 1)))})
      ≤ ∑' T : ℕ, poissonProductMeasure M (⋃ α : Fin M,
          {ω : PoissonOmega M | fluxGrowthBound sys L T <
            scaledPoissonPathOne N (ω α) (Real.toNNReal (sys.rateBound * ((T : ℝ) + 1)))}) :=
        measure_iUnion_le _
    _ ≤ ∑' T : ℕ, ∑ α : Fin M, poissonProductMeasure M
          {ω : PoissonOmega M | fluxGrowthBound sys L T <
            scaledPoissonPathOne N (ω α) (Real.toNNReal (sys.rateBound * ((T : ℝ) + 1)))} :=
        tsum_le_tsum fun T ↦ measure_iUnion_fintype_le _ _
    _ ≤ ∑' T : ℕ, ∑ _α : Fin M, ENNReal.ofReal ((1 / (4 * (max M 1 : ℝ))) *
          (1 / 2 : ℝ) ^ (T + 1) * Real.exp (-(N : ℝ) * L)) :=
        tsum_le_tsum fun T ↦ Finset.sum_le_sum fun α _ ↦ hterm T α
    _ ≤ ∑' T : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 1)) *
          ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := by
        refine tsum_le_tsum fun T ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hratio : (M : ℝ) * (1 / (4 * (max M 1 : ℝ))) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hfac : 0 ≤ (1 / 2 : ℝ) ^ (T + 1) * Real.exp (-(N : ℝ) * L) := by positivity
        calc (M : ℝ) * ((1 / (4 * (max M 1 : ℝ))) * (1 / 2 : ℝ) ^ (T + 1) *
              Real.exp (-(N : ℝ) * L))
            = ((M : ℝ) * (1 / (4 * (max M 1 : ℝ)))) *
                ((1 / 2 : ℝ) ^ (T + 1) * Real.exp (-(N : ℝ) * L)) := by ring
          _ ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (T + 1) * Real.exp (-(N : ℝ) * L)) :=
              mul_le_mul_of_nonneg_right hratio hfac
          _ = (1 / 2 : ℝ) ^ (T + 1) * ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := by ring
    _ = ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := by
        rw [ENNReal.tsum_mul_right, tsum_half_pow_succ, one_mul]

private lemma poissonProductMeasure_goodEvent2_compl_le {M d m : ℕ} (sys : PdmpSystem M d m)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    poissonProductMeasure M (goodEvent2 sys L N)ᶜ ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := by
  have hN_pos : 0 < N := hN
  have hM_le : (M : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast le_max_left M 1
  have hM1_ge1 : (1 : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast le_max_right M 1
  have hM1_pos : (0 : ℝ) < (max M 1 : ℝ) := by linarith
  have hcompl : (goodEvent2 sys L N)ᶜ =
      ⋃ (T : ℕ) (k : ℕ) (_ : modThreshold sys L T k ≤ N) (α : Fin M)
        (j : Fin (modGridSize sys L T k)),
        {ω : PoissonOmega M | 1 / ((k : ℝ) + 1) ≤
          scaledPoissonPathOne N (ω α)
              (Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * modStep sys L k)) -
            scaledPoissonPathOne N (ω α)
              (Real.toNNReal ((j.1 : ℝ) * sys.rateBound * modStep sys L k))} := by
    ext ω; simp only [goodEvent2, mem_compl_iff, mem_iInter, mem_iUnion, mem_ofPred_eq,
      not_forall, not_lt, exists_prop]
  rw [hcompl]
  have hTk : ∀ (T k : ℕ),
      poissonProductMeasure M
        (⋃ (_ : modThreshold sys L T k ≤ N) (α : Fin M) (j : Fin (modGridSize sys L T k)),
          {ω : PoissonOmega M | 1 / ((k : ℝ) + 1) ≤
            scaledPoissonPathOne N (ω α)
                (Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * modStep sys L k)) -
              scaledPoissonPathOne N (ω α)
                (Real.toNNReal ((j.1 : ℝ) * sys.rateBound * modStep sys L k))}) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 1)) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) *
        ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L))) := fun T k ↦ by
    by_cases hN0 : modThreshold sys L T k ≤ N
    · simp only [hN0, iUnion_true]
      let δ := modStep sys L k
      have hδ : 0 < δ := modStep_pos sys hL k
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by dsimp only [ε]; positivity
      let θ : ℝ := (2 * L + 2) * ((k : ℝ) + 1)
      have hθ : 0 < θ := by dsimp only [θ]; positivity
      let Q := modGridSize sys L T k
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
        dsimp only [Q, modGridSize]; positivity
      have hpiece : ∀ (α : Fin M) (j : Fin Q),
          poissonProductMeasure M {ω : PoissonOmega M | ε ≤
            scaledPoissonPathOne N (ω α)
                (Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * δ)) -
              scaledPoissonPathOne N (ω α)
                (Real.toNNReal ((j.1 : ℝ) * sys.rateBound * δ))} ≤
          ENNReal.ofReal (Real.exp (-(modThreshold sys L T k : ℝ) * (L + 1)) *
            Real.exp (-(N : ℝ) * L)) := fun α j ↦ by
        let s : ℝ≥0 := Real.toNNReal ((j.1 : ℝ) * sys.rateBound * δ)
        let t : ℝ≥0 := Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * δ)
        have hst : s ≤ t := Real.toNNReal_mono (by
          have hK := sys.rateBound_pos; nlinarith)
        let A : Set PoissonChannelOmega :=
          {η | ε ≤ scaledPoissonPathOne N η t - scaledPoissonPathOne N η s}
        have hmA : MeasurableSet A :=
          measurableSet_le measurable_const
            (((measurable_monotoneCadlagHalfLine_eval t).comp
              (measurable_scaledPoissonPathOne N)).sub
              ((measurable_monotoneCadlagHalfLine_eval s).comp
                (measurable_scaledPoissonPathOne N)))
        have hpre : {ω : PoissonOmega M | ε ≤
            scaledPoissonPathOne N (ω α) t - scaledPoissonPathOne N (ω α) s} =
            Function.eval α ⁻¹' A := rfl
        rw [hpre, poissonProductMeasure_eval_preimage α hmA]
        refine (scaledPoissonPathOne_increment_ge_le hN_pos hst ε).trans ?_
        refine (poissonMeasure_ge_le_chernoff _ hθ.le ((N : ℝ) * ε)).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsub_coe : (((N : ℝ≥0) * (t - s) : ℝ≥0) : ℝ) =
            2 * (N : ℝ) * sys.rateBound * δ := by
          rw [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub hst,
            Real.coe_toNNReal _ (by have hK := sys.rateBound_pos; positivity),
            Real.coe_toNNReal _ (by have hK := sys.rateBound_pos; positivity)]
          ring
        rw [hsub_coe]
        have hθε : θ * ε = 2 * L + 2 := by
          dsimp only [θ, ε]; field_simp
        have hδ_mul : 2 * sys.rateBound * δ * (Real.exp θ - 1) = 1 := by
          have he : Real.exp θ - 1 ≠ 0 :=
            (sub_pos.mpr (Real.one_lt_exp_iff.mpr hθ)).ne'
          dsimp only [δ, modStep]
          change 2 * sys.rateBound * (1 / (2 * sys.rateBound * (Real.exp θ - 1))) *
            (Real.exp θ - 1) = 1
          field_simp [sys.rateBound_pos.ne', he]
        have hN_ge : (modThreshold sys L T k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
        have h1 : -θ * ((N : ℝ) * ε) + 2 * (N : ℝ) * sys.rateBound * δ * (Real.exp θ - 1) =
            -(N : ℝ) * (2 * L + 1) := by
          calc -θ * ((N : ℝ) * ε) + 2 * (N : ℝ) * sys.rateBound * δ * (Real.exp θ - 1)
              = -(N : ℝ) * (θ * ε) + (N : ℝ) * (2 * sys.rateBound * δ * (Real.exp θ - 1)) := by
                ring
            _ = -(N : ℝ) * (2 * L + 2) + (N : ℝ) * 1 := by rw [hθε, hδ_mul]
            _ = -(N : ℝ) * (2 * L + 1) := by ring
        rw [h1]; nlinarith
      calc poissonProductMeasure M (⋃ (α : Fin M) (j : Fin Q),
              {ω : PoissonOmega M | ε ≤
                scaledPoissonPathOne N (ω α)
                    (Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * δ)) -
                  scaledPoissonPathOne N (ω α)
                    (Real.toNNReal ((j.1 : ℝ) * sys.rateBound * δ))})
          ≤ ∑ α : Fin M, poissonProductMeasure M (⋃ j : Fin Q,
              {ω : PoissonOmega M | ε ≤
                scaledPoissonPathOne N (ω α)
                    (Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * δ)) -
                  scaledPoissonPathOne N (ω α)
                    (Real.toNNReal ((j.1 : ℝ) * sys.rateBound * δ))}) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ α : Fin M, ∑ j : Fin Q, poissonProductMeasure M
              {ω : PoissonOmega M | ε ≤
                scaledPoissonPathOne N (ω α)
                    (Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * δ)) -
                  scaledPoissonPathOne N (ω α)
                    (Real.toNNReal ((j.1 : ℝ) * sys.rateBound * δ))} :=
            Finset.sum_le_sum fun α _ ↦ measure_iUnion_fintype_le _ _
        _ ≤ ∑ _α : Fin M, ∑ _j : Fin Q,
              ENNReal.ofReal (Real.exp (-(modThreshold sys L T k : ℝ) * (L + 1)) *
                Real.exp (-(N : ℝ) * L)) :=
            Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun j _ ↦ hpiece α j
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 1)) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) *
              ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            let B : ℝ := 4 * (max M 1 : ℝ) * (Q : ℝ) * (2 : ℝ) ^ (T + 1) * (2 : ℝ) ^ (k + 1)
            have hB_pos : 0 < B := by dsimp only [B]; positivity
            have hN0_ge : Real.log B / (L + 1) ≤ (modThreshold sys L T k : ℝ) := by
              have h1 : Real.log B / (L + 1) ≤
                  (Nat.ceil (Real.log B / (L + 1)) : ℝ) := Nat.le_ceil _
              dsimp only [modThreshold]; push_cast; linarith
            have hlog_le : Real.log B ≤ (modThreshold sys L T k : ℝ) * (L + 1) :=
              (div_le_iff₀ (by linarith)).mp hN0_ge
            have hexp_le : Real.exp (-(modThreshold sys L T k : ℝ) * (L + 1)) ≤ B⁻¹ := by
              rw [← Real.exp_log hB_pos, ← Real.exp_neg]
              exact Real.exp_le_exp.mpr (by linarith)
            have hMQ_le : (M : ℝ) * (Q : ℝ) * B⁻¹ ≤
                (1 / 2 : ℝ) ^ (T + 1) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ)) := by
              have h1 : (M : ℝ) * (Q : ℝ) * B⁻¹ ≤ (max M 1 : ℝ) * (Q : ℝ) * B⁻¹ := by gcongr
              have h2 : (max M 1 : ℝ) * (Q : ℝ) * B⁻¹ =
                  (1 / 2 : ℝ) ^ (T + 1) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ)) := by
                dsimp only [B]
                rw [one_div_pow, one_div_pow]
                field_simp [hM1_pos.ne', hQ_pos.ne']
              linarith
            calc (M : ℝ) * ((Q : ℝ) * (Real.exp (-(modThreshold sys L T k : ℝ) * (L + 1)) *
                  Real.exp (-(N : ℝ) * L)))
                = ((M : ℝ) * (Q : ℝ) * Real.exp (-(modThreshold sys L T k : ℝ) * (L + 1))) *
                    Real.exp (-(N : ℝ) * L) := by ring
              _ ≤ ((M : ℝ) * (Q : ℝ) * B⁻¹) * Real.exp (-(N : ℝ) * L) := by gcongr
              _ ≤ ((1 / 2 : ℝ) ^ (T + 1) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ))) *
                    Real.exp (-(N : ℝ) * L) :=
                  mul_le_mul_of_nonneg_right hMQ_le (Real.exp_pos _).le
              _ = (1 / 2 : ℝ) ^ (T + 1) * ((1 / 2 : ℝ) ^ (k + 1) *
                    ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L))) := by ring
    · simp [hN0]
  calc poissonProductMeasure M (⋃ (T : ℕ) (k : ℕ) (_ : modThreshold sys L T k ≤ N)
          (α : Fin M) (j : Fin (modGridSize sys L T k)),
          {ω : PoissonOmega M | 1 / ((k : ℝ) + 1) ≤
            scaledPoissonPathOne N (ω α)
                (Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * modStep sys L k)) -
              scaledPoissonPathOne N (ω α)
                (Real.toNNReal ((j.1 : ℝ) * sys.rateBound * modStep sys L k))})
      ≤ ∑' T : ℕ, poissonProductMeasure M (⋃ (k : ℕ) (_ : modThreshold sys L T k ≤ N)
          (α : Fin M) (j : Fin (modGridSize sys L T k)),
          {ω : PoissonOmega M | 1 / ((k : ℝ) + 1) ≤
            scaledPoissonPathOne N (ω α)
                (Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * modStep sys L k)) -
              scaledPoissonPathOne N (ω α)
                (Real.toNNReal ((j.1 : ℝ) * sys.rateBound * modStep sys L k))}) :=
        measure_iUnion_le _
    _ ≤ ∑' T : ℕ, ∑' k : ℕ, poissonProductMeasure M
          (⋃ (_ : modThreshold sys L T k ≤ N) (α : Fin M) (j : Fin (modGridSize sys L T k)),
            {ω : PoissonOmega M | 1 / ((k : ℝ) + 1) ≤
              scaledPoissonPathOne N (ω α)
                  (Real.toNNReal (((j.1 : ℝ) + 2) * sys.rateBound * modStep sys L k)) -
                scaledPoissonPathOne N (ω α)
                  (Real.toNNReal ((j.1 : ℝ) * sys.rateBound * modStep sys L k))}) :=
        tsum_le_tsum fun T ↦ measure_iUnion_le _
    _ ≤ ∑' T : ℕ, ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 1)) *
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) *
            ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L))) :=
        tsum_le_tsum fun T ↦ tsum_le_tsum fun k ↦ hTk T k
    _ = ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := by
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_half_pow_succ, one_mul]

private lemma measurableSet_badPiece3 {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ) (N T : ℕ)
    (n : Fin (jumpStepCap sys L N T + 1)) (α : Fin M)
    (j : Fin (jumpCountCap sys L N T + 1)) :
    MeasurableSet (badPiece3 sys L N T n α j) := by
  have h1 : MeasurableSet {ω : PoissonOmega M | isGoodPoissonOmega ω} :=
    measurableSet_isGoodPoissonOmega M
  have h2 : MeasurableSet {ω : PoissonOmega M | (pdmpJumpState sys N ω n.1).count α = j.1} :=
    ((measurable_pi_apply α).comp (measurable_pdmpJumpState sys N n.1).2.1)
      (measurableSet_singleton j.1)
  have h3 : MeasurableSet
      {ω : PoissonOmega M | (pdmpJumpState sys N ω (n.1 + 1)).count α = j.1 + 1} :=
    ((measurable_pi_apply α).comp (measurable_pdmpJumpState sys N (n.1 + 1)).2.1)
      (measurableSet_singleton (j.1 + 1))
  have h4 : MeasurableSet {ω : PoissonOmega M | (pdmpJumpState sys N ω n.1).time ≠ ⊤} :=
    ((measurable_pdmpJumpState sys N n.1).1 (measurableSet_singleton ⊤)).compl
  have h5 : MeasurableSet {ω : PoissonOmega M | (pdmpJumpState sys N ω (n.1 + 1)).time ≠ ⊤} :=
    ((measurable_pdmpJumpState sys N (n.1 + 1)).1 (measurableSet_singleton ⊤)).compl
  have h6 : MeasurableSet {ω : PoissonOmega M |
      (((pdmpJumpState sys N ω (n.1 + 1)).time.untopD 0 : ℝ≥0) : ℝ) -
        (((pdmpJumpState sys N ω n.1).time.untopD 0 : ℝ≥0) : ℝ) ≤
        2 * jumpGapRadius sys L N T} :=
    measurableSet_le
      ((measurable_coe_nnreal_real.comp ((measurable_pdmpJumpState sys N (n.1 + 1)).1.untopD 0)).sub
        (measurable_coe_nnreal_real.comp ((measurable_pdmpJumpState sys N n.1).1.untopD 0)))
      measurable_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private lemma untopD_eq_untop_of_ne_top {a : WithTop ℝ≥0} (ha : a ≠ ⊤) :
    a.untopD 0 = a.untop ha := by
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp ha; rfl

private lemma poissonProductMeasure_badEvent3_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (L : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    poissonProductMeasure M (⋃ T : ℕ, badEvent3T sys L N T) ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := by
  have hN_pos : 0 < N := hN
  have hM_le : (M : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast le_max_left M 1
  have hM1_pos : (0 : ℝ) < (max M 1 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
  have hT : ∀ T : ℕ, poissonProductMeasure M (badEvent3T sys L N T) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 1)) *
        ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := fun T ↦ by
    let η := jumpGapRadius sys L N T
    have hη : 0 < η := jumpGapRadius_pos sys L hN T
    let D : ℝ := 2 * (N : ℝ) * sys.rateBound * η
    have hD : 0 ≤ D := by dsimp only [D]; have hK := sys.rateBound_pos; positivity
    have hpiece : ∀ (n : Fin (jumpStepCap sys L N T + 1)) (α : Fin M)
        (j : Fin (jumpCountCap sys L N T + 1)),
        poissonProductMeasure M (badPiece3 sys L N T n α j) ≤ ENNReal.ofReal D := fun n α j ↦ by
      refine poissonProductMeasure_coord_disintegrate α j.1
        (measurableSet_badPiece3 sys L N T n α j) fun ω ↦ ?_
      let S : Set ℝ≥0 := {x : ℝ≥0 | setPoissonCoord ω α j.1 x ∈ badPiece3 sys L N T n α j}
      rcases S.eq_empty_or_nonempty with hS | hS
      · change ((ProbabilityTheory.expMeasure 1).map Real.toNNReal) S ≤ _
        rw [hS, measure_empty]; exact zero_le
      · let SR : Set ℝ := (fun x : ℝ≥0 ↦ (x : ℝ)) '' S
        have hSR_ne : SR.Nonempty := hS.image _
        have hSR_bdd : BddBelow SR := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact x.coe_nonneg⟩
        let a : ℝ := sInf SR
        have hdiam : ∀ {x₁ x₂ : ℝ≥0}, x₁ ∈ S → x₂ ∈ S → x₁ ≤ x₂ →
            (x₂ : ℝ) - (x₁ : ℝ) ≤ D := fun {x₁ x₂} hx₁ hx₂ h12 ↦ by
          have hgap :
              ((pdmpJumpState sys N (setPoissonCoord ω α j.1 x₂) (n.1 + 1)).time.untop
                  hx₂.2.2.2.2.1 : ℝ) -
                ((pdmpJumpState sys N (setPoissonCoord ω α j.1 x₂) n.1).time.untop
                  hx₂.2.2.2.1 : ℝ) ≤ 2 * η := by
            rw [← untopD_eq_untop_of_ne_top hx₂.2.2.2.2.1,
              ← untopD_eq_untop_of_ne_top hx₂.2.2.2.1]
            exact hx₂.2.2.2.2.2
          exact pdmpJumpState_two_point_diam sys hN_pos ω α j.1 n.1 h12
            hx₁.1 hx₂.1 hx₁.2.1 hx₂.2.2.1 hx₁.2.2.2.1 hx₂.2.2.2.2.1 hgap
        have hsub : S ⊆ {x : ℝ≥0 | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + D} := fun x hx ↦ by
          refine ⟨csInf_le hSR_bdd ⟨x, hx, rfl⟩, ?_⟩
          have hle : (x : ℝ) - D ≤ a := le_csInf hSR_ne fun r ⟨y, hy, hr⟩ ↦ by
            rw [← hr]
            rcases le_total y x with hyx | hxy
            · linarith [hdiam hy hx hyx]
            · linarith [NNReal.coe_le_coe.mpr hxy]
          linarith
        exact (measure_mono hsub).trans (expMeasure_toNNReal_Icc_le hD)
    calc poissonProductMeasure M (badEvent3T sys L N T)
        ≤ ∑ n : Fin (jumpStepCap sys L N T + 1),
            poissonProductMeasure M (⋃ (α : Fin M) (j : Fin (jumpCountCap sys L N T + 1)),
              badPiece3 sys L N T n α j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ n : Fin (jumpStepCap sys L N T + 1), ∑ α : Fin M,
            poissonProductMeasure M (⋃ j : Fin (jumpCountCap sys L N T + 1),
              badPiece3 sys L N T n α j) :=
          Finset.sum_le_sum fun _ _ ↦ measure_iUnion_fintype_le _ _
      _ ≤ ∑ n : Fin (jumpStepCap sys L N T + 1), ∑ α : Fin M,
            ∑ j : Fin (jumpCountCap sys L N T + 1),
              poissonProductMeasure M (badPiece3 sys L N T n α j) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ measure_iUnion_fintype_le _ _
      _ ≤ ∑ _n : Fin (jumpStepCap sys L N T + 1), ∑ _α : Fin M,
            ∑ _j : Fin (jumpCountCap sys L N T + 1), ENNReal.ofReal D :=
          Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun α _ ↦
            Finset.sum_le_sum fun j _ ↦ hpiece n α j
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 1)) *
            ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ((jumpStepCap sys L N T + 1 : ℕ) : ℝ) *
              ((M : ℝ) * (((jumpCountCap sys L N T + 1 : ℕ) : ℝ) * D)) ≤
              ((jumpStepCap sys L N T + 1 : ℕ) : ℝ) *
              ((max M 1 : ℝ) * (((jumpCountCap sys L N T + 1 : ℕ) : ℝ) * D)) := by gcongr
          have h2 : ((jumpStepCap sys L N T + 1 : ℕ) : ℝ) *
              ((max M 1 : ℝ) * (((jumpCountCap sys L N T + 1 : ℕ) : ℝ) * D)) =
              (1 / 2 : ℝ) ^ (T + 1) * ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := by
            dsimp only [D, η, jumpGapRadius]
            have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
            have hS_ne : ((jumpStepCap sys L N T + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hJ_ne : ((jumpCountCap sys L N T + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [sys.rateBound_pos.ne', hM1_pos.ne', hN_ne, hS_ne, hJ_ne]
          linarith
  calc poissonProductMeasure M (⋃ T : ℕ, badEvent3T sys L N T)
      ≤ ∑' T : ℕ, poissonProductMeasure M (badEvent3T sys L N T) := measure_iUnion_le _
    _ ≤ ∑' T : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + 1)) *
          ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) :=
        tsum_le_tsum hT
    _ = ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) := by
        rw [ENNReal.tsum_mul_right, tsum_half_pow_succ, one_mul]

/-- Exponential tail probability bound for the combined good event `goodEvent sys L N`. -/
theorem poissonProductMeasure_goodEvent_compl_le {M d m : ℕ} (sys : PdmpSystem M d m)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    poissonProductMeasure M (goodEvent sys L N)ᶜ ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by
  have hsub : (goodEvent sys L N)ᶜ ⊆
      ({ω : PoissonOmega M | ¬ isGoodPoissonOmega ω} ∪ (goodEvent1 sys L N)ᶜ) ∪
        ((goodEvent2 sys L N)ᶜ ∪ (⋃ T : ℕ, badEvent3T sys L N T)) := by
    intro ω hω
    simp only [goodEvent, mem_compl_iff, mem_inter_iff, not_and_or, Classical.not_not] at hω
    rcases hω with ((h0 | h1) | h2) | h3
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hnull : poissonProductMeasure M {ω : PoissonOmega M | ¬ isGoodPoissonOmega ω} = 0 :=
    ae_iff.mp (ae_isGoodPoissonOmega M)
  have hb1 := poissonProductMeasure_goodEvent1_compl_le sys L hN
  have hb2 := poissonProductMeasure_goodEvent2_compl_le sys hL hN
  have hb3 := poissonProductMeasure_badEvent3_le sys L hN
  calc poissonProductMeasure M (goodEvent sys L N)ᶜ
      ≤ poissonProductMeasure M (({ω | ¬ isGoodPoissonOmega ω} ∪ (goodEvent1 sys L N)ᶜ) ∪
          ((goodEvent2 sys L N)ᶜ ∪ (⋃ T : ℕ, badEvent3T sys L N T))) := measure_mono hsub
    _ ≤ (poissonProductMeasure M {ω | ¬ isGoodPoissonOmega ω} +
          poissonProductMeasure M (goodEvent1 sys L N)ᶜ) +
        (poissonProductMeasure M (goodEvent2 sys L N)ᶜ +
          poissonProductMeasure M (⋃ T : ℕ, badEvent3T sys L N T)) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ (0 + ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L))) +
        (ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L)) +
          ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(N : ℝ) * L))) := by
        rw [hnull]; exact add_le_add (add_le_add le_rfl hb1) (add_le_add hb2 hb3)
    _ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [Real.exp_pos (-(N : ℝ) * L)]

/-- Any sample in `goodEvent sys L N` satisfies `isGoodPoissonOmega`. -/
theorem goodEvent_isGood {M d m : ℕ} {sys : PdmpSystem M d m} {L : ℝ} {N : ℕ}
    {ω : PoissonOmega M} (hω : ω ∈ goodEvent sys L N) : isGoodPoissonOmega ω :=
  hω.1.1.1

/-- Uniform flux upper bound on `[0, T]` for samples in `goodEvent sys L N`. -/
theorem goodEvent_flux_le {M d m : ℕ} (sys : PdmpSystem M d m) {L : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {ω : PoissonOmega M} (hω : ω ∈ goodEvent sys L N)
    (T : ℕ) (α : Fin M) {t : ℝ≥0} (ht : t ≤ (T : ℝ≥0)) :
    (pdmpSamplePath sys N ω).flux α t ≤ fluxGrowthBound sys L T := by
  have hgood : isGoodPoissonOmega ω := goodEvent_isGood hω
  rw [pdmpSamplePath_kurtz_identity sys hN hgood α t, scaledPoissonPath_apply]
  have hcum : Real.toNNReal (cumulIntensity sys (pdmpSamplePath sys N ω) α t) ≤
      Real.toNNReal (sys.rateBound * ((T : ℝ) + 1)) :=
    Real.toNNReal_mono ((cumulIntensity_le sys _ α t).trans
      (mul_le_mul_of_nonneg_left (by have := NNReal.coe_le_coe.mpr ht; push_cast at this; linarith)
        sys.rateBound_pos.le))
  exact ((scaledPoissonPathOne N (ω α)).monotone hcum).trans
    (mem_iInter.mp (mem_iInter.mp hω.1.1.2 T) α)

/-- Uniform oscillation bound on `[0, T]` for samples in `goodEvent sys L N` with
$N \ge N_0(T, k)$. -/
theorem goodEvent_flux_osc_lt {M d m : ℕ} (sys : PdmpSystem M d m) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) {ω : PoissonOmega M} (hω : ω ∈ goodEvent sys L N)
    {T k : ℕ} (hN0 : modThreshold sys L T k ≤ N) (α : Fin M) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ (T : ℝ≥0)) (hdiff : (t : ℝ) - (s : ℝ) ≤ modStep sys L k) :
    (pdmpSamplePath sys N ω).flux α t - (pdmpSamplePath sys N ω).flux α s <
      1 / ((k : ℝ) + 1) := by
  have hgood : isGoodPoissonOmega ω := goodEvent_isGood hω
  have hδ : 0 < modStep sys L k := modStep_pos sys hL k
  have hKδ : 0 < sys.rateBound * modStep sys L k := mul_pos sys.rateBound_pos hδ
  let Λs := cumulIntensity sys (pdmpSamplePath sys N ω) α s
  let Λt := cumulIntensity sys (pdmpSamplePath sys N ω) α t
  have hΛs_nn : 0 ≤ Λs := cumulIntensity_nonneg sys _ α s
  have hΛs_le : Λs ≤ sys.rateBound * (T : ℝ) :=
    (cumulIntensity_le sys _ α s).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hst.trans ht) sys.rateBound_pos.le)
  have hΛt_le : Λt ≤ Λs + sys.rateBound * modStep sys L k := by
    have h1 := cumulIntensity_sub_le sys (pdmpSamplePath sys N ω) α hst
    have h2 := mul_le_mul_of_nonneg_left hdiff sys.rateBound_pos.le
    linarith
  let j : ℕ := Nat.floor (Λs / (sys.rateBound * modStep sys L k))
  have hj_lt : j < modGridSize sys L T k := by
    have hj_le : (j : ℝ) ≤ Λs / (sys.rateBound * modStep sys L k) :=
      Nat.floor_le (div_nonneg hΛs_nn hKδ.le)
    have hdiv_le : Λs / (sys.rateBound * modStep sys L k) ≤ (T : ℝ) / modStep sys L k := by
      calc Λs / (sys.rateBound * modStep sys L k)
          ≤ (sys.rateBound * (T : ℝ)) / (sys.rateBound * modStep sys L k) :=
            div_le_div_of_nonneg_right hΛs_le hKδ.le
        _ = (T : ℝ) / modStep sys L k := mul_div_mul_left _ _ sys.rateBound_pos.ne'
    have hlt_ceil : (j : ℝ) < (Nat.ceil (((T : ℝ) + 1) / modStep sys L k) : ℝ) + 1 := by
      have h1 : (T : ℝ) / modStep sys L k < ((T : ℝ) + 1) / modStep sys L k :=
        div_lt_div_of_pos_right (by linarith) hδ
      have h2 := Nat.le_ceil (((T : ℝ) + 1) / modStep sys L k)
      linarith
    have hlt' : (j : ℝ) < (modGridSize sys L T k : ℝ) := by
      dsimp only [modGridSize]; push_cast; exact hlt_ceil
    exact_mod_cast hlt'
  have hlo : (j : ℝ) * sys.rateBound * modStep sys L k ≤ Λs := by
    have := (le_div_iff₀ hKδ).mp (Nat.floor_le (div_nonneg hΛs_nn hKδ.le))
    linarith
  have hhi : Λt ≤ ((j : ℝ) + 2) * sys.rateBound * modStep sys L k := by
    have := (div_lt_iff₀ hKδ).mp (Nat.lt_floor_add_one (Λs / (sys.rateBound * modStep sys L k)))
    linarith
  have hmem := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp
    hω.1.2 T) k) hN0) α) ⟨j, hj_lt⟩
  rw [pdmpSamplePath_kurtz_identity sys hN hgood α t,
    pdmpSamplePath_kurtz_identity sys hN hgood α s,
    scaledPoissonPath_apply]
  have hy_lo : scaledPoissonPathOne N (ω α)
      (Real.toNNReal ((j : ℝ) * sys.rateBound * modStep sys L k)) ≤
      scaledPoissonPathOne N (ω α) (Real.toNNReal Λs) :=
    (scaledPoissonPathOne N (ω α)).monotone (Real.toNNReal_mono hlo)
  have hy_hi : scaledPoissonPathOne N (ω α) (Real.toNNReal Λt) ≤
      scaledPoissonPathOne N (ω α)
        (Real.toNNReal (((j : ℝ) + 2) * sys.rateBound * modStep sys L k)) :=
    (scaledPoissonPathOne N (ω α)).monotone (Real.toNNReal_mono hhi)
  linarith [show scaledPoissonPathOne N (ω α)
      (Real.toNNReal (((j : ℝ) + 2) * sys.rateBound * modStep sys L k)) -
    scaledPoissonPathOne N (ω α)
      (Real.toNNReal ((j : ℝ) * sys.rateBound * modStep sys L k)) <
    1 / ((k : ℝ) + 1) from hmem]

private lemma goodEvent_count_le {M d m : ℕ} (sys : PdmpSystem M d m) {L : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {ω : PoissonOmega M} (hω : ω ∈ goodEvent sys L N) {T n : ℕ}
    (hle : (pdmpJumpState sys N ω n).time ≤ (((T : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)) (α : Fin M) :
    (pdmpJumpState sys N ω n).count α ≤ Nat.floor ((N : ℝ) * fluxGrowthBound sys L T) := by
  have hgood := goodEvent_isGood hω
  have ht : (pdmpJumpState sys N ω n).time ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
  let τ := (pdmpJumpState sys N ω n).time.untop ht
  have hτ_le : τ ≤ (T : ℝ≥0) + 1 := WithTop.coe_le_coe.mp ((WithTop.coe_untop _ ht).symm ▸ hle)
  let r : ℝ≥0 := Real.toNNReal (sys.rateBound * ((T : ℝ) + 1))
  have hcum_le : (pdmpJumpState sys N ω n).cumul α ≤ r :=
    (pdmpJumpState_cumul_le_rateBound_mul_time sys hN hgood n ht α).trans
      (Real.toNNReal_mono (mul_le_mul_of_nonneg_left
        (by simpa using NNReal.coe_le_coe.mpr hτ_le) sys.rateBound_pos.le))
  have harr_le : TauCeti.Probability.arrival (fun j (ω' : PoissonChannelOmega) ↦ ω' j)
      ((pdmpJumpState sys N ω n).count α) (ω α) ≤ (N : ℝ≥0) * r :=
    (pdmpJumpState_arrival_le_mul_cumul sys hN hgood n ht α).trans
      (mul_le_mul_of_nonneg_left hcum_le zero_le)
  let c := unitPoissonCount (ω α) ((N : ℝ≥0) * r)
  have hc_ge : (pdmpJumpState sys N ω n).count α ≤ c := by
    obtain ⟨_, hlt⟩ := (unitPoissonCount_eq_iff_of_good (hgood α)
      (t := (N : ℝ≥0) * r) (k := c)).mp rfl
    by_contra! hgt
    exact not_lt_of_ge ((monotone_arrival _ (ω α) hgt).trans harr_le) hlt
  have hG1 := mem_iInter.mp (mem_iInter.mp hω.1.1.2 T) α
  change scaledPoissonPathOne N (ω α) r ≤ fluxGrowthBound sys L T at hG1
  rw [scaledPoissonPathOne_apply_of_pos hN, unitPoissonPath_apply_of_good (hgood α)] at hG1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc_real : (c : ℝ) ≤ (N : ℝ) * fluxGrowthBound sys L T := by
    rw [inv_mul_eq_div, div_le_iff₀' hN_pos] at hG1; exact hG1
  exact hc_ge.trans (Nat.le_floor hc_real)

/-- Uniform non-explosion bound from `goodEvent sys L N`: jump `nmax + 1` strictly exceeds
`T + 1`. -/
theorem goodEvent_jumpTime_gt {M d m : ℕ} (sys : PdmpSystem M d m) {L : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {ω : PoissonOmega M} (hω : ω ∈ goodEvent sys L N) (T : ℕ) :
    (((T : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) <
      (pdmpJumpState sys N ω (jumpStepCap sys L N T + 1)).time := by
  by_contra! hle
  have ht : (pdmpJumpState sys N ω (jumpStepCap sys L N T + 1)).time ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hle
  have hsum : ∑ α : Fin M, (pdmpJumpState sys N ω (jumpStepCap sys L N T + 1)).count α ≤
      jumpStepCap sys L N T := by
    calc ∑ α : Fin M, (pdmpJumpState sys N ω (jumpStepCap sys L N T + 1)).count α
        ≤ ∑ _α : Fin M, Nat.floor ((N : ℝ) * fluxGrowthBound sys L T) :=
          Finset.sum_le_sum fun α _ ↦ goodEvent_count_le sys hN hω hle α
      _ = M * Nat.floor ((N : ℝ) * fluxGrowthBound sys L T) := by simp
      _ ≤ M * (Nat.floor ((N : ℝ) * fluxGrowthBound sys L T) + 1) :=
          Nat.mul_le_mul_left M (Nat.le_succ _)
  have hge := pdmpJumpState_le_sum_count sys hN (goodEvent_isGood hω)
    (jumpStepCap sys L N T + 1) ht
  omega

/-- Uniform jump-gap lower bound from `goodEvent sys L N`: consecutive jump times within
$[0, T + 1]$ are separated by more than $2 \eta(N, T)$. -/
theorem goodEvent_jumpGap_gt {M d m : ℕ} (sys : PdmpSystem M d m) {L : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {ω : PoissonOmega M} (hω : ω ∈ goodEvent sys L N) {T k : ℕ}
    (hle : (pdmpJumpState sys N ω (k + 1)).time ≤ (((T : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)) :
    ∃ (htk : (pdmpJumpState sys N ω k).time ≠ ⊤)
      (htk1 : (pdmpJumpState sys N ω (k + 1)).time ≠ ⊤),
      2 * jumpGapRadius sys L N T <
        ((pdmpJumpState sys N ω (k + 1)).time.untop htk1 : ℝ) -
          ((pdmpJumpState sys N ω k).time.untop htk : ℝ) := by
  have hgood := goodEvent_isGood hω
  have htk1 : (pdmpJumpState sys N ω (k + 1)).time ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hle
  have htk : (pdmpJumpState sys N ω k).time ≠ ⊤ :=
    ne_top_of_lt (pdmpJumpState_time_strictMono_of_ne_top sys hN hgood htk1)
  refine ⟨htk, htk1, ?_⟩
  by_contra! hgap
  have hk_lt : k < jumpStepCap sys L N T + 1 := by
    by_contra! hge
    exact not_lt_of_ge ((pdmpJumpState_time_mono sys N ω (by omega)).trans hle)
      (goodEvent_jumpTime_gt sys hN hω T)
  set st := pdmpJumpState sys N ω k
  have hτ₀ : st.time = ((st.time.untop htk : ℝ≥0) : WithTop ℝ≥0) :=
    (WithTop.coe_untop _ htk).symm
  have hstep := pdmpJumpState_succ sys N ω k
  obtain ⟨α, hα_inc⟩ : ∃ α : Fin M,
      (pdmpJumpState sys N ω (k + 1)).count α = st.count α + 1 := by
    cases hw : jumpWaitMin sys N ω st using WithTop.recTopCoe with
    | top =>
      exact (htk1 (by rw [hstep, pdmpJumpStep_of_waitMin_top sys N ω hτ₀ hw])).elim
    | coe Δ =>
      obtain ⟨α, hα⟩ := exists_min_chan_of_waitMin_coe sys N ω st hw
      refine ⟨α, ?_⟩
      rw [hstep, pdmpJumpStep_of_waitMin_coe sys N ω hτ₀ hw]
      exact ite_eq_left_iff.mpr fun h ↦ (h hα).elim
  have hlek : (pdmpJumpState sys N ω k).time ≤ (((T : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) :=
    (pdmpJumpState_time_mono sys N ω (Nat.le_succ k)).trans hle
  have hj_lt : st.count α < jumpCountCap sys L N T + 1 :=
    Nat.lt_succ_of_le ((goodEvent_count_le sys hN hω hlek α).trans (Nat.le_succ _))
  have hbad : ω ∈ badPiece3 sys L N T ⟨k, hk_lt⟩ α ⟨st.count α, hj_lt⟩ := by
    refine ⟨hgood, rfl, hα_inc, htk, htk1, ?_⟩
    rw [untopD_eq_untop_of_ne_top htk1, untopD_eq_untop_of_ne_top htk]
    exact hgap
  exact hω.2 (mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨⟨k, hk_lt⟩,
    mem_iUnion.mpr ⟨α, mem_iUnion.mpr ⟨⟨st.count α, hj_lt⟩, hbad⟩⟩⟩⟩)

end TailBounds

end Papers.arxiv_2406_12493
