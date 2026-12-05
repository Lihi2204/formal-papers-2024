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

public import Papers.arxiv_2406_12493.PdmpTightnessTail
public import PaperLib.Probability.LargeDeviations.InverseContraction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Unconditional Exponential Tightness of Coupled PDMP Laws

Unconditional exponential tightness of the $N$-scaled coupled PDMP laws `pdmpLaw sys` on
`PdmpTrajectory sys` at inverse speed `invSpeedReal (N : ℝ)` under standard Lean axioms
(`arXiv:2406.12493v1`, Section 4):

1. **Unbounded-$N$ compactness**: asymptotic Arzelà–Ascoli extraction on the rational grid
   $a / (b + 1)$ combined with concentration stability (`pdmpTrajectory_conc_sup_bound`),
   slow ODE Gronwall stability (`pdmpTrajectory_slow_gronwall_bound`), and uniform-on-compacts
   closedness (`isClosed_pdmpTrajectory_uniform`).
2. **Bounded-$N$ compactness**: finite-fiber pigeonhole to constant $N^*$, diagonal extraction
   of jump times (compactified via $\arctan$) and jump counts on `PiecewisePdmpData`, and
   convergence via `truncTraj`, `continuous_truncTraj`, and `piecewiseTrajectory_agreeOn_truncTraj`.
3. **Exponential tightness (`isExponentiallyTight_pdmpLaw`)**: sequential compactness of the
   good trajectory closure combined with `poissonProductMeasure_goodEvent_compl_le`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Interval Uniformity

namespace Papers.arxiv_2406_12493

/-! ### 1. General Compactness and Skorokhod Helpers -/

section TightnessHelpers

private def ratGrid (a b : ℕ) : ℝ≥0 :=
  (a : ℝ≥0) / ((b : ℝ≥0) + 1)

private lemma ratGrid_coe (a b : ℕ) :
    (ratGrid a b : ℝ) = (a : ℝ) / ((b : ℝ) + 1) := by
  simp [ratGrid]

private lemma ratGrid_le_nat (a b : ℕ) : ratGrid a b ≤ (a : ℝ≥0) := by
  rw [← NNReal.coe_le_coe, ratGrid_coe, NNReal.coe_natCast]
  exact div_le_self (Nat.cast_nonneg a) (by linarith [Nat.cast_nonneg (α := ℝ) b])

private lemma exists_subseq_tendsto_atTop {N : ℕ → ℕ} (h : ¬ BddAbove (Set.range N)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (N ∘ φ) atTop atTop := by
  have hstep : ∀ k m : ℕ, ∃ i : ℕ, m < i ∧ k < N i := fun k m ↦ by
    let B : ℕ := max k ((Finset.range (m + 1)).sup N)
    have hnot : ¬ ∀ i : ℕ, N i ≤ B := fun hall ↦
      h ⟨B, by rintro _ ⟨i, rfl⟩; exact hall i⟩
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine ⟨i, ?_, lt_of_le_of_lt (le_max_left _ _) hi⟩
    by_contra! him
    have hle : N i ≤ B := (Finset.le_sup (f :=
      N) (Finset.mem_range.mpr (Nat.lt_succ_of_le him))).trans
      (le_max_right _ _)
    omega
  choose next hnext_gt hnext_val using hstep
  let φ : ℕ → ℕ := Nat.rec 0 fun k prev ↦ next k prev
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt k (φ k)
  refine ⟨φ, hφ_mono, tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : k < N (φ (k + 1)) := hnext_val k (φ k)
  change b ≤ N (φ (k + 1))
  omega

private lemma exists_const_subseq_of_bddAbove {N : ℕ → ℕ} (h : BddAbove (Set.range N)) :
    ∃ (Nstar : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i, N (φ i) = Nstar := by
  obtain ⟨B, hB⟩ := h
  let f : ℕ → Fin (B + 1) := fun i ↦ ⟨N i, Nat.lt_succ_of_le (hB ⟨i, rfl⟩)⟩
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  have hinf : {i : ℕ | N i = c.1}.Infinite :=
    (Set.infinite_coe_iff.mp hc).mono fun i hi ↦ congrArg Fin.val hi
  have hstep : ∀ m : ℕ, ∃ i : ℕ, m < i ∧ N i = c.1 := fun m ↦ by
    obtain ⟨i, hi_mem, hi_gt⟩ := hinf.exists_gt m
    exact ⟨i, hi_gt, hi_mem⟩
  obtain ⟨i₀, hi₀⟩ := hinf.nonempty
  choose next hnext_gt hnext_eq using hstep
  let φ : ℕ → ℕ := Nat.rec i₀ fun _ prev ↦ next prev
  refine ⟨c.1, φ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k), fun i ↦ ?_⟩
  cases i with
  | zero => exact hi₀
  | succ k => exact hnext_eq (φ k)

private lemma gronwallBound_zero_le_exp {C Cξ δ T s : ℝ} (hC : 0 ≤ C) (hCξ : 0 ≤ Cξ)
    (hδ : 0 ≤ δ) (hsT : s ≤ T) :
    gronwallBound 0 C (C * (Cξ * δ)) s ≤ Cξ * Real.exp (C * T) * δ := by
  rw [gronwallBound]
  split_ifs with hC0
  · subst hC0; simp only [zero_mul, add_zero]; positivity
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have h1 : C * (Cξ * δ) / C = Cξ * δ := mul_div_cancel_left₀ _ hCpos.ne'
    rw [zero_mul, zero_add, h1]
    have hexp : Real.exp (C * s) - 1 ≤ Real.exp (C * T) := by
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT hC)
      linarith
    calc Cξ * δ * (Real.exp (C * s) - 1)
        ≤ Cξ * δ * Real.exp (C * T) := mul_le_mul_of_nonneg_left hexp (mul_nonneg hCξ hδ)
      _ = Cξ * Real.exp (C * T) * δ := by ring

private lemma tendsto_skorokhod_of_agreeOn {E : Type*} [MetricSpace E]
    {f : ℕ → ProbabilityTheory.SkorokhodSpace E} {fLim : ProbabilityTheory.SkorokhodSpace E}
    (h : ∀ T : ℝ≥0, ∃ (g : ℕ → ProbabilityTheory.SkorokhodSpace E)
        (gLim : ProbabilityTheory.SkorokhodSpace E),
      Tendsto g atTop (𝓝 gLim) ∧
      (∀ t ≤ T, fLim t = gLim t) ∧
      (∀ᶠ i in atTop, ∀ t ≤ T, f i t = g i t)) :
    Tendsto f atTop (𝓝 fLim) := by
  rw [ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]
  intro T₀ ε hε
  obtain ⟨g, gLim, hg_lim, hLim_ag, hi_ag⟩ := h (T₀ + 1)
  let η : ℝ := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have hg_ev := (ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt.mp hg_lim)
    T₀ η hη
  filter_upwards [hg_ev, hi_ag] with i ⟨γ, hγ⟩ hfi_ag
  refine ⟨γ, ?_⟩
  have hds_eq : ProbabilityTheory.SkorokhodSpace.distSupAt fLim (f i) γ T₀ =
      ProbabilityTheory.SkorokhodSpace.distSupAt gLim (g i) γ T₀ := by
    have hfun : (fun t : Set.Iic T₀ ↦ dist (fLim (γ t.1)) (f i t.1)) =
        (fun t : Set.Iic T₀ ↦ dist (gLim (γ t.1)) (g i t.1)) := by
      funext t
      have ht1 : t.1 ≤ T₀ + 1 := t.2.trans (le_self_add (a := T₀) (b := 1))
      have htd : |(γ t.1 : ℝ) - (t.1 : ℝ)| < 1 :=
        ((ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ t.2).trans
          (ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt gLim (g i) T₀
            γ)).trans_lt (hγ.trans_le (min_le_right ε 1))
      have hγt : γ t.1 ≤ T₀ + 1 := NNReal.coe_le_coe.mp (by
        have hle := NNReal.coe_le_coe.mpr t.2
        rw [NNReal.coe_add, NNReal.coe_one]
        linarith [(abs_lt.mp htd).2])
      rw [hLim_ag (γ t.1) hγt, hfi_ag t.1 ht1]
    change (⨆ t : Set.Iic T₀, dist (fLim (γ t.1)) (f i t.1)) =
      ⨆ t : Set.Iic T₀, dist (gLim (γ t.1)) (g i t.1)
    rw [hfun]
  rw [ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def, hds_eq,
    ← ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def]
  exact hγ.trans_le (min_le_left ε 1)

private lemma pdmpJumpState_count_le_step {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) (k : ℕ) (α : Fin M) :
    (pdmpJumpState sys N ω k).count α ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pdmpJumpState_succ]
    set st := pdmpJumpState sys N ω k
    cases ht : st.time using WithTop.recTopCoe with
    | top => rw [pdmpJumpStep_of_time_top sys N ω ht]; exact ih.trans (Nat.le_succ k)
    | coe τ =>
      cases hw : jumpWaitMin sys N ω st using WithTop.recTopCoe with
      | top => rw [pdmpJumpStep_of_waitMin_top sys N ω ht hw]; exact ih.trans (Nat.le_succ k)
      | coe Δ =>
        rw [pdmpJumpStep_of_waitMin_coe sys N ω ht hw]
        dsimp only; split_ifs <;> omega

private def withTopToArc (x : WithTop ℝ≥0) : ℝ :=
  match (x : Option ℝ≥0) with
  | none => Real.pi / 2
  | some t => Real.arctan (t : ℝ)

private lemma withTopToArc_coe (t : ℝ≥0) : withTopToArc (t : WithTop ℝ≥0) = Real.arctan (t : ℝ) :=
  rfl

private lemma withTopToArc_top : withTopToArc ⊤ = Real.pi / 2 := rfl

private lemma withTopToArc_mem_Icc (x : WithTop ℝ≥0) :
    withTopToArc x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  cases x using WithTop.recTopCoe with
  | top => rw [withTopToArc_top]; exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  | coe t => exact ⟨Real.arctan_nonneg.mpr t.coe_nonneg, (Real.arctan_lt_pi_div_two _).le⟩

private lemma withTopToArc_strictMono : StrictMono withTopToArc := by
  intro a b hab
  cases a using WithTop.recTopCoe with
  | top => exact absurd hab (not_lt_of_ge le_top)
  | coe t =>
    cases b using WithTop.recTopCoe with
    | top => exact Real.arctan_lt_pi_div_two (t : ℝ)
    | coe s =>
      exact Real.arctan_strictMono (NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp hab))

private lemma withTopToArc_lt_pi_div_two_iff (x : WithTop ℝ≥0) :
    withTopToArc x < Real.pi / 2 ↔ x ≠ ⊤ := by
  cases x using WithTop.recTopCoe with
  | top => simp [withTopToArc_top]
  | coe t => exact iff_of_true (Real.arctan_lt_pi_div_two _) WithTop.coe_ne_top

private lemma tendsto_untopD_of_tendsto_withTopToArc {τ : ℕ → WithTop ℝ≥0} {y : ℝ}
    (hy0 : 0 ≤ y) (hy : y < Real.pi / 2)
    (hlim : Tendsto (fun i ↦ withTopToArc (τ i)) atTop (𝓝 y)) :
    (∀ᶠ i in atTop, τ i ≠ ⊤) ∧
      Tendsto (fun i ↦ (τ i).untopD 0) atTop (𝓝 (Real.toNNReal (Real.tan y))) := by
  have hev_lt : ∀ᶠ i in atTop, withTopToArc (τ i) < Real.pi / 2 :=
    hlim.eventually (Iio_mem_nhds hy)
  have hev_ne : ∀ᶠ i in atTop, τ i ≠ ⊤ :=
    hev_lt.mono fun i hi ↦ (withTopToArc_lt_pi_div_two_iff (τ i)).mp hi
  have hcos : Real.cos y ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy⟩).ne'
  have htan : Tendsto (fun i ↦ Real.tan (withTopToArc (τ i))) atTop (𝓝 (Real.tan y)) :=
    (Real.continuousAt_tan.mpr hcos).tendsto.comp hlim
  have hnn : Tendsto (fun i ↦ Real.toNNReal (Real.tan (withTopToArc (τ i)))) atTop
      (𝓝 (Real.toNNReal (Real.tan y))) :=
    continuous_real_toNNReal.continuousAt.tendsto.comp htan
  refine ⟨hev_ne, hnn.congr' (hev_ne.mono fun i hi ↦ ?_)⟩
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hi
  dsimp only
  rw [← ht, withTopToArc_coe, Real.tan_arctan, Real.toNNReal_coe, WithTop.untopD_coe]

private lemma withTop_untopD_eq_untop {a : WithTop ℝ≥0} (ha : a ≠ ⊤) :
    a.untopD 0 = a.untop ha := by
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp ha; rfl

end TightnessHelpers

/-! ### 2. Sequential Compactness: Unbounded-$N$ Case -/

section UnboundedNCompactness

private lemma exists_tendsto_of_unbounded_N {M d m : ℕ} (sys : PdmpSystem M d m) {L : ℝ}
    (hL : 0 < L) {N : ℕ → ℕ} {ω : ℕ → PoissonOmega M}
    (hN : ∀ i, 1 ≤ N i) (hω : ∀ i, ω i ∈ goodEvent sys L (N i))
    (hunbdd : ¬ BddAbove (Set.range N)) :
    ∃ (xLim : PdmpTrajectory sys) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun i ↦ pdmpSamplePath sys (N (φ i)) (ω (φ i))) atTop (𝓝 xLim) := by
  obtain ⟨φ₀, hφ₀_mono, hN_top⟩ := exists_subseq_tendsto_atTop hunbdd
  let N' : ℕ → ℕ := N ∘ φ₀
  let ω' : ℕ → PoissonOmega M := ω ∘ φ₀
  let traj : ℕ → PdmpTrajectory sys := fun i ↦ pdmpSamplePath sys (N' i) (ω' i)
  have hN' : ∀ i, 1 ≤ N' i := fun i ↦ hN (φ₀ i)
  have hω' : ∀ i, ω' i ∈ goodEvent sys L (N' i) := fun i ↦ hω (φ₀ i)
  -- Compact countable product on `Fin M × ℕ × ℕ` for rational grid extraction
  let I : Fin M × ℕ × ℕ → Type := fun p ↦ Set.Icc (0 : ℝ) (fluxGrowthBound sys L p.2.1)
  have : ∀ p, CompactSpace (I p) := fun p ↦ isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → ∀ p : Fin M × ℕ × ℕ, I p := fun i p ↦
    ⟨(traj i).flux p.1 (ratGrid p.2.1 p.2.2),
      ((traj i).flux p.1).nonneg _,
      goodEvent_flux_le sys (hN' i) (hω' i) p.2.1 p.1 (ratGrid_le_nat p.2.1 p.2.2)⟩
  obtain ⟨g_sub, -, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (∀ p : Fin M × ℕ × ℕ, I p))).isSeqCompact
      (fun _ ↦ Set.mem_univ _) (x := F)
  let g : Fin M → ℕ → ℕ → ℝ := fun α a b ↦ (g_sub (α, a, b)).1
  have hg_lim : ∀ (α : Fin M) (a b : ℕ),
      Tendsto (fun i ↦ (traj (ψ i)).flux α (ratGrid a b)) atTop (𝓝 (g α a b)) := fun α a b ↦ by
    have h1 := (tendsto_pi_nhds.mp hψ_lim) (α, a, b)
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  have hg_nonneg : ∀ α a b, 0 ≤ g α a b := fun α a b ↦ (g_sub (α, a, b)).2.1
  have hg_mono : ∀ (α : Fin M) {a₁ b₁ a₂ b₂ : ℕ}, ratGrid a₁ b₁ ≤ ratGrid a₂ b₂ →
      g α a₁ b₁ ≤ g α a₂ b₂ := fun α {a₁ b₁ a₂ b₂} hle ↦
    le_of_tendsto_of_tendsto (hg_lim α a₁ b₁) (hg_lim α a₂ b₂)
      (Eventually.of_forall fun i ↦ ((traj (ψ i)).flux α).monotone hle)
  have hg_zero : ∀ α : Fin M, g α 0 0 = 0 := fun α ↦ by
    have h0 : (fun i ↦ (traj (ψ i)).flux α (ratGrid 0 0)) = fun _ ↦ 0 := funext fun i ↦ by
      have : ratGrid 0 0 = 0 := by simp [ratGrid]
      rw [this, MonotoneCadlagHalfLine.map_zero]
    have hlim := hg_lim α 0 0
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hNψ_top : Tendsto (N' ∘ ψ) atTop atTop := hN_top.comp hψ_mono.tendsto_atTop
  have hg_osc : ∀ (T k : ℕ) (α : Fin M) {a₁ b₁ a₂ b₂ : ℕ},
      ratGrid a₁ b₁ ≤ ratGrid a₂ b₂ → ratGrid a₂ b₂ ≤ (T : ℝ≥0) →
      (ratGrid a₂ b₂ : ℝ) - (ratGrid a₁ b₁ : ℝ) ≤ modStep sys L k →
      g α a₂ b₂ - g α a₁ b₁ ≤ 1 / ((k : ℝ) + 1) :=
    fun T k α {a₁ b₁ a₂ b₂} h12 h2T hdiff ↦ by
    have hev : ∀ᶠ i in atTop, modThreshold sys L T k ≤ N' (ψ i) :=
      hNψ_top.eventually (eventually_ge_atTop (modThreshold sys L T k))
    refine le_of_tendsto ((hg_lim α a₂ b₂).sub (hg_lim α a₁ b₁)) (hev.mono fun i hi ↦ ?_)
    exact (goodEvent_flux_osc_lt sys hL (hN' (ψ i)) (hω' (ψ i)) hi α h12 h2T hdiff).le
  -- Extend `g` to continuous monotone paths `z_fun α : ℝ≥0 → ℝ`
  let z_fun : Fin M → ℝ≥0 → ℝ := fun α t ↦
    sInf {r : ℝ | ∃ (a b : ℕ), t ≤ ratGrid a b ∧ g α a b = r}
  have hset_ne : ∀ (α : Fin M) (t : ℝ≥0),
      {r : ℝ | ∃ (a b : ℕ), t ≤ ratGrid a b ∧ g α a b = r}.Nonempty := fun α t ↦
    ⟨g α (Nat.ceil (t : ℝ)) 0, Nat.ceil (t : ℝ), 0, by
      rw [← NNReal.coe_le_coe, ratGrid_coe]; simp [Nat.le_ceil], rfl⟩
  have hset_bdd : ∀ (α : Fin M) (t : ℝ≥0),
      BddBelow {r : ℝ | ∃ (a b : ℕ), t ≤ ratGrid a b ∧ g α a b = r} := fun α t ↦
    ⟨0, by rintro r ⟨a, b, _, rfl⟩; exact hg_nonneg α a b⟩
  have hz_le_grid : ∀ (α : Fin M) (t : ℝ≥0) (a b : ℕ), t ≤ ratGrid a b →
      z_fun α t ≤ g α a b := fun α t a b hle ↦
    csInf_le (hset_bdd α t) ⟨a, b, hle, rfl⟩
  have hgrid_le_z : ∀ (α : Fin M) (t : ℝ≥0) (a b : ℕ), ratGrid a b ≤ t →
      g α a b ≤ z_fun α t := fun α t a b hle ↦
    le_csInf (hset_ne α t) fun r ⟨a', b', ht', hr⟩ ↦ hr ▸ hg_mono α (hle.trans ht')
  have hz_at_grid : ∀ (α : Fin M) (a b : ℕ), z_fun α (ratGrid a b) = g α a b := fun α a b ↦
    le_antisymm (hz_le_grid α _ a b le_rfl) (hgrid_le_z α _ a b le_rfl)
  have hz_zero : ∀ α : Fin M, z_fun α 0 = 0 := fun α ↦ by
    have h0 : ratGrid 0 0 = 0 := by simp [ratGrid]
    rw [← h0, hz_at_grid, hg_zero]
  have hz_mono : ∀ α : Fin M, Monotone (z_fun α) := fun α s t hst ↦
    le_csInf (hset_ne α t) fun r ⟨a, b, ht, hr⟩ ↦ hr ▸ hz_le_grid α s a b (hst.trans ht)
  have hz_osc : ∀ (T k : ℕ) (α : Fin M) {s t : ℝ≥0}, s ≤ t → t ≤ (T : ℝ≥0) →
      (t : ℝ) - (s : ℝ) ≤ modStep sys L k / 2 →
      z_fun α t - z_fun α s ≤ 1 / ((k : ℝ) + 1) := fun T k α {s t} hst ht hdiff ↦ by
    have hδ : 0 < modStep sys L k := modStep_pos sys hL k
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < modStep sys L k / 4 by positivity)
    let j₁ : ℕ := Nat.floor ((s : ℝ) * ((m : ℝ) + 1))
    let j₂ : ℕ := Nat.floor ((t : ℝ) * ((m : ℝ) + 1)) + 1
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hj₁_le : ratGrid j₁ m ≤ s := by
      rw [← NNReal.coe_le_coe, ratGrid_coe, div_le_iff₀ hm1_pos]
      exact Nat.floor_le (by positivity)
    have ht_le_j₂ : t ≤ ratGrid j₂ m := by
      rw [← NNReal.coe_le_coe, ratGrid_coe, le_div_iff₀ hm1_pos]
      dsimp only [j₂]; push_cast
      exact (Nat.lt_floor_add_one _).le
    have hs_sub : (s : ℝ) - (ratGrid j₁ m : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      rw [ratGrid_coe]
      have h1 := (Nat.lt_floor_add_one ((s : ℝ) * ((m : ℝ) + 1))).le
      have h2 : (s : ℝ) ≤ ((j₁ : ℝ) + 1) / ((m : ℝ) + 1) := (le_div_iff₀ hm1_pos).mpr h1
      rw [add_div] at h2; linarith
    have ht_sub : (ratGrid j₂ m : ℝ) - (t : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      rw [ratGrid_coe]
      have h1 : (Nat.floor ((t : ℝ) * ((m : ℝ) + 1)) : ℝ) ≤ (t : ℝ) * ((m : ℝ) + 1) :=
        Nat.floor_le (by positivity)
      dsimp only [j₂]; push_cast
      rw [add_div]
      have h2 : (Nat.floor ((t : ℝ) * ((m : ℝ) + 1)) : ℝ) / ((m : ℝ) + 1) ≤ (t : ℝ) :=
        (div_le_iff₀ hm1_pos).mpr h1
      linarith
    have hj₂_le_T : ratGrid j₂ m ≤ ((T + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ratGrid_coe, NNReal.coe_natCast, div_le_iff₀ hm1_pos]
      have h1 : (Nat.floor ((t : ℝ) * ((m : ℝ) + 1)) : ℝ) ≤ (T : ℝ) * ((m : ℝ) + 1) :=
        (Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hm1_pos.le)
      dsimp only [j₂]; push_cast; linarith
    have hj_diff : (ratGrid j₂ m : ℝ) - (ratGrid j₁ m : ℝ) ≤ modStep sys L k := by linarith
    have hosc_g := hg_osc (T + 1) k α (hj₁_le.trans (hst.trans ht_le_j₂)) hj₂_le_T hj_diff
    linarith [hgrid_le_z α s j₁ m hj₁_le, hz_le_grid α t j₂ m ht_le_j₂]
  have hz_cont : ∀ α : Fin M, Continuous (z_fun α) := fun α ↦ by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let T : ℕ := Nat.ceil (t₀ : ℝ) + 1
    let δ : ℝ := min 1 (modStep sys L k / 2)
    have hδ : 0 < δ := lt_min zero_lt_one (half_pos (modStep_pos sys hL k))
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [NNReal.dist_eq] at ht
    have ht₀_le : t₀ ≤ (T : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; dsimp only [T]; push_cast
      linarith [Nat.le_ceil (t₀ : ℝ)]
    have ht_le : t ≤ (T : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; dsimp only [T]; push_cast
      linarith [Nat.le_ceil (t₀ : ℝ), (abs_lt.mp ht).2, min_le_left 1 (modStep sys L k / 2)]
    have hdiff_le : |(t : ℝ) - (t₀ : ℝ)| ≤ modStep sys L k / 2 :=
      ht.le.trans (min_le_right 1 (modStep sys L k / 2))
    rw [Real.dist_eq]
    rcases le_total t t₀ with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hz_mono α hle))]
      have hd : (t₀ : ℝ) - (t : ℝ) ≤ modStep sys L k / 2 := by
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))] at hdiff_le
      exact (hz_osc T k α hle ht₀_le hd).trans_lt hk
    · rw [abs_of_nonneg (sub_nonneg.mpr (hz_mono α hle))]
      have hd : (t : ℝ) - (t₀ : ℝ) ≤ modStep sys L k / 2 := by
        rwa [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))] at hdiff_le
      exact (hz_osc T k α hle ht_le hd).trans_lt hk
  let zLim : Fin M → MonotoneCadlagHalfLine := fun α ↦
    ⟨⟨z_fun α, (hz_cont α).isCadlag⟩, hz_zero α, hz_mono α⟩
  -- Uniform convergence of `flux` on every `[0, T]`
  have hz_unif : ∀ (T : ℝ≥0) (α : Fin M), ∀ ε > 0,
      ∃ I₀ : ℕ, ∀ i ≥ I₀, ∀ s ≤ T, |(traj (ψ i)).flux α s - zLim α s| < ε := by
    intro T α ε hε
    let T' : ℕ := Nat.ceil (T : ℝ)
    have hTT' : T ≤ (T' : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact Nat.le_ceil (T : ℝ)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < modStep sys L k / 2 by
      exact half_pos (modStep_pos sys hL k))
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let P : ℕ := T' * (m + 1) + 1
    have hgrid_ev : ∀ᶠ i in atTop,
        modThreshold sys L (T' + 1) k ≤ N' (ψ i) ∧
        ∀ j : Fin (P + 1), |(traj (ψ i)).flux α (ratGrid j.1 m) - g α j.1 m| < ε / 4 := by
      refine (hNψ_top.eventually (eventually_ge_atTop (modThreshold sys L (T' + 1) k))).and ?_
      rw [eventually_all]
      intro j
      have hlim := Metric.tendsto_nhds.mp (hg_lim α j.1 m) (ε / 4) (by positivity)
      exact hlim.mono fun i hi ↦ by simpa [Real.dist_eq] using hi
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp hgrid_ev
    refine ⟨I₀, fun i hi s hs ↦ ?_⟩
    obtain ⟨hNi, hgrid_i⟩ := hI₀ i hi
    have hsT' : s ≤ (T' : ℝ≥0) := hs.trans hTT'
    let j : ℕ := Nat.floor ((s : ℝ) * ((m : ℝ) + 1))
    have hj_lt_P : j < P := by
      have h1 : (j : ℝ) ≤ (T' : ℝ) * ((m : ℝ) + 1) :=
        (Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hsT') hm1_pos.le)
      have h2 : j ≤ T' * (m + 1) := by
        exact_mod_cast (by push_cast; exact h1 : (j : ℝ) ≤ (T' * (m + 1) : ℕ))
      dsimp only [P]; omega
    have hj_le_s : ratGrid j m ≤ s := by
      rw [← NNReal.coe_le_coe, ratGrid_coe, div_le_iff₀ hm1_pos]
      exact Nat.floor_le (by positivity)
    have hs_le_j1 : s ≤ ratGrid (j + 1) m := by
      rw [← NNReal.coe_le_coe, ratGrid_coe, le_div_iff₀ hm1_pos]
      push_cast; exact (Nat.lt_floor_add_one _).le
    have hj1_le_T'1 : ratGrid (j + 1) m ≤ ((T' + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ratGrid_coe, NNReal.coe_natCast, div_le_iff₀ hm1_pos]
      have h1 : (j : ℝ) ≤ (T' : ℝ) * ((m : ℝ) + 1) :=
        (Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hsT') hm1_pos.le)
      push_cast; linarith
    have hstep_eq : (ratGrid (j + 1) m : ℝ) - (ratGrid j m : ℝ) = 1 / ((m : ℝ) + 1) := by
      rw [ratGrid_coe, ratGrid_coe]; push_cast; ring
    have hosc1 : (traj (ψ i)).flux α s - (traj (ψ i)).flux α (ratGrid j m) < ε / 4 := by
      have h1 := ((traj (ψ i)).flux α).monotone hs_le_j1
      have h2 := goodEvent_flux_osc_lt sys hL (hN' (ψ i)) (hω' (ψ i)) hNi α
        (hj_le_s.trans hs_le_j1) hj1_le_T'1 (by linarith [hstep_eq, modStep_pos sys hL k])
      linarith
    have hosc2 : zLim α s - zLim α (ratGrid j m) < ε / 4 := by
      have h1 : z_fun α s ≤ z_fun α (ratGrid (j + 1) m) := hz_mono α hs_le_j1
      have h2 := hz_osc (T' + 1) k α (hj_le_s.trans hs_le_j1) hj1_le_T'1 (by linarith [hstep_eq])
      change z_fun α s - z_fun α (ratGrid j m) < ε / 4
      linarith
    have hnn1 : 0 ≤ (traj (ψ i)).flux α s - (traj (ψ i)).flux α (ratGrid j m) :=
      sub_nonneg.mpr (((traj (ψ i)).flux α).monotone hj_le_s)
    have hnn2 : 0 ≤ zLim α s - zLim α (ratGrid j m) :=
      sub_nonneg.mpr (hz_mono α hj_le_s)
    have hpt : |(traj (ψ i)).flux α (ratGrid j m) - zLim α (ratGrid j m)| < ε / 4 := by
      change |(traj (ψ i)).flux α (ratGrid j m) - z_fun α (ratGrid j m)| < ε / 4
      rw [hz_at_grid]
      exact hgrid_i ⟨j, Nat.lt_succ_of_lt hj_lt_P⟩
    have htri : |(traj (ψ i)).flux α s - zLim α s| ≤
        |(traj (ψ i)).flux α s - (traj (ψ i)).flux α (ratGrid j m)| +
        |(traj (ψ i)).flux α (ratGrid j m) - zLim α (ratGrid j m)| +
        |zLim α (ratGrid j m) - zLim α s| := by
      linarith [abs_sub_le ((traj (ψ i)).flux α s) ((traj (ψ i)).flux α (ratGrid j m)) (zLim α s),
        abs_sub_le ((traj (ψ i)).flux α (ratGrid j m)) (zLim α (ratGrid j m)) (zLim α s)]
    rw [abs_of_nonneg hnn1, abs_sub_comm (zLim α (ratGrid j m)), abs_of_nonneg hnn2] at htri
    linarith
  -- Limit concentration path `xLim` and uniform convergence on `[0, T]`
  let x_fun : ℝ≥0 → Fin d → ℝ := fun t j ↦
    sys.initConc j + ∑ α : Fin M, zLim α t * sys.stoich α j
  have hx_cont : Continuous x_fun := by
    refine continuous_pi fun j ↦ continuous_const.add ?_
    change Continuous fun t ↦ ∑ α ∈ (Finset.univ : Finset (Fin M)), z_fun α t * sys.stoich α j
    refine Finset.induction_on (Finset.univ : Finset (Fin M)) continuous_const fun α s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact ((hz_cont α).mul continuous_const).add ih
  let xLim : ProbabilityTheory.SkorokhodSpace (Fin d → ℝ) := ⟨x_fun, hx_cont.isCadlag⟩
  have hx_unif : ∀ (T : ℝ≥0), ∀ ε > 0,
      ∃ I₀ : ℕ, ∀ i ≥ I₀, ∀ s ≤ T, ‖(traj (ψ i)).conc s - xLim s‖ < ε := by
    intro T ε hε
    let Cξ : ℝ := stoichNormConst sys + 1
    have hCξ : 0 < Cξ := by linarith [stoichNormConst_nonneg sys]
    let η : ℝ := ε / Cξ
    have hη : 0 < η := div_pos hε hCξ
    have hev : ∀ᶠ i in atTop, ∀ α : Fin M, ∀ s ≤ T, |(traj (ψ i)).flux α s - zLim α s| < η := by
      rw [eventually_all]
      intro α
      obtain ⟨Iα, hIα⟩ := hz_unif T α η hη
      exact eventually_atTop.mpr ⟨Iα, hIα⟩
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp hev
    refine ⟨I₀, fun i hi s hs ↦ ?_⟩
    rw [pi_norm_lt_iff hε]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs, (traj (ψ i)).conc_eq s j]
    change |(sys.initConc j + ∑ α : Fin M, (traj (ψ i)).flux α s * sys.stoich α j) -
      (sys.initConc j + ∑ α : Fin M, zLim α s * sys.stoich α j)| < ε
    have hdiff : (sys.initConc j + ∑ α : Fin M, (traj (ψ i)).flux α s * sys.stoich α j) -
        (sys.initConc j + ∑ α : Fin M, zLim α s * sys.stoich α j) =
        ∑ α : Fin M, ((traj (ψ i)).flux α s - zLim α s) * sys.stoich α j := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff]
    calc |∑ α : Fin M, ((traj (ψ i)).flux α s - zLim α s) * sys.stoich α j|
        ≤ ∑ α : Fin M, |((traj (ψ i)).flux α s - zLim α s) * sys.stoich α j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α : Fin M, |(traj (ψ i)).flux α s - zLim α s| * |sys.stoich α j| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ α : Fin M, η * ‖sys.stoich α‖ := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          have h2 : |sys.stoich α j| ≤ ‖sys.stoich α‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (sys.stoich α) j
          exact mul_le_mul (hI₀ i hi α s hs).le h2 (abs_nonneg _) hη.le
      _ = stoichNormConst sys * η := by
          rw [stoichNormConst_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ < Cξ * η := mul_lt_mul_of_pos_right (by linarith) hη
      _ = ε := mul_div_cancel₀ _ hCξ.ne'
  -- Uniform Cauchyness of `slow` via Gronwall stability
  have hu_cauchy : ∀ (T : ℝ≥0), ∀ ε > 0,
      ∃ I₀ : ℕ, ∀ i₁ ≥ I₀, ∀ i₂ ≥ I₀, ∀ s ≤ T,
        ‖(traj (ψ i₁)).slow s - (traj (ψ i₂)).slow s‖ < ε := by
    intro T ε hε
    let Kgr : ℝ := (stoichNormConst sys + 1) * Real.exp (sys.lipschitzConst * (T : ℝ))
    have hKgr : 0 < Kgr := mul_pos (by linarith [stoichNormConst_nonneg sys]) (Real.exp_pos _)
    let δ : ℝ := ε / (2 * Kgr)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hev : ∀ᶠ i in atTop, ∀ α : Fin M, ∀ s ≤ T,
        |(traj (ψ i)).flux α s - zLim α s| < δ / 2 := by
      rw [eventually_all]
      intro α
      obtain ⟨Iα, hIα⟩ := hz_unif T α (δ / 2) (half_pos hδ)
      exact eventually_atTop.mpr ⟨Iα, hIα⟩
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp hev
    refine ⟨I₀, fun i₁ hi₁ i₂ hi₂ s hs ↦ ?_⟩
    have hflux12 : ∀ α (r : ℝ≥0), (r : ℝ) ≤ (T : ℝ) →
        |(traj (ψ i₁)).flux α r - (traj (ψ i₂)).flux α r| ≤ δ := fun α r hr ↦ by
      have hr' : r ≤ T := NNReal.coe_le_coe.mp hr
      have h1 := hI₀ i₁ hi₁ α r hr'
      have h2 := hI₀ i₂ hi₂ α r hr'
      linarith [abs_sub_le ((traj (ψ i₁)).flux α r) (zLim α r) ((traj (ψ i₂)).flux α r),
        abs_sub_comm (zLim α r) ((traj (ψ i₂)).flux α r)]
    have hgr := pdmpTrajectory_slow_gronwall_bound sys (traj (ψ i₁)) (traj (ψ i₂)) hδ.le hflux12
      (NNReal.coe_le_coe.mpr hs)
    have hle := gronwallBound_zero_le_exp sys.lipschitzConst_nonneg (stoichNormConst_nonneg sys)
      hδ.le (NNReal.coe_le_coe.mpr hs)
    have hlt : stoichNormConst sys * Real.exp (sys.lipschitzConst * (T : ℝ)) * δ < ε := by
      have h1 : stoichNormConst sys * Real.exp (sys.lipschitzConst * (T : ℝ)) * δ ≤
          Kgr * δ := by
        dsimp only [Kgr]
        have := Real.exp_pos (sys.lipschitzConst * (T : ℝ))
        nlinarith
      have h2 : Kgr * δ = ε / 2 := by dsimp only [δ]; field_simp [hKgr.ne']
      linarith
    exact (hgr.trans hle).trans_lt hlt
  have hu_pt_lim : ∀ s : ℝ≥0, ∃ v : Fin m → ℝ,
      Tendsto (fun i ↦ (traj (ψ i)).slow s) atTop (𝓝 v) := fun s ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨I₀, hI₀⟩ := hu_cauchy s ε hε
    exact ⟨I₀, fun i₁ hi₁ i₂ hi₂ ↦ by rw [dist_eq_norm]; exact hI₀ i₁ hi₁ i₂ hi₂ s le_rfl⟩
  choose u_fun hu_lim using hu_pt_lim
  have hu_unif : ∀ (T : ℝ≥0), ∀ ε > 0,
      ∃ I₀ : ℕ, ∀ i ≥ I₀, ∀ s ≤ T, ‖(traj (ψ i)).slow s - u_fun s‖ < ε := by
    intro T ε hε
    obtain ⟨I₀, hI₀⟩ := hu_cauchy T (ε / 2) (half_pos hε)
    refine ⟨I₀, fun i hi s hs ↦ ?_⟩
    have hle : ‖(traj (ψ i)).slow s - u_fun s‖ ≤ ε / 2 := by
      have htend : Tendsto (fun j ↦ ‖(traj (ψ i)).slow s - (traj (ψ j)).slow s‖) atTop
          (𝓝 ‖(traj (ψ i)).slow s - u_fun s‖) :=
        (tendsto_const_nhds.sub (hu_lim s)).norm
      exact le_of_tendsto htend (eventually_atTop.mpr ⟨I₀, fun j hj ↦ (hI₀ i hi j hj s hs).le⟩)
    linarith
  have hu_cont : Continuous u_fun := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨I₀, hI₀⟩ := hu_unif (t₀ + 1) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp (traj (ψ I₀)).slow.continuous t₀ (ε / 3)
      (by positivity)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht ↦ ?_⟩
    have ht1 : t ≤ t₀ + 1 := NNReal.coe_le_coe.mp (by
      rw [NNReal.dist_eq] at ht; rw [NNReal.coe_add, NNReal.coe_one]
      linarith [(abs_lt.mp (ht.trans_le (min_le_right δ 1))).2])
    have ht01 : t₀ ≤ t₀ + 1 := le_add_right le_rfl
    have h1 : dist (u_fun t) ((traj (ψ I₀)).slow t) < ε / 3 := by
      rw [dist_comm, dist_eq_norm]; exact hI₀ I₀ le_rfl t ht1
    have h2 : dist ((traj (ψ I₀)).slow t) ((traj (ψ I₀)).slow t₀) < ε / 3 :=
      hball t (ht.trans_le (min_le_left δ 1))
    have h3 : dist ((traj (ψ I₀)).slow t₀) (u_fun t₀) < ε / 3 := by
      rw [dist_eq_norm]; exact hI₀ I₀ le_rfl t₀ ht01
    linarith [dist_triangle (u_fun t) ((traj (ψ I₀)).slow t) (u_fun t₀),
      dist_triangle ((traj (ψ I₀)).slow t) ((traj (ψ I₀)).slow t₀) (u_fun t₀)]
  let uLim : C(ℝ≥0, Fin m → ℝ) := ⟨u_fun, hu_cont⟩
  have hclosed := isClosed_pdmpTrajectory_uniform sys (z := zLim) (x := xLim) (u := uLim)
    (ω := fun i ↦ traj (ψ i)) hz_unif hx_unif hu_unif
  let x_lim : PdmpTrajectory sys := ⟨zLim, xLim, uLim, hclosed.1, hclosed.2⟩
  refine ⟨x_lim, φ₀ ∘ ψ, hφ₀_mono.comp hψ_mono, ?_⟩
  rw [PdmpTrajectory.isInducing_embed.tendsto_nhds_iff]
  change Tendsto (fun i ↦ ((traj (ψ i)).flux, (traj (ψ i)).conc, (traj (ψ i)).slow))
    atTop (𝓝 (zLim, xLim, uLim))
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun α ↦ ?_) (Tendsto.prodMk_nhds ?_ ?_)
  · rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.tendsto_nhds_iff]
    refine ProbabilityTheory.SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
    obtain ⟨I₀, hI₀⟩ := hz_unif T α ε hε
    exact eventually_atTop.mpr ⟨I₀, fun i hi t ht ↦ hI₀ i hi t ht⟩
  · refine ProbabilityTheory.SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
    obtain ⟨I₀, hI₀⟩ := hx_unif T ε hε
    exact eventually_atTop.mpr ⟨I₀, fun i hi t ht ↦ by rw [dist_eq_norm]; exact hI₀ i hi t ht⟩
  · rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K_cpt hK_cpt; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    rcases K_cpt.eq_empty_or_nonempty with rfl | _
    · simp
    · obtain ⟨T, hT⟩ := hK_cpt.bddAbove
      obtain ⟨I₀, hI₀⟩ := hu_unif T ε hε
      exact eventually_atTop.mpr ⟨I₀, fun i hi t ht ↦ by
        rw [dist_comm, dist_eq_norm]; exact hI₀ i hi t (hT ht)⟩

end UnboundedNCompactness

/-! ### 3. Sequential Compactness: Bounded-$N$ Case -/

section BoundedNCompactness

private def limSlowSeq {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (τ : ℕ → WithTop ℝ≥0) (c : ℕ → Fin M → ℕ) : ℕ → Fin m → ℝ
  | 0 => sys.initSlow
  | k + 1 =>
    if h : τ k ≠ ⊤ ∧ τ (k + 1) ≠ ⊤ then
      odeFlow sys (jumpConc sys N (c k)) (limSlowSeq sys N τ c k)
        ((τ (k + 1)).untop h.2 - (τ k).untop h.1)
    else limSlowSeq sys N τ c k

private lemma exists_tendsto_of_bounded_N {M d m : ℕ} (sys : PdmpSystem M d m) (L : ℝ)
    {N : ℕ → ℕ} {ω : ℕ → PoissonOmega M}
    (hN : ∀ i, 1 ≤ N i) (hω : ∀ i, ω i ∈ goodEvent sys L (N i))
    (hbdd : BddAbove (Set.range N)) :
    ∃ (xLim : PdmpTrajectory sys) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun i ↦ pdmpSamplePath sys (N (φ i)) (ω (φ i))) atTop (𝓝 xLim) := by
  obtain ⟨Nstar, φ₀, hφ₀_mono, hN_eq⟩ := exists_const_subseq_of_bddAbove hbdd
  have hNstar : 1 ≤ Nstar := hN_eq 0 ▸ hN (φ₀ 0)
  have hNstar_pos : 0 < Nstar := hNstar
  let ω' : ℕ → PoissonOmega M := ω ∘ φ₀
  have hω' : ∀ i, ω' i ∈ goodEvent sys L Nstar := fun i ↦ by
    simpa only [ω', Function.comp_apply, hN_eq i] using hω (φ₀ i)
  let D : ℕ → PiecewisePdmpData sys Nstar := fun i ↦
    sampleData sys hNstar_pos (goodEvent_isGood (hω' i))
  -- Compact countable product for jump times (via arctan) and finite jump counts
  let P : ℕ → Type := fun k ↦ Set.Icc (0 : ℝ) (Real.pi / 2) × (Fin M → Fin (k + 1))
  have : ∀ k, CompactSpace (P k) := fun k ↦
    @instCompactSpaceProd _ _ _ _ (isCompact_iff_compactSpace.mp isCompact_Icc) inferInstance
  let F : ℕ → ∀ k : ℕ, P k := fun i k ↦
    (⟨withTopToArc ((D i).τ k), withTopToArc_mem_Icc _⟩,
      fun α ↦ ⟨(D i).c k α, Nat.lt_succ_of_le (by
        simpa only [D, sampleData_c] using pdmpJumpState_count_le_step sys Nstar (ω' i) k α)⟩)
  obtain ⟨limP, -, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (∀ k : ℕ, P k))).isSeqCompact
      (fun _ ↦ Set.mem_univ _) (x := F)
  let y : ℕ → ℝ := fun k ↦ (limP k).1.1
  let cLim : ℕ → Fin M → ℕ := fun k α ↦ ((limP k).2 α).1
  have hy_mem : ∀ k, y k ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := fun k ↦ (limP k).1.2
  have hy_lim : ∀ k : ℕ,
      Tendsto (fun i ↦ withTopToArc ((D (ψ i)).τ k)) atTop (𝓝 (y k)) := fun k ↦
    continuous_subtype_val.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hψ_lim) k))
  have hc_ev : ∀ k : ℕ, ∀ᶠ i in atTop, (D (ψ i)).c k = cLim k := fun k ↦ by
    have h1 : Tendsto (fun i ↦ (F (ψ i) k).2) atTop (𝓝 (limP k).2) :=
      continuous_snd.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hψ_lim) k)
    have h2 : ∀ᶠ i in atTop, (limP k).2 = (F (ψ i) k).2 :=
      h1.eventually ((isOpen_discrete _).mem_nhds rfl)
    exact h2.mono fun i hi ↦ funext fun α ↦ congrArg Fin.val (congrFun hi.symm α)
  have hy_mono : Monotone y := fun a b hab ↦
    le_of_tendsto_of_tendsto (hy_lim a) (hy_lim b)
      (Eventually.of_forall fun i ↦ withTopToArc_strictMono.monotone ((D (ψ i)).τ_mono hab))
  have hy_zero : y 0 = 0 := by
    have h0 : (fun i ↦ withTopToArc ((D (ψ i)).τ 0)) = fun _ ↦ 0 := funext fun i ↦ by
      rw [(D (ψ i)).τ_zero]; exact Real.arctan_zero
    have hlim := hy_lim 0
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  let τLim : ℕ → WithTop ℝ≥0 := fun k ↦
    if y k < Real.pi / 2 then (Real.toNNReal (Real.tan (y k)) : WithTop ℝ≥0) else ⊤
  have hτLim_arc : ∀ k : ℕ, withTopToArc (τLim k) = y k := fun k ↦ by
    dsimp only [τLim]; split_ifs with hk
    · rw [withTopToArc_coe]
      have htan_nn : 0 ≤ Real.tan (y k) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two (hy_mem k).1 hk.le
      rw [Real.coe_toNNReal _ htan_nn,
        Real.arctan_tan (by linarith [(hy_mem k).1, Real.pi_pos]) hk]
    · exact le_antisymm (hy_mem k).2 (not_lt.mp hk) |>.symm
  have hτLim_zero : τLim 0 = (0 : WithTop ℝ≥0) := by
    simp [τLim, hy_zero, Real.pi_pos]; rfl
  have hτLim_mono : Monotone τLim := fun a b hab ↦ by
    by_contra! hgt
    exact not_le_of_gt (by rw [← hτLim_arc b, ← hτLim_arc a]; exact withTopToArc_strictMono hgt)
      (hy_mono hab)
  have hτLim_strict : ∀ k : ℕ, τLim (k + 1) ≠ ⊤ → τLim k < τLim (k + 1) := fun k hk1 ↦ by
    have hy1_lt : y (k + 1) < Real.pi / 2 := by
      rw [← hτLim_arc (k + 1)]; exact (withTopToArc_lt_pi_div_two_iff _).mpr hk1
    have hy0_lt : y k < Real.pi / 2 := (hy_mono (Nat.le_succ k)).trans_lt hy1_lt
    obtain ⟨hev0, hlim0⟩ := tendsto_untopD_of_tendsto_withTopToArc (hy_mem k).1 hy0_lt (hy_lim k)
    obtain ⟨hev1, hlim1⟩ :=
      tendsto_untopD_of_tendsto_withTopToArc (hy_mem (k + 1)).1 hy1_lt (hy_lim (k + 1))
    let t₀ : ℝ≥0 := Real.toNNReal (Real.tan (y k))
    let t₁ : ℝ≥0 := Real.toNNReal (Real.tan (y (k + 1)))
    let T : ℕ := Nat.ceil (t₁ : ℝ)
    have ht1_lt : y (k + 1) < Real.arctan ((T : ℝ) + 1) := by
      have hle : (t₁ : ℝ) < (T : ℝ) + 1 := by linarith [Nat.le_ceil (t₁ : ℝ)]
      have htan_nn : 0 ≤ Real.tan (y (k + 1)) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two (hy_mem (k + 1)).1 hy1_lt.le
      have harc : y (k + 1) = Real.arctan (t₁ : ℝ) := by
        dsimp only [t₁]; rw [Real.coe_toNNReal _ htan_nn,
          Real.arctan_tan (by linarith [(hy_mem (k + 1)).1, Real.pi_pos]) hy1_lt]
      rw [harc]; exact Real.arctan_strictMono hle
    have hev_le : ∀ᶠ i in atTop, (D (ψ i)).τ (k + 1) ≤ (((T : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
      refine ((hy_lim (k + 1)).eventually (Iio_mem_nhds ht1_lt)).mono fun i hi ↦ ?_
      have hi' : withTopToArc ((D (ψ i)).τ (k + 1)) <
          withTopToArc (((T : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
        rw [withTopToArc_coe, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
        exact hi
      exact (withTopToArc_strictMono.lt_iff_lt.mp hi').le
    have hgap_ev : ∀ᶠ i in atTop,
        2 * jumpGapRadius sys L Nstar T ≤
          ((((D (ψ i)).τ (k + 1)).untopD 0 : ℝ≥0) : ℝ) -
            ((((D (ψ i)).τ k).untopD 0 : ℝ≥0) : ℝ) := by
      filter_upwards [hev_le] with i hi
      have hi' : (pdmpJumpState sys Nstar (ω' (ψ i)) (k + 1)).time ≤
          (((T : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
        simpa only [D, sampleData_τ] using hi
      obtain ⟨htk, htk1, hgap⟩ := goodEvent_jumpGap_gt sys hNstar (hω' (ψ i)) hi'
      simp only [D, sampleData_τ]
      rw [withTop_untopD_eq_untop htk1, withTop_untopD_eq_untop htk]
      exact hgap.le
    have hdiff_lim : Tendsto (fun i ↦ ((((D (ψ i)).τ (k + 1)).untopD 0 : ℝ≥0) : ℝ) -
        ((((D (ψ i)).τ k).untopD 0 : ℝ≥0) : ℝ)) atTop (𝓝 ((t₁ : ℝ) - (t₀ : ℝ))) :=
      (NNReal.continuous_coe.continuousAt.tendsto.comp hlim1).sub
        (NNReal.continuous_coe.continuousAt.tendsto.comp hlim0)
    have hgap_lim : 2 * jumpGapRadius sys L Nstar T ≤ (t₁ : ℝ) - (t₀ : ℝ) :=
      ge_of_tendsto hdiff_lim hgap_ev
    have ht_lt : t₀ < t₁ := NNReal.coe_lt_coe.mp (by
      linarith [jumpGapRadius_pos sys L hNstar T])
    have hτ0_eq : τLim k = (t₀ : WithTop ℝ≥0) :=
      ite_eq_left_iff.mpr fun h ↦ (h hy0_lt).elim
    have hτ1_eq : τLim (k + 1) = (t₁ : WithTop ℝ≥0) :=
      ite_eq_left_iff.mpr fun h ↦ (h hy1_lt).elim
    rw [hτ0_eq, hτ1_eq, WithTop.coe_lt_coe]; exact ht_lt
  have hτLim_nonexp : ∀ T₀ : ℝ≥0, ∃ n : ℕ, (T₀ : WithTop ℝ≥0) < τLim n := fun T₀ ↦ by
    let T : ℕ := Nat.ceil (T₀ : ℝ)
    let n : ℕ := jumpStepCap sys L Nstar T + 1
    refine ⟨n, ?_⟩
    have hge_ev : ∀ i : ℕ, Real.arctan ((T : ℝ) + 1) ≤ withTopToArc ((D (ψ i)).τ n) := fun i ↦ by
      have hgt := goodEvent_jumpTime_gt sys hNstar (hω' (ψ i)) T
      have hle := (withTopToArc_strictMono hgt).le
      rw [withTopToArc_coe, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at hle
      simpa only [D, sampleData_τ, n] using hle
    have hge_y : Real.arctan ((T : ℝ) + 1) ≤ y n :=
      ge_of_tendsto (hy_lim n) (Eventually.of_forall hge_ev)
    have hlt_arc : withTopToArc (T₀ : WithTop ℝ≥0) < withTopToArc (τLim n) := by
      rw [withTopToArc_coe, hτLim_arc]
      exact (Real.arctan_strictMono (by linarith [Nat.le_ceil (T₀ : ℝ)])).trans_le hge_y
    exact withTopToArc_strictMono.lt_iff_lt.mp hlt_arc
  have hcLim_zero : cLim 0 = 0 := by
    obtain ⟨i, hi⟩ := (hc_ev 0).exists
    rw [← hi]; exact (D (ψ i)).c_zero
  have hcLim_mono : Monotone cLim := fun a b hab ↦ by
    obtain ⟨i, hia, hib⟩ := ((hc_ev a).and (hc_ev b)).exists
    rw [← hia, ← hib]; exact (D (ψ i)).c_mono hab
  let DLim : PiecewisePdmpData sys Nstar :=
    { τ := τLim
      c := cLim
      u := limSlowSeq sys Nstar τLim cLim
      τ_zero := hτLim_zero
      τ_mono := hτLim_mono
      τ_strict := hτLim_strict
      τ_nonexp := hτLim_nonexp
      c_zero := hcLim_zero
      c_mono := hcLim_mono
      u_zero := rfl
      u_succ := fun k hk0 hk1 ↦ by simp [limSlowSeq, hk0, hk1] }
  -- Local agreement with `truncTraj` on any `[0, T]`
  have htrunc_agree : ∀ T : ℝ≥0, ∃ (g : ℕ → PdmpTrajectory sys) (gLim : PdmpTrajectory sys),
      Tendsto g atTop (𝓝 gLim) ∧
      (∀ t ≤ T, (∀ α, (piecewiseTrajectory DLim).flux α t = gLim.flux α t) ∧
        (piecewiseTrajectory DLim).conc t = gLim.conc t ∧
        (piecewiseTrajectory DLim).slow t = gLim.slow t) ∧
      (∀ᶠ i in atTop, ∀ t ≤ T,
        (∀ α, (piecewiseTrajectory (D (ψ i))).flux α t = (g i).flux α t) ∧
        (piecewiseTrajectory (D (ψ i))).conc t = (g i).conc t ∧
        (piecewiseTrajectory (D (ψ i))).slow t = (g i).slow t) := fun T ↦ by
    let r : ℕ := pwIndex DLim T
    have hr_ne : DLim.τ r ≠ ⊤ := pwTime_ne_top DLim T
    have hr_lt : (T : WithTop ℝ≥0) < DLim.τ (r + 1) := lt_pwTime_succ DLim T
    have hk_ne : ∀ k : Fin (r + 1), DLim.τ k.1 ≠ ⊤ := fun k ↦
      ne_top_of_le_ne_top hr_ne (DLim.τ_mono (Nat.le_of_lt_succ k.2))
    let c_fin : Fin (r + 1) → Fin M → ℕ := fun k ↦ DLim.c k.1
    have hc_fin0 : c_fin 0 = 0 := DLim.c_zero
    have hc_fin_mono : Monotone c_fin := fun _ _ h ↦ DLim.c_mono h
    let τ_fin : {τ : Fin (r + 1) → ℝ≥0 // τ 0 = 0 ∧ StrictMono τ} :=
      ⟨fun k ↦ (DLim.τ k.1).untop (hk_ne k),
        WithTop.coe_inj.mp ((WithTop.coe_untop _ (hk_ne 0)).trans DLim.τ_zero),
        Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
          rw [← WithTop.coe_lt_coe, WithTop.coe_untop, WithTop.coe_untop]
          exact DLim.τ_strict k.1 (hk_ne k.succ)⟩
    have hτ_fin_eq : ∀ k : Fin (r + 1), DLim.τ k.1 = (τ_fin.1 k : WithTop ℝ≥0) := fun k ↦
      (WithTop.coe_untop _ (hk_ne k)).symm
    -- Eventually the first `r` jump times are finite, strictly increasing, and `T < τ (r + 1)`
    have hev_all : ∀ᶠ i in atTop,
        (∀ k : Fin (r + 1), (D (ψ i)).c k.1 = c_fin k) ∧
        (∀ k : Fin (r + 1), (D (ψ i)).τ k.1 ≠ ⊤) ∧
        (T : WithTop ℝ≥0) < (D (ψ i)).τ (r + 1) := by
      have hc_fin_ev : ∀ᶠ i in atTop, ∀ k : Fin (r + 1), (D (ψ i)).c k.1 = c_fin k := by
        rw [eventually_all]; intro k; exact hc_ev k.1
      have hne_ev : ∀ᶠ i in atTop, ∀ k : Fin (r + 1), (D (ψ i)).τ k.1 ≠ ⊤ := by
        rw [eventually_all]; intro k
        have hyk_lt : y k.1 < Real.pi / 2 := by
          rw [← hτLim_arc k.1]; exact (withTopToArc_lt_pi_div_two_iff _).mpr (hk_ne k)
        exact (tendsto_untopD_of_tendsto_withTopToArc (hy_mem k.1).1 hyk_lt (hy_lim k.1)).1
      have hT_ev : ∀ᶠ i in atTop, (T : WithTop ℝ≥0) < (D (ψ i)).τ (r + 1) := by
        have harc_lt : withTopToArc (T : WithTop ℝ≥0) < y (r + 1) := by
          rw [← hτLim_arc (r + 1)]; exact withTopToArc_strictMono hr_lt
        exact ((hy_lim (r + 1)).eventually (Ioi_mem_nhds harc_lt)).mono fun i hi ↦
          withTopToArc_strictMono.lt_iff_lt.mp hi
      exact hc_fin_ev.and (hne_ev.and hT_ev)
    classical
    let τ_seq : ℕ → {τ : Fin (r + 1) → ℝ≥0 // τ 0 = 0 ∧ StrictMono τ} := fun i ↦
      if h : ∀ k : Fin (r + 1), (D (ψ i)).τ k.1 ≠ ⊤ then
        ⟨fun k ↦ ((D (ψ i)).τ k.1).untop (h k),
          WithTop.coe_inj.mp ((WithTop.coe_untop _ (h 0)).trans (D (ψ i)).τ_zero),
          Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
            rw [← WithTop.coe_lt_coe, WithTop.coe_untop, WithTop.coe_untop]
            exact (D (ψ i)).τ_strict k.1 (h k.succ)⟩
      else τ_fin
    have hτ_seq_lim : Tendsto τ_seq atTop (𝓝 τ_fin) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro k
      have hyk_lt : y k.1 < Real.pi / 2 := by
        rw [← hτLim_arc k.1]; exact (withTopToArc_lt_pi_div_two_iff _).mpr (hk_ne k)
      have hlim_k := (tendsto_untopD_of_tendsto_withTopToArc (hy_mem k.1).1 hyk_lt (hy_lim k.1)).2
      have hval_eq : Real.toNNReal (Real.tan (y k.1)) = τ_fin.1 k := by
        apply WithTop.coe_injective
        rw [← hτ_fin_eq k]
        change (Real.toNNReal (Real.tan (y k.1)) : WithTop ℝ≥0) = τLim k.1
        exact (ite_eq_left_iff.mpr fun h ↦ (h hyk_lt).elim).symm
      rw [hval_eq] at hlim_k
      refine hlim_k.congr' (hev_all.mono fun i hi ↦ ?_)
      have hτ_val : (τ_seq i).1 k = ((D (ψ i)).τ k.1).untop (hi.2.1 k) := by
        dsimp only [τ_seq]; split_ifs with h
        · rfl
        · exact (h hi.2.1).elim
      dsimp only
      rw [hτ_val]
      exact withTop_untopD_eq_untop (hi.2.1 k)
    let g : ℕ → PdmpTrajectory sys :=
      fun i ↦ truncTraj sys Nstar r c_fin hc_fin0 hc_fin_mono (τ_seq i)
    let gLim : PdmpTrajectory sys := truncTraj sys Nstar r c_fin hc_fin0 hc_fin_mono τ_fin
    refine ⟨g, gLim,
      (continuous_truncTraj sys Nstar r c_fin hc_fin0 hc_fin_mono).continuousAt.tendsto.comp
        hτ_seq_lim,
      piecewiseTrajectory_agreeOn_truncTraj sys Nstar r DLim τ_fin c_fin hc_fin0 hc_fin_mono
        hτ_fin_eq (fun _ ↦ rfl) hr_lt,
      hev_all.mono fun i hi ↦ ?_⟩
    have hτ_i : ∀ k : Fin (r + 1), (D (ψ i)).τ k.1 = ((τ_seq i).1 k : WithTop ℝ≥0) := fun k ↦ by
      have hτ_val : (τ_seq i).1 k = ((D (ψ i)).τ k.1).untop (hi.2.1 k) := by
        dsimp only [τ_seq]; split_ifs with h
        · rfl
        · exact (h hi.2.1).elim
      rw [hτ_val, WithTop.coe_untop]
    exact piecewiseTrajectory_agreeOn_truncTraj sys Nstar r (D (ψ i)) (τ_seq i) c_fin hc_fin0
      hc_fin_mono hτ_i hi.1 hi.2.2
  -- Assemble convergence in `PdmpTrajectory sys`
  refine ⟨piecewiseTrajectory DLim, φ₀ ∘ ψ, hφ₀_mono.comp hψ_mono, ?_⟩
  have hpath_eq : (fun i ↦ pdmpSamplePath sys (N ((φ₀ ∘ ψ) i)) (ω ((φ₀ ∘ ψ) i))) =
      fun i ↦ piecewiseTrajectory (D (ψ i)) := funext fun i ↦ by
    change pdmpSamplePath sys (N (φ₀ (ψ i))) (ω (φ₀ (ψ i))) = _
    have hNi : N (φ₀ (ψ i)) = Nstar := hN_eq (ψ i)
    rw [hNi]
    exact pdmpSamplePath_eq_piecewise sys hNstar_pos (goodEvent_isGood (hω' (ψ i)))
  rw [hpath_eq, PdmpTrajectory.isInducing_embed.tendsto_nhds_iff]
  change Tendsto (fun i ↦ ((piecewiseTrajectory (D (ψ i))).flux,
      (piecewiseTrajectory (D (ψ i))).conc, (piecewiseTrajectory (D (ψ i))).slow))
    atTop (𝓝 ((piecewiseTrajectory DLim).flux, (piecewiseTrajectory DLim).conc,
      (piecewiseTrajectory DLim).slow))
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun α ↦ ?_) (Tendsto.prodMk_nhds ?_ ?_)
  · rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.tendsto_nhds_iff]
    refine tendsto_skorokhod_of_agreeOn fun T ↦ ?_
    obtain ⟨g, gLim, hg_lim, hLim_ag, hi_ag⟩ := htrunc_agree T
    refine ⟨fun i ↦ ((g i).flux α).toSkorokhod, (gLim.flux α).toSkorokhod, ?_,
      fun t ht ↦ (hLim_ag t ht).1 α, hi_ag.mono fun i hi t ht ↦ (hi t ht).1 α⟩
    exact MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp
      ((continuous_apply α).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp
          (PdmpTrajectory.isInducing_embed.continuous.continuousAt.tendsto.comp hg_lim)))
  · refine tendsto_skorokhod_of_agreeOn fun T ↦ ?_
    obtain ⟨g, gLim, hg_lim, hLim_ag, hi_ag⟩ := htrunc_agree T
    refine ⟨fun i ↦ (g i).conc, gLim.conc, ?_,
      fun t ht ↦ (hLim_ag t ht).2.1, hi_ag.mono fun i hi t ht ↦ (hi t ht).2.1⟩
    exact (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp
      (PdmpTrajectory.isInducing_embed.continuous.continuousAt.tendsto.comp hg_lim)
  · rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K_cpt hK_cpt
    rcases K_cpt.eq_empty_or_nonempty with rfl | _
    · rw [Metric.tendstoUniformlyOn_iff]; simp
    · obtain ⟨T, hT⟩ := hK_cpt.bddAbove
      obtain ⟨g, gLim, hg_lim, hLim_ag, hi_ag⟩ := htrunc_agree T
      have hgslow : Tendsto (fun i ↦ (g i).slow) atTop (𝓝 gLim.slow) :=
        (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp
          (PdmpTrajectory.isInducing_embed.continuous.continuousAt.tendsto.comp hg_lim)
      have hgunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hgslow)
        K_cpt hK_cpt
      rw [Metric.tendstoUniformlyOn_iff] at hgunif ⊢
      intro ε hε
      filter_upwards [hgunif ε hε, hi_ag] with i hgi hi_eq t ht
      rw [(hLim_ag t (hT ht)).2.2, (hi_eq t (hT ht)).2.2]
      exact hgi t ht

end BoundedNCompactness

/-! ### 4. Relative Compactness and Unconditional Exponential Tightness -/

section MainTheorem

private lemma isCompact_closure_goodTrajectorySet {M d m : ℕ} (sys : PdmpSystem M d m)
    {L : ℝ} (hL : 0 < L) :
    IsCompact (closure (⋃ (N : ℕ) (_ : 1 ≤ N), pdmpSamplePath sys N '' goodEvent sys L N)) := by
  let _ : MetricSpace (PdmpTrajectory sys) :=
    TopologicalSpace.metrizableSpaceMetric (PdmpTrajectory sys)
  let S : Set (PdmpTrajectory sys) :=
    ⋃ (N : ℕ) (_ : 1 ≤ N), pdmpSamplePath sys N '' goodEvent sys L N
  rw [isCompact_iff_isSeqCompact]
  intro v hv
  have hex : ∀ i : ℕ, ∃ u ∈ S, dist (v i) u < 1 / ((i : ℝ) + 1) := fun i ↦
    Metric.mem_closure_iff.mp (hv i) (1 / ((i : ℝ) + 1)) (by positivity)
  choose u hu_mem hu_dist using hex
  have hdecomp : ∀ i : ℕ, ∃ (N : ℕ) (ω : PoissonOmega M),
      1 ≤ N ∧ ω ∈ goodEvent sys L N ∧ pdmpSamplePath sys N ω = u i := fun i ↦ by
    obtain ⟨N, hN_mem⟩ := mem_iUnion.mp (hu_mem i)
    obtain ⟨hN1, ω, hω, heq⟩ := mem_iUnion.mp hN_mem
    exact ⟨N, ω, hN1, hω, heq⟩
  choose N ω hN hω hpath using hdecomp
  have hex_sub : ∃ (xLim : PdmpTrajectory sys) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 xLim) := by
    rcases em (BddAbove (Set.range N)) with hbdd | hunbdd
    · obtain ⟨xLim, φ, hφ, hlim⟩ := exists_tendsto_of_bounded_N sys L hN hω hbdd
      exact ⟨xLim, φ, hφ, hlim.congr fun i ↦ hpath (φ i)⟩
    · obtain ⟨xLim, φ, hφ, hlim⟩ := exists_tendsto_of_unbounded_N sys hL hN hω hunbdd
      exact ⟨xLim, φ, hφ, hlim.congr fun i ↦ hpath (φ i)⟩
  obtain ⟨xLim, φ, hφ, hu_lim⟩ := hex_sub
  have hv_lim : Tendsto (v ∘ φ) atTop (𝓝 xLim) := by
    rw [Metric.tendsto_nhds] at hu_lim ⊢
    intro ε hε
    have h1 : ∀ᶠ i in atTop, dist (u (φ i)) xLim < ε / 2 := hu_lim (ε / 2) (half_pos hε)
    obtain ⟨I₁, hI₁⟩ := exists_nat_one_div_lt (half_pos hε)
    have h2 : ∀ᶠ i in atTop, dist (v (φ i)) (u (φ i)) < ε / 2 := by
      refine eventually_atTop.mpr ⟨I₁, fun i hi ↦ ?_⟩
      have hφi : I₁ ≤ φ i := hi.trans (hφ.id_le i)
      have hdiv : 1 / ((φ i : ℝ) + 1) ≤ 1 / ((I₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hφi 1)
      exact (hu_dist (φ i)).trans_le (hdiv.trans hI₁.le)
    filter_upwards [h1, h2] with i h1i h2i
    exact (dist_triangle (v (φ i)) (u (φ i)) xLim).trans_lt (by linarith)
  exact ⟨xLim, isClosed_closure.mem_of_tendsto hv_lim (Eventually.of_forall fun i ↦ hv (φ i)),
    φ, hφ, hv_lim⟩

/-- **Unconditional exponential tightness of the coupled PDMP laws** (`arXiv:2406.12493v1`,
Section 4): for every `PdmpSystem M d m`, the family
`pdmpLaw sys` is exponentially tight on `PdmpTrajectory sys` at inverse speed
`invSpeedReal (N : ℝ)` under standard Lean axioms. -/
theorem isExponentiallyTight_pdmpLaw {M d m : ℕ} (sys : PdmpSystem M d m) :
    IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (pdmpLaw sys) := by
  rw [isExponentiallyTight_def]
  intro B
  let L : ℝ := (B : ℝ) + 1
  have hL : 0 < L := by dsimp only [L]; linarith [B.coe_nonneg]
  let S : Set (PdmpTrajectory sys) :=
    ⋃ (N : ℕ) (_ : 1 ≤ N), pdmpSamplePath sys N '' goodEvent sys L N
  refine ⟨closure S, isCompact_closure_goodTrajectorySet sys hL, ?_⟩
  have htail : ∀ᶠ N : ℕ in atTop,
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (pdmpLaw sys N (closure S)ᶜ) ≤
        ((-L : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hpre : pdmpSamplePath sys N ⁻¹' (closure S)ᶜ ⊆ (goodEvent sys L N)ᶜ := by
      intro ω hω hgood
      exact hω (subset_closure (mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨hN1, ⟨ω, hgood, rfl⟩⟩⟩))
    have hmeas_le : pdmpLaw sys N (closure S)ᶜ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by
      rw [pdmpLaw_def, Measure.map_apply (measurable_pdmpSamplePath sys N)
        isClosed_closure.isOpen_compl.measurableSet]
      exact (measure_mono hpre).trans (poissonProductMeasure_goodEvent_compl_le sys hL hN1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [invSpeedReal_mul_log_eq_of_pos hN_pos]
    have hlog := ENNReal.log_monotone hmeas_le
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    refine (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (by positivity))).trans_eq ?_
    rw [← EReal.coe_mul]
    congr 1
    field_simp [hN_pos.ne']
  refine (limsup_le_of_le (by isBoundedDefault) htail).trans_lt ?_
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
  dsimp only [L]
  linarith

end MainTheorem

end Papers.arxiv_2406_12493
