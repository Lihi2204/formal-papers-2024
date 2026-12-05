module

public import PaperLib.Analysis.Fourier.CrystallineMeasure
public import PaperLib.Analysis.Fourier.MeyerKolountzakis

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Thinned Dipole Sequences and Rapidly Decaying Wave-Packet Test Functions

Subsequence thinning, smooth compactly supported cutoff `η`, and localized Schwartz wave-packet
construction `ψ(x) = ∑' k, τ'_k^{1/3} η(λ'_k (x - λ'_k))` for Lemma 2 of S. Yu. Favorov,
*"The crystalline measure that is not a Fourier Quasicrystal"* (`arXiv:2401.01121`,
`main.tex`, lines 144–178).

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2401_01121.exists_thinned_dipole_seq`
* `Papers.arxiv_2401_01121.dipoleSmoothCutoff`
* `Papers.arxiv_2401_01121.dipolePacket`
* `Papers.arxiv_2401_01121.dipoleTestFunction`

## Source correspondence

* `main.tex` (`arXiv:2401.01121`), Proof of Lemma 2 (`\label{L2}`,
  lines 155–178): subsequence thinning (`exists_thinned_dipole_seq`), smooth cutoff
  (`dipoleSmoothCutoff`), and Schwartz wave-packet series (`dipoleTestFunction`).
-/

namespace Papers.arxiv_2401_01121

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ContDiff ENNReal SchwartzMap Topology

private lemma tau_lt_one_div_three_mul_lam {lam tau : ℝ} (hlam : 4 ≤ lam) (htau : 0 < tau)
    (hratio : Real.log tau / Real.log lam ≤ -2) : tau < 1 / (3 * lam) := by
  have hlam_pos : 0 < lam := by linarith
  have hlog_lam : 0 < Real.log lam := Real.log_pos (by linarith)
  have hlog_tau : Real.log tau ≤ -2 * Real.log lam := by
    have := (div_le_iff₀ hlog_lam).mp hratio; linarith
  have h3_lt : Real.log (3 * lam) < 2 * Real.log lam := by
    have hlt : 3 * lam < lam ^ 2 := by nlinarith
    have h1 := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow] at h1; simpa using h1
  have hlog_bound : Real.log tau < Real.log (1 / (3 * lam)) := by
    rw [one_div, Real.log_inv]; linarith
  exact (Real.log_lt_log_iff htau (by positivity)).mp hlog_bound

/-- **Subsequence thinning for Lemma 2**: given `λ_n → ∞`, `τ_n → 0`, and
`log τ_n / log λ_n → -∞`, extract a strictly increasing subsequence `m_k` such that
`λ'_{k+1} ≥ λ'_k + 1 ≥ 5`, `τ'_k < 1/(3λ'_k)`, and `τ'_{k+1} ≤ τ'_k / 64`. -/
theorem exists_thinned_dipole_seq {lam tau : ℕ → ℝ}
    (htau_pos : ∀ n, 0 < tau n)
    (htau_tendsto : Tendsto tau atTop (𝓝 0))
    (hlam_tendsto : Tendsto lam atTop atTop)
    (hratio : Tendsto (fun n ↦ Real.log (tau n) / Real.log (lam n)) atTop atBot) :
    ∃ m : ℕ → ℕ,
      StrictMono m ∧
      (∀ k, 4 ≤ lam (m k)) ∧
      (∀ k, lam (m k) + 1 ≤ lam (m (k + 1))) ∧
      (∀ k, tau (m k) < 1 / (3 * lam (m k))) ∧
      (∀ k, tau (m (k + 1)) ≤ tau (m k) / 64) := by
  have hgood : ∀ (N : ℕ) (L T : ℝ), 0 < T →
      ∃ n : ℕ, N < n ∧ L ≤ lam n ∧ tau n ≤ T ∧ Real.log (tau n) / Real.log (lam n) ≤ -2 := by
    intro N L T hT
    have hev : ∀ᶠ n in atTop,
        N < n ∧ L ≤ lam n ∧ tau n ≤ T ∧ Real.log (tau n) / Real.log (lam n) ≤ -2 := by
      refine (eventually_gt_atTop N).and ((hlam_tendsto.eventually_ge_atTop L).and ?_)
      have htau_le : ∀ᶠ n in atTop, tau n ≤ T :=
        ((tendsto_order.mp htau_tendsto).2 T hT).mono fun _ h ↦ h.le
      exact htau_le.and (hratio.eventually_le_atBot (-2))
    exact hev.exists
  obtain ⟨n₀, _, hlam₀, _, hratio₀⟩ := hgood 0 4 1 zero_lt_one
  let State := {n : ℕ // 4 ≤ lam n ∧ Real.log (tau n) / Real.log (lam n) ≤ -2}
  let nextState : State → State := fun prev ↦
    let hk := hgood prev.1 (lam prev.1 + 1) (tau prev.1 / 64)
      (div_pos (htau_pos prev.1) (by norm_num))
    ⟨Classical.choose hk,
      by linarith [prev.2.1, (Classical.choose_spec hk).2.1],
      (Classical.choose_spec hk).2.2.2⟩
  let build : ℕ → State := Nat.rec ⟨n₀, hlam₀, hratio₀⟩ (fun _ prev ↦ nextState prev)
  have hbuild_step : ∀ k : ℕ,
      (build k).1 < (build (k + 1)).1 ∧
      lam (build k).1 + 1 ≤ lam (build (k + 1)).1 ∧
      tau (build (k + 1)).1 ≤ tau (build k).1 / 64 := by
    intro k
    have hsucc : build (k + 1) = nextState (build k) := rfl
    rw [hsucc]
    dsimp only [nextState]
    set hk := hgood (build k).1 (lam (build k).1 + 1) (tau (build k).1 / 64)
      (div_pos (htau_pos (build k).1) (by norm_num))
    exact ⟨(Classical.choose_spec hk).1, (Classical.choose_spec hk).2.1,
      (Classical.choose_spec hk).2.2.1⟩
  refine ⟨fun k ↦ (build k).1, strictMono_nat_of_lt_succ fun k ↦ (hbuild_step k).1,
    fun k ↦ (build k).2.1, fun k ↦ (hbuild_step k).2.1,
    fun k ↦ tau_lt_one_div_three_mul_lam (build k).2.1 (htau_pos _) (build k).2.2,
    fun k ↦ (hbuild_step k).2.2⟩

/-- Smooth even bump function `η : ℝ → ℝ` supported in `[-5/12, 5/12] ⊂ (-1/2, 1/2)` with
`0 ≤ η x ≤ 1` everywhere and `η x = 1` for `|x| ≤ 1/3`. -/
def dipoleSmoothCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition (((5 / 12 : ℝ) ^ 2 - x ^ 2) / ((5 / 12 : ℝ) ^ 2 - (1 / 3 : ℝ) ^ 2))

private lemma dipoleSmoothCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) dipoleSmoothCutoff :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (((contDiff_const.sub (contDiff_id.pow 2))).div_const _)

/-- `dipoleSmoothCutoff x = 1` whenever `|x| ≤ 1 / 3`. -/
theorem dipoleSmoothCutoff_eq_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 3) :
    dipoleSmoothCutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : x ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- `dipoleSmoothCutoff x = 0` whenever `5 / 12 ≤ |x|`. -/
theorem dipoleSmoothCutoff_eq_zero_of_abs_ge {x : ℝ} (hx : 5 / 12 ≤ |x|) :
    dipoleSmoothCutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (5 / 12 : ℝ) ^ 2 ≤ x ^ 2 := by
    have h1 : (5 / 12 : ℝ) ^ 2 ≤ |x| ^ 2 := by nlinarith [abs_nonneg x]
    rwa [sq_abs] at h1
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

private lemma hasCompactSupport_iteratedDeriv_dipoleSmoothCutoff (n : ℕ) :
    HasCompactSupport (iteratedDeriv n dipoleSmoothCutoff) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(5 / 12 : ℝ)) (b := 5 / 12)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  apply hx
  have hev0 : dipoleSmoothCutoff =ᶠ[𝓝 x] 0 := by
    have hopen : IsOpen (Set.Icc (-(5 / 12 : ℝ)) (5 / 12))ᶜ := isClosed_Icc.isOpen_compl
    filter_upwards [hopen.mem_nhds hnot] with y hy
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hy
    have habs : 5 / 12 ≤ |y| := by
      rcases hy with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact dipoleSmoothCutoff_eq_zero_of_abs_ge habs
  exact (Filter.EventuallyEq.iteratedDeriv_eq n hev0).trans (by simp)

private def dipolePacketFun (lam tau : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (((tau k) ^ (1 / 3 : ℝ) * dipoleSmoothCutoff (lam k * (x - lam k)) : ℝ) : ℂ)

private lemma dipolePacketFun_eq_zero_of_notMem (lam tau : ℕ → ℝ) (k : ℕ) (hlam : 4 ≤ lam k)
    {x : ℝ} (hx : x ∉ Set.Ioo (lam k - 1 / (2 * lam k)) (lam k + 1 / (2 * lam k))) :
    dipolePacketFun lam tau k x = 0 := by
  have hlam_pos : 0 < lam k := by linarith
  have habs : 5 / 12 ≤ |lam k * (x - lam k)| := by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rw [abs_mul, abs_of_pos hlam_pos]
    rcases hx with hle | hge
    · rw [abs_of_nonpos (by linarith [show (0 : ℝ) < 1 / (2 * lam k) by positivity])]
      have hsub : 1 / (2 * lam k) ≤ lam k - x := by linarith
      rw [div_le_iff₀ (by positivity)] at hsub
      linarith
    · rw [abs_of_nonneg (by linarith [show (0 : ℝ) < 1 / (2 * lam k) by positivity])]
      have hsub : 1 / (2 * lam k) ≤ x - lam k := by linarith
      rw [div_le_iff₀ (by positivity)] at hsub
      linarith
  simp [dipolePacketFun, dipoleSmoothCutoff_eq_zero_of_abs_ge habs]

private lemma dipolePacketFun_contDiff (lam tau : ℕ → ℝ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (dipolePacketFun lam tau k) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (dipoleSmoothCutoff_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

private lemma dipolePacketFun_hasCompactSupport (lam tau : ℕ → ℝ) (k : ℕ) (hlam : 4 ≤ lam k) :
    HasCompactSupport (dipolePacketFun lam tau k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := lam k - 1 / (2 * lam k)) (b := lam k + 1 / (2 * lam k))) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  exact hx (dipolePacketFun_eq_zero_of_notMem lam tau k hlam
    fun hioo ↦ hnot (Set.Ioo_subset_Icc_self hioo))

/-- Single compactly supported Schwartz wave packet `τ_k^{1/3} η(λ_k (x - λ_k))` localized inside
`(λ_k - 1/(2λ_k), λ_k + 1/(2λ_k))`. -/
def dipolePacket (lam tau : ℕ → ℝ) (hlam : ∀ k, 4 ≤ lam k) (k : ℕ) : 𝓢(ℝ, ℂ) :=
  (dipolePacketFun_hasCompactSupport lam tau k (hlam k)).toSchwartzMap
    (dipolePacketFun_contDiff lam tau k)

/-- Pointwise evaluation of `dipolePacket`. -/
@[simp]
theorem dipolePacket_apply (lam tau : ℕ → ℝ) (hlam : ∀ k, 4 ≤ lam k) (k : ℕ) (x : ℝ) :
    dipolePacket lam tau hlam k x =
      (((tau k) ^ (1 / 3 : ℝ) * dipoleSmoothCutoff (lam k * (x - lam k)) : ℝ) : ℂ) := by
  simp [dipolePacket, dipolePacketFun]

/-- The topological support of `dipolePacket lam tau hlam k` lies inside
`(λ_k - 1/(2λ_k), λ_k + 1/(2λ_k))`. -/
theorem tsupport_dipolePacket_subset (lam tau : ℕ → ℝ) (hlam : ∀ k, 4 ≤ lam k) (k : ℕ) :
    tsupport ((dipolePacket lam tau hlam k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ⊆
      Set.Ioo (lam k - 1 / (2 * lam k)) (lam k + 1 / (2 * lam k)) := by
  have hlam_pos : 0 < lam k := by linarith [hlam k]
  refine (closure_minimal (fun x hx ↦ ?_)
    (isClosed_Icc (a := lam k - 5 / (12 * lam k)) (b := lam k + 5 / (12 * lam k)))).trans
    (Set.Icc_subset_Ioo
      (by have : 5 / (12 * lam k) < 1 / (2 * lam k) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
          linarith)
      (by have : 5 / (12 * lam k) < 1 / (2 * lam k) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
          linarith))
  rw [Function.mem_support] at hx
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  have habs : 5 / 12 ≤ |lam k * (x - lam k)| := by
    rw [abs_mul, abs_of_pos hlam_pos]
    rcases hnot with hlt | hgt
    · rw [abs_of_nonpos (by linarith [show (0 : ℝ) < 5 / (12 * lam k) by positivity])]
      have hsub : 5 / (12 * lam k) ≤ lam k - x := by linarith
      rw [div_le_iff₀ (by positivity)] at hsub
      linarith
    · rw [abs_of_nonneg (by linarith [show (0 : ℝ) < 5 / (12 * lam k) by positivity])]
      have hsub : 5 / (12 * lam k) ≤ x - lam k := by linarith
      rw [div_le_iff₀ (by positivity)] at hsub
      linarith
  exact hx (by simp [dipolePacket, dipolePacketFun, dipoleSmoothCutoff_eq_zero_of_abs_ge habs])

private lemma rpow_one_sixth_le {tau : ℕ → ℝ} (htau_pos : ∀ k, 0 < tau k)
    (htau_step : ∀ k, tau (k + 1) ≤ tau k / 64) (k : ℕ) :
    (tau k) ^ (1 / 6 : ℝ) ≤ (tau 0) ^ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h64 : (64 : ℝ) ^ (-(1 / 6 : ℝ)) = 1 / 2 := by
      have h26 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [h26, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (tau (k + 1)) ^ (1 / 6 : ℝ)
        ≤ (tau k / 64) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (htau_pos _).le (htau_step k) (by norm_num)
      _ = (tau k) ^ (1 / 6 : ℝ) * (64 : ℝ) ^ (-(1 / 6 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (htau_pos k).le (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 64)]
      _ = (tau k) ^ (1 / 6 : ℝ) * (1 / 2 : ℝ) := by rw [h64]
      _ ≤ ((tau 0) ^ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = (tau 0) ^ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private lemma dipolePacket_iteratedDeriv_eq (lam tau : ℕ → ℝ) (hlam : ∀ k, 4 ≤ lam k)
    (k n : ℕ) (x : ℝ) :
    iteratedDeriv n ((dipolePacket lam tau hlam k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x =
      (((tau k) ^ (1 / 3 : ℝ) * (lam k) ^ n *
        iteratedDeriv n dipoleSmoothCutoff (lam k * (x - lam k)) : ℝ) : ℂ) := by
  have hcomp :
      ((dipolePacket lam tau hlam k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
        Complex.ofRealCLM ∘
          (fun y : ℝ ↦ (tau k) ^ (1 / 3 : ℝ) * dipoleSmoothCutoff (lam k * (y - lam k))) := by
    ext y; rfl
  have hcd : ContDiff ℝ n
      (fun y : ℝ ↦ (tau k) ^ (1 / 3 : ℝ) * dipoleSmoothCutoff (lam k * (y - lam k))) :=
    (contDiff_const.mul (dipoleSmoothCutoff_contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).of_le (mod_cast le_top)
  rw [hcomp, Complex.ofRealCLM.iteratedDeriv_comp_left hcd.contDiffAt le_rfl]
  change (((iteratedDeriv n (fun y : ℝ ↦ (tau k) ^ (1 / 3 : ℝ) *
      dipoleSmoothCutoff (lam k * (y - lam k))) x : ℝ)) : ℂ) = _
  congr 1
  rw [iteratedDeriv_const_mul_field]
  have h1 :
      iteratedDeriv n (fun y : ℝ ↦ dipoleSmoothCutoff (lam k * (y - lam k))) x =
        (lam k) ^ n * iteratedDeriv n dipoleSmoothCutoff (lam k * (x - lam k)) := by
    have hshift :
        (fun y : ℝ ↦ dipoleSmoothCutoff (lam k * (y - lam k))) =
          fun y : ℝ ↦ (fun z : ℝ ↦ dipoleSmoothCutoff (lam k * z)) (y - lam k) := rfl
    rw [hshift, congrFun (iteratedDeriv_comp_sub_const
      (f := fun z : ℝ ↦ dipoleSmoothCutoff (lam k * z)) (s := lam k) (n := n)) x]
    exact congrFun (iteratedDeriv_comp_const_mul
      (dipoleSmoothCutoff_contDiff.of_le (mod_cast le_top)) (lam k)) (x - lam k)
  rw [h1]; ring

private lemma dipolePacket_decay_bound (lam tau : ℕ → ℝ)
    (hlam0 : ∀ k, 4 ≤ lam k) (htau_pos : ∀ k, 0 < tau k)
    (htau_step : ∀ k, tau (k + 1) ≤ tau k / 64)
    (hratio : Tendsto (fun k ↦ Real.log (tau k) / Real.log (lam k)) atTop atBot)
    (a n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (x : ℝ),
      ‖x‖ ^ a * ‖iteratedDeriv n ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖ ≤
        C * (1 / 2 : ℝ) ^ k := by
  have hcont_d : Continuous (fun y : ℝ ↦ ‖iteratedDeriv n dipoleSmoothCutoff y‖) :=
    Continuous.norm
      ((dipoleSmoothCutoff_contDiff.of_le (mod_cast le_top)).continuous_iteratedDeriv n le_rfl)
  have hcomp_d : HasCompactSupport (fun y : ℝ ↦ ‖iteratedDeriv n dipoleSmoothCutoff y‖) :=
    HasCompactSupport.norm (hasCompactSupport_iteratedDeriv_dipoleSmoothCutoff n)
  obtain ⟨y₀, hy₀⟩ := hcont_d.exists_forall_ge_of_hasCompactSupport hcomp_d
  set D : ℝ := ‖iteratedDeriv n dipoleSmoothCutoff y₀‖
  have hD : 0 ≤ D := norm_nonneg _
  have hev : ∀ᶠ k in atTop,
      Real.log (tau k) / Real.log (lam k) ≤ -(6 * ((a + n : ℕ) : ℝ)) :=
    hratio.eventually_le_atBot _
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  let B₀ : ℝ := Finset.sup' (Finset.range (K₀ + 1)) Finset.nonempty_range_add_one
    (fun k ↦ (tau k) ^ (1 / 6 : ℝ) * (lam k) ^ (a + n))
  set M : ℝ := max 1 B₀
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hprod_le : ∀ k : ℕ, (tau k) ^ (1 / 6 : ℝ) * (lam k) ^ (a + n) ≤ M := by
    intro k
    by_cases hk : k ≤ K₀
    · exact (Finset.le_sup' (fun j ↦ (tau j) ^ (1 / 6 : ℝ) * (lam j) ^ (a + n))
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    · push Not at hk
      have hlam_k : 4 ≤ lam k := hlam0 k
      have hlog_lam : 0 < Real.log (lam k) := Real.log_pos (by linarith)
      have hlog_tau : Real.log (tau k) ≤ -(6 * ((a + n : ℕ) : ℝ)) * Real.log (lam k) := by
        have := (div_le_iff₀ hlog_lam).mp (hK₀ k hk.le); linarith
      have h16 : (tau k) ^ (1 / 6 : ℝ) ≤ (lam k) ^ (-((a + n : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos (htau_pos k), Real.rpow_def_of_pos (by linarith)]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc (tau k) ^ (1 / 6 : ℝ) * (lam k) ^ (a + n)
          ≤ (lam k) ^ (-((a + n : ℕ) : ℝ)) * (lam k) ^ ((a + n : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_right h16 (pow_nonneg (by linarith) _)
        _ = 1 := by
            rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
        _ ≤ M := le_max_left _ _
  refine ⟨(2 : ℝ) ^ a * D * M * (tau 0) ^ (1 / 6 : ℝ),
    by have := Real.rpow_nonneg (htau_pos 0).le (1 / 6 : ℝ); positivity, fun k x ↦ ?_⟩
  by_cases hx : x ∈ Set.Ioo (lam k - 1 / (2 * lam k)) (lam k + 1 / (2 * lam k))
  · have hlam_k : 4 ≤ lam k := hlam0 k
    have hlam_pos : 0 < lam k := by linarith
    have hx_abs : ‖x‖ ≤ 2 * lam k := by
      rw [Real.norm_eq_abs, abs_le]
      have hb : 1 / (2 * lam k) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [dipolePacket_iteratedDeriv_eq lam tau hlam0 k n x, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (htau_pos k).le _),
      abs_of_nonneg (pow_nonneg hlam_pos.le n)]
    have hsplit : (tau k) ^ (1 / 3 : ℝ) = (tau k) ^ (1 / 6 : ℝ) * (tau k) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add (htau_pos k)]; norm_num
    have ht16 : 0 ≤ (tau k) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (htau_pos k).le _
    calc |x| ^ a * ((tau k) ^ (1 / 3 : ℝ) * (lam k) ^ n *
          |iteratedDeriv n dipoleSmoothCutoff (lam k * (x - lam k))|)
        ≤ (2 * lam k) ^ a * ((tau k) ^ (1 / 6 : ℝ) * (tau k) ^ (1 / 6 : ℝ) * (lam k) ^ n * D) := by
          rw [hsplit]
          refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx_abs a) ?_
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (hy₀ _) (by positivity)
      _ = (2 : ℝ) ^ a * D * ((tau k) ^ (1 / 6 : ℝ) * (lam k) ^ (a + n)) *
            (tau k) ^ (1 / 6 : ℝ) := by
          rw [mul_pow, pow_add]; ring
      _ ≤ (2 : ℝ) ^ a * D * M * ((tau 0) ^ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k) := by
          refine mul_le_mul ?_ (rpow_one_sixth_le htau_pos htau_step k) ht16 (by positivity)
          exact mul_le_mul_of_nonneg_left (hprod_le k) (by positivity)
      _ = ((2 : ℝ) ^ a * D * M * (tau 0) ^ (1 / 6 : ℝ)) * (1 / 2 : ℝ) ^ k := by ring
  · have hzero : iteratedDeriv n ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x = 0 := by
      have hev0 : ∀ᶠ y in 𝓝 x, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y = 0 := by
        have hopen : IsOpen (tsupport ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ))ᶜ :=
          (isClosed_tsupport _).isOpen_compl
        have hx_not : x ∈ (tsupport ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ))ᶜ :=
          fun hm ↦ hx (tsupport_dipolePacket_subset lam tau hlam0 k hm)
        filter_upwards [hopen.mem_nhds hx_not] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact (Filter.EventuallyEq.iteratedDeriv_eq n hev0).trans (by simp)
    rw [hzero, norm_zero, mul_zero]
    have ht0 : 0 ≤ (tau 0) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (htau_pos 0).le _
    exact mul_nonneg (by positivity) (pow_nonneg (by norm_num) k)

private lemma lam_ge_four_add_nat {lam : ℕ → ℝ} (hlam0 : ∀ k, 4 ≤ lam k)
    (hlam_step : ∀ k, lam k + 1 ≤ lam (k + 1)) (k : ℕ) : 4 + (k : ℝ) ≤ lam k := by
  induction k with
  | zero => simpa using hlam0 0
  | succ k ih =>
    push_cast
    linarith [hlam_step k]

private lemma dipolePacket_eventually_eq_zero_on_ball (lam tau : ℕ → ℝ)
    (hlam0 : ∀ k, 4 ≤ lam k) (hlam_step : ∀ k, lam k + 1 ≤ lam (k + 1)) (x₀ : ℝ) :
    ∃ N₀ : ℕ, ∀ k ≥ N₀, ∀ y ∈ Metric.ball x₀ 1,
      ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y = 0 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|x₀| + 2)
  refine ⟨N₀, fun k hk y hy ↦ ?_⟩
  apply dipolePacketFun_eq_zero_of_notMem lam tau k (hlam0 k)
  rw [Set.mem_Ioo, not_and_or, not_lt]
  left
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  have hk_cast : |x₀| + 2 < (k : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hk)
  have hlam_k := lam_ge_four_add_nat hlam0 hlam_step k
  have hb : 1 / (2 * lam k) ≤ 1 := by
    rw [div_le_one (by linarith [hlam0 k])]; linarith [hlam0 k]
  have hx₀ : x₀ ≤ |x₀| := le_abs_self x₀
  linarith [hy.2]

/-- Schwartz wave-packet test function `ψ(x) = ∑' k, τ'_k^{1/3} η(λ'_k (x - λ'_k))` constructed
from thinned sequences `(λ'_k, τ'_k)` in Lemma 2. -/
def dipoleTestFunction (lam tau : ℕ → ℝ)
    (hlam0 : ∀ k, 4 ≤ lam k) (hlam_step : ∀ k, lam k + 1 ≤ lam (k + 1))
    (htau_pos : ∀ k, 0 < tau k) (htau_step : ∀ k, tau (k + 1) ≤ tau k / 64)
    (hratio : Tendsto (fun k ↦ Real.log (tau k) / Real.log (lam k)) atTop atBot) :
    𝓢(ℝ, ℂ) where
  toFun x := ∑' k : ℕ, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x
  smooth' := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    obtain ⟨N₀, hN₀⟩ := dipolePacket_eventually_eq_zero_on_ball lam tau hlam0 hlam_step x₀
    have hev : (fun x ↦ ∑' k : ℕ, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x) =ᶠ[𝓝 x₀]
        (fun x ↦ ∑ k ∈ Finset.range N₀, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x) := by
      filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with y hy
      exact tsum_eq_sum fun k hk ↦ hN₀ k (Nat.not_lt.mp (Finset.mem_range.not.mp hk)) y hy
    exact ((ContDiff.sum fun k _ ↦
      (dipolePacket lam tau hlam0 k).smooth ⊤).contDiffAt).congr_of_eventuallyEq hev
  decay' a n := by
    obtain ⟨C, hC, hbd⟩ := dipolePacket_decay_bound lam tau hlam0 htau_pos htau_step hratio a n
    refine ⟨2 * C, fun x ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := dipolePacket_eventually_eq_zero_on_ball lam tau hlam0 hlam_step x
    have hev : (fun y ↦ ∑' k : ℕ, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) =ᶠ[𝓝 x]
        (fun y ↦ ∑ k ∈ Finset.range N₀, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) := by
      filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
      exact tsum_eq_sum fun k hk ↦ hN₀ k (Nat.not_lt.mp (Finset.mem_range.not.mp hk)) y hy
    have hderiv_eq :
        iteratedDeriv n (fun y ↦ ∑' k : ℕ, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) x =
          ∑ k ∈ Finset.range N₀,
            iteratedDeriv n ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x := by
      rw [Filter.EventuallyEq.iteratedDeriv_eq n hev,
        show (fun y ↦ ∑ k ∈ Finset.range N₀, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) =
          ∑ k ∈ Finset.range N₀, fun y ↦ ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y by
          ext y; simp]
      exact iteratedDeriv_sum (I := Finset.range N₀)
        (f := fun k y ↦ ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) (x := x)
        fun k _ ↦ ((dipolePacket lam tau hlam0 k).smooth (n : ℕ∞)).contDiffAt
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hderiv_eq]
    have hgeom : (∑ k ∈ Finset.range N₀, (1 / 2 : ℝ) ^ k) ≤ 2 := by
      calc ∑ k ∈ Finset.range N₀, (1 / 2 : ℝ) ^ k
          ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
            Summable.sum_le_tsum (Finset.range N₀) (fun _ _ ↦ by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        _ = 2 := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc ‖x‖ ^ a * ‖∑ k ∈ Finset.range N₀,
          iteratedDeriv n ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖
        ≤ ‖x‖ ^ a * ∑ k ∈ Finset.range N₀,
            ‖iteratedDeriv n ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ∑ k ∈ Finset.range N₀,
            ‖x‖ ^ a * ‖iteratedDeriv n ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range N₀, C * (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ ↦ hbd k x
      _ = C * ∑ k ∈ Finset.range N₀, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left hgeom hC
      _ = 2 * C := mul_comm _ _

/-- Finite partial sums of `dipolePacket` converge to `dipoleTestFunction` in `𝓢(ℝ, ℂ)`. -/
theorem tendsto_partial_sum_dipoleTestFunction (lam tau : ℕ → ℝ)
    (hlam0 : ∀ k, 4 ≤ lam k) (hlam_step : ∀ k, lam k + 1 ≤ lam (k + 1))
    (htau_pos : ∀ k, 0 < tau k) (htau_step : ∀ k, tau (k + 1) ≤ tau k / 64)
    (hratio : Tendsto (fun k ↦ Real.log (tau k) / Real.log (lam k)) atTop atBot) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, dipolePacket lam tau hlam0 k) atTop
      (𝓝 (dipoleTestFunction lam tau hlam0 hlam_step htau_pos htau_step hratio)) := by
  rw [(schwartz_withSeminorms ℝ ℝ ℂ).tendsto_nhds]
  intro ⟨a, n⟩ ε hε
  obtain ⟨C, hC, hbd⟩ := dipolePacket_decay_bound lam tau hlam0 htau_pos htau_step hratio a n
  have hlim : Tendsto (fun N : ℕ ↦ (2 * C) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * C)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  refine (SchwartzMap.seminorm_le_bound' ℝ a n _ (by positivity) fun x ↦ ?_).trans_lt (hN₀ N hN)
  obtain ⟨M₀, hM₀⟩ := dipolePacket_eventually_eq_zero_on_ball lam tau hlam0 hlam_step x
  let M : ℕ := max N M₀
  have hev :
      (((∑ k ∈ Finset.range N, dipolePacket lam tau hlam0 k) -
        dipoleTestFunction lam tau hlam0 hlam_step htau_pos htau_step hratio : 𝓢(ℝ, ℂ)) :
          ℝ → ℂ) =ᶠ[𝓝 x]
        fun y ↦ -(∑ k ∈ Finset.Ico N M,
          ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) := by
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    simp only [sub_apply, sum_apply, dipoleTestFunction]
    change (∑ i ∈ Finset.range N, ((dipolePacket lam tau hlam0 i : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) -
        (∑' k : ℕ, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) =
      -∑ i ∈ Finset.Ico N M, ((dipolePacket lam tau hlam0 i : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y
    have hts :
        (∑' k : ℕ, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) =
          ∑ k ∈ Finset.range M, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y :=
      tsum_eq_sum (s := Finset.range M) fun k hk ↦
        hM₀ k (le_trans (le_max_right N M₀) (Nat.not_lt.mp (Finset.mem_range.not.mp hk))) y hy
    rw [hts, ← Finset.sum_range_add_sum_Ico _ (le_max_left N M₀)]
    ring
  have hderiv_eq :
      iteratedDeriv n
          (((∑ k ∈ Finset.range N, dipolePacket lam tau hlam0 k) -
            dipoleTestFunction lam tau hlam0 hlam_step htau_pos htau_step hratio : 𝓢(ℝ, ℂ)) :
              ℝ → ℂ) x =
        -(∑ k ∈ Finset.Ico N M,
          iteratedDeriv n ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x) := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hev]
    have hneg :
        iteratedDeriv n
            (fun y ↦ -(∑ k ∈ Finset.Ico N M,
              ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y)) x =
          -(iteratedDeriv n
            (fun y ↦ ∑ k ∈ Finset.Ico N M,
              ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) x) :=
      iteratedDeriv_neg n _ x
    rw [hneg,
      show (fun y ↦ ∑ k ∈ Finset.Ico N M, ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) =
        ∑ k ∈ Finset.Ico N M, fun y ↦ ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y by
        ext y; simp]
    congr 1
    exact iteratedDeriv_sum (I := Finset.Ico N M)
      (f := fun k y ↦ ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y) (x := x)
      fun k _ ↦ ((dipolePacket lam tau hlam0 k).smooth (n : ℕ∞)).contDiffAt
  rw [hderiv_eq, norm_neg]
  have hgeom : (∑ k ∈ Finset.Ico N M, (1 / 2 : ℝ) ^ k) ≤ 2 * (1 / 2 : ℝ) ^ N := by
    have hshift :
        (∑ k ∈ Finset.Ico N M, (1 / 2 : ℝ) ^ k) =
          (1 / 2 : ℝ) ^ N * ∑ j ∈ Finset.range (M - N), (1 / 2 : ℝ) ^ j := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
    rw [hshift, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ∑ j ∈ Finset.range (M - N), (1 / 2 : ℝ) ^ j
        ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
          Summable.sum_le_tsum (Finset.range (M - N)) (fun _ _ ↦ by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc |x| ^ a * ‖∑ k ∈ Finset.Ico N M,
        iteratedDeriv n ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖
      ≤ ‖x‖ ^ a * ∑ k ∈ Finset.Ico N M,
          ‖iteratedDeriv n ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖ := by
        rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ k ∈ Finset.Ico N M,
          ‖x‖ ^ a * ‖iteratedDeriv n ((dipolePacket lam tau hlam0 k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.Ico N M, C * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ ↦ hbd k x
    _ = C * ∑ k ∈ Finset.Ico N M, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2 * (1 / 2 : ℝ) ^ N) := mul_le_mul_of_nonneg_left hgeom hC
    _ = (2 * C) * (1 / 2 : ℝ) ^ N := by ring

end

end

end Papers.arxiv_2401_01121
