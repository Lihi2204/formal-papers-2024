module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing, Hyers--Ulam stability and hyperbolicity for nonautonomous linear delay
   differential equations", arXiv:2401.10764, https://arxiv.org/abs/2401.10764, DOI:
   https://doi.org/10.1142/s0219199724500123. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10764.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponential Dichotomy Implies Hyers–Ulam Stability and Shadowing (`arXiv:2401.10764`, Theorem 1)

This module proves Theorem 1 of Backes, Dragičević, and Pituk (`arXiv:2401.10764`):
if the nonautonomous linear delay differential equation $x'(t) = L(t) x_t$ on $[0, \infty)$
with delay $r \ge 0$ and continuous $L : [0, \infty) \to \mathcal{L}(C([-r, 0], E), E)$ over a
real Banach space $E$ admits an exponential dichotomy, then it is Hyers–Ulam stable and hence
shadowable.

The proof uses elementary forward and backward telescoping along uniform partitions of $[a, b]$
together with the local Grönwall bound (`ODE.norm_sub_historySlice_le_of_isNonhomDelaySolOn`) and
requires only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without assuming
finite-dimensionality of $E$.
-/

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_10764

section Helpers

private lemma div_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    x / (1 - Real.exp (-x)) ≤ Real.exp x := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h1 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have h2 : x / Real.exp x ≤ 1 - Real.exp (-x) := by
    calc x / Real.exp x
        ≤ (Real.exp x - 1) / Real.exp x := div_le_div_of_nonneg_right h1 hexp_pos.le
      _ = 1 - Real.exp (-x) := by rw [sub_div, div_self hexp_pos.ne', Real.exp_neg, one_div]
  have h3 : 0 < 1 - Real.exp (-x) := lt_of_lt_of_le (div_pos hx hexp_pos) h2
  rw [div_le_iff₀ h3]
  calc x = (x / Real.exp x) * Real.exp x := by rw [div_mul_cancel₀ _ hexp_pos.ne']
    _ ≤ (1 - Real.exp (-x)) * Real.exp x := mul_le_mul_of_nonneg_right h2 hexp_pos.le
    _ = Real.exp x * (1 - Real.exp (-x)) := mul_comm _ _

private lemma tendsto_exp_const_mul_div_succ (c : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.exp (c * ((m : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmul : Tendsto (fun m : ℕ ↦ c * ((m : ℝ) + 1)⁻¹) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul hinv
  have hexp :
      Tendsto (fun m : ℕ ↦ Real.exp (c * ((m : ℝ) + 1)⁻¹)) atTop (𝓝 (Real.exp (c * 0))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp hmul).congr (fun _ ↦ rfl)
  simpa only [mul_zero, Real.exp_zero] using hexp

private lemma exists_normBound_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r a b : ℝ} {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (ha : 0 ≤ a) (hab : a ≤ b) (hL : ContinuousOn L (Set.Ici 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.Icc a b, ‖L τ‖ ≤ M := by
  have hLc : ContinuousOn (fun τ ↦ ‖L τ‖) (Set.Icc a b) :=
    ((hL.mono (Set.Ici_subset_Ici.mpr ha)).mono Set.Icc_subset_Ici_self).norm
  obtain ⟨τ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hLc
  exact ⟨‖L τ₀‖, norm_nonneg _, fun τ hτ ↦ hmax hτ⟩

private lemma norm_historySlice_sub_delayEvolOp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {r a b s t M δ : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {z y : ℝ → E}
    (hL : ContinuousOn L (Set.Ici 0)) (hz_cont : ContinuousOn z (Set.Ici 0))
    (hy_sol : ODE.IsNonhomDelaySolOn r L z 0 y) (hz_bdd : ∀ τ ≥ 0, ‖z τ‖ ≤ δ)
    (ha : 0 ≤ a) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hM : 0 ≤ M) (hLM : ∀ τ ∈ Set.Icc a b, ‖L τ‖ ≤ M) :
    ‖ODE.historySlice r y t - ODE.delayEvolOp r L t s (ODE.historySlice r y s)‖ ≤
      (t - s) * δ * Real.exp (M * (t - s)) := by
  have hs0 : 0 ≤ s := le_trans ha has
  have hLs : ContinuousOn L (Set.Ici s) := hL.mono (Set.Ici_subset_Ici.mpr hs0)
  have hzs : ContinuousOn z (Set.Ici s) := hz_cont.mono (Set.Ici_subset_Ici.mpr hs0)
  have hys : ODE.IsNonhomDelaySolOn r L z s y := hy_sol.mono hs0
  let x := ODE.homDelaySol r L s (ODE.historySlice r y s)
  have hx_spec := ODE.homDelaySol_spec hr hLs (ODE.historySlice r y s)
  have hLMst : ∀ τ ∈ Set.Icc s t, ‖L τ‖ ≤ M :=
    fun τ hτ ↦ hLM τ ⟨le_trans has hτ.1, le_trans hτ.2 htb⟩
  have hgron := ODE.norm_sub_historySlice_le_of_isNonhomDelaySolOn hr hst hLs hzs
    continuous_zero.continuousOn hys hx_spec.1 hM hLMst t ⟨hst, le_rfl⟩
  rw [ODE.delayEvolOp_apply hr hst hLs]
  have hint_le : ∫ τ in s..t, ‖z τ - (0 : ℝ → E) τ‖ ≤ (t - s) * δ := by
    have hi1 : IntervalIntegrable (fun τ ↦ ‖z τ - (0 : ℝ → E) τ‖) MeasureTheory.volume s t := by
      have hc : ContinuousOn (fun τ ↦ ‖z τ - (0 : ℝ → E) τ‖) (Set.Icc s t) :=
        ((hzs.mono Set.Icc_subset_Ici_self).sub continuous_zero.continuousOn).norm
      exact (Set.uIcc_of_le hst ▸ hc).intervalIntegrable
    have hpt : ∀ τ ∈ Set.Icc s t, ‖z τ - (0 : ℝ → E) τ‖ ≤ δ := fun τ hτ ↦ by
      simpa only [Pi.zero_apply, sub_zero] using hz_bdd τ (le_trans hs0 hτ.1)
    have hmono := intervalIntegral.integral_mono_on hst hi1 intervalIntegrable_const hpt
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
  calc ‖ODE.historySlice r y t - ODE.historySlice r x t‖
      ≤ (‖ODE.historySlice r y s - ODE.historySlice r x s‖ +
          ∫ τ in s..t, ‖z τ - (0 : ℝ → E) τ‖) * Real.exp (M * (t - s)) := hgron
    _ = (∫ τ in s..t, ‖z τ - (0 : ℝ → E) τ‖) * Real.exp (M * (t - s)) := by
          rw [hx_spec.2, sub_self, norm_zero, zero_add]
    _ ≤ (t - s) * δ * Real.exp (M * (t - s)) :=
          mul_le_mul_of_nonneg_right hint_le (Real.exp_pos _).le

private lemma idempotent_apply_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP : IsIdempotentElem P) (x : X) : P (P x) = P x := by
  simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq x

private lemma sub_idempotent_mem_ker {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP : IsIdempotentElem P) (x : X) :
    (ContinuousLinearMap.id ℝ X - P) x ∈ LinearMap.ker (P : X →ₗ[ℝ] X) := by
  simp [idempotent_apply_self hP x]

private lemma forward_telescope_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r a b D lam δ : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    {P : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E)}
    (hL : ContinuousOn L (Set.Ici 0)) (hD : 0 < D) (hlam : 0 < lam)
    (hcomm : ∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
      (ODE.delayEvolOp r L t s).comp (P s) = (P t).comp (ODE.delayEvolOp r L t s))
    (hfwd : ∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
      ‖(ODE.delayEvolOp r L t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s)))
    {z y : ℝ → E} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hy_sol : ODE.IsNonhomDelaySolOn r L z 0 y)
    (hδ : 0 ≤ δ) (hz_bdd : ∀ τ ≥ 0, ‖z τ‖ ≤ δ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖P b (ODE.historySlice r y b) -
        ODE.delayEvolOp r L b a (P a (ODE.historySlice r y a))‖ ≤
      (D * δ / lam) * (1 - Real.exp (-lam * (b - a))) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [ODE.delayEvolOp_self hr (hL.mono (Set.Ici_subset_Ici.mpr ha)),
      ContinuousLinearMap.id_apply, sub_self, norm_zero]
    simp
  obtain ⟨M, hM, hLM⟩ := exists_normBound_on_Icc ha hab hL
  let T := ODE.delayEvolOp r L
  let φ := ODE.historySlice r y
  have h_approx : ∀ m : ℕ,
      ‖P b (φ b) - T b a (P a (φ a))‖ ≤
        (D * δ / lam) * (1 - Real.exp (-lam * (b - a))) *
          Real.exp ((lam + M) * (b - a) * ((m : ℝ) + 1)⁻¹) := by
    intro m
    let n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let h : ℝ := (b - a) / (n : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab_lt) hn_pos
    let τ : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
    have hτ0 : τ 0 = a := by simp [τ]
    have hτn : τ n = b := by
      dsimp [τ, h]
      rw [mul_div_cancel₀ _ hn_pos.ne']
      ring
    have hτ_mono : ∀ {k l : ℕ}, k ≤ l → τ k ≤ τ l := fun hkl ↦ by
      dsimp [τ]
      gcongr
    have hτ_le_b : ∀ {k : ℕ}, k ≤ n → τ k ≤ b := fun hk ↦ (hτ_mono hk).trans_eq hτn
    have ha_le_τ : ∀ k : ℕ, a ≤ τ k := fun k ↦ hτ0.symm.trans_le (hτ_mono (Nat.zero_le k))
    let u : ℕ → C(Set.Icc (-r) (0 : ℝ), E) := fun k ↦ T b (τ k) (P (τ k) (φ (τ k)))
    have hun : u n = P b (φ b) := by
      dsimp [u, T]
      rw [hτn, ODE.delayEvolOp_self hr (hL.mono (Set.Ici_subset_Ici.mpr (le_trans ha hab))),
        ContinuousLinearMap.id_apply]
    have hu0 : u 0 = T b a (P a (φ a)) := by
      dsimp [u]
      rw [hτ0]
    have htele : P b (φ b) - T b a (P a (φ a)) = ∑ k ∈ Finset.range n, (u (k + 1) - u k) := by
      rw [← hun, ← hu0, Finset.sum_range_sub]
    have hterm : ∀ k ∈ Finset.range n,
        ‖u (k + 1) - u k‖ ≤
          D * h * δ * Real.exp (M * h) * (Real.exp (-lam * h)) ^ (n - 1 - k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk1 : k + 1 ≤ n := hk
      have hτk_nonneg : 0 ≤ τ k := le_trans ha (ha_le_τ k)
      have hτk1_nonneg : 0 ≤ τ (k + 1) := le_trans ha (ha_le_τ (k + 1))
      have hτ_step : τ k ≤ τ (k + 1) := hτ_mono (Nat.le_succ k)
      have hτk1_le_b : τ (k + 1) ≤ b := hτ_le_b hk1
      have hcomp_eq : T b (τ k) = (T b (τ (k + 1))).comp (T (τ (k + 1)) (τ k)) :=
        (ODE.delayEvolOp_comp hr hτ_step hτk1_le_b
          (hL.mono (Set.Ici_subset_Ici.mpr hτk_nonneg))).symm
      have huk : u k = T b (τ (k + 1)) (P (τ (k + 1)) (T (τ (k + 1)) (τ k) (φ (τ k)))) := by
        dsimp [u]
        rw [hcomp_eq, ContinuousLinearMap.comp_apply]
        have hcm := DFunLike.congr_fun
          (hcomm (τ (k + 1)) hτk1_nonneg (τ k) hτk_nonneg hτ_step) (φ (τ k))
        simp only [ContinuousLinearMap.comp_apply] at hcm
        rw [hcm]
      have hdiff : u (k + 1) - u k =
          ((T b (τ (k + 1))).comp (P (τ (k + 1))))
            (φ (τ (k + 1)) - T (τ (k + 1)) (τ k) (φ (τ k))) := by
        rw [huk]
        dsimp [u]
        simp only [← map_sub]
      rw [hdiff]
      have h_op := hfwd b (le_trans ha hab) (τ (k + 1)) hτk1_nonneg hτk1_le_b
      have h_loc := norm_historySlice_sub_delayEvolOp_le hr hL hz_cont hy_sol hz_bdd ha
        (ha_le_τ k) hτ_step hτk1_le_b hM hLM
      have hstep_sub : τ (k + 1) - τ k = h := by
        dsimp [τ]
        push_cast
        ring
      have hb_sub : b - τ (k + 1) = ((n - 1 - k : ℕ) : ℝ) * h := by
        rw [← hτn]
        dsimp [τ]
        have hnat : n - 1 - k + (k + 1) = n := by omega
        have hcast : ((n - 1 - k + (k + 1) : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast hnat
        push_cast at hcast
        have hk_sub : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + 1) := by linarith
        rw [hk_sub]
        push_cast
        ring
      rw [hstep_sub] at h_loc
      have hexp_pow :
          Real.exp (-lam * (b - τ (k + 1))) = (Real.exp (-lam * h)) ^ (n - 1 - k) := by
        rw [hb_sub, ← Real.exp_nat_mul]
        congr 1
        ring
      calc ‖((T b (τ (k + 1))).comp (P (τ (k + 1))))
              (φ (τ (k + 1)) - T (τ (k + 1)) (τ k) (φ (τ k)))‖
          ≤ ‖(T b (τ (k + 1))).comp (P (τ (k + 1)))‖ *
              ‖φ (τ (k + 1)) - T (τ (k + 1)) (τ k) (φ (τ k))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (D * Real.exp (-lam * (b - τ (k + 1)))) * (h * δ * Real.exp (M * h)) :=
            mul_le_mul h_op h_loc (norm_nonneg _)
              (mul_nonneg hD.le (Real.exp_pos _).le)
        _ = D * h * δ * Real.exp (M * h) * (Real.exp (-lam * h)) ^ (n - 1 - k) := by
            rw [hexp_pow]
            ring
    let q : ℝ := Real.exp (-lam * h)
    have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hq_ne : q ≠ 1 := hq_lt_one.ne
    have hq_pow : q ^ n = Real.exp (-lam * (b - a)) := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [h]
      field_simp [hn_pos.ne']
    have hsum_geom :
        ∑ k ∈ Finset.range n, q ^ (n - 1 - k) =
          (1 - Real.exp (-lam * (b - a))) / (1 - q) := by
      rw [Finset.sum_range_reflect (fun j ↦ q ^ j) n, geom_sum_eq hq_ne, hq_pow,
        ← neg_div_neg_eq, neg_sub, neg_sub]
    calc ‖P b (φ b) - T b a (P a (φ a))‖
        = ‖∑ k ∈ Finset.range n, (u (k + 1) - u k)‖ := by rw [htele]
      _ ≤ ∑ k ∈ Finset.range n, ‖u (k + 1) - u k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, D * h * δ * Real.exp (M * h) * q ^ (n - 1 - k) :=
            Finset.sum_le_sum hterm
      _ = D * h * δ * Real.exp (M * h) * ∑ k ∈ Finset.range n, q ^ (n - 1 - k) := by
            rw [← Finset.mul_sum]
      _ = (D * δ / lam) * (1 - Real.exp (-lam * (b - a))) *
            ((lam * h) / (1 - Real.exp (-lam * h))) * Real.exp (M * h) := by
            rw [hsum_geom]
            dsimp [q]
            field_simp [hlam.ne']
      _ ≤ (D * δ / lam) * (1 - Real.exp (-lam * (b - a))) *
            Real.exp (lam * h) * Real.exp (M * h) := by
            have h1 : 0 ≤ (D * δ / lam) * (1 - Real.exp (-lam * (b - a))) := by
              have hexp_le : Real.exp (-lam * (b - a)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith)
              exact mul_nonneg (div_nonneg (mul_nonneg hD.le hδ) hlam.le) (sub_nonneg.mpr hexp_le)
            have hdiv : (lam * h) / (1 - Real.exp (-lam * h)) ≤ Real.exp (lam * h) := by
              simpa only [neg_mul] using div_one_sub_exp_neg_le (mul_pos hlam hh_pos)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv h1) (Real.exp_pos _).le
      _ = (D * δ / lam) * (1 - Real.exp (-lam * (b - a))) *
            Real.exp ((lam + M) * (b - a) * ((m : ℝ) + 1)⁻¹) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            dsimp [h, n]
            push_cast
            ring
  have htend :
      Tendsto (fun m : ℕ ↦ (D * δ / lam) * (1 - Real.exp (-lam * (b - a))) *
        Real.exp ((lam + M) * (b - a) * ((m : ℝ) + 1)⁻¹))
        atTop (𝓝 ((D * δ / lam) * (1 - Real.exp (-lam * (b - a))))) := by
    simpa only [mul_one] using tendsto_const_nhds.mul
      (tendsto_exp_const_mul_div_succ ((lam + M) * (b - a)))
  exact ge_of_tendsto htend (Eventually.of_forall h_approx)

private lemma contEvolBack_sub_proj_evol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r c s t : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    {P : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E)}
    (hL : ContinuousOn L (Set.Ici 0))
    (hidem : ∀ u ≥ 0, IsIdempotentElem (P u))
    (hcomm : ∀ u ≥ 0, ∀ v ≥ 0, v ≤ u →
      (ODE.delayEvolOp r L u v).comp (P v) = (P u).comp (ODE.delayEvolOp r L u v))
    (hker : ∀ u ≥ 0, ∀ v ≥ 0, v ≤ u →
      Dynamics.RestrictsToKerEquiv (ODE.delayEvolOp r L u v) (P v) (P u))
    (hc : 0 ≤ c) (hcs : c ≤ s) (hst : s ≤ t) (w : C(Set.Icc (-r) (0 : ℝ), E)) :
    Dynamics.contEvolBack (ODE.delayEvolOp r L) P c t
        ((ContinuousLinearMap.id ℝ (C(Set.Icc (-r) (0 : ℝ), E)) - P t)
          (ODE.delayEvolOp r L t s w)) =
      Dynamics.contEvolBack (ODE.delayEvolOp r L) P c s
        ((ContinuousLinearMap.id ℝ (C(Set.Icc (-r) (0 : ℝ), E)) - P s) w) := by
  let T := ODE.delayEvolOp r L
  let B := Dynamics.contEvolBack T P
  let Q : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E) :=
    fun u ↦ ContinuousLinearMap.id ℝ (C(Set.Icc (-r) (0 : ℝ), E)) - P u
  have hs0 : 0 ≤ s := le_trans hc hcs
  have ht0 : 0 ≤ t := le_trans hs0 hst
  have hQ_comm : Q t (T t s w) = T t s (Q s w) := by
    simp only [Q, FunLike.coe_sub, ContinuousLinearMap.id_apply, Pi.sub_apply, map_sub]
    have hcm := DFunLike.congr_fun (hcomm t ht0 s hs0 hst) w
    simp only [ContinuousLinearMap.comp_apply] at hcm
    rw [hcm]
  have hmem : Q s w ∈ LinearMap.ker (P s : C(Set.Icc (-r) (0 : ℝ), E) →ₗ[ℝ]
      C(Set.Icc (-r) (0 : ℝ), E)) :=
    sub_idempotent_mem_ker (hidem s hs0) w
  have hB_comp : (B c s).comp (B s t) = B c t :=
    Dynamics.contEvolBack_comp
      (ODE.delayEvolOp_comp hr hcs hst (hL.mono (Set.Ici_subset_Ici.mpr hc)))
      (hidem s hs0) (hidem t ht0) (hker s hs0 c hc hcs) (hker t ht0 s hs0 hst)
  calc B c t (Q t (T t s w))
      = B c s (B s t (Q t (T t s w))) := by
          rw [← hB_comp, ContinuousLinearMap.comp_apply]
    _ = B c s (B s t (T t s (Q s w))) := by rw [hQ_comm]
    _ = B c s (Q s w) := by
          rw [Dynamics.contEvolBack_apply_evol_of_mem_ker (hidem t ht0)
            (hker t ht0 s hs0 hst) hmem]

private lemma backward_telescope_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r c a b D lam δ : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    {P : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E)}
    (hL : ContinuousOn L (Set.Ici 0)) (hD : 0 < D) (hlam : 0 < lam)
    (hidem : ∀ u ≥ 0, IsIdempotentElem (P u))
    (hcomm : ∀ u ≥ 0, ∀ v ≥ 0, v ≤ u →
      (ODE.delayEvolOp r L u v).comp (P v) = (P u).comp (ODE.delayEvolOp r L u v))
    (hker : ∀ u ≥ 0, ∀ v ≥ 0, v ≤ u →
      Dynamics.RestrictsToKerEquiv (ODE.delayEvolOp r L u v) (P v) (P u))
    (hbwd : ∀ u ≥ 0, ∀ v ≥ 0, u ≤ v →
      ‖(Dynamics.contEvolBack (ODE.delayEvolOp r L) P u v).comp
          (ContinuousLinearMap.id ℝ _ - P v)‖ ≤ D * Real.exp (-lam * (v - u)))
    {z y : ℝ → E} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hy_sol : ODE.IsNonhomDelaySolOn r L z 0 y)
    (hδ : 0 ≤ δ) (hz_bdd : ∀ τ ≥ 0, ‖z τ‖ ≤ δ)
    (hc : 0 ≤ c) (hca : c ≤ a) (hab : a ≤ b) :
    ‖Dynamics.contEvolBack (ODE.delayEvolOp r L) P c b
          ((ContinuousLinearMap.id ℝ (C(Set.Icc (-r) (0 : ℝ), E)) - P b)
            (ODE.historySlice r y b)) -
        Dynamics.contEvolBack (ODE.delayEvolOp r L) P c a
          ((ContinuousLinearMap.id ℝ (C(Set.Icc (-r) (0 : ℝ), E)) - P a)
            (ODE.historySlice r y a))‖ ≤
      (D * δ / lam) * (Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c))) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [sub_self, norm_zero, sub_self, mul_zero]
  have ha : 0 ≤ a := le_trans hc hca
  obtain ⟨M, hM, hLM⟩ := exists_normBound_on_Icc ha hab hL
  let T := ODE.delayEvolOp r L
  let B := Dynamics.contEvolBack T P
  let Q : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E) :=
    fun u ↦ ContinuousLinearMap.id ℝ (C(Set.Icc (-r) (0 : ℝ), E)) - P u
  let φ := ODE.historySlice r y
  have h_approx : ∀ m : ℕ,
      ‖B c b (Q b (φ b)) - B c a (Q a (φ a))‖ ≤
        (D * δ / lam) * (Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c))) *
          Real.exp ((lam + M) * (b - a) * ((m : ℝ) + 1)⁻¹) := by
    intro m
    let n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let h : ℝ := (b - a) / (n : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab_lt) hn_pos
    let τ : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
    have hτ0 : τ 0 = a := by simp [τ]
    have hτn : τ n = b := by
      dsimp [τ, h]
      rw [mul_div_cancel₀ _ hn_pos.ne']
      ring
    have hτ_mono : ∀ {k l : ℕ}, k ≤ l → τ k ≤ τ l := fun hkl ↦ by
      dsimp [τ]
      gcongr
    have hτ_le_b : ∀ {k : ℕ}, k ≤ n → τ k ≤ b := fun hk ↦ (hτ_mono hk).trans_eq hτn
    have ha_le_τ : ∀ k : ℕ, a ≤ τ k := fun k ↦ hτ0.symm.trans_le (hτ_mono (Nat.zero_le k))
    let v : ℕ → C(Set.Icc (-r) (0 : ℝ), E) := fun k ↦ B c (τ k) (Q (τ k) (φ (τ k)))
    have hvn : v n = B c b (Q b (φ b)) := by dsimp [v]; rw [hτn]
    have hv0 : v 0 = B c a (Q a (φ a)) := by dsimp [v]; rw [hτ0]
    have htele : B c b (Q b (φ b)) - B c a (Q a (φ a)) =
        ∑ k ∈ Finset.range n, (v (k + 1) - v k) := by
      rw [← hvn, ← hv0, Finset.sum_range_sub]
    have hterm : ∀ k ∈ Finset.range n,
        ‖v (k + 1) - v k‖ ≤
          D * Real.exp (-lam * (a - c)) * Real.exp (-lam * h) * h * δ * Real.exp (M * h) *
            (Real.exp (-lam * h)) ^ k := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk1 : k + 1 ≤ n := hk
      have hτk_nonneg : 0 ≤ τ k := le_trans ha (ha_le_τ k)
      have hτk1_nonneg : 0 ≤ τ (k + 1) := le_trans ha (ha_le_τ (k + 1))
      have hτ_step : τ k ≤ τ (k + 1) := hτ_mono (Nat.le_succ k)
      have hτk1_le_b : τ (k + 1) ≤ b := hτ_le_b hk1
      have hvk : v k = B c (τ (k + 1)) (Q (τ (k + 1)) (T (τ (k + 1)) (τ k) (φ (τ k)))) := by
        dsimp [v]
        exact (contEvolBack_sub_proj_evol hr hL hidem hcomm hker hc
          (le_trans hca (ha_le_τ k)) hτ_step (φ (τ k))).symm
      have hdiff : v (k + 1) - v k =
          ((B c (τ (k + 1))).comp (Q (τ (k + 1))))
            (φ (τ (k + 1)) - T (τ (k + 1)) (τ k) (φ (τ k))) := by
        rw [hvk]
        dsimp [v]
        simp only [← map_sub]
      rw [hdiff]
      have h_op := hbwd c hc (τ (k + 1)) hτk1_nonneg (le_trans hca (ha_le_τ (k + 1)))
      have h_loc := norm_historySlice_sub_delayEvolOp_le hr hL hz_cont hy_sol hz_bdd ha
        (ha_le_τ k) hτ_step hτk1_le_b hM hLM
      have hstep_sub : τ (k + 1) - τ k = h := by
        dsimp [τ]
        push_cast
        ring
      rw [hstep_sub] at h_loc
      have hexp_split : Real.exp (-lam * (τ (k + 1) - c)) =
          Real.exp (-lam * (a - c)) * Real.exp (-lam * h) * (Real.exp (-lam * h)) ^ k := by
        have hsub : τ (k + 1) - c = (a - c) + h + (k : ℝ) * h := by
          dsimp [τ]
          push_cast
          ring
        rw [hsub, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc ‖((B c (τ (k + 1))).comp (Q (τ (k + 1))))
              (φ (τ (k + 1)) - T (τ (k + 1)) (τ k) (φ (τ k)))‖
          ≤ ‖(B c (τ (k + 1))).comp (Q (τ (k + 1)))‖ *
              ‖φ (τ (k + 1)) - T (τ (k + 1)) (τ k) (φ (τ k))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (D * Real.exp (-lam * (τ (k + 1) - c))) * (h * δ * Real.exp (M * h)) :=
            mul_le_mul h_op h_loc (norm_nonneg _)
              (mul_nonneg hD.le (Real.exp_pos _).le)
        _ = D * Real.exp (-lam * (a - c)) * Real.exp (-lam * h) * h * δ * Real.exp (M * h) *
              (Real.exp (-lam * h)) ^ k := by
            rw [hexp_split]
            ring
    let q : ℝ := Real.exp (-lam * h)
    have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hq_ne : q ≠ 1 := hq_lt_one.ne
    have hq_pow : q ^ n = Real.exp (-lam * (b - a)) := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [h]
      field_simp [hn_pos.ne']
    have hsum_geom : ∑ k ∈ Finset.range n, q ^ k = (1 - Real.exp (-lam * (b - a))) / (1 - q) := by
      rw [geom_sum_eq hq_ne, hq_pow, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hexp_diff : Real.exp (-lam * (a - c)) * (1 - Real.exp (-lam * (b - a))) =
        Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    have hexp_diff_nonneg : 0 ≤ Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c)) := by
      rw [sub_nonneg]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ‖B c b (Q b (φ b)) - B c a (Q a (φ a))‖
        = ‖∑ k ∈ Finset.range n, (v (k + 1) - v k)‖ := by rw [htele]
      _ ≤ ∑ k ∈ Finset.range n, ‖v (k + 1) - v k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n,
            D * Real.exp (-lam * (a - c)) * q * h * δ * Real.exp (M * h) * q ^ k :=
            Finset.sum_le_sum hterm
      _ = D * Real.exp (-lam * (a - c)) * q * h * δ * Real.exp (M * h) *
            ∑ k ∈ Finset.range n, q ^ k := by rw [← Finset.mul_sum]
      _ = (D * δ / lam) * (Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c))) *
            q * ((lam * h) / (1 - q)) * Real.exp (M * h) := by
            rw [hsum_geom, ← hexp_diff]
            field_simp [hlam.ne']
      _ ≤ (D * δ / lam) * (Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c))) *
            1 * Real.exp (lam * h) * Real.exp (M * h) := by
            have h1 : 0 ≤ (D * δ / lam) *
                (Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c))) :=
              mul_nonneg (div_nonneg (mul_nonneg hD.le hδ) hlam.le) hexp_diff_nonneg
            have hdiv : (lam * h) / (1 - q) ≤ Real.exp (lam * h) := by
              simpa only [q, neg_mul] using div_one_sub_exp_neg_le (mul_pos hlam hh_pos)
            have hmul1 :
                (D * δ / lam) * (Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c))) * q ≤
                  (D * δ / lam) * (Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c))) * 1 :=
              mul_le_mul_of_nonneg_left hq_lt_one.le h1
            have hmul2 := mul_le_mul hmul1 hdiv (div_nonneg (mul_pos hlam hh_pos).le
              (sub_pos.mpr hq_lt_one).le) (mul_nonneg h1 zero_le_one)
            exact mul_le_mul_of_nonneg_right hmul2 (Real.exp_pos _).le
      _ = (D * δ / lam) * (Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c))) *
            Real.exp ((lam + M) * (b - a) * ((m : ℝ) + 1)⁻¹) := by
            rw [mul_one, mul_assoc, ← Real.exp_add]
            congr 2
            dsimp [h, n]
            push_cast
            ring
  have htend :
      Tendsto (fun m : ℕ ↦ (D * δ / lam) *
        (Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c))) *
        Real.exp ((lam + M) * (b - a) * ((m : ℝ) + 1)⁻¹))
        atTop (𝓝 ((D * δ / lam) * (Real.exp (-lam * (a - c)) - Real.exp (-lam * (b - c))))) := by
    simpa only [mul_one] using tendsto_const_nhds.mul
      (tendsto_exp_const_mul_div_succ ((lam + M) * (b - a)))
  exact ge_of_tendsto htend (Eventually.of_forall h_approx)

private lemma evol_apply_contEvolBack_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r t s : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    {P : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E)}
    (hL : ContinuousOn L (Set.Ici 0))
    (hidem : ∀ u ≥ 0, IsIdempotentElem (P u))
    (hker : ∀ u ≥ 0, ∀ v ≥ 0, v ≤ u →
      Dynamics.RestrictsToKerEquiv (ODE.delayEvolOp r L u v) (P v) (P u))
    (ht : 0 ≤ t) (hts : t ≤ s) (w : C(Set.Icc (-r) (0 : ℝ), E)) :
    ODE.delayEvolOp r L t 0 (Dynamics.contEvolBack (ODE.delayEvolOp r L) P 0 s w) =
      Dynamics.contEvolBack (ODE.delayEvolOp r L) P t s w := by
  let T := ODE.delayEvolOp r L
  let B := Dynamics.contEvolBack T P
  have hs0 : 0 ≤ s := le_trans ht hts
  have hB_comp : (B 0 t).comp (B t s) = B 0 s :=
    Dynamics.contEvolBack_comp (ODE.delayEvolOp_comp hr ht hts hL)
      (hidem t ht) (hidem s hs0) (hker t ht 0 le_rfl ht) (hker s hs0 t ht hts)
  calc T t 0 (B 0 s w)
      = T t 0 (B 0 t (B t s w)) := by rw [← hB_comp, ContinuousLinearMap.comp_apply]
    _ = (ContinuousLinearMap.id ℝ (C(Set.Icc (-r) (0 : ℝ), E)) - P t) (B t s w) :=
          Dynamics.apply_contEvolBack (hidem t ht) (hker t ht 0 le_rfl ht) (B t s w)
    _ = B t s w := by simp [B]

end Helpers

public section

/-- **Theorem 1 (part 1, Hyers–Ulam stability)** (`\label{T1}`, citing
`[BDPS, Theorem 2.3 (\gamma = 0, f \equiv 0)]`): if the nonautonomous linear delay differential
equation $x'(t) = L(t) x_t$ on $[0, \infty)$ admits an exponential dichotomy, then it is
Hyers–Ulam stable. -/
theorem hasExponentialDichotomy_implies_hyersUlamStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici 0))
    (hdich : HasExponentialDichotomy r L) :
    IsHyersUlamStable r L := by
  rw [isHyersUlamStable_iff]
  obtain ⟨P, D, lam, hD, hlam, hidem, hcomm, hker, hfwd, hbwd⟩ :=
    hasExponentialDichotomy_iff_projections.mp hdich
  let T := ODE.delayEvolOp r L
  let B := Dynamics.contEvolBack T P
  let Q : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E) :=
    fun s ↦ ContinuousLinearMap.id ℝ (C(Set.Icc (-r) (0 : ℝ), E)) - P s
  refine ⟨2 * D / lam, by positivity, fun y δ hδ hy_cont hy_c1 hy_bdd ↦ ?_⟩
  obtain ⟨hz_cont, hy_sol⟩ := isNonhomDelaySolOn_residual_of_contDiffOn hL hy_cont hy_c1
  let z : ℝ → E := fun t ↦ derivWithin y (Set.Ici 0) t - L t (ODE.historySlice r y t)
  let φ := ODE.historySlice r y
  let seq : ℕ → C(Set.Icc (-r) (0 : ℝ), E) := fun n ↦ B 0 n (Q n (φ n))
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend0 :
        Tendsto (fun m : ℕ ↦ (D * δ / lam) * Real.exp (-lam * (m : ℝ))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun m : ℕ ↦ -lam * (m : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
      have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-lam * (m : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa only [mul_zero] using tendsto_const_nhds.mul hexp
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound : ∀ {i j : ℕ}, N ≤ i → i ≤ j → dist (seq j) (seq i) < ε := by
      intro i j hi hij
      have htel := backward_telescope_bound hr hL hD hlam hidem hcomm hker hbwd hz_cont hy_sol
        hδ.le hy_bdd le_rfl (Nat.cast_nonneg i) (Nat.cast_le.mpr hij)
      have hle : dist (seq j) (seq i) ≤ (D * δ / lam) * Real.exp (-lam * (i : ℝ)) := by
        rw [dist_eq_norm]
        refine htel.trans ?_
        have hexp_nonneg : 0 ≤ Real.exp (-lam * ((j : ℝ) - 0)) := (Real.exp_pos _).le
        have hcoef : 0 ≤ D * δ / lam := div_nonneg (mul_nonneg hD.le hδ.le) hlam.le
        have hsub : Real.exp (-lam * ((i : ℝ) - 0)) - Real.exp (-lam * ((j : ℝ) - 0)) ≤
            Real.exp (-lam * (i : ℝ)) := by
          rw [sub_zero]
          linarith
        exact mul_le_mul_of_nonneg_left hsub hcoef
      have hN_i := hN i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg hD.le hδ.le) hlam.le) (Real.exp_pos _).le)] at hN_i
      exact lt_of_le_of_lt hle hN_i
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]
      exact hbound hm hmn
    · exact hbound hn hnm
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete hcauchy
  let φ₀ : C(Set.Icc (-r) (0 : ℝ), E) := P 0 (φ 0) + η
  let x : ℝ → E := ODE.homDelaySol r L 0 φ₀
  refine ⟨x, (ODE.homDelaySol_spec hr hL φ₀).1, fun t ht ↦ ?_⟩
  have hx_t : ODE.historySlice r x t = T t 0 (P 0 (φ 0)) + T t 0 η := by
    dsimp [x, T]
    rw [← ODE.delayEvolOp_apply hr ht hL φ₀]
    dsimp [φ₀]
    rw [map_add]
  have hφ_split : φ t = P t (φ t) + Q t (φ t) := by
    dsimp [Q]
    simp
  have hfwd_bound : ‖T t 0 (P 0 (φ 0)) - P t (φ t)‖ ≤ D * δ / lam := by
    rw [norm_sub_rev]
    have htel := forward_telescope_bound hr hL hD hlam hcomm hfwd hz_cont hy_sol hδ.le hy_bdd
      le_rfl ht
    refine htel.trans ?_
    have hcoef : 0 ≤ D * δ / lam := div_nonneg (mul_nonneg hD.le hδ.le) hlam.le
    have h1 : 1 - Real.exp (-lam * (t - 0)) ≤ 1 := by linarith [Real.exp_pos (-lam * (t - 0))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hcoef
  have hbwd_bound : ‖T t 0 η - Q t (φ t)‖ ≤ D * δ / lam := by
    have htend_t : Tendsto (fun n : ℕ ↦ B t n (Q n (φ n))) atTop (𝓝 (T t 0 η)) := by
      have hT_tend : Tendsto (fun n : ℕ ↦ T t 0 (seq n)) atTop (𝓝 (T t 0 η)) :=
        (T t 0).continuous.continuousAt.tendsto.comp hη
      refine hT_tend.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge t
      rw [EventuallyEq, eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have htn : t ≤ (n : ℝ) := le_trans hN (Nat.cast_le.mpr hn)
      dsimp [T, B, seq]
      exact evol_apply_contEvolBack_zero hr hL hidem hker ht htn (Q n (φ n))
    have h_ev : ∀ᶠ n : ℕ in atTop, ‖B t n (Q n (φ n)) - Q t (φ t)‖ ≤ D * δ / lam := by
      obtain ⟨N, hN⟩ := exists_nat_ge t
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have htn : t ≤ (n : ℝ) := le_trans hN (Nat.cast_le.mpr hn)
      have htel := backward_telescope_bound hr hL hD hlam hidem hcomm hker hbwd hz_cont hy_sol
        hδ.le hy_bdd ht le_rfl htn
      have hBtt : B t t (Q t (φ t)) = Q t (φ t) := by
        dsimp [B, T]
        rw [Dynamics.contEvolBack_self
          (ODE.delayEvolOp_self hr (hL.mono (Set.Ici_subset_Ici.mpr ht))) (hidem t ht)]
        dsimp [Q]
        simp [idempotent_apply_self (hidem t ht)]
      rw [hBtt] at htel
      refine htel.trans ?_
      have hcoef : 0 ≤ D * δ / lam := div_nonneg (mul_nonneg hD.le hδ.le) hlam.le
      have hsub : Real.exp (-lam * (t - t)) - Real.exp (-lam * ((n : ℝ) - t)) ≤ 1 := by
        rw [sub_self, mul_zero, Real.exp_zero]
        linarith [Real.exp_pos (-lam * ((n : ℝ) - t))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsub hcoef
    have htend_norm : Tendsto (fun n : ℕ ↦ ‖B t n (Q n (φ n)) - Q t (φ t)‖) atTop
        (𝓝 ‖T t 0 η - Q t (φ t)‖) :=
      (htend_t.sub tendsto_const_nhds).norm
    exact le_of_tendsto htend_norm h_ev
  calc ‖ODE.historySlice r x t - ODE.historySlice r y t‖
      = ‖(T t 0 (P 0 (φ 0)) - P t (φ t)) + (T t 0 η - Q t (φ t))‖ := by
          change ‖ODE.historySlice r x t - φ t‖ = _
          rw [hx_t]
          nth_rw 1 [hφ_split]
          congr 1
          abel
    _ ≤ ‖T t 0 (P 0 (φ 0)) - P t (φ t)‖ + ‖T t 0 η - Q t (φ t)‖ := norm_add_le _ _
    _ ≤ D * δ / lam + D * δ / lam := add_le_add hfwd_bound hbwd_bound
    _ = (2 * D / lam) * δ := by ring

/-- **Theorem 1 (part 2, shadowing property)** (`\label{T1}`, citing
`[BDPS, Theorem 2.3 (\gamma = 0, f \equiv 0)]`): if the nonautonomous linear delay differential
equation $x'(t) = L(t) x_t$ on $[0, \infty)$ admits an exponential dichotomy, then it is
shadowable. -/
theorem hasExponentialDichotomy_implies_shadowable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    (hL : ContinuousOn L (Set.Ici 0))
    (hdich : HasExponentialDichotomy r L) :
    IsShadowable r L :=
  (hasExponentialDichotomy_implies_hyersUlamStable hr hL hdich).isShadowable

end

end Papers.arxiv_2401_10764
