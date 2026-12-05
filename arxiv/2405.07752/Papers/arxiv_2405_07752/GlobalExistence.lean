module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pigeonhole
public import Papers.arxiv_2405_07752.Defs

/-!
# Global Existence, Uniqueness, and Shift Invariance (Section 2.2.1)

This module formalizes extremal concentration helpers, the event-by-event construction
`(dfTrajX, dfTrajA)` of coupled degrade-and-fire trajectories, global existence, uniqueness,
semigroup shift invariance, bounded invariant box propagation, and finite-history congruence
when `τ < R` for Section 2.2.1 of Bastien Fernandez and Matteo Tanzi, *Feedback-delay
dependence of the stability of cluster periodic orbits in populations of degrade-and-fire
oscillators with common activator* (`arXiv:2405.07752v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.minConc`, `Papers.arxiv_2405_07752.maxConc`: minimum and
  maximum repressor concentrations over `Fin N` (`0 < N`).
* `Papers.arxiv_2405_07752.dfTrajX`, `Papers.arxiv_2405_07752.dfTrajA`: canonical
  event-by-event global trajectory of `(ODE1)`–`(ODE2)`.
* `Papers.arxiv_2405_07752.isDFTrajectory_dfTraj`,
  `Papers.arxiv_2405_07752.IsDFTrajectory.eq_dfTraj`,
  `Papers.arxiv_2405_07752.IsDFTrajectory.unique`,
  `Papers.arxiv_2405_07752.existsUnique_dfTrajectory`: global existence and uniqueness.
* `Papers.arxiv_2405_07752.IsDFTrajectory.shift`,
  `Papers.arxiv_2405_07752.dfTraj_congr_of_lt_tau`,
  `Papers.arxiv_2405_07752.dfTraj_in_box`: time-shift semigroup, finite-memory congruence for
  `τ < R`, and forward invariance of `[0, R + ν A_max]^N × [0, A_max]`.

## Source correspondence

* Section 2.2.1 (`Sec:DefSec`, global existence and uniqueness, lines 101–116).
* Section 2.2.2 (`Prop:Attractingset`): forward invariance of `Q` (`dfTraj_in_box`).
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral

/-! ### Extremal Concentrations -/

/-- Minimum repressor concentration `min_i x_i` over `Fin N` (`0 < N`). -/
noncomputable def minConc {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) x

theorem minConc_def {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    minConc hN x = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) x := by rfl

/-- Maximum repressor concentration `max_i x_i` over `Fin N` (`0 < N`). -/
noncomputable def maxConc {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) x

theorem maxConc_def {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    maxConc hN x = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) x := by rfl

theorem minConc_le {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (i : Fin N) : minConc hN x ≤ x i :=
  Finset.inf'_le x (Finset.mem_univ i)

@[simp]
theorem le_minConc_iff {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} {c : ℝ} :
    c ≤ minConc hN x ↔ ∀ i, c ≤ x i := by simp [minConc, Finset.le_inf'_iff]

theorem lt_minConc_iff {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} {c : ℝ} :
    c < minConc hN x ↔ ∀ i, c < x i := by simp [minConc, Finset.lt_inf'_iff]

theorem le_maxConc {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (i : Fin N) : x i ≤ maxConc hN x :=
  Finset.le_sup' x (Finset.mem_univ i)

@[simp]
theorem maxConc_le_iff {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} {c : ℝ} :
    maxConc hN x ≤ c ↔ ∀ i, x i ≤ c := by simp [maxConc, Finset.sup'_le_iff]

private theorem exists_eq_minConc {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    ∃ i : Fin N, v i = minConc hN v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) v
  exact ⟨i, hi.symm⟩

private theorem minConc_le_meanConc {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    minConc hN v ≤ meanConc v := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [meanConc_def, le_div_iff₀ hN']
  calc
    minConc hN v * N = ∑ _i : Fin N, minConc hN v := by simp [mul_comm]
    _ ≤ ∑ i : Fin N, v i := Finset.sum_le_sum fun i _ ↦ minConc_le hN v i

private theorem meanConc_sub_const {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (c : ℝ) :
    meanConc (fun i ↦ v i - c) = meanConc v - c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [meanConc_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN']

/-! ### Event-by-Event Construction and Global Existence & Uniqueness -/

private structure DFEvent (N : ℕ) where
  T : ℝ
  v : Fin N → ℝ
  A : ℝ → ℝ

private noncomputable def dfEvent (R β ν τ : ℝ) {N : ℕ} (hN : 0 < N)
    (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ) : ℕ → DFEvent N
  | 0 => { T := 0, v := fun i ↦ if x₀ i = 0 then R + ν * A_init (-τ) else x₀ i, A := A_init }
  | m + 1 =>
    let st := dfEvent R β ν τ hN x₀ A_init m
    let Δ := minConc hN st.v
    let T' := st.T + Δ
    let A' := fun t ↦
      if t ≤ st.T then st.A t else phiFlow β (fun u ↦ meanConc st.v - u) (t - st.T) (st.A st.T)
    { T := T', v := fun i ↦ if st.v i = Δ then R + ν * A' (T' - τ) else st.v i - Δ, A := A' }

/-- Canonical global repressor trajectory `x(t)` of the coupled degrade-and-fire population
starting from `(x₀, A_init)`, constructed event-by-event on `[0, +∞)` and equal to `x₀` for
`t ≤ 0`. -/
noncomputable def dfTrajX (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ)
    (t : ℝ) : Fin N → ℝ := by
  classical
  exact if hN : 0 < N then
    if t ≤ 0 then x₀
    else if hex : ∃ m : ℕ, t ≤ (dfEvent R β ν τ hN x₀ A_init (m + 1)).T then
      let m := Nat.find hex
      fun i ↦ (dfEvent R β ν τ hN x₀ A_init m).v i - (t - (dfEvent R β ν τ hN x₀ A_init m).T)
    else x₀
  else x₀

/-- Canonical global activator trajectory `A(t)` of the coupled degrade-and-fire population
starting from `(x₀, A_init)`, constructed event-by-event on `(0, +∞)` and equal to `A_init(t)`
for `t ≤ 0`. -/
noncomputable def dfTrajA (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ)
    (t : ℝ) : ℝ := by
  classical
  exact if hN : 0 < N then
    if t ≤ 0 then A_init t
    else if hex : ∃ m : ℕ, t ≤ (dfEvent R β ν τ hN x₀ A_init (m + 1)).T then
      (dfEvent R β ν τ hN x₀ A_init (Nat.find hex + 1)).A t
    else A_init t
  else if t ≤ 0 then A_init t else A_init 0 * Real.exp (-β * t)

@[simp]
theorem dfTrajX_of_nonpos (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ)
    {t : ℝ} (ht : t ≤ 0) : dfTrajX R β ν τ x₀ A_init t = x₀ := by simp [dfTrajX, ht]

@[simp]
theorem dfTrajA_of_nonpos (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ)
    {t : ℝ} (ht : t ≤ 0) : dfTrajA R β ν τ x₀ A_init t = A_init t := by simp [dfTrajA, ht]

section EventLemmas

variable {R ν τ : ℝ} (β : ℝ) {N : ℕ} (hN : 0 < N) (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
  {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i)
  (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s)

private noncomputable def dfFiringIdx (i : Fin N) : ℕ → ℕ
  | 0 => if x₀ i = 0 then 1 else 0
  | m + 1 =>
    let st := dfEvent R β ν τ hN x₀ A_init m
    if st.v i = minConc hN st.v then dfFiringIdx i m + 1 else dfFiringIdx i m

include hR hν hτ hx₀ hA_init

private theorem dfEvent_inv (m : ℕ) :
    let st := dfEvent R β ν τ hN x₀ A_init m
    0 ≤ st.T ∧ (∀ i, 0 < st.v i) ∧ (∀ s ∈ Icc (-τ) st.T, 0 ≤ st.A s) := by
  induction m with
  | zero =>
    refine ⟨le_rfl, fun i ↦ ?_, hA_init⟩
    dsimp [dfEvent]; split_ifs with h0
    · linarith [mul_nonneg hν (hA_init (-τ) ⟨le_rfl, by linarith⟩)]
    · exact lt_of_le_of_ne (hx₀ i) (Ne.symm h0)
  | succ m ih =>
    obtain ⟨hTm, hvm, hAm⟩ := ih
    let st := dfEvent R β ν τ hN x₀ A_init m
    let Δ := minConc hN st.v
    have hΔ : 0 < Δ := (lt_minConc_iff hN).mpr hvm
    have hT1 : (dfEvent R β ν τ hN x₀ A_init (m + 1)).T = st.T + Δ := rfl
    have hA' : ∀ s ∈ Icc (-τ) (st.T + Δ),
        0 ≤ (dfEvent R β ν τ hN x₀ A_init (m + 1)).A s := by
      intro s hs; dsimp [dfEvent]; split_ifs with hle
      · exact hAm s ⟨hs.1, hle⟩
      · refine phiFlow_nonneg (by linarith) (hAm st.T ⟨by linarith, le_rfl⟩) fun u hu ↦ ?_
        linarith [minConc_le_meanConc hN st.v, hu.2, hs.2]
    refine ⟨by rw [hT1]; linarith, fun i ↦ ?_, by simpa [hT1] using hA'⟩
    change 0 < if st.v i = Δ
      then R + ν * (dfEvent R β ν τ hN x₀ A_init (m + 1)).A (st.T + Δ - τ)
      else st.v i - Δ
    split_ifs with heq
    · have hmem : st.T + Δ - τ ∈ Icc (-τ) (st.T + Δ) :=
        ⟨by linarith [hTm, hΔ], by linarith [hτ]⟩
      linarith [mul_nonneg hν (hA' _ hmem)]
    · exact sub_pos.mpr (lt_of_le_of_ne (minConc_le hN st.v i) (Ne.symm heq))

private theorem dfEvent_T_strictMono : StrictMono (fun m ↦ (dfEvent R β ν τ hN x₀ A_init m).T) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have hΔ : 0 < minConc hN (dfEvent R β ν τ hN x₀ A_init m).v :=
      (lt_minConc_iff hN).mpr (dfEvent_inv β hN hR hν hτ hx₀ hA_init m).2.1
    change (dfEvent R β ν τ hN x₀ A_init m).T <
      (dfEvent R β ν τ hN x₀ A_init m).T + minConc hN (dfEvent R β ν τ hN x₀ A_init m).v
    linarith

private theorem dfEvent_A_eq_of_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {t : ℝ}
    (ht : t ≤ (dfEvent R β ν τ hN x₀ A_init m₁).T) :
    (dfEvent R β ν τ hN x₀ A_init m₂).A t = (dfEvent R β ν τ hN x₀ A_init m₁).A t := by
  induction m₂, hm using Nat.le_induction with
  | base => rfl
  | succ k hmk ih =>
    have ht' : t ≤ (dfEvent R β ν τ hN x₀ A_init k).T :=
      ht.trans ((dfEvent_T_strictMono β hN hR hν hτ hx₀ hA_init).monotone hmk)
    change (if t ≤ (dfEvent R β ν τ hN x₀ A_init k).T then (dfEvent R β ν τ hN x₀ A_init k).A t
      else _) = _
    simp [ht', ih]

private theorem dfEvent_tendsto_T :
    Tendsto (fun m ↦ (dfEvent R β ν τ hN x₀ A_init m).T) atTop atTop := by
  let st := dfEvent R β ν τ hN x₀ A_init
  have hE_mono : ∀ i : Fin N, Monotone (fun m ↦ (st m).T + (st m).v i) := fun i ↦
    monotone_nat_of_le_succ fun m ↦ by
      have hinv0 := dfEvent_inv β hN hR hν hτ hx₀ hA_init m
      have hinv1 := dfEvent_inv β hN hR hν hτ hx₀ hA_init (m + 1)
      have hΔ : 0 < minConc hN (st m).v := (lt_minConc_iff hN).mpr hinv0.2.1
      change (st m).T + (st m).v i ≤ ((st m).T + minConc hN (st m).v) +
        (if (st m).v i = minConc hN (st m).v then R + ν * (st (m + 1)).A ((st (m + 1)).T - τ)
         else (st m).v i - minConc hN (st m).v)
      split_ifs
      · have hm : (st (m + 1)).T - τ ∈ Icc (-τ) (st (m + 1)).T := by
          change (st m).T + minConc hN (st m).v - τ ∈ Icc (-τ) ((st m).T + minConc hN (st m).v)
          exact ⟨by linarith [hinv0.1], by linarith⟩
        linarith [mul_nonneg hν (hinv1.2.2 _ hm)]
      · linarith
  have hstepN : ∀ m : ℕ, (st m).T + R ≤ (st (m + N + 1)).T := by
    intro m
    choose idx hidx using fun r ↦ exists_eq_minConc hN (st r).v
    obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (N + 1) ↦ idx (m + k.1)) (by simp)
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ k₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    let a := m + k₁.1; let b := m + k₂.1
    have hmono := (dfEvent_T_strictMono β hN hR hν hτ hx₀ hA_init).monotone
    have hTa : (st m).T ≤ (st (a + 1)).T := hmono (by dsimp [a]; omega)
    have hTb : (st (b + 1)).T ≤ (st (m + N + 1)).T := hmono (by dsimp [b]; omega)
    have hinv0 := dfEvent_inv β hN hR hν hτ hx₀ hA_init a
    have hinv1 := dfEvent_inv β hN hR hν hτ hx₀ hA_init (a + 1)
    have hΔ : 0 < minConc hN (st a).v := (lt_minConc_iff hN).mpr hinv0.2.1
    have hjump : (st (a + 1)).T + R ≤ (st (a + 1)).T + (st (a + 1)).v (idx a) := by
      change (st (a + 1)).T + R ≤ (st (a + 1)).T + (if (st a).v (idx a) = minConc hN (st a).v
        then R + ν * (st (a + 1)).A ((st (a + 1)).T - τ) else _)
      simp only [hidx a, ↓reduceIte]
      have hm : (st (a + 1)).T - τ ∈ Icc (-τ) (st (a + 1)).T := by
        change (st a).T + minConc hN (st a).v - τ ∈ Icc (-τ) ((st a).T + minConc hN (st a).v)
        exact ⟨by linarith [hinv0.1], by linarith⟩
      linarith [mul_nonneg hν (hinv1.2.2 _ hm)]
    have hE := hE_mono (idx a) (show a + 1 ≤ b by dsimp [a, b]; omega)
    have hEb : (st b).T + (st b).v (idx a) = (st (b + 1)).T := by
      rw [show idx a = idx b from heq, hidx b]; rfl
    linarith
  have hmul : ∀ q : ℕ, (q : ℝ) * R ≤ (st (q * (N + 1))).T := by
    intro q; induction q with
    | zero => simp [st, dfEvent]
    | succ q ih =>
      have hs := hstepN (q * (N + 1))
      rw [show q * (N + 1) + N + 1 = (q + 1) * (N + 1) by ring] at hs
      push_cast; linarith
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨q, hq⟩ := exists_nat_gt (B / R)
  refine ⟨q * (N + 1), fun m hm ↦ ?_⟩
  exact ((div_lt_iff₀ hR).mp hq).le.trans
    ((hmul q).trans ((dfEvent_T_strictMono β hN hR hν hτ hx₀ hA_init).monotone hm))

private theorem dfTraj_on_Ioc (m : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (dfEvent R β ν τ hN x₀ A_init m).T (dfEvent R β ν τ hN x₀ A_init (m + 1)).T) :
    dfTrajX R β ν τ x₀ A_init t =
        (fun i ↦ (dfEvent R β ν τ hN x₀ A_init m).v i -
          (t - (dfEvent R β ν τ hN x₀ A_init m).T)) ∧
      dfTrajA R β ν τ x₀ A_init t = (dfEvent R β ν τ hN x₀ A_init (m + 1)).A t := by
  classical
  have hTm := (dfEvent_inv β hN hR hν hτ hx₀ hA_init m).1
  have ht_pos : ¬ t ≤ 0 := by linarith [ht.1]
  have hex : ∃ k : ℕ, t ≤ (dfEvent R β ν τ hN x₀ A_init (k + 1)).T := ⟨m, ht.2⟩
  have hfind : Nat.find hex = m := by
    refine le_antisymm (Nat.find_min' hex ht.2) ?_
    by_contra hlt; push Not at hlt
    have hle := (dfEvent_T_strictMono β hN hR hν hτ hx₀ hA_init).monotone hlt
    linarith [Nat.find_spec hex, ht.1]
  exact ⟨by simp [dfTrajX, hN, ht_pos, hex, hfind], by simp [dfTrajA, hN, ht_pos, hex, hfind]⟩

private theorem dfTrajA_eq_event_A (M : ℕ) {t : ℝ}
    (ht : t ≤ (dfEvent R β ν τ hN x₀ A_init M).T) :
    dfTrajA R β ν τ x₀ A_init t = (dfEvent R β ν τ hN x₀ A_init M).A t := by
  classical
  by_cases ht0 : t ≤ 0
  · rw [dfTrajA_of_nonpos _ _ _ _ _ _ ht0]
    exact (dfEvent_A_eq_of_le β hN hR hν hτ hx₀ hA_init (Nat.zero_le M) ht0).symm
  · push Not at ht0
    have hM_pos : 0 < M := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at ht; exact not_le.mpr ht0 ht
    obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
    have hex : ∃ k : ℕ, t ≤ (dfEvent R β ν τ hN x₀ A_init (k + 1)).T := ⟨M', ht⟩
    have hk_le : Nat.find hex ≤ M' := Nat.find_min' hex ht
    have hk_spec : t ≤ (dfEvent R β ν τ hN x₀ A_init (Nat.find hex + 1)).T := Nat.find_spec hex
    have hk_gt : (dfEvent R β ν τ hN x₀ A_init (Nat.find hex)).T < t := by
      cases hm : Nat.find hex with
      | zero => exact ht0
      | succ k' => exact not_le.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self k'))
    rw [(dfTraj_on_Ioc β hN hR hν hτ hx₀ hA_init (Nat.find hex) ⟨hk_gt, hk_spec⟩).2]
    exact (dfEvent_A_eq_of_le β hN hR hν hτ hx₀ hA_init (Nat.succ_le_succ hk_le) hk_spec).symm

private theorem dfFiringIdx_spec (i : Fin N) (m : ℕ) :
    let st := dfEvent R β ν τ hN x₀ A_init m
    let k := dfFiringIdx β hN (R := R) (ν := ν) (τ := τ) (x₀ := x₀) (A_init := A_init) i m
    st.T + st.v i = firingSeq R ν τ (x₀ i) (dfTrajA R β ν τ x₀ A_init) k ∧
      (∀ j, k = j + 1 → firingSeq R ν τ (x₀ i) (dfTrajA R β ν τ x₀ A_init) j ≤ st.T) := by
  induction m with
  | zero =>
    dsimp [dfEvent, dfFiringIdx]; split_ifs with h0
    · refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [firingSeq_succ, firingSeq_zero, h0, zero_add, zero_sub,
          dfTrajA_of_nonpos _ _ _ _ _ _ (neg_nonpos.mpr hτ)]
        ring
      · obtain rfl : j = 0 := by omega
        simp [firingSeq_zero, h0]
    · exact ⟨by simp [firingSeq_zero], fun _ hj ↦ by cases hj⟩
  | succ m ih =>
    obtain ⟨hE, hprev⟩ := ih
    let st := dfEvent R β ν τ hN x₀ A_init m
    let st1 := dfEvent R β ν τ hN x₀ A_init (m + 1)
    let Δ := minConc hN st.v
    let k := dfFiringIdx β hN (R := R) (ν := ν) (τ := τ) (x₀ := x₀) (A_init := A_init) i m
    change st1.T + st1.v i = firingSeq R ν τ (x₀ i) (dfTrajA R β ν τ x₀ A_init)
        (if st.v i = Δ then k + 1 else k) ∧
      ∀ j, (if st.v i = Δ then k + 1 else k) = j + 1 →
        firingSeq R ν τ (x₀ i) (dfTrajA R β ν τ x₀ A_init) j ≤ st1.T
    split_ifs with heq
    · have hT1_eq : st1.T = firingSeq R ν τ (x₀ i) (dfTrajA R β ν τ x₀ A_init) k := by
        change st.T + Δ = _; rw [← heq, hE]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · change st1.T + (if st.v i = Δ then R + ν * st1.A (st1.T - τ) else _) = _
        simp only [heq, ↓reduceIte, firingSeq_succ]
        rw [← dfTrajA_eq_event_A β hN hR hν hτ hx₀ hA_init (m + 1) (by linarith), hT1_eq]; ring
      · obtain rfl : j = k := by omega
        exact hT1_eq.ge
    · refine ⟨?_, fun j hj ↦ ?_⟩
      · change (st.T + Δ) + (if st.v i = Δ then _ else st.v i - Δ) = _
        simp only [heq, ↓reduceIte]; linarith
      · have hΔ : 0 < Δ :=
          (lt_minConc_iff hN).mpr (dfEvent_inv β hN hR hν hτ hx₀ hA_init m).2.1
        change _ ≤ st.T + Δ; linarith [hprev j hj]

private theorem dfTraj_evol_step (m : ℕ) :
    let Tm := (dfEvent R β ν τ hN x₀ A_init m).T
    let f := fun s ↦ meanConc (dfTrajX R β ν τ x₀ A_init s)
    IntervalIntegrable (fun s ↦ Real.exp (β * s) * f s) volume 0 Tm ∧
      dfTrajA R β ν τ x₀ A_init Tm = phiFlow β f Tm (A_init 0) := by
  induction m with
  | zero =>
    exact ⟨IntervalIntegrable.refl, by
      change dfTrajA R β ν τ x₀ A_init 0 = _; simp [dfEvent]⟩
  | succ m ih =>
    obtain ⟨hInt_m, hVal_m⟩ := ih
    let st := dfEvent R β ν τ hN x₀ A_init m
    let st1 := dfEvent R β ν τ hN x₀ A_init (m + 1)
    let f := fun s ↦ meanConc (dfTrajX R β ν τ x₀ A_init s)
    have hTm := (dfEvent_inv β hN hR hν hτ hx₀ hA_init m).1
    have hlt : st.T < st1.T := dfEvent_T_strictMono β hN hR hν hτ hx₀ hA_init (Nat.lt_succ_self m)
    have heq_on : EqOn (fun s ↦ Real.exp (β * s) * f s)
        (fun s ↦ Real.exp (β * s) * (meanConc st.v - (s - st.T))) (uIoc st.T st1.T) := by
      rw [uIoc_of_le hlt.le]; intro s hs
      dsimp [f]
      rw [(dfTraj_on_Ioc β hN hR hν hτ hx₀ hA_init m hs).1, meanConc_sub_const hN]
    have hInt_seg : IntervalIntegrable (fun s ↦ Real.exp (β * s) * f s) volume st.T st1.T :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub (continuous_id.sub continuous_const))).intervalIntegrable _ _).congr
        heq_on.symm
    refine ⟨hInt_m.trans hInt_seg, ?_⟩
    have hsplit : st1.T = st.T + (st1.T - st.T) := by ring
    rw [hsplit, phiFlow_add (A_init 0) hInt_m (by rwa [← hsplit]), ← hVal_m, ← hsplit,
      (dfTraj_on_Ioc β hN hR hν hτ hx₀ hA_init m ⟨hlt, le_rfl⟩).2]
    change (if st1.T ≤ st.T then st.A st1.T else
        phiFlow β (fun u ↦ meanConc st.v - u) (st1.T - st.T) (st.A st.T)) = _
    have hAst : st.A st.T = dfTrajA R β ν τ x₀ A_init st.T :=
      (dfTrajA_eq_event_A β hN hR hν hτ hx₀ hA_init m le_rfl).symm
    rw [ite_eq_right (fun h ↦ absurd h (not_le.mpr hlt)), hAst, phiFlow_def, phiFlow_def]
    congr 2; refine integral_congr_ae ?_; filter_upwards with u hu
    rw [uIoc_of_le (sub_nonneg.mpr hlt.le)] at hu
    have hm : st.T + u ∈ Ioc st.T st1.T := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    change Real.exp (β * u) * (meanConc st.v - u) =
      Real.exp (β * u) * meanConc (dfTrajX R β ν τ x₀ A_init (st.T + u))
    rw [(dfTraj_on_Ioc β hN hR hν hτ hx₀ hA_init m hm).1, meanConc_sub_const hN]
    change Real.exp (β * u) * (meanConc st.v - u) =
      Real.exp (β * u) * (meanConc st.v - (st.T + u - st.T)); ring_nf

end EventLemmas

/-- Global existence of a coupled trajectory `(dfTrajX, dfTrajA)` for `(ODE1)`–`(ODE2)` on
`[0, +∞)` starting from any non-negative initial concentrations `x₀` and activator history
`A_init` on `[-τ, 0]`. -/
theorem isDFTrajectory_dfTraj {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) :
    IsDFTrajectory R β ν τ x₀ A_init
      (dfTrajX R β ν τ x₀ A_init) (dfTrajA R β ν τ x₀ A_init) := by
  let st := dfEvent R β ν τ hN x₀ A_init
  let x := dfTrajX R β ν τ x₀ A_init
  let A := dfTrajA R β ν τ x₀ A_init
  have hT_unb := dfEvent_tendsto_T β hN hR hν hτ hx₀ hA_init
  have hA_nonneg : ∀ s, -τ ≤ s → 0 ≤ A s := fun s hs ↦ by
    obtain ⟨M, hM⟩ := (Tendsto.eventually_ge_atTop hT_unb s).exists
    change 0 ≤ dfTrajA R β ν τ x₀ A_init s
    rw [dfTrajA_eq_event_A β hN hR hν hτ hx₀ hA_init M hM]
    exact (dfEvent_inv β hN hR hν hτ hx₀ hA_init M).2.2 s ⟨hs, hM⟩
  have hfind_Ioc : ∀ {t : ℝ}, 0 < t → ∃ m : ℕ, t ∈ Ioc (st m).T (st (m + 1)).T := by
    classical
    intro t ht
    have hex : ∃ m : ℕ, t ≤ (st (m + 1)).T :=
      (Tendsto.eventually_ge_atTop (hT_unb.comp (tendsto_add_atTop_nat 1)) t).exists
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hm : Nat.find hex with
    | zero => exact ht
    | succ m' => exact not_le.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self m'))
  refine
    { init_x := dfTrajX_of_nonpos _ _ _ _ _ _ le_rfl
      init_A := fun s hs ↦ dfTrajA_of_nonpos _ _ _ _ _ _ hs.2
      x_nonneg := ?_, A_nonneg := hA_nonneg, x_before_first := ?_,
      x_between_firings := ?_, mean_integrable := ?_, evol_A := ?_ }
  · intro t ht i; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hx₀ i
    · obtain ⟨m, hm⟩ := hfind_Ioc ht_pos
      rw [(dfTraj_on_Ioc β hN hR hν hτ hx₀ hA_init m hm).1]
      have hT1 : (st (m + 1)).T = (st m).T + minConc hN (st m).v := rfl
      linarith [minConc_le hN (st m).v i, hm.2]
  · intro i t ht htx; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · obtain ⟨m, hm⟩ := hfind_Ioc ht_pos
      rw [(dfTraj_on_Ioc β hN hR hν hτ hx₀ hA_init m hm).1]
      obtain ⟨hE, hprev⟩ := dfFiringIdx_spec β hN hR hν hτ hx₀ hA_init i m
      cases hk : dfFiringIdx β hN (R := R) (ν := ν) (τ := τ)
          (x₀ := x₀) (A_init := A_init) i m with
      | zero => rw [hk, firingSeq_zero] at hE; linarith
      | succ j =>
        have hF0 := firingSeq_ge_add_mul_R hR.le hν (hx₀ i) hA_nonneg j
        linarith [hprev j hk, hm.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hR.le]
  · intro i k t hgt hle
    have hFk_nn := firingSeq_nonneg hR.le hν (hx₀ i) hA_nonneg k
    obtain ⟨m, hm⟩ := hfind_Ioc (lt_of_le_of_lt hFk_nn hgt)
    rw [(dfTraj_on_Ioc β hN hR hν hτ hx₀ hA_init m hm).1]
    obtain ⟨hE, hprev⟩ := dfFiringIdx_spec β hN hR hν hτ hx₀ hA_init i m
    have hF_mono := firingSeq_strictMono hR hν (hx₀ i) hA_nonneg
    have hle_Em : (st (m + 1)).T ≤ (st m).T + (st m).v i := by
      change (st m).T + minConc hN (st m).v ≤ _; linarith [minConc_le hN (st m).v i]
    cases hk : dfFiringIdx β hN (R := R) (ν := ν) (τ := τ)
        (x₀ := x₀) (A_init := A_init) i m with
    | zero => rw [hk] at hE; linarith [hF_mono.monotone (Nat.zero_le k), hm.2]
    | succ j =>
      have hFj_le := hprev j hk; rw [hk] at hE
      have hjk : j = k := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt'
        · linarith [hF_mono.monotone (Nat.succ_le_of_lt hlt), hm.2]
        · linarith [hF_mono.monotone (Nat.succ_le_of_lt hgt'), hm.1]
      subst hjk; linarith
  · intro t ht; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact IntervalIntegrable.refl
    · obtain ⟨m, hm⟩ := hfind_Ioc ht_pos
      have hTm := (dfEvent_inv β hN hR hν hτ hx₀ hA_init m).1
      exact ((dfTraj_evol_step β hN hR hν hτ hx₀ hA_init (m + 1)).1).mono_set (by
        rw [uIcc_of_le ht_pos.le, uIcc_of_le (hTm.trans (hm.1.le.trans hm.2))]
        exact Icc_subset_Icc_right hm.2)
  · intro t ht; rw [dfTrajA_of_nonpos _ _ _ _ _ _ le_rfl]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · obtain ⟨m, hm⟩ := hfind_Ioc ht_pos
      obtain ⟨hInt_m, hVal_m⟩ := dfTraj_evol_step β hN hR hν hτ hx₀ hA_init m
      have hTm := (dfEvent_inv β hN hR hν hτ hx₀ hA_init m).1
      have hseg : IntervalIntegrable (fun s ↦ Real.exp (β * s) * meanConc (x s))
          volume (st m).T t :=
        ((dfTraj_evol_step β hN hR hν hτ hx₀ hA_init (m + 1)).1).mono_set (by
          rw [uIcc_of_le hm.1.le, uIcc_of_le (hTm.trans (hm.1.le.trans hm.2))]
          exact Icc_subset_Icc hTm hm.2)
      have hsplit : t = (st m).T + (t - (st m).T) := by ring
      rw [hsplit, phiFlow_add (A_init 0) hInt_m (by rwa [← hsplit]), ← hVal_m, ← hsplit,
        (dfTraj_on_Ioc β hN hR hν hτ hx₀ hA_init m hm).2]
      change (if t ≤ (st m).T then (st m).A t else
        phiFlow β (fun u ↦ meanConc (st m).v - u) (t - (st m).T) ((st m).A (st m).T)) = _
      have hAst : (st m).A (st m).T = dfTrajA R β ν τ x₀ A_init (st m).T :=
        (dfTrajA_eq_event_A β hN hR hν hτ hx₀ hA_init m le_rfl).symm
      rw [ite_eq_right (fun h ↦ absurd h (not_le.mpr hm.1)), hAst, phiFlow_def, phiFlow_def]
      congr 2; refine integral_congr_ae ?_; filter_upwards with u hu
      rw [uIoc_of_le (sub_nonneg.mpr hm.1.le)] at hu
      have hmem : (st m).T + u ∈ Ioc (st m).T (st (m + 1)).T :=
        ⟨by linarith [hu.1], by linarith [hu.2, hm.2]⟩
      change Real.exp (β * u) * (meanConc (st m).v - u) =
        Real.exp (β * u) * meanConc (dfTrajX R β ν τ x₀ A_init ((st m).T + u))
      rw [(dfTraj_on_Ioc β hN hR hν hτ hx₀ hA_init m hmem).1, meanConc_sub_const hN]
      change Real.exp (β * u) * (meanConc (st m).v - u) =
        Real.exp (β * u) * (meanConc (st m).v - ((st m).T + u - (st m).T)); ring_nf

/-- Uniqueness of coupled trajectories: any `IsDFTrajectory` agrees with `(dfTrajX, dfTrajA)` for
all `t ≥ 0` on repressor concentrations and all `s ≥ -τ` on activator concentrations. -/
theorem IsDFTrajectory.eq_dfTraj {R β ν τ : ℝ} {N : ℕ} {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ} (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hN : 0 < N) (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    (∀ t, 0 ≤ t → x t = dfTrajX R β ν τ x₀ A_init t) ∧
      (∀ s, -τ ≤ s → A s = dfTrajA R β ν τ x₀ A_init s) := by
  have hx₀ : ∀ i, 0 ≤ x₀ i := fun i ↦ by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
  have hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s := fun s hs ↦
    htraj.init_A s hs ▸ htraj.A_nonneg s hs.1
  have hcanon := isDFTrajectory_dfTraj (β := β) hN hR hν hτ hx₀ hA_init
  let st := dfEvent R β ν τ hN x₀ A_init
  let xC := dfTrajX R β ν τ x₀ A_init; let AC := dfTrajA R β ν τ x₀ A_init
  have hstep : ∀ M : ℕ,
      (∀ t ∈ Icc 0 (st M).T, x t = xC t) ∧ (∀ s ∈ Icc (-τ) (st M).T, A s = AC s) := by
    intro M; induction M with
    | zero =>
      refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
      · obtain rfl : t = 0 := le_antisymm ht.2 ht.1; simp [htraj.init_x, xC]
      · have hs0 : s ≤ 0 := hs.2
        rw [htraj.init_A s ⟨hs.1, hs0⟩]
        exact (dfTrajA_of_nonpos _ _ _ _ _ _ hs0).symm
    | succ M ih =>
      obtain ⟨ih_x, ih_A⟩ := ih
      have hTM_nn := (dfEvent_inv β hN hR hν hτ hx₀ hA_init M).1
      have hF_eq : ∀ i : Fin N, ∀ r ≤ dfFiringIdx β hN (R := R) (ν := ν) (τ := τ)
            (x₀ := x₀) (A_init := A_init) i M,
          firingSeq R ν τ (x₀ i) A r = firingSeq R ν τ (x₀ i) AC r := by
        intro i r hr; induction r with
        | zero => simp
        | succ r ihr =>
          have hr_lt : r < dfFiringIdx β hN (R := R) (ν := ν) (τ := τ)
              (x₀ := x₀) (A_init := A_init) i M := Nat.lt_of_succ_le hr
          obtain ⟨_, hprev⟩ := dfFiringIdx_spec β hN hR hν hτ hx₀ hA_init i M
          have hFr_le : firingSeq R ν τ (x₀ i) AC r ≤ (st M).T := by
            obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hr_lt)
            exact ((firingSeq_strictMono hR hν (hx₀ i) hcanon.A_nonneg).monotone
              (show r ≤ q by omega)).trans (hprev q hq)
          have hFr_nn := firingSeq_nonneg hR.le hν (hx₀ i) hcanon.A_nonneg r
          simp only [firingSeq_succ, ihr hr_lt.le]; rw [ih_A _ ⟨by linarith, by linarith⟩]
      have hx_M1 : ∀ t ∈ Icc 0 (st (M + 1)).T, x t = xC t := by
        intro t ht; by_cases hle : t ≤ (st M).T
        · exact ih_x t ⟨ht.1, hle⟩
        · push Not at hle; ext i
          obtain ⟨hE, hprev⟩ := dfFiringIdx_spec β hN hR hν hτ hx₀ hA_init i M
          have hle_Em : (st (M + 1)).T ≤ (st M).T + (st M).v i := by
            change (st M).T + minConc hN (st M).v ≤ _; linarith [minConc_le hN (st M).v i]
          cases hk : dfFiringIdx β hN (R := R) (ν := ν) (τ := τ)
              (x₀ := x₀) (A_init := A_init) i M with
          | zero =>
            rw [hk, firingSeq_zero] at hE
            have hxb1 := htraj.x_before_first i t ht.1 (by linarith [ht.2])
            have hxb2 := hcanon.x_before_first i t ht.1 (by linarith [ht.2])
            dsimp [xC] at *; rw [hxb1, hxb2]
          | succ j =>
            have hj1 := hF_eq i (j + 1) (by omega); have hj0 := hF_eq i j (by omega)
            have hFj_lt : firingSeq R ν τ (x₀ i) AC j < t := (hprev j hk).trans_lt hle
            rw [hk] at hE
            have ht_le : t ≤ firingSeq R ν τ (x₀ i) AC (j + 1) := by linarith [ht.2]
            have hx1 := htraj.x_between_firings i j t (hj0 ▸ hFj_lt) (hj1 ▸ ht_le)
            have hx2 := hcanon.x_between_firings i j t hFj_lt ht_le
            dsimp [xC] at *; rw [hx1, hx2, hj1]
      refine ⟨hx_M1, fun s hs ↦ ?_⟩; by_cases hle : s ≤ (st M).T
      · exact ih_A s ⟨hs.1, hle⟩
      · push Not at hle; have hs_nn : 0 ≤ s := hTM_nn.trans hle.le
        have he1 := htraj.evol_A s hs_nn; have he2 := hcanon.evol_A s hs_nn
        have hA0 := ih_A 0 ⟨by linarith, hTM_nn⟩
        dsimp [AC] at *; rw [he1, he2, hA0, phiFlow_def, phiFlow_def]
        congr 2; refine integral_congr fun u hu ↦ ?_; rw [uIcc_of_le hs_nn] at hu
        exact congrArg (fun v ↦ Real.exp (β * u) * meanConc v)
          (hx_M1 u ⟨hu.1, hu.2.trans hs.2⟩)
  have hT_unb := dfEvent_tendsto_T β hN hR hν hτ hx₀ hA_init
  exact ⟨fun t ht ↦ (hstep (Tendsto.eventually_ge_atTop hT_unb t).exists.choose).1 t
      ⟨ht, (Tendsto.eventually_ge_atTop hT_unb t).exists.choose_spec⟩,
    fun s hs ↦ (hstep (Tendsto.eventually_ge_atTop hT_unb s).exists.choose).2 s
      ⟨hs, (Tendsto.eventually_ge_atTop hT_unb s).exists.choose_spec⟩⟩

/-- Two coupled trajectories sharing the same initial datum `(x₀, A_init)` coincide on `[0, +∞)`
and `[-τ, +∞)`. -/
theorem IsDFTrajectory.unique {R β ν τ : ℝ} {N : ℕ} {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    {x₁ x₂ : ℝ → Fin N → ℝ} {A₁ A₂ : ℝ → ℝ}
    (h₁ : IsDFTrajectory R β ν τ x₀ A_init x₁ A₁) (h₂ : IsDFTrajectory R β ν τ x₀ A_init x₂ A₂)
    (hN : 0 < N) (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    (∀ t, 0 ≤ t → x₁ t = x₂ t) ∧ (∀ s, -τ ≤ s → A₁ s = A₂ s) := by
  obtain ⟨hx₁, hA₁⟩ := h₁.eq_dfTraj hN hR hν hτ
  obtain ⟨hx₂, hA₂⟩ := h₂.eq_dfTraj hN hR hν hτ
  exact ⟨fun t ht ↦ (hx₁ t ht).trans (hx₂ t ht).symm,
    fun s hs ↦ (hA₁ s hs).trans (hA₂ s hs).symm⟩

/-- Global existence and uniqueness of coupled trajectories `(x, A)` on `[0, +∞)` and
`[-τ, +∞)` for any non-negative initial datum `(x₀, A_init)`. -/
theorem existsUnique_dfTrajectory {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) :
    ∃ x : ℝ → Fin N → ℝ, ∃ A : ℝ → ℝ,
      IsDFTrajectory R β ν τ x₀ A_init x A ∧
      ∀ x' A', IsDFTrajectory R β ν τ x₀ A_init x' A' →
        (∀ t, 0 ≤ t → x' t = x t) ∧ (∀ s, -τ ≤ s → A' s = A s) :=
  ⟨dfTrajX R β ν τ x₀ A_init, dfTrajA R β ν τ x₀ A_init,
    isDFTrajectory_dfTraj hN hR hν hτ hx₀ hA_init, fun _ _ h' ↦ h'.eq_dfTraj hN hR hν hτ⟩

/-- Time-shift invariance (semigroup property) of `IsDFTrajectory`: shifting any trajectory
forward by `t₀ ≥ 0` yields a trajectory starting from `(x t₀, fun s ↦ A (s + t₀))`. -/
theorem IsDFTrajectory.shift {R β ν τ : ℝ} {N : ℕ} {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ} (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hR : 0 < R) (hν : 0 ≤ ν) (_hτ : 0 ≤ τ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsDFTrajectory R β ν τ (x t₀) (fun s ↦ A (s + t₀))
      (fun t ↦ x (t + t₀)) (fun s ↦ A (s + t₀)) := by
  classical
  have hx₀ : ∀ i, 0 ≤ x₀ i := fun i ↦ by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
  let A' := fun s ↦ A (s + t₀)
  have hfiring_shift : ∀ i : Fin N, ∃ m₀ : ℕ,
      (∀ k : ℕ, firingSeq R ν τ (x t₀ i) A' k + t₀ = firingSeq R ν τ (x₀ i) A (m₀ + k)) ∧
      (∀ j, m₀ = j + 1 → firingSeq R ν τ (x₀ i) A j < t₀) := by
    intro i; let F := firingSeq R ν τ (x₀ i) A
    have hF_unb := tendsto_firingSeq_atTop hR hν (hx₀ i) htraj.A_nonneg
    have hex : ∃ m : ℕ, t₀ ≤ F m := (Tendsto.eventually_ge_atTop hF_unb t₀).exists
    have hm₀_spec : t₀ ≤ F (Nat.find hex) := Nat.find_spec hex
    have hm₀_prev : ∀ j, Nat.find hex = j + 1 → F j < t₀ := fun j hj ↦
      not_le.mp (Nat.find_min hex (by omega))
    have hbase : x t₀ i + t₀ = F (Nat.find hex) := by
      cases hm : Nat.find hex with
      | zero =>
        rw [hm] at hm₀_spec
        have hle : t₀ ≤ x₀ i := by simpa [F, firingSeq_zero] using hm₀_spec
        have := htraj.x_before_first i t₀ ht₀ hle
        simp only [F, firingSeq_zero]; linarith
      | succ j =>
        have hlt := hm₀_prev j hm; rw [hm] at hm₀_spec
        have := htraj.x_between_firings i j t₀ hlt hm₀_spec
        dsimp [F] at *; linarith
    refine ⟨Nat.find hex, fun k ↦ ?_, hm₀_prev⟩; induction k with
    | zero => simpa [Nat.add_zero] using hbase
    | succ k ih =>
      simp only [firingSeq_succ, Nat.add_succ]
      have harg : firingSeq R ν τ (x t₀ i) A' k - τ + t₀ = F (Nat.find hex + k) - τ := by linarith
      dsimp [A', F] at *; rw [harg]; linarith
  have hInt_shift : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun s ↦ Real.exp (β * s) * meanConc (x (s + t₀))) volume 0 t := by
    intro t ht
    have hsub : IntervalIntegrable (fun s ↦ Real.exp (β * s) * meanConc (x s))
        volume t₀ (t₀ + t) :=
      (htraj.mean_integrable (t₀ + t) (by linarith)).mono_set (by
        rw [uIcc_of_le (le_add_of_nonneg_right ht), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_left ht₀)
    have hcomp := hsub.comp_add_right t₀
    simp only [sub_self, add_sub_cancel_left] at hcomp
    refine (hcomp.const_mul (Real.exp (-β * t₀))).congr fun s _ ↦ ?_
    have hexp : Real.exp (-β * t₀) * Real.exp (β * (s + t₀)) = Real.exp (β * s) := by
      rw [← Real.exp_add]; ring_nf
    calc
      Real.exp (-β * t₀) * (Real.exp (β * (s + t₀)) * meanConc (x (s + t₀)))
        = (Real.exp (-β * t₀) * Real.exp (β * (s + t₀))) * meanConc (x (s + t₀)) := by ring
      _ = Real.exp (β * s) * meanConc (x (s + t₀)) := by rw [hexp]
  refine
    { init_x := by simp
      init_A := fun _ _ ↦ rfl
      x_nonneg := fun t ht i ↦ htraj.x_nonneg (t + t₀) (by linarith) i
      A_nonneg := fun s hs ↦ htraj.A_nonneg (s + t₀) (by linarith)
      x_before_first := ?_, x_between_firings := ?_,
      mean_integrable := hInt_shift, evol_A := ?_ }
  · intro i t ht htx
    obtain ⟨m₀, hm₀_eq, hm₀_prev⟩ := hfiring_shift i
    have h0 := hm₀_eq 0; simp only [firingSeq_zero, Nat.add_zero] at h0
    cases hm : m₀ with
    | zero =>
      rw [hm, firingSeq_zero] at h0
      have := htraj.x_before_first i (t + t₀) (by linarith) (by linarith); linarith
    | succ j =>
      rw [hm] at h0
      have := htraj.x_between_firings i j (t + t₀) (by linarith [hm₀_prev j hm]) (by linarith)
      linarith
  · intro i k t hgt hle
    obtain ⟨m₀, hm₀_eq, _⟩ := hfiring_shift i
    have hk := hm₀_eq k; have hk1 := hm₀_eq (k + 1)
    dsimp [A'] at hk hk1; rw [← Nat.add_assoc] at hk1
    have := htraj.x_between_firings i (m₀ + k) (t + t₀) (by linarith) (by linarith); linarith
  · intro t ht; have h1 := htraj.mean_integrable t₀ ht₀
    have h2 : IntervalIntegrable (fun s ↦ Real.exp (β * s) * meanConc (x s))
        volume t₀ (t₀ + t) :=
      (htraj.mean_integrable (t₀ + t) (by linarith)).mono_set (by
        rw [uIcc_of_le (le_add_of_nonneg_right ht), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_left ht₀)
    rw [add_comm t t₀, htraj.evol_A (t₀ + t) (by linarith), phiFlow_add (A 0) h1 h2,
      ← htraj.evol_A t₀ ht₀, zero_add]
    simp only [phiFlow_def]; congr 2; refine integral_congr fun s _ ↦ ?_; rw [add_comm t₀ s]

/-- When `τ < R`, the forward trajectory `(dfTrajX, dfTrajA)` on `[0, +∞)` depends on `A_init`
only through `A_init 0` and the values `A_init (x₀ i - τ)` at oscillators with `x₀ i < τ`. -/
theorem dfTraj_congr_of_lt_tau {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    {x₀ : Fin N → ℝ} {A₁ A₂ : ℝ → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hA₁ : ∀ s ∈ Icc (-τ) 0, 0 ≤ A₁ s)
    (h0 : A₁ 0 = A₂ 0) (hlt : ∀ i, x₀ i < τ → A₁ (x₀ i - τ) = A₂ (x₀ i - τ)) :
    (∀ t, 0 ≤ t → dfTrajX R β ν τ x₀ A₁ t = dfTrajX R β ν τ x₀ A₂ t) ∧
      (∀ t, 0 ≤ t → dfTrajA R β ν τ x₀ A₁ t = dfTrajA R β ν τ x₀ A₂ t) := by
  let st₁ := dfEvent R β ν τ hN x₀ A₁; let st₂ := dfEvent R β ν τ hN x₀ A₂
  have hcanon₁ := isDFTrajectory_dfTraj (β := β) hN hR hν hτ hx₀ hA₁
  have hstep : ∀ m : ℕ, (st₁ m).T = (st₂ m).T ∧ (st₁ m).v = (st₂ m).v ∧
      (∀ t ∈ Icc 0 (st₁ m).T, (st₁ m).A t = (st₂ m).A t) ∧
      (∀ s, s ≤ 0 → (st₂ m).A s = A₂ s) := by
    intro m; induction m with
    | zero =>
      refine ⟨rfl, ?_, fun t ht ↦ ?_, fun _ _ ↦ rfl⟩
      · ext i; dsimp [st₁, st₂, dfEvent]; split_ifs with hi
        · rcases eq_or_lt_of_le hτ with rfl | hτ_pos
          · simp [h0]
          · simpa [hi] using congrArg (fun z ↦ R + ν * z) (hlt i (by linarith))
        · rfl
      · obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact h0
    | succ m ih =>
      obtain ⟨hT, hv, hA, hA2_neg⟩ := ih
      have hT1 : (st₁ (m + 1)).T = (st₂ (m + 1)).T := by
        change (st₁ m).T + minConc hN (st₁ m).v = (st₂ m).T + minConc hN (st₂ m).v; rw [hT, hv]
      have hTm_nn := (dfEvent_inv β hN hR hν hτ hx₀ hA₁ m).1
      have hA1 : ∀ t ∈ Icc 0 (st₁ (m + 1)).T, (st₁ (m + 1)).A t = (st₂ (m + 1)).A t := by
        intro t ht
        change (if t ≤ (st₁ m).T then (st₁ m).A t else _) =
          (if t ≤ (st₂ m).T then (st₂ m).A t else _)
        rw [← hT]; split_ifs with hle
        · exact hA t ⟨ht.1, hle⟩
        · have hAst : (st₁ m).A (st₁ m).T = (st₂ m).A (st₁ m).T := hA (st₁ m).T ⟨hTm_nn, le_rfl⟩
          change phiFlow β (fun u ↦ meanConc (st₁ m).v - u) (t - (st₁ m).T)
              ((st₁ m).A (st₁ m).T) =
            phiFlow β (fun u ↦ meanConc (st₂ m).v - u) (t - (st₁ m).T) ((st₂ m).A (st₁ m).T)
          rw [hv, hAst]
      have hA2_neg1 : ∀ s, s ≤ 0 → (st₂ (m + 1)).A s = A₂ s := by
        intro s hs; change (if s ≤ (st₂ m).T then (st₂ m).A s else _) = A₂ s
        have hsT : s ≤ (st₂ m).T := by linarith [hT]
        simp [hsT, hA2_neg s hs]
      refine ⟨hT1, ?_, hA1, hA2_neg1⟩; ext i
      change (if (st₁ m).v i = minConc hN (st₁ m).v
          then R + ν * (st₁ (m + 1)).A ((st₁ (m + 1)).T - τ)
          else (st₁ m).v i - minConc hN (st₁ m).v) =
        (if (st₂ m).v i = minConc hN (st₂ m).v
          then R + ν * (st₂ (m + 1)).A ((st₂ (m + 1)).T - τ)
          else (st₂ m).v i - minConc hN (st₂ m).v)
      rw [← hv, ← hT1]; split_ifs with heq
      · by_cases hge : 0 ≤ (st₁ (m + 1)).T - τ
        · rw [hA1 _ ⟨hge, by linarith⟩]
        · push Not at hge
          obtain ⟨hE, _⟩ := dfFiringIdx_spec β hN hR hν hτ hx₀ hA₁ i m
          have hT1_eq : (st₁ (m + 1)).T = (st₁ m).T + (st₁ m).v i := by
            change (st₁ m).T + minConc hN (st₁ m).v = _; rw [heq]
          cases hk : dfFiringIdx β hN (R := R) (ν := ν) (τ := τ)
              (x₀ := x₀) (A_init := A₁) i m with
          | zero =>
            rw [hk, firingSeq_zero] at hE
            have hxi_eq : (st₁ (m + 1)).T = x₀ i := by linarith
            rw [hxi_eq, ← dfTrajA_eq_event_A β hN hR hν hτ hx₀ hA₁ (m + 1) (by linarith),
              dfTrajA_of_nonpos _ _ _ _ _ _ (by linarith), hA2_neg1 _ (by linarith),
              hlt i (by linarith)]
          | succ j =>
            rw [hk] at hE
            linarith [firingSeq_step_ge_R hR.le hν (hx₀ i) hcanon₁.A_nonneg j,
              firingSeq_nonneg hR.le hν (hx₀ i) hcanon₁.A_nonneg j]
      · rfl
  classical
  have hT_unb := (dfEvent_tendsto_T β hN hR hν hτ hx₀ hA₁).comp (tendsto_add_atTop_nat 1)
  have hex_iff : ∀ t m, t ≤ (st₁ (m + 1)).T ↔ t ≤ (st₂ (m + 1)).T := fun t m ↦ by
    rw [(hstep (m + 1)).1]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hex₁ : ∃ m : ℕ, t ≤ (st₁ (m + 1)).T := (Tendsto.eventually_ge_atTop hT_unb t).exists
      have hex₂ : ∃ m : ℕ, t ≤ (st₂ (m + 1)).T := by simpa only [← hex_iff] using hex₁
      have hfind : Nat.find hex₁ = Nat.find hex₂ := by simp only [hex_iff]
      change (if _ : 0 < N then if t ≤ 0 then x₀ else
          if h₁ : ∃ m : ℕ, t ≤ (st₁ (m + 1)).T then
            fun i ↦ (st₁ (Nat.find h₁)).v i - (t - (st₁ (Nat.find h₁)).T)
          else x₀ else x₀) =
        (if _ : 0 < N then if t ≤ 0 then x₀ else
          if h₂ : ∃ m : ℕ, t ≤ (st₂ (m + 1)).T then
            fun i ↦ (st₂ (Nat.find h₂)).v i - (t - (st₂ (Nat.find h₂)).T)
          else x₀ else x₀)
      rw [dite_eq_left hN, dite_eq_left hN, ite_eq_right (fun h ↦ absurd h (not_le.mpr ht_pos)),
        ite_eq_right (fun h ↦ absurd h (not_le.mpr ht_pos)), dite_eq_left hex₁, dite_eq_left hex₂,
        ← hfind, (hstep _).2.1, (hstep _).1]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using h0
    · have hex₁ : ∃ m : ℕ, t ≤ (st₁ (m + 1)).T := (Tendsto.eventually_ge_atTop hT_unb t).exists
      have hex₂ : ∃ m : ℕ, t ≤ (st₂ (m + 1)).T := by simpa only [← hex_iff] using hex₁
      have hfind : Nat.find hex₁ = Nat.find hex₂ := by simp only [hex_iff]
      change (if _ : 0 < N then if t ≤ 0 then A₁ t else
          if h₁ : ∃ m : ℕ, t ≤ (st₁ (m + 1)).T then (st₁ (Nat.find h₁ + 1)).A t else A₁ t
          else _) =
        (if _ : 0 < N then if t ≤ 0 then A₂ t else
          if h₂ : ∃ m : ℕ, t ≤ (st₂ (m + 1)).T then (st₂ (Nat.find h₂ + 1)).A t else A₂ t
          else _)
      rw [dite_eq_left hN, dite_eq_left hN, ite_eq_right (fun h ↦ absurd h (not_le.mpr ht_pos)),
        ite_eq_right (fun h ↦ absurd h (not_le.mpr ht_pos)), dite_eq_left hex₁, dite_eq_left hex₂,
        ← hfind]
      exact (hstep (Nat.find hex₁ + 1)).2.2.1 t ⟨ht_pos.le, Nat.find_spec hex₁⟩

/-- Forward invariance of the compact box `[0, R + ν A_max]^N × [0, A_max]`
(`A_max = R / (β - ν)`) from Lemma 2.2 (`Prop:Attractingset`) for `(dfTrajX, dfTrajA)`. -/
theorem dfTraj_in_box {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Icc 0 (R + ν * (R / (β - ν))))
    (hA_init : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (R / (β - ν))) :
    (∀ t, 0 ≤ t → ∀ i, dfTrajX R β ν τ x₀ A_init t i ∈ Icc 0 (R + ν * (R / (β - ν)))) ∧
      (∀ s, -τ ≤ s → dfTrajA R β ν τ x₀ A_init s ∈ Icc 0 (R / (β - ν))) := by
  let Amax := R / (β - ν); let Xmax := R + ν * Amax
  have hβ_pos : 0 < β := hν.trans hνβ
  have hβν_pos : 0 < β - ν := sub_pos.mpr hνβ
  have hXmax_eq : Xmax = β * Amax := by dsimp [Xmax, Amax]; field_simp [hβν_pos.ne']; ring
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ (hx₀ i).1
  have hA_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s := fun s hs ↦ (hA_init s hs).1
  have hcanon := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ hx₀_nn hA_nn
  let st := dfEvent R β ν τ hN x₀ A_init
  have hinv_up : ∀ m : ℕ,
      (∀ i, (st m).v i ≤ Xmax) ∧ (∀ s ∈ Icc (-τ) (st m).T, (st m).A s ≤ Amax) := by
    intro m; induction m with
    | zero =>
      refine ⟨fun i ↦ ?_, fun s hs ↦ (hA_init s hs).2⟩
      dsimp [st, dfEvent]; split_ifs
      · have h1 := (hA_init (-τ) ⟨le_rfl, by linarith⟩).2
        dsimp [Xmax]; linarith [mul_le_mul_of_nonneg_left h1 hν.le]
      · exact (hx₀ i).2
    | succ m ih =>
      obtain ⟨hv_le, hA_le⟩ := ih
      have hinv_m := dfEvent_inv β hN hR hν.le hτ hx₀_nn hA_nn m
      have hΔ_pos : 0 < minConc hN (st m).v := (lt_minConc_iff hN).mpr hinv_m.2.1
      have hA_m1 : ∀ s ∈ Icc (-τ) (st (m + 1)).T, (st (m + 1)).A s ≤ Amax := by
        intro s hs
        change (if s ≤ (st m).T then (st m).A s else
          phiFlow β (fun u ↦ meanConc (st m).v - u) (s - (st m).T)
            ((st m).A (st m).T)) ≤ Amax
        split_ifs with hle
        · exact hA_le s ⟨hs.1, hle⟩
        · push Not at hle; rw [phiFlow_affine hβ_pos.ne']
          have hm_le : meanConc (st m).v ≤ β * Amax :=
            hXmax_eq ▸ meanConc_le_of_forall_le hN hv_le
          have hAT_le : (st m).A (st m).T ≤ Amax := hA_le _ ⟨by linarith [hinv_m.1], le_rfl⟩
          have hd_pos : 0 < s - (st m).T := sub_pos.mpr hle
          have hexp_le : Real.exp (-β * (s - (st m).T)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          have hexp_nn : 0 ≤ Real.exp (-β * (s - (st m).T)) := Real.exp_nonneg _
          have h1 : (st m).A (st m).T * Real.exp (-β * (s - (st m).T)) ≤
              Amax * Real.exp (-β * (s - (st m).T)) := mul_le_mul_of_nonneg_right hAT_le hexp_nn
          have h2 : (meanConc (st m).v / β + 1 / β ^ 2) * (1 - Real.exp (-β * (s - (st m).T))) ≤
              (Amax + 1 / β ^ 2) * (1 - Real.exp (-β * (s - (st m).T))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have : meanConc (st m).v / β ≤ Amax := (div_le_iff₀ hβ_pos).mpr (by linarith)
            linarith
          have h3 : (1 / β ^ 2) * (1 - Real.exp (-β * (s - (st m).T))) ≤
              (s - (st m).T) / β := by
            have hexp_ge : 1 - β * (s - (st m).T) ≤ Real.exp (-β * (s - (st m).T)) := by
              linarith [Real.add_one_le_exp (-β * (s - (st m).T))]
            have hmul := mul_le_mul_of_nonneg_left
              (show 1 - Real.exp (-β * (s - (st m).T)) ≤ β * (s - (st m).T) by linarith)
              (show 0 ≤ 1 / β ^ 2 by positivity)
            calc (1 / β ^ 2) * (1 - Real.exp (-β * (s - (st m).T)))
                ≤ (1 / β ^ 2) * (β * (s - (st m).T)) := hmul
              _ = (s - (st m).T) / β := by field_simp [hβ_pos.ne']
          linarith
      refine ⟨fun i ↦ ?_, hA_m1⟩
      change (if (st m).v i = minConc hN (st m).v then R + ν * (st (m + 1)).A ((st (m + 1)).T - τ)
        else (st m).v i - minConc hN (st m).v) ≤ Xmax
      split_ifs
      · have hm : (st (m + 1)).T - τ ∈ Icc (-τ) (st (m + 1)).T := by
          change (st m).T + minConc hN (st m).v - τ ∈ Icc (-τ) ((st m).T + minConc hN (st m).v)
          exact ⟨by linarith [hinv_m.1], by linarith⟩
        dsimp [Xmax]; linarith [mul_le_mul_of_nonneg_left (hA_m1 _ hm) hν.le]
      · linarith [hv_le i]
  have hT_unb := dfEvent_tendsto_T β hN hR hν.le hτ hx₀_nn hA_nn
  refine ⟨fun t ht i ↦ ⟨hcanon.x_nonneg t ht i, ?_⟩, fun s hs ↦ ⟨hcanon.A_nonneg s hs, ?_⟩⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using (hx₀ i).2
    · classical
      have hex : ∃ m : ℕ, t ≤ (st (m + 1)).T :=
        (Tendsto.eventually_ge_atTop (hT_unb.comp (tendsto_add_atTop_nat 1)) t).exists
      have hgt : (st (Nat.find hex)).T < t := by
        cases hm : Nat.find hex with
        | zero => exact ht_pos
        | succ m' => exact not_le.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self m'))
      rw [(dfTraj_on_Ioc β hN hR hν.le hτ hx₀_nn hA_nn (Nat.find hex)
        ⟨hgt, Nat.find_spec hex⟩).1]
      linarith [(hinv_up (Nat.find hex)).1 i]
  · obtain ⟨M, hM⟩ := (Tendsto.eventually_ge_atTop hT_unb s).exists
    rw [dfTrajA_eq_event_A β hN hR hν.le hτ hx₀_nn hA_nn M hM]
    exact (hinv_up M).2 s ⟨hs, hM⟩

end Papers.arxiv_2405_07752
