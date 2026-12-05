module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Couthures, Thomas Mongaillard,
   Vineeth S. Varma, Samson Lasaulce, Irinel-Constantin Morărescu, "Analysis of a continuous
   opinion and discrete action dynamics model coupled with an external dynamics" (compiled title:
   "Analysis of a continuous opinion and discrete action dynamics model coupled with an external
   observation dynamics"), arXiv:2403.09473v1, https://arxiv.org/abs/2403.09473, DOI:
   https://doi.org/10.23919/ECC64448.2024.10591291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09473.OpinionAsymptotics

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coupled CODA and External Observation Dynamics: Pollution Asymptotics

Formalization of Section 3.2 of `arXiv:2403.09473v1`
(`main_arxiv.tex`), under standard Lean axioms.

## Main declarations

- **Pollution equilibrium**:
  `Dynamics.coupledPollution_tendsto_of_tendsto_counts`,
  `Dynamics.coupledPollution_tendsto_of_tendsto_counts_of_Ioo`,
  `Dynamics.posCount_isStationarySeq_of_coupledPollution_tendsto`.
- **Stationarity of observation action (Lemma 2)**:
  `Dynamics.coupledEnvAction_isStationarySeq_of_upper_invariant`,
  `Dynamics.coupledEnvAction_isStationarySeq_of_lower_invariant`,
  `Dynamics.lemma_pollution_stationarity_erratum_counterexample`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2403.09473v1`), Section 3.2:
  - Pollution equilibrium (`\label{eq:equilibria_state}`, lines 221–228):
    `Dynamics.coupledPollution_tendsto_of_tendsto_counts`,
    `Dynamics.coupledPollution_tendsto_of_tendsto_counts_of_Ioo`,
    `Dynamics.posCount_isStationarySeq_of_coupledPollution_tendsto`.
  - Observation-action stationarity (Lemma 2, lines 231–234):
    `Dynamics.coupledEnvAction_isStationarySeq_of_upper_invariant`,
    `Dynamics.coupledEnvAction_isStationarySeq_of_lower_invariant`.

## Formalization Notes

- Lemma 2 (`main_arxiv.tex`, line 233) misprints the second disjunct as
  `p(k) ≥ N * emin / (1 - γ) ∧ N * emax / (1 - γ) ≥ pbar` rather than
  `p(k) ≥ N * emin / (1 - γ) ∧ pbar ≤ N * emin / (1 - γ)`, refuted by
  `Dynamics.lemma_pollution_stationarity_erratum_counterexample`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_09473

namespace Dynamics

private lemma inDegree_eq_card_filter_pa {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    G.inDegree i = (Finset.univ.filter fun u ↦ G.Adj u i).card := by
  rw [← card_inNeighborFinset]; congr 1; ext u; simp

private lemma posNeighborCount_eq_card_filter_pa {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (q : V → ℝ) (i : V) :
    posNeighborCount G q i = (Finset.univ.filter fun u ↦ G.Adj u i ∧ q u = 1).card := by
  rw [posNeighborCount_def]; congr 1; ext u; simp

private lemma posCount_eq_card_filter {V : Type*} [Fintype V] (q : V → ℝ) :
    posCount q = (Finset.univ.filter fun u ↦ q u = 1).card := by
  rw [posCount_def]; congr 1

private lemma negCount_eq_card_filter {V : Type*} [Fintype V] (q : V → ℝ) :
    negCount q = (Finset.univ.filter fun u ↦ q u = -1).card := by
  rw [negCount_def]; congr 1

section PollutionAsymptotics

variable {V : Type*} [Fintype V]

/-- Pollution equilibrium convergence. -/
theorem coupledPollution_tendsto_of_tendsto_counts (G : Digraph V) (β : ℝ) {γ : ℝ}
    (hγ : |γ| < 1) (emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ) {nPos nNeg : ℝ}
    (hpos : Filter.Tendsto
      (fun k ↦ (posCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ))
      Filter.atTop (nhds nPos))
    (hneg : Filter.Tendsto
      (fun k ↦ (negCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ))
      Filter.atTop (nhds nNeg)) :
    Filter.Tendsto (coupledPollution G β γ emin emax pbar θ₀ p₀)
      Filter.atTop (nhds ((nPos * emax + nNeg * emin) / (1 - γ))) := by
  have h1γ_pos : 0 < 1 - |γ| := sub_pos.mpr hγ
  have h1γ_ne : 1 - γ ≠ 0 := by have hlt := (abs_lt.mp hγ).2; linarith
  set p := coupledPollution G β γ emin emax pbar θ₀ p₀
  let u : ℕ → ℝ := fun k ↦
    (posCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ) * emax +
      (negCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ) * emin
  set uStar := nPos * emax + nNeg * emin
  set pStar := uStar / (1 - γ)
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds uStar) :=
    (hpos.mul tendsto_const_nhds).add (hneg.mul tendsto_const_nhds)
  have hp_rec : ∀ k, p (k + 1) - pStar = γ * (p k - pStar) + (u k - uStar) := fun k ↦ by
    have hsucc : p (k + 1) = γ * p k + u k := by
      change coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) =
        γ * coupledPollution G β γ emin emax pbar θ₀ p₀ k + u k
      rw [coupledPollution_succ]; dsimp [u]
      rw [pollutionStep_eq_posCount_negCount γ emin emax
        (fun i ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k i)]; ring
    have hpStar : pStar = γ * pStar + uStar := by
      calc uStar / (1 - γ) = (γ * uStar + uStar * (1 - γ)) / (1 - γ) := by ring
        _ = (γ * uStar) / (1 - γ) + (uStar * (1 - γ)) / (1 - γ) := add_div _ _ _
        _ = γ * (uStar / (1 - γ)) + uStar := by rw [mul_div_assoc, mul_div_cancel_right₀ _ h1γ_ne]
    linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  let η := ε * (1 - |γ|) / 2
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu_lim η (div_pos (mul_pos hε h1γ_pos) (by norm_num))
  have hbound : ∀ m : ℕ, |p (K + m) - pStar| ≤ |γ| ^ m * |p K - pStar| + ε / 2 := fun m ↦ by
    induction m with
    | zero => simp only [add_zero, pow_zero, one_mul]; linarith
    | succ m ih =>
      have hd : |u (K + m) - uStar| < η := by
        simpa [Real.dist_eq] using hK (K + m) (Nat.le_add_right K m)
      have hstep_abs : |p (K + (m + 1)) - pStar| ≤ |γ| * |p (K + m) - pStar| + η := by
        rw [← Nat.add_assoc, hp_rec (K + m)]
        calc |γ * (p (K + m) - pStar) + (u (K + m) - uStar)|
            ≤ |γ * (p (K + m) - pStar)| + |u (K + m) - uStar| := abs_add_le _ _
          _ = |γ| * |p (K + m) - pStar| + |u (K + m) - uStar| := by rw [abs_mul]
          _ ≤ |γ| * |p (K + m) - pStar| + η := by linarith
      calc |p (K + (m + 1)) - pStar| ≤ |γ| * |p (K + m) - pStar| + η := hstep_abs
        _ ≤ |γ| * (|γ| ^ m * |p K - pStar| + ε / 2) + η := by gcongr
        _ = |γ| ^ (m + 1) * |p K - pStar| + ε / 2 := by rw [pow_succ']; dsimp [η]; ring
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
    (Filter.Tendsto.mul_const |p K - pStar|
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg γ) hγ)) (ε / 2) (half_pos hε)
  refine ⟨K + M, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow_lt : |γ| ^ (M + d) * |p K - pStar| < ε / 2 := by
    have hd := hM (M + d) (Nat.le_add_right M d)
    rwa [Real.dist_eq, zero_mul, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg γ) (M + d)) (abs_nonneg _))] at hd
  rw [Real.dist_eq, Nat.add_assoc]; linarith [hbound (M + d)]

/-- Pollution equilibrium convergence for autonomous decay rate `γ ∈ (0, 1)`. -/
theorem coupledPollution_tendsto_of_tendsto_counts_of_Ioo (G : Digraph V) (β : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ) {nPos nNeg : ℝ}
    (hpos : Filter.Tendsto
      (fun k ↦ (posCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ))
      Filter.atTop (nhds nPos))
    (hneg : Filter.Tendsto
      (fun k ↦ (negCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ))
      Filter.atTop (nhds nNeg)) :
    Filter.Tendsto (coupledPollution G β γ emin emax pbar θ₀ p₀)
      Filter.atTop (nhds ((nPos * emax + nNeg * emin) / (1 - γ))) :=
  coupledPollution_tendsto_of_tendsto_counts G β
    (abs_lt.mpr ⟨by linarith, hγ1⟩) emin emax pbar θ₀ p₀ hpos hneg

/-- Whenever `emin ≠ emax`, convergence of the pollution trajectory forces the action-count
sequences `(n^+(k))` and `(n^-(k))` to be stationary. -/
theorem posCount_isStationarySeq_of_coupledPollution_tendsto (G : Digraph V) (β γ : ℝ)
    {emin emax : ℝ} (he : emin ≠ emax) (pbar : ℝ) (θ₀ : V → ℝ) (p₀ pStar : ℝ)
    (hp : Filter.Tendsto (coupledPollution G β γ emin emax pbar θ₀ p₀)
      Filter.atTop (nhds pStar)) :
    IsStationarySeq (fun k ↦ posCount (coupledAction G β γ emin emax pbar θ₀ p₀ k)) ∧
      IsStationarySeq (fun k ↦ negCount (coupledAction G β γ emin emax pbar θ₀ p₀ k)) := by
  have hdiff : emax - emin ≠ 0 := sub_ne_zero.mpr he.symm
  have hlim_num : Filter.Tendsto
      (fun k ↦ (coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) -
        γ * coupledPollution G β γ emin emax pbar θ₀ p₀ k - (Fintype.card V : ℝ) * emin) /
          (emax - emin))
      Filter.atTop (nhds ((pStar - γ * pStar - (Fintype.card V : ℝ) * emin) / (emax - emin))) :=
    ((((hp.comp (Filter.tendsto_add_atTop_nat 1)).sub (tendsto_const_nhds.mul hp)).sub
      tendsto_const_nhds).div_const _)
  have hcast : Filter.Tendsto
      (fun k ↦ (posCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ))
      Filter.atTop (nhds ((pStar - γ * pStar - (Fintype.card V : ℝ) * emin) / (emax - emin))) := by
    refine hlim_num.congr fun k ↦ ?_
    have hbin := isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k
    have hcard : (posCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ) +
        (negCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ) = (Fintype.card V : ℝ) :=
      mod_cast posCount_add_negCount_eq_card hbin
    rw [coupledPollution_succ, pollutionStep_eq_posCount_negCount γ emin emax hbin]
    have hneg_eq : (negCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ) =
        (Fintype.card V : ℝ) - (posCount (coupledAction G β γ emin emax pbar θ₀ p₀ k) : ℝ) := by
      linarith
    rw [hneg_eq]
    field_simp [hdiff]
    ring
  obtain ⟨nPlus, hnPlus, _⟩ := natCast_tendsto_imp_eventuallyConstant hcast
  obtain ⟨K, hK⟩ := isEventuallyConstant_iff_exists_forall_ge.mp hnPlus
  refine ⟨hnPlus.isStationarySeq, ⟨Fintype.card V - nPlus,
    isEventuallyConstant_iff_exists_forall_ge.mpr ⟨K, fun k hk ↦ ?_⟩⟩⟩
  have hsum := posCount_add_negCount_eq_card
    (isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k)
  rw [hK k hk] at hsum
  omega

private lemma isEventuallyConstant_envAction_of_halfspace (p qp : ℕ → ℝ) (pbar : ℝ) (k₀ : ℕ)
    (hbin : ∀ k, IsBinaryAction (qp k))
    (hstep : ∀ k, qp (k + 1) = envActionStep pbar (qp k) (p (k + 1)))
    (s : ℝ) (hs : IsBinaryAction s)
    (hbound : ∀ m : ℕ, s * p (k₀ + m) ≤ s * pbar)
    (hstrict : ∀ m : ℕ, s * p (k₀ + m) < s * pbar → qp (k₀ + m) = s) :
    IsStationarySeq qp := by
  have hpersist : ∀ m₀ : ℕ, qp (k₀ + m₀) = s → ∀ m : ℕ, qp (k₀ + m₀ + m) = s := fun m₀ hs₀ m ↦ by
    induction m with
    | zero => simpa using hs₀
    | succ m ih =>
      have hb : s * p (k₀ + m₀ + m + 1) ≤ s * pbar := by
        rw [show k₀ + m₀ + m + 1 = k₀ + (m₀ + m + 1) from by omega]; exact hbound (m₀ + m + 1)
      rw [← Nat.add_assoc, hstep, ih]
      rcases hs with rfl | rfl
      · rcases lt_or_eq_of_le (by linarith : p (k₀ + m₀ + m + 1) ≤ pbar) with hlt | heq
        · exact envActionStep_of_lt pbar 1 hlt
        · rw [heq, envActionStep_self]
      · rcases lt_or_eq_of_le (by linarith : pbar ≤ p (k₀ + m₀ + m + 1)) with hgt | heq
        · exact envActionStep_of_gt pbar (-1) hgt
        · rw [← heq, envActionStep_self]
  by_cases hs₀ : qp k₀ = s
  · refine ⟨s, isEventuallyConstant_iff_exists_forall_ge.mpr ⟨k₀, fun k hk ↦ ?_⟩⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; simpa using hpersist 0 (by simpa using hs₀) m
  · have hns : qp k₀ = -s := by
      rcases hs with rfl | rfl
      · exact (hbin k₀).resolve_left hs₀
      · simpa using (hbin k₀).resolve_right hs₀
    by_cases hex : ∃ m₀ : ℕ, s * p (k₀ + m₀) < s * pbar
    · obtain ⟨m₀, hm₀⟩ := hex
      refine ⟨s, isEventuallyConstant_iff_exists_forall_ge.mpr ⟨k₀ + m₀, fun k hk ↦ ?_⟩⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; exact hpersist m₀ (hstrict m₀ hm₀) m
    · push Not at hex
      have heq_pbar : ∀ m : ℕ, p (k₀ + m) = pbar := fun m ↦ by
        have h1 := hbound m; have h2 := hex m; rcases hs with rfl | rfl <;> linarith
      have hconst : ∀ m : ℕ, qp (k₀ + m) = -s := fun m ↦ by
        induction m with
        | zero => simpa using hns
        | succ m ih =>
          have heq := heq_pbar (m + 1); rw [← Nat.add_assoc] at heq ⊢
          rw [hstep, ih, heq, envActionStep_self]
      refine ⟨-s, isEventuallyConstant_iff_exists_forall_ge.mpr ⟨k₀, fun k hk ↦ ?_⟩⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; exact hconst m

/-- Lemma 2, first disjunct. -/
theorem coupledEnvAction_isStationarySeq_of_upper_invariant (G : Digraph V) (β : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {emin emax : ℝ} (he : emin ≤ emax) (pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ)
    (hk₀ : ∃ k₀ : ℕ,
      coupledPollution G β γ emin emax pbar θ₀ p₀ k₀ ≤
        (Fintype.card V : ℝ) * emax / (1 - γ) ∧
      (Fintype.card V : ℝ) * emax / (1 - γ) ≤ pbar) :
    IsStationarySeq (coupledEnvAction G β γ emin emax pbar θ₀ p₀) := by
  obtain ⟨k₀, hp_le, hmax_le⟩ := hk₀
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  set Pmax := (Fintype.card V : ℝ) * emax / (1 - γ)
  have hPmax_fp : γ * Pmax + (Fintype.card V : ℝ) * emax = Pmax := by
    dsimp [Pmax]; field_simp [h1γ_pos.ne']; ring
  have hp_inv : ∀ m : ℕ, coupledPollution G β γ emin emax pbar θ₀ p₀ (k₀ + m) ≤ Pmax := fun m ↦ by
    induction m with
    | zero => simpa using hp_le
    | succ m ih =>
      rw [← Nat.add_assoc, coupledPollution_succ]
      calc pollutionStep γ emin emax (coupledAction G β γ emin emax pbar θ₀ p₀ (k₀ + m))
              (coupledPollution G β γ emin emax pbar θ₀ p₀ (k₀ + m))
          ≤ γ * coupledPollution G β γ emin emax pbar θ₀ p₀ (k₀ + m) +
              (Fintype.card V : ℝ) * emax :=
            pollutionStep_le γ he
              (isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ (k₀ + m)) _
        _ ≤ γ * Pmax + (Fintype.card V : ℝ) * emax := by gcongr
        _ = Pmax := hPmax_fp
  exact isEventuallyConstant_envAction_of_halfspace _ _ pbar k₀
    (isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀)
    (coupledEnvAction_succ G β γ emin emax pbar θ₀ p₀) 1 isBinaryAction_one
    (fun m ↦ by simpa using (hp_inv m).trans hmax_le)
    (fun m hm ↦ coupledEnvAction_eq_one_of_lt (by simpa using hm))

/-- Lemma 2, repaired second disjunct. -/
theorem coupledEnvAction_isStationarySeq_of_lower_invariant (G : Digraph V) (β : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {emin emax : ℝ} (he : emin ≤ emax) (pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ)
    (hk₀ : ∃ k₀ : ℕ,
      (Fintype.card V : ℝ) * emin / (1 - γ) ≤
        coupledPollution G β γ emin emax pbar θ₀ p₀ k₀ ∧
      pbar ≤ (Fintype.card V : ℝ) * emin / (1 - γ)) :
    IsStationarySeq (coupledEnvAction G β γ emin emax pbar θ₀ p₀) := by
  obtain ⟨k₀, hmin_le, hpbar_le⟩ := hk₀
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  set Pmin := (Fintype.card V : ℝ) * emin / (1 - γ)
  have hPmin_fp : γ * Pmin + (Fintype.card V : ℝ) * emin = Pmin := by
    dsimp [Pmin]; field_simp [h1γ_pos.ne']; ring
  have hp_inv : ∀ m : ℕ, Pmin ≤ coupledPollution G β γ emin emax pbar θ₀ p₀ (k₀ + m) := fun m ↦ by
    induction m with
    | zero => simpa using hmin_le
    | succ m ih =>
      rw [← Nat.add_assoc, coupledPollution_succ]
      calc Pmin = γ * Pmin + (Fintype.card V : ℝ) * emin := hPmin_fp.symm
        _ ≤ γ * coupledPollution G β γ emin emax pbar θ₀ p₀ (k₀ + m) +
              (Fintype.card V : ℝ) * emin := by gcongr
        _ ≤ pollutionStep γ emin emax (coupledAction G β γ emin emax pbar θ₀ p₀ (k₀ + m))
              (coupledPollution G β γ emin emax pbar θ₀ p₀ (k₀ + m)) :=
            le_pollutionStep γ he
              (isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ (k₀ + m)) _
  exact isEventuallyConstant_envAction_of_halfspace _ _ pbar k₀
    (isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀)
    (coupledEnvAction_succ G β γ emin emax pbar θ₀ p₀) (-1) isBinaryAction_neg_one
    (fun m ↦ by have := hpbar_le.trans (hp_inv m); linarith)
    (fun m hm ↦ coupledEnvAction_eq_neg_one_of_gt (by linarith))

/-- Erratum counterexample for Lemma 2 (`main_arxiv.tex`, line 233). -/
theorem lemma_pollution_stationarity_erratum_counterexample :
    let G : Digraph (Fin 1) := ⟨fun _ _ ↦ True⟩
    let β : ℝ := 3 / 4
    let γ : ℝ := 1 / 2
    let emin : ℝ := 0
    let emax : ℝ := 1
    let pbar : ℝ := 1
    let θ₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let p₀ : ℝ := 3 / 2
    IsOffBorderInitial pbar θ₀ p₀ ∧
    0 < γ ∧ γ < 1 ∧ 0 < β ∧ β < 1 ∧ emin ≤ emax ∧
    (Fintype.card (Fin 1) : ℝ) * emin / (1 - γ) ≤ coupledPollution G β γ emin emax pbar θ₀ p₀ 0 ∧
    (Fintype.card (Fin 1) : ℝ) * emax / (1 - γ) ≥ pbar ∧
    ¬ IsStationarySeq (coupledEnvAction G β γ emin emax pbar θ₀ p₀) := by
  intro G β γ emin emax pbar θ₀ p₀
  have hoff : IsOffBorderInitial pbar θ₀ p₀ := isOffBorderInitial_iff.mpr
    ⟨fun i ↦ by fin_cases i; constructor <;> norm_num [θ₀], by norm_num [p₀, pbar]⟩
  have hd1_nat : G.inDegree 0 = 1 := by
    rw [inDegree_eq_card_filter_pa, Finset.card_eq_one]
    exact ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [G], fun u _ ↦ Fin.eq_zero u⟩⟩
  have hdeg : 0 < G.inDegree 0 := by omega
  refine ⟨hoff, by norm_num [γ], by norm_num [γ], by norm_num [β], by norm_num [β],
    by norm_num [emin, emax], by norm_num [p₀, emin, γ], by norm_num [emax, γ, pbar], ?_⟩
  rintro ⟨qpStar, hqp⟩
  obtain ⟨K_qp, hK_qp⟩ := isEventuallyConstant_iff_exists_forall_ge.mp hqp
  have hqpStarBin : IsBinaryAction qpStar := by
    rw [← hK_qp K_qp le_rfl]; exact isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀ K_qp
  have hrat_step : ∀ (r : ℚ) (c : ℤ), -1 < r → r < 1 →
      (c = -2 ∨ c = -1 ∨ c = 1 ∨ c = 2) → r + (1 - r ^ 2) * ((c : ℚ) / 2 - r) ≠ 0 := by
    intro r c hr0 hr1 hc heq
    let p : ℤ := r.num; let q : ℤ := (r.den : ℤ)
    have hq_pos : (0 : ℤ) < q := Int.natCast_pos.mpr r.pos
    have hq_ne : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq_pos.ne'
    have hr_eq : r = (p : ℚ) / (q : ℚ) := (Rat.num_div_den r).symm
    have hint_eq : 2 * p ^ 3 = q * (c * p ^ 2 - c * q ^ 2) := by
      exact_mod_cast show (2 * (p : ℚ) ^ 3 : ℚ) = ((q * (c * p ^ 2 - c * q ^ 2) : ℤ) : ℚ) by
        rw [hr_eq] at heq; field_simp [hq_ne] at heq; push_cast; linarith
    have hq_dvd_2 : r.den ∣ 2 := (r.reduced.symm.pow_right 3).dvd_of_dvd_mul_right (by
      simpa [q, Int.natAbs_mul, Int.natAbs_pow] using
        Int.natAbs_dvd_natAbs.mpr (⟨c * p ^ 2 - c * q ^ 2, hint_eq⟩ : q ∣ 2 * p ^ 3))
    have hq_le2 : q ≤ 2 := by
      have hle : (r.den : ℤ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by norm_num) hq_dvd_2
      exact hle
    have hp_lo : -q < p := by
      rw [hr_eq, lt_div_iff₀ (Int.cast_pos.mpr hq_pos)] at hr0
      exact_mod_cast (by push_cast; linarith : ((-q : ℤ) : ℚ) < (p : ℚ))
    have hp_hi : p < q := by
      rw [hr_eq, div_lt_iff₀ (Int.cast_pos.mpr hq_pos)] at hr1
      have hlt : p < 1 * q := by exact_mod_cast hr1
      linarith
    interval_cases q
    · interval_cases p; simp [hr_eq] at heq
      rcases hc with rfl | rfl | rfl | rfl <;> norm_num at heq
    · interval_cases p <;> rcases hc with rfl | rfl | rfl | rfl <;> norm_num [hr_eq] at heq
  have hθ_Ioo_all : ∀ k, coupledOpinion G β γ emin emax pbar θ₀ p₀ k 0 ∈ Set.Ioo (-1 : ℝ) 1 := by
    suffices h : ∀ k, ∃ r : ℚ,
        coupledOpinion G β γ emin emax pbar θ₀ p₀ k 0 = (r : ℝ) ∧ -1 < r ∧ r < 1 ∧ r ≠ 0 by
      intro k; obtain ⟨r, hkr, hr0, hr1, _⟩ := h k
      rw [hkr]; exact ⟨by exact_mod_cast hr0, by exact_mod_cast hr1⟩
    intro k; induction k with
    | zero => exact ⟨1 / 2, by simp [θ₀], by norm_num, by norm_num, by norm_num⟩
    | succ k ih =>
      obtain ⟨r, hkr, hr0, hr1, hr_ne⟩ := ih
      have hd1 : (G.inDegree 0 : ℝ) = 1 := by exact_mod_cast hd1_nat
      have hq0_bin := isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k 0
      have hqp_bin := isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀ k
      have hf_eq : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k 0 =
          (1 / 4 : ℝ) * coupledAction G β γ emin emax pbar θ₀ p₀ k 0 +
            (3 / 4 : ℝ) * coupledEnvAction G β γ emin emax pbar θ₀ p₀ k := by
        rw [coupledEffectiveField_eq, effectiveField_def,
          posNeighborCount_sub_negNeighborCount_eq G 0
            (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k j), hd1]
        have hpos_eq : (posNeighborCount G
            (coupledAction G β γ emin emax pbar θ₀ p₀ k) 0 : ℝ) =
            (coupledAction G β γ emin emax pbar θ₀ p₀ k 0 + 1) / 2 := by
          rcases hq0_bin with h1 | hm1
          · rw [posNeighborCount_eq_card_filter_pa,
              show Finset.univ.filter
                (fun u ↦ G.Adj u 0 ∧ coupledAction G β γ emin emax pbar θ₀ p₀ k u = 1) = {0} from by
                ext u; fin_cases u; simp [G, h1]]; simp [h1]
          · rw [posNeighborCount_eq_card_filter_pa, Finset.card_eq_zero.mpr
              (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
                fin_cases u; simp [hm1] at hu; norm_num at hu), hm1]; norm_num
        rw [hpos_eq]; dsimp [β]; ring
      obtain ⟨c, hc_mem, hfc⟩ : ∃ c : ℤ, (c = -2 ∨ c = -1 ∨ c = 1 ∨ c = 2) ∧
          coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k 0 = (c : ℝ) / 2 := by
        rcases hq0_bin with h1 | hm1 <;> rcases hqp_bin with h2 | hm2
        · exact ⟨2, .inr (.inr (.inr rfl)), by rw [hf_eq, h1, h2]; norm_num⟩
        · exact ⟨-1, .inr (.inl rfl), by rw [hf_eq, h1, hm2]; norm_num⟩
        · exact ⟨1, .inr (.inr (.inl rfl)), by rw [hf_eq, hm1, h2]; norm_num⟩
        · exact ⟨-2, .inl rfl, by rw [hf_eq, hm1, hm2]; norm_num⟩
      let r' : ℚ := r + (1 - r ^ 2) * ((c : ℚ) / 2 - r)
      have hkr' : coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) 0 = (r' : ℝ) := by
        rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ k hdeg,
          hfc, hkr, cubicOpinionMap_def]
        dsimp [r']; push_cast; ring
      have hr'_Ioo : (r' : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [← hkr', coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ k hdeg,
          hfc, hkr]
        exact cubicOpinionMap_mem_Ioo_of_ne_zero
          (by rcases hc_mem with rfl | rfl | rfl | rfl <;> constructor <;> norm_num)
          ⟨by exact_mod_cast hr0, by exact_mod_cast hr1⟩ (by exact_mod_cast hr_ne)
      exact ⟨r', hkr', by exact_mod_cast hr'_Ioo.1, by exact_mod_cast hr'_Ioo.2,
        hrat_step r c hr0 hr1 hc_mem⟩
  have hev_sign : ∀ (s : ℝ), IsBinaryAction s →
      (∀ k ≥ K_qp, coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = s) →
      ∀ᶠ k in Filter.atTop, 0 < s * coupledOpinion G β γ emin emax pbar θ₀ p₀ k 0 := by
    intro s hs hKs
    let θ : ℕ → ℝ := fun m ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ (K_qp + m) 0
    have hθ_Ioo : ∀ m, θ m ∈ Set.Ioo (-1 : ℝ) 1 := fun m ↦ hθ_Ioo_all (K_qp + m)
    have hf_bound : ∀ m,
        (1 / 2 : ℝ) ≤ s * coupledEffectiveField G β γ emin emax pbar θ₀ p₀ (K_qp + m) 0 := by
      intro m
      have hd1 : (G.inDegree 0 : ℝ) = 1 := by exact_mod_cast hd1_nat
      have hpos_le : (posNeighborCount G
          (coupledAction G β γ emin emax pbar θ₀ p₀ (K_qp + m)) 0 : ℝ) ≤ 1 := by
        rw [posNeighborCount_eq_card_filter_pa]
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β
        (coupledEnvAction G β γ emin emax pbar θ₀ p₀ (K_qp + m)) 0
        (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ (K_qp + m) j),
        hKs (K_qp + m) (Nat.le_add_right K_qp m), hd1]
      rcases hs with rfl | rfl <;> dsimp [β] <;> nlinarith [Nat.cast_nonneg (α := ℝ)
        (posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ (K_qp + m)) 0)]
    have hstep_ge : ∀ m, (1 - (θ m) ^ 2) * (1 / 2 - s * θ m) ≤ s * θ (m + 1) - s * θ m := by
      intro m
      have h1x : 0 ≤ 1 - (θ m) ^ 2 := by nlinarith [(hθ_Ioo m).1, (hθ_Ioo m).2]
      have hsucc : θ (m + 1) - θ m = (1 - (θ m) ^ 2) *
          (coupledEffectiveField G β γ emin emax pbar θ₀ p₀ (K_qp + m) 0 - θ m) := by
        dsimp [θ]; rw [← Nat.add_assoc,
          coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ (K_qp + m) hdeg,
          coupledEffectiveField_eq, cubicOpinionMap_sub_self]
      rw [show s * θ (m + 1) - s * θ m = (1 - (θ m) ^ 2) *
          (s * coupledEffectiveField G β γ emin emax pbar θ₀ p₀ (K_qp + m) 0 - s * θ m) by
        rw [show s * θ (m + 1) - s * θ m = s * (θ (m + 1) - θ m) by ring, hsucc]; ring]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hf_bound m) _) h1x
    let y : ℕ → ℝ := fun m ↦ min (s * θ m) (1 / 4)
    have hy_mono : Monotone y := monotone_nat_of_le_succ fun m ↦ by
      dsimp [y]; refine le_min ?_ (min_le_right _ _)
      by_cases hlt : s * θ m < 1 / 4
      · have hinc := le_trans
          (mul_nonneg (by nlinarith [(hθ_Ioo m).1, (hθ_Ioo m).2]) (by linarith)) (hstep_ge m)
        exact (min_le_left _ _).trans (by linarith)
      · push Not at hlt
        refine (min_le_right _ _).trans ?_
        by_cases hle2 : s * θ m ≤ 1 / 2
        · have hinc := le_trans
            (mul_nonneg (by nlinarith [(hθ_Ioo m).1, (hθ_Ioo m).2]) (by linarith)) (hstep_ge m)
          linarith
        · push Not at hle2
          have hs_sq : s ^ 2 = 1 := hs.sq_eq_one
          have hid : s * θ m + (1 - (θ m) ^ 2) * (1 / 2 - s * θ m) =
              1 / 2 + (s * θ m) ^ 2 * (s * θ m - 1 / 2) := by
            calc s * θ m + (1 - (θ m) ^ 2) * (1 / 2 - s * θ m)
                = s * θ m + (1 - s ^ 2 * (θ m) ^ 2) * (1 / 2 - s * θ m) := by rw [hs_sq, one_mul]
              _ = 1 / 2 + (s * θ m) ^ 2 * (s * θ m - 1 / 2) := by ring
          have hcub : 0 ≤ (s * θ m) ^ 2 * (s * θ m - 1 / 2) :=
            mul_nonneg (sq_nonneg _) (by linarith)
          linarith [hstep_ge m]
    have hy_bdd : BddAbove (Set.range y) := ⟨1 / 4, by rintro _ ⟨m, rfl⟩; exact min_le_right _ _⟩
    set L := ⨆ m, y m
    have hL : Filter.Tendsto y Filter.atTop (nhds L) := tendsto_atTop_ciSup hy_mono hy_bdd
    have hL_le : L ≤ 1 / 4 := ciSup_le fun _ ↦ min_le_right _ _
    have hL_gt : -1 < L := lt_of_lt_of_le (lt_min (by
      rcases hs with rfl | rfl <;> linarith [(hθ_Ioo 0).1, (hθ_Ioo 0).2]) (by norm_num))
      (le_ciSup hy_bdd 0)
    have hL_eq : L = 1 / 4 := by
      by_contra hne
      have hL_lt : L < 1 / 4 := lt_of_le_of_ne hL_le hne
      have hy_eq : ∀ m, y m = s * θ m := fun m ↦ by
        have hym_lt : y m < 1 / 4 := lt_of_le_of_lt (le_ciSup hy_bdd m) hL_lt
        dsimp [y] at hym_lt ⊢
        rcases min_lt_iff.mp hym_lt with h1 | h2
        · exact min_eq_left h1.le
        · norm_num at h2
      have hsq : ∀ m, (y m) ^ 2 = (θ m) ^ 2 := fun m ↦ by
        rw [hy_eq m]; rcases hs with rfl | rfl <;> ring
      have hle_lim : (1 - L ^ 2) * (1 / 2 - L) ≤ L - L :=
        le_of_tendsto_of_tendsto
          ((tendsto_const_nhds.sub (hL.pow 2)).mul (tendsto_const_nhds.sub hL))
          ((hL.comp (Filter.tendsto_add_atTop_nat 1)).sub hL)
          (Filter.Eventually.of_forall fun m ↦ by
            dsimp only [Function.comp_apply]; rw [hsq m, hy_eq (m + 1), hy_eq m]; exact hstep_ge m)
      have hpos : 0 < (1 - L ^ 2) * (1 / 2 - L) := mul_pos (by nlinarith) (by linarith)
      linarith
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((hL_eq ▸ hL).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    refine Filter.eventually_atTop.mpr ⟨K_qp + M, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_assoc]; exact lt_of_lt_of_le (hM (M + d) (Nat.le_add_right M d)) (min_le_left _ _)
  have hev_act : ∀ᶠ k in Filter.atTop, coupledAction G β γ emin emax pbar θ₀ p₀ k 0 = qpStar :=
    (hev_sign qpStar hqpStarBin hK_qp).mono fun k hk ↦ by
      rcases hqpStarBin with rfl | rfl
      · exact coupledAction_eq_one_of_pos (by linarith)
      · exact coupledAction_eq_neg_one_of_neg (by linarith)
  rcases hqpStarBin with rfl | rfl
  · have hp_lim := coupledPollution_tendsto_of_tendsto_counts_of_Ioo G β (γ := γ)
      (by norm_num [γ]) (by norm_num [γ]) emin emax pbar θ₀ p₀ (nPos := 1) (nNeg := 0)
      (tendsto_const_nhds.congr' (hev_act.mono fun k hk ↦ by
        dsimp only; rw [posCount_eq_card_filter,
          show Finset.univ.filter (fun u ↦ coupledAction G β γ emin emax pbar θ₀ p₀ k u = 1) =
            Finset.univ from by ext u; fin_cases u; simp [hk]]; simp))
      (tendsto_const_nhds.congr' (hev_act.mono fun k hk ↦ by
        dsimp only; rw [negCount_eq_card_filter, Finset.card_eq_zero.mpr
          (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
            fin_cases u; simp [hk] at hu; norm_num at hu)]; simp))
    rw [show ((1 : ℝ) * emax + 0 * emin) / (1 - γ) = 2 by dsimp [emin, emax, γ]; norm_num] at hp_lim
    obtain ⟨k, hk1, hk2⟩ := ((hp_lim.eventually (Ioi_mem_nhds (by norm_num [pbar] : pbar < 2))).and
      (Filter.eventually_atTop.mpr ⟨K_qp, hK_qp⟩)).exists
    have := coupledEnvAction_eq_neg_one_of_gt hk1; linarith
  · have hp_lim := coupledPollution_tendsto_of_tendsto_counts_of_Ioo G β (γ := γ)
      (by norm_num [γ]) (by norm_num [γ]) emin emax pbar θ₀ p₀ (nPos := 0) (nNeg := 1)
      (tendsto_const_nhds.congr' (hev_act.mono fun k hk ↦ by
        dsimp only; rw [posCount_eq_card_filter, Finset.card_eq_zero.mpr
          (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
            fin_cases u; simp [hk] at hu; norm_num at hu)]; simp))
      (tendsto_const_nhds.congr' (hev_act.mono fun k hk ↦ by
        dsimp only; rw [negCount_eq_card_filter,
          show Finset.univ.filter (fun u ↦ coupledAction G β γ emin emax pbar θ₀ p₀ k u = -1) =
            Finset.univ from by ext u; fin_cases u; simp [hk]]; simp))
    rw [show ((0 : ℝ) * emax + 1 * emin) / (1 - γ) = 0 by dsimp [emin, emax, γ]; norm_num] at hp_lim
    obtain ⟨k, hk1, hk2⟩ :=
      ((hp_lim.eventually (Iio_mem_nhds (by norm_num [pbar] : (0 : ℝ) < pbar))).and
        (Filter.eventually_atTop.mpr ⟨K_qp, hK_qp⟩)).exists
    have := coupledEnvAction_eq_one_of_lt hk1; linarith

end PollutionAsymptotics

end Dynamics

end Papers.arxiv_2403_09473
