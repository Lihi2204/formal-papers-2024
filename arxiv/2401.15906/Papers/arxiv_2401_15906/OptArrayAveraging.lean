module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   Prajjwal Gupta, Aditya Vikram Singh, Novoneel Chakraborty, Abhay Sharma, "Mean Estimation
   with User-Level Privacy for Spatio-Temporal IoT Datasets", arXiv:2401.15906 (v7),
   https://arxiv.org/abs/2401.15906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15906.Minimax
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FinCases

/-!
# Optimal Threshold Selection for Array-Averaging

Formalization of Section VI (`opt-array-av.tex`) of *Mean Estimation with User-Level Privacy for
Spatio-Temporal IoT Datasets* (`arXiv:2401.15906v7`).

## Main declarations

- `eta`, `etaNat`, `E1WorstReal_convexOn`, `E1Worst_discrete_convex`,
  `eta_strictConcaveOn_sortedInterval`, `eta_not_convexOn_sortedInterval`,
  `eta_not_convexOn_Icc_min_max`, `exists_nat_strictConcave_of_two_le_diff`.
- `meanUserSamples`, `E2Bar`, `E2Bar_le_tildeDeltaFArr_div_sensitivity`, `EBar`,
  `EBar_convexOn_univ`, `qRatio`, `EBarSubdiff`, `EBarSubdiff_eq_tauCeti_subdifferential`,
  `EBarOpt`, `isMinOn_EBar_iff`, `isMinOn_EBar_Icc_iff_zero_mem_EBarSubdiff`,
  `EBar_boundary_values`.
- `IsPaperStationaryCond`, `paperSubderivFormula`, `isMinOn_of_isPaperStationaryCond`,
  counterexamples (`(4,2,1)`, `(4,3,1)`, `(10,3,3,1,1,1,1)`, `(6,2,2,2)`), and boundary orderings.

## Source correspondence & notes (`opt-array-av.tex`)

`:6-22` (`eta` concavity, Lemma VI.1; `:12` omits `k < L`, `m_k - m_{k+1} ≥ 2` suffices); `:24-36`
(`E2Bar` lower-bounds `\tilde{\Delta}_{f_{\mathrm{arr}}}/\Delta_f`, `EBar`); `:39-71` (Lemma VI.2 &
Steps (i)-(ii): `:52` mixes one-sided slopes; `(1)-(3)` imply optimality, not differentiability on
`(4,3,1)`, and fail necessity on `(4,2,1)` at `7/3` and `(6,2,2,2)` at `3`, refuting Step (ii)).
-/

@[expose] public section

namespace Papers.arxiv_2401_15906

open Set
open scoped BigOperators

section NonConvexityOfEta

private lemma gammaSumReal_eq {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    gammaSumReal m x = ∑ ℓ : Fin L, min (m ℓ : ℝ) x := rfl

private lemma E1WorstReal_eq (U : ℝ) {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    E1WorstReal U m x = U * (1 - gammaSumReal m x / (totalSamples m : ℝ)) := rfl

/-- Ratio `\eta(m, x) = x / \sum_\ell \min\{m_\ell, x\}` on `ℝ`. -/
noncomputable def eta {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : ℝ := x / gammaSumReal m x

/-- Discrete ratio `\eta(m, k) = k / \sum_\ell \min\{m_\ell, k\}` on `ℕ`. -/
noncomputable def etaNat {L : ℕ} (m : Fin L → ℕ) (k : ℕ) : ℝ := (k : ℝ) / (gammaSum m k : ℝ)

/-- Consistency of `gammaSumReal` with `gammaSum` on natural numbers. -/
lemma gammaSumReal_natCast_eq {L : ℕ} (m : Fin L → ℕ) (k : ℕ) :
    gammaSumReal m (k : ℝ) = (gammaSum m k : ℝ) := by
  rw [gammaSumReal_eq, gammaSum_def, Nat.cast_sum]; simp_rw [Nat.cast_min]

/-- Consistency of `eta` with `etaNat`, and scaling relation with `E_2^{(\varepsilon)}`. -/
lemma eta_natCast_eq_and_E2Eps {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) (k : ℕ) :
    eta m (k : ℝ) = etaNat m k ∧ E2Eps U m ε k = (U / ε) * etaNat m k :=
  ⟨by rw [eta, etaNat, gammaSumReal_natCast_eq], by rw [E2Eps_def, etaNat]; ring⟩

/-- Saturation and linear endpoint identities for `gammaSumReal`. -/
lemma gammaSumReal_endpoints {L : ℕ} (m : Fin L → ℕ) :
    (∀ {x : ℝ}, (maxUserSamples m : ℝ) ≤ x → gammaSumReal m x = (totalSamples m : ℝ)) ∧
    (∀ {x : ℝ}, x ≤ (minUserSamples m : ℝ) → gammaSumReal m x = (L : ℝ) * x) :=
  ⟨fun hx ↦ (gammaSumReal_eq m _).trans (totalSamples_def m ▸
    Nat.cast_sum (s := Finset.univ) (f := m) (R := ℝ) ▸ Finset.sum_congr rfl fun ℓ _ ↦
      min_eq_left ((Nat.cast_le.mpr (le_maxUserSamples m ℓ)).trans hx)),
   fun hx ↦ (gammaSumReal_eq m _).trans ((Finset.sum_congr rfl fun ℓ _ ↦
    min_eq_right (hx.trans (Nat.cast_le.mpr (minUserSamples_le m ℓ)))).trans (by simp))⟩

/-- Concavity of `gammaSumReal m` on all of `ℝ`. -/
theorem gammaSumReal_concaveOn {L : ℕ} (m : Fin L → ℕ) : ConcaveOn ℝ Set.univ (gammaSumReal m) := by
  change ConcaveOn ℝ Set.univ (fun x ↦ ∑ ℓ : Fin L, min (m ℓ : ℝ) x)
  induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : ℝ) convex_univ
  | insert ℓ _ hℓ ih =>
    exact (((concaveOn_const (m ℓ : ℝ) convex_univ).inf
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).concaveOn convex_univ)).add ih).congr
      fun _ _ ↦ by simp [Finset.sum_insert hℓ]

/-- Convexity of the real-valued worst-case clipping bias on `ℝ`. -/
theorem E1WorstReal_convexOn {L : ℕ} {U : ℝ} (hU : 0 ≤ U) (m : Fin L → ℕ) :
    ConvexOn ℝ Set.univ (E1WorstReal U m) :=
  ((((gammaSumReal_concaveOn m).neg.smul (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m)))
    |>.add_const 1).smul hU)).congr fun _ _ ↦ by
      simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul, E1WorstReal_eq]; ring

/-- Discrete convexity of worst-case clipping bias on positive integers. -/
theorem E1Worst_discrete_convex {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U : ℝ} (hU : 0 ≤ U) {k₁ k₂ k : ℕ} (hk1 : 0 < k₁) (hk2 : 0 < k₂) (hk : 0 < k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hcomb : a * (k₁ : ℝ) + b * (k₂ : ℝ) = (k : ℝ)) :
    E1Worst U m k ≤ a * E1Worst U m k₁ + b * E1Worst U m k₂ := by
  have heq {j : ℕ} (hj : 0 < j) : E1WorstReal U m (j : ℝ) = E1Worst U m j := by
    rw [E1WorstReal_eq, gammaSumReal_natCast_eq, E1Worst_eq hL hm hU hj]
  simpa only [smul_eq_mul, hcomb, heq hk, heq hk1, heq hk2] using
    (E1WorstReal_convexOn hU m).2 (mem_univ (k₁ : ℝ)) (mem_univ (k₂ : ℝ)) ha hb hab

/-- Exact rational expression for `\eta(m)` on each sorted count interval `[m_{t+1}, m_t]`. -/
lemma eta_eqOn_sortedInterval {L : ℕ} (m : Fin L → ℕ) {t : ℕ} (ht : t + 1 < L) :
    let σ := orderPermDesc m
    let c : ℝ := ∑ i : Fin L, if t + 1 ≤ (i : ℕ) then (m (σ i) : ℝ) else 0
    Set.EqOn (eta m) (fun x ↦ x / (c + ((t + 1 : ℕ) : ℝ) * x))
      (Set.Icc (m (σ ⟨t + 1, ht⟩) : ℝ) (m (σ ⟨t, by omega⟩) : ℝ)) :=
  fun _ hx ↦ by rw [eta, gammaSumReal_eq_on_sortedInterval m ht hx]

private lemma strictConcaveOn_linear_div (c₁ c₂ a b : ℝ) (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (ha : 0 < a) : StrictConcaveOn ℝ (Set.Icc a b) (fun x ↦ x / (c₁ + c₂ * x)) := by
  let f : ℝ → ℝ := fun x ↦ x / (c₁ + c₂ * x); let f' : ℝ → ℝ := fun x ↦ c₁ / (c₁ + c₂ * x) ^ 2
  have hpos : ∀ y ∈ Set.Icc a b, 0 < c₁ + c₂ * y := fun _ hy ↦ by nlinarith [hy.1]
  refine strictConcaveOn_of_deriv2_neg (convex_Icc a b) (ContinuousOn.div continuousOn_id
    (Continuous.continuousOn (by fun_prop)) fun y hy ↦ (hpos y hy).ne') fun x hx ↦ ?_
  rw [interior_Icc] at hx; have hpx := hpos x (Ioo_subset_Icc_self hx)
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ ↦ c₁ + c₂ * t) c₂ y := by
    simpa using ((hasDerivAt_id' y).const_mul c₂).const_add c₁
  have heq : deriv f =ᶠ[nhds x] f' := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y
    hy ↦ (by convert ((hasDerivAt_id' y).fun_div (hd y) (hpos y
      (Ioo_subset_Icc_self hy)).ne') using 1; dsimp [f']; ring : HasDerivAt f (f' y) y).deriv
  have hdiv' : HasDerivAt f' (-2 * c₁ * c₂ * (c₁ + c₂ * x) / (c₁ + c₂ * x) ^ 4) x := by
    convert (hasDerivAt_const x c₁).fun_div ((hd x).fun_mul (hd x))
      (mul_pos hpx hpx).ne' using 1 <;> [(ext t; dsimp [f']; rw [sq]); ring]
  change deriv (deriv f) x < 0; rw [heq.deriv_eq, hdiv'.deriv]
  exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hc1 hc2, hpx]) (pow_pos hpx 4)

/-- Strict concavity of `\eta` on each sorted interval `[m_{t+1}, m_t]`. -/
theorem eta_strictConcaveOn_sortedInterval {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {t : ℕ} (ht : t + 1 < L) : let σ := orderPermDesc m
    StrictConcaveOn ℝ (Set.Icc (m (σ ⟨t + 1, ht⟩) : ℝ) (m (σ ⟨t, by omega⟩) : ℝ)) (eta m) :=
  (strictConcaveOn_linear_div _ _ _ _ (lt_of_lt_of_le (Nat.cast_pos.mpr (hm _)) (by
    simpa using Finset.single_le_sum (f := fun i : Fin L ↦ if t + 1 ≤ (i : ℕ) then
      (m (orderPermDesc m i) : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> positivity)
      (Finset.mem_univ (⟨t + 1, ht⟩ : Fin L)))) (by positivity)
    (Nat.cast_pos.mpr (hm _))).congr (eta_eqOn_sortedInterval m ht).symm

/-- Concavity of `\eta` on each closed sorted interval `[m_{t+1}, m_t]`. -/
theorem eta_concaveOn_sortedInterval {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {t : ℕ} (ht : t + 1 < L) : let σ := orderPermDesc m
    ConcaveOn ℝ (Set.Icc (m (σ ⟨t + 1, ht⟩) : ℝ) (m (σ ⟨t, by omega⟩) : ℝ)) (eta m) :=
  (eta_strictConcaveOn_sortedInterval hm ht).concaveOn

private lemma not_convexOn_of_strictConcave_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : StrictConcaveOn ℝ (Set.Icc a b) f) : ¬ ConvexOn ℝ (Set.Icc a b) f := fun hc ↦ by
  linarith [hs.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.ne (by norm_num)
    (by norm_num) (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1), hc.2 (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)]

/-- Non-convexity of `\eta` and `E^{(\varepsilon)}` on non-degenerate sorted intervals. -/
theorem eta_not_convexOn_sortedInterval {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {t : ℕ} (ht : t + 1 < L)
    (hgap : m (orderPermDesc m ⟨t + 1, ht⟩) < m (orderPermDesc m ⟨t, by omega⟩)) :
    let σ := orderPermDesc m
    ¬ ConvexOn ℝ (Set.Icc (m (σ ⟨t + 1, ht⟩) : ℝ) (m (σ ⟨t, by omega⟩) : ℝ)) (eta m) ∧
    ¬ ConvexOn ℝ (Set.Icc (m (σ ⟨t + 1, ht⟩) : ℝ) (m (σ ⟨t, by omega⟩) : ℝ))
      (EEpsWorstReal U m ε) := ⟨not_convexOn_of_strictConcave_Icc (Nat.cast_lt.mpr hgap)
      (eta_strictConcaveOn_sortedInterval hm ht),
   not_convexOn_of_strictConcave_Icc (Nat.cast_lt.mpr hgap)
      (EEpsWorstReal_strictConcaveOn_sortedInterval hm hU hε ht)⟩

/-- Non-convexity of `\eta` on `[m_\star, m^\star]` whenever `m_\star < m^\star`. -/
theorem eta_not_convexOn_Icc_min_max {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hlt : minUserSamples m < maxUserSamples m) :
    ¬ ConvexOn ℝ (Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) (eta m) := by
  intro hconv; let σ := orderPermDesc m
  by_cases hex : ∃ (t : ℕ) (ht : t + 1 < L), m (σ ⟨t + 1, ht⟩) < m (σ ⟨t, by omega⟩)
  · obtain ⟨t, ht, hgap⟩ := hex
    exact (eta_not_convexOn_sortedInterval hm one_pos one_pos ht hgap).1 (hconv.subset
      (Icc_subset_Icc (Nat.cast_le.mpr (minUserSamples_le m _))
        (Nat.cast_le.mpr (le_maxUserSamples m _))) (convex_Icc _ _))
  · push Not at hex
    obtain ⟨ℓmax, hℓmax⟩ := exists_eq_maxUserSamples hL m
    obtain ⟨ℓmin, hℓmin⟩ := exists_eq_minUserSamples hL m
    have hc : ∀ t (ht : t < L), m (σ ⟨0, hL⟩) ≤ m (σ ⟨t, ht⟩) :=
      Nat.rec (fun _ ↦ le_rfl) fun k ih hk ↦ (ih _).trans (hex k hk)
    have h1 : maxUserSamples m ≤ m (σ ⟨0, hL⟩) := by
      simpa [σ, hℓmax] using orderPermDesc_antitone m
        (show (⟨0, hL⟩ : Fin L) ≤ σ.symm ℓmax from Fin.mk_le_mk.mpr (Nat.zero_le _))
    have h2 : m (σ ⟨0, hL⟩) ≤ minUserSamples m :=
      (hc _ (σ.symm ℓmin).2).trans_eq (by simp [σ, hℓmin]); omega

private lemma strictConcave_at_succ_of_two_le {f : ℝ → ℝ} {aNat bNat : ℕ}
    (hgap : 2 ≤ bNat - aNat) (hf : StrictConcaveOn ℝ (Set.Icc (aNat : ℝ) (bNat : ℝ)) f) :
    (((bNat : ℝ) - ((aNat + 1 : ℕ) : ℝ)) / (bNat - aNat)) * f aNat +
      ((((aNat + 1 : ℕ) : ℝ) - aNat) / (bNat - aNat)) * f bNat < f ((aNat + 1 : ℕ) : ℝ) := by
  have hk1 : (aNat : ℝ) < ((aNat + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self aNat
  have hk2 : ((aNat + 1 : ℕ) : ℝ) < bNat := by exact_mod_cast (by omega : aNat + 1 < bNat)
  have hba : (0 : ℝ) < (bNat : ℝ) - aNat := sub_pos.mpr (hk1.trans hk2)
  simpa only [smul_eq_mul, show (((bNat : ℝ) - ((aNat + 1 : ℕ) : ℝ)) / (bNat - aNat)) * aNat +
    ((((aNat + 1 : ℕ) : ℝ) - aNat) / (bNat - aNat)) * bNat = ((aNat + 1 : ℕ) : ℝ) by
      field_simp [hba.ne']; ring] using hf.2 (left_mem_Icc.mpr (hk1.le.trans hk2.le))
    (right_mem_Icc.mpr (hk1.le.trans hk2.le)) (hk1.trans hk2).ne (div_pos (sub_pos.mpr hk2) hba)
    (div_pos (sub_pos.mpr hk1) hba) (by field_simp [hba.ne']; ring)

/-- Strict violation of discrete convexity for `\eta`, `E_2^{(\varepsilon)}`, and
`E^{(\varepsilon)}` at `aNat + 1 \in (m_{t+1}, m_t)` when `m_t - m_{t+1} \ge 2`. -/
theorem exists_nat_strictConcave_of_two_le_diff {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {t : ℕ} (ht : t + 1 < L)
    (hgap : 2 ≤ m (orderPermDesc m ⟨t, by omega⟩) - m (orderPermDesc m ⟨t + 1, ht⟩)) :
    let σ := orderPermDesc m; let aNat := m (σ ⟨t + 1, ht⟩); let bNat := m (σ ⟨t, by omega⟩)
    ∃ k₀ : ℕ, aNat < k₀ ∧ k₀ < bNat ∧ (((bNat : ℝ) - k₀) / (bNat - aNat)) * etaNat m aNat +
        (((k₀ : ℝ) - aNat) / (bNat - aNat)) * etaNat m bNat < etaNat m k₀ ∧
      (((bNat : ℝ) - k₀) / (bNat - aNat)) * E2Eps U m ε aNat +
        (((k₀ : ℝ) - aNat) / (bNat - aNat)) * E2Eps U m ε bNat < E2Eps U m ε k₀ ∧
      (((bNat : ℝ) - k₀) / (bNat - aNat)) * EEpsWorst U m ε aNat +
        (((k₀ : ℝ) - aNat) / (bNat - aNat)) * EEpsWorst U m ε bNat < EEpsWorst U m ε k₀ := by
  let σ := orderPermDesc m; let aNat := m (σ ⟨t + 1, ht⟩); let bNat := m (σ ⟨t, by omega⟩)
  have h1 := strictConcave_at_succ_of_two_le hgap (eta_strictConcaveOn_sortedInterval hm ht)
  have h3 := strictConcave_at_succ_of_two_le hgap
    (EEpsWorstReal_strictConcaveOn_sortedInterval hm hU hε ht)
  simp only [(eta_natCast_eq_and_E2Eps U m ε _).1] at h1
  simp only [EEpsWorstReal_natCast_eq hL hm hU.le ε (hm _),
    EEpsWorstReal_natCast_eq hL hm hU.le ε (Nat.succ_pos _)] at h3
  refine ⟨aNat + 1, Nat.lt_succ_self _, by dsimp only [aNat, bNat, σ] at *; omega, h1, ?_, h3⟩
  simp_rw [(eta_natCast_eq_and_E2Eps U m ε _).2]
  nlinarith [mul_lt_mul_of_pos_left h1 (div_pos hU hε)]

end NonConvexityOfEta

section RelaxedOptimizationObjective

/-- Mean per-user sample count `\overline{m} = (\sum_\ell m_\ell) / L`. -/
noncomputable def meanUserSamples {L : ℕ} (m : Fin L → ℕ) : ℝ := (totalSamples m : ℝ) / (L : ℝ)

/-- Unfolding identity for `meanUserSamples`. -/
lemma meanUserSamples_def {L : ℕ} (m : Fin L → ℕ) :
    meanUserSamples m = (totalSamples m : ℝ) / (L : ℝ) := rfl

/-- Bounds `m_\star \le \overline{m} \le m^\star`. -/
lemma meanUserSamples_mem_Icc {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) :
    meanUserSamples m ∈ Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ) := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [meanUserSamples, totalSamples_def, mem_Icc, le_div_iff₀ hLp, div_le_iff₀ hLp]
  exact_mod_cast (⟨(Finset.sum_le_sum fun ℓ _ ↦ minUserSamples_le m ℓ).trans_eq'
    (by simp [mul_comm]), (Finset.sum_le_sum fun ℓ _ ↦ le_maxUserSamples m ℓ).trans_eq
    (by simp [mul_comm])⟩ : minUserSamples m * L ≤ ∑ ℓ, m ℓ ∧ ∑ ℓ, m ℓ ≤ maxUserSamples m * L)

/-- Strict inequality `m_\star < \overline{m}` whenever `m_\star < m^\star`. -/
lemma minUserSamples_lt_meanUserSamples {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hlt : minUserSamples m < maxUserSamples m) : (minUserSamples m : ℝ) < meanUserSamples m := by
  obtain ⟨ℓmax, hℓmax⟩ := exists_eq_maxUserSamples hL m
  rw [meanUserSamples, totalSamples_def, lt_div_iff₀ (Nat.cast_pos.mpr hL)]
  exact_mod_cast ((Finset.sum_lt_sum (fun ℓ _ ↦ minUserSamples_le m ℓ)
    ⟨ℓmax, Finset.mem_univ _, hℓmax ▸ hlt⟩).trans_eq' (by simp [mul_comm]))

/-- Surrogate inverse-gain proxy `\overline{E_2}^{(\varepsilon)}(x) =
\max\{x / m^\star, \overline{m} / m^\star\}`. -/
noncomputable def E2Bar {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : ℝ :=
  max (x / (maxUserSamples m : ℝ)) (meanUserSamples m / (maxUserSamples m : ℝ))

/-- Unfolding identity for `E2Bar`. -/
lemma E2Bar_def {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    E2Bar m x = max (x / (maxUserSamples m : ℝ)) (meanUserSamples m / (maxUserSamples m : ℝ)) :=
  rfl

/-- Lower-bound, endpoint equalities, and strict interior gap vs
`\tilde{\Delta}_{f_{\mathrm{arr}}} / \Delta_f`. -/
theorem E2Bar_le_tildeDeltaFArr_div_sensitivity {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) : (∀ {k : ℕ}, 0 < k → E2Bar m (k : ℝ) ≤
      tildeDeltaFArr U m k / userLevelSensitivity U (sampleAverage (m := m))) ∧
    (tildeDeltaFArr U m (minUserSamples m) / userLevelSensitivity U (sampleAverage (m := m)) =
      E2Bar m (minUserSamples m : ℝ)) ∧
    (tildeDeltaFArr U m (maxUserSamples m) / userLevelSensitivity U (sampleAverage (m := m)) =
      E2Bar m (maxUserSamples m : ℝ)) ∧
    (∀ {k : ℕ}, minUserSamples m < k → k < maxUserSamples m → E2Bar m (k : ℝ) <
      tildeDeltaFArr U m k / userLevelSensitivity U (sampleAverage (m := m))) := by
  have hmmax : (0 : ℝ) < maxUserSamples m := Nat.cast_pos.mpr (maxUserSamples_pos hL hm)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have htot : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have hsens (k : ℕ) : tildeDeltaFArr U m k / userLevelSensitivity U (sampleAverage (m := m)) =
      ((k : ℝ) / (gammaSum m k : ℝ)) * (totalSamples m : ℝ) / (maxUserSamples m : ℝ) := by
    rw [show tildeDeltaFArr U m k = U * k / gammaSum m k from rfl,
      userLevelSensitivity_sampleAverage hL hm hU]; field_simp [hU.ne']
  refine ⟨fun {k} hk ↦ ?_, ?_, ?_, fun {k} hk1 hk2 ↦ ?_⟩
  · have hgp : (0 : ℝ) < gammaSum m k := Nat.cast_pos.mpr (gammaSum_pos hL hm hk)
    have hgle : (gammaSum m k : ℝ) ≤ L * k := by exact_mod_cast
      ((gammaSum_def m k ▸ Finset.sum_le_sum fun ℓ _ ↦ min_le_right _ _).trans_eq (by simp))
    rw [E2Bar, hsens, max_le_iff, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hmmax, div_le_div_iff_of_pos_right hmmax]
    exact ⟨(le_div_iff₀ hgp).mpr (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (gammaSum_le_totalSamples m k)) (by positivity)),
      by rw [meanUserSamples, div_le_div_iff₀ hL_pos hgp]; nlinarith⟩
  · rw [hsens, ← gammaSumReal_natCast_eq, (gammaSumReal_endpoints m).2 le_rfl, E2Bar, max_eq_right
      (div_le_div_of_nonneg_right (meanUserSamples_mem_Icc hL m).1 hmmax.le), meanUserSamples]
    field_simp [(Nat.cast_pos.mpr (minUserSamples_pos hL hm)).ne', hL_pos.ne', hmmax.ne']
  · rw [hsens, ← gammaSumReal_natCast_eq, (gammaSumReal_endpoints m).1 le_rfl, E2Bar, max_eq_left
      (div_le_div_of_nonneg_right (meanUserSamples_mem_Icc hL m).2 hmmax.le)]
    field_simp [htot.ne', hmmax.ne']
  · have hgp : (0 : ℝ) < gammaSum m k :=
      Nat.cast_pos.mpr (gammaSum_pos hL hm (lt_trans (minUserSamples_pos hL hm) hk1))
    obtain ⟨ℓmax, hℓmax⟩ := exists_eq_maxUserSamples hL m
    obtain ⟨ℓmin, hℓmin⟩ := exists_eq_minUserSamples hL m
    have hgtot : (gammaSum m k : ℝ) < totalSamples m := by exact_mod_cast (gammaSum_def m k ▸
      totalSamples_def m ▸ Finset.sum_lt_sum (fun ℓ _ ↦ min_le_left _ _)
        ⟨ℓmax, Finset.mem_univ _, min_lt_of_right_lt (hℓmax ▸ hk2)⟩)
    have hgLk : (gammaSum m k : ℝ) < L * k := by exact_mod_cast ((gammaSum_def m k ▸
      Finset.sum_lt_sum (fun ℓ _ ↦ min_le_right _ _) ⟨ℓmin, Finset.mem_univ _,
        min_lt_of_left_lt (hℓmin ▸ hk1)⟩).trans_eq (by simp))
    rw [E2Bar, hsens, max_lt_iff, div_mul_eq_mul_div,
      div_lt_div_iff_of_pos_right hmmax, div_lt_div_iff_of_pos_right hmmax]
    exact ⟨(lt_div_iff₀ hgp).mpr (mul_lt_mul_of_pos_left hgtot
        (Nat.cast_pos.mpr ((minUserSamples_pos hL hm).trans hk1))),
      by rw [meanUserSamples, div_lt_div_iff₀ hL_pos hgp]; nlinarith⟩

/-- Relaxed objective `\overline{E}(x) = (1 - \sum_\ell \min\{m_\ell, x\} / \sum m_\ell) +
\overline{E_2}(x)`. -/
noncomputable def EBar {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : ℝ :=
  (1 - gammaSumReal m x / (totalSamples m : ℝ)) + E2Bar m x

/-- Unfolding identity for `EBar`. -/
lemma EBar_def {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    EBar m x = (1 - gammaSumReal m x / (totalSamples m : ℝ)) + E2Bar m x := rfl

/-- Global convexity of `\overline{E_2}` and `\overline{E}` on `ℝ` and `[m_\star, m^\star]`. -/
theorem EBar_convexOn_univ {L : ℕ} (m : Fin L → ℕ) :
    ConvexOn ℝ Set.univ (E2Bar m) ∧ ConvexOn ℝ Set.univ (EBar m) ∧
      ConvexOn ℝ (Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) (EBar m) :=
  have h2 : ConvexOn ℝ Set.univ (E2Bar m) :=
    (((LinearMap.lsmul ℝ ℝ ((maxUserSamples m : ℝ)⁻¹)).convexOn convex_univ).congr
      fun _ _ ↦ by simp [div_eq_inv_mul]).sup (convexOn_const _ convex_univ)
  have hE : ConvexOn ℝ Set.univ (EBar m) := ((E1WorstReal_convexOn zero_le_one m).congr
    fun _ _ ↦ by rw [show E1WorstReal 1 m _ = 1 * _ from rfl, one_mul]).add h2
  ⟨h2, hE, hE.subset (subset_univ _) (convex_Icc _ _)⟩

end RelaxedOptimizationObjective

section SubdifferentialAndMinimizers

/-- Ratio `q = (\sum_\ell m_\ell) / m^\star`. -/
noncomputable def qRatio {L : ℕ} (m : Fin L → ℕ) : ℝ :=
  (totalSamples m : ℝ) / (maxUserSamples m : ℝ)

/-- Unfolding identity for `qRatio`. -/
lemma qRatio_def {L : ℕ} (m : Fin L → ℕ) :
    qRatio m = (totalSamples m : ℝ) / (maxUserSamples m : ℝ) := rfl

/-- Bounds `1 \le q \le L`. -/
lemma one_le_qRatio_le_card {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    1 ≤ qRatio m ∧ qRatio m ≤ (L : ℝ) := by
  obtain ⟨ℓmax, hℓmax⟩ := exists_eq_maxUserSamples hL m
  have hmmax : (0 : ℝ) < maxUserSamples m := Nat.cast_pos.mpr (maxUserSamples_pos hL hm)
  refine ⟨(one_le_div hmmax).mpr (Nat.cast_le.mpr (hℓmax ▸ Finset.single_le_sum
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓmax))), (div_le_iff₀ hmmax).mpr ?_⟩
  exact_mod_cast (totalSamples_def m ▸ (Finset.sum_le_sum fun ℓ _ ↦
    le_maxUserSamples m ℓ).trans_eq (by simp) : totalSamples m ≤ L * maxUserSamples m)

/-- Number of users with `x \le m_\ell`. -/
noncomputable def geCount {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin L ↦ x ≤ (m ℓ : ℝ)).card

/-- Unfolding identity for `geCount`. -/
lemma geCount_def {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    geCount m x = (Finset.univ.filter fun ℓ : Fin L ↦ x ≤ (m ℓ : ℝ)).card := rfl

/-- Number of users with `x < m_\ell`. -/
noncomputable def gtCount {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin L ↦ x < (m ℓ : ℝ)).card

/-- Unfolding identity for `gtCount`. -/
lemma gtCount_def {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    gtCount m x = (Finset.univ.filter fun ℓ : Fin L ↦ x < (m ℓ : ℝ)).card := rfl

private lemma card_filter_real_eq_sum {L : ℕ} (p : Fin L → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ ℓ : Fin L, if p ℓ then (1 : ℝ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Exact left directional derivative of `\overline{E}` at `x`. -/
noncomputable def EBarLeftSlope {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : ℝ :=
  -(geCount m x : ℝ) / (totalSamples m : ℝ) +
    if meanUserSamples m < x then 1 / (maxUserSamples m : ℝ) else 0

/-- Unfolding identity for `EBarLeftSlope`. -/
lemma EBarLeftSlope_def {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    EBarLeftSlope m x = -(geCount m x : ℝ) / (totalSamples m : ℝ) +
      if meanUserSamples m < x then 1 / (maxUserSamples m : ℝ) else 0 := rfl

/-- Exact right directional derivative of `\overline{E}` at `x`. -/
noncomputable def EBarRightSlope {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : ℝ :=
  -(gtCount m x : ℝ) / (totalSamples m : ℝ) +
    if meanUserSamples m ≤ x then 1 / (maxUserSamples m : ℝ) else 0

/-- Unfolding identity for `EBarRightSlope`. -/
lemma EBarRightSlope_def {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    EBarRightSlope m x = -(gtCount m x : ℝ) / (totalSamples m : ℝ) +
      if meanUserSamples m ≤ x then 1 / (maxUserSamples m : ℝ) else 0 := rfl

/-- Ordering `EBarLeftSlope m x \le EBarRightSlope m x`. -/
lemma EBarLeftSlope_le_EBarRightSlope {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    EBarLeftSlope m x ≤ EBarRightSlope m x :=
  add_le_add (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr (Finset.card_le_card
    fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.le⟩)))
    (Nat.cast_nonneg _)) (by split_ifs <;> first | exact le_rfl | linarith | positivity)

/-- Closed subdifferential interval `[EBarLeftSlope m x, EBarRightSlope m x]` of `\overline{E}`. -/
noncomputable def EBarSubdiff {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : Set ℝ :=
  Set.Icc (EBarLeftSlope m x) (EBarRightSlope m x)

/-- Membership characterization for `EBarSubdiff`. -/
@[simp, grind =]
lemma mem_EBarSubdiff_iff {L : ℕ} (m : Fin L → ℕ) (x s : ℝ) :
    s ∈ EBarSubdiff m x ↔ EBarLeftSlope m x ≤ s ∧ s ≤ EBarRightSlope m x := Set.mem_Icc

private lemma max_div_eq_add_sub_min (a M y : ℝ) (hM : 0 ≤ M) :
    max (y / M) (a / M) = (y + a - min a y) / M := by
  rcases le_total a y with h | h
  · rw [min_eq_left h, add_sub_cancel_right, max_eq_left (div_le_div_of_nonneg_right h hM)]
  · rw [min_eq_right h, add_sub_cancel_left, max_eq_right (div_le_div_of_nonneg_right h hM)]

private lemma hasDerivWithinAt_Ici_min_const (c x : ℝ) :
    HasDerivWithinAt (fun y : ℝ ↦ min c y) (if x < c then 1 else 0) (Set.Ici x) x := by
  split_ifs with h
  · exact (hasDerivAt_id x).hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Icc_mem_nhdsGE h) fun _ hy ↦ min_eq_right hy.2) (min_eq_right h.le)
  · exact (hasDerivWithinAt_const x (Set.Ici x) c).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hy ↦
        min_eq_left ((not_lt.mp h).trans hy)) (min_eq_left (not_lt.mp h))

private lemma hasDerivWithinAt_Iic_min_const (c x : ℝ) :
    HasDerivWithinAt (fun y : ℝ ↦ min c y) (if x ≤ c then 1 else 0) (Set.Iic x) x := by
  split_ifs with h
  · exact (hasDerivAt_id x).hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      self_mem_nhdsWithin fun _ hy ↦ min_eq_right (hy.trans h)) (min_eq_right h)
  · exact (hasDerivWithinAt_const x (Set.Iic x) c).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Icc_mem_nhdsLE (not_le.mp h)) fun _ hy ↦ min_eq_left hy.1) (min_eq_left (not_le.mp h).le)

private lemma hasDerivWithinAt_EBar_of_mins {L : ℕ} (m : Fin L → ℕ) {s : Set ℝ} {x : ℝ}
    {d_min : Fin L → ℝ} {d_mean slope : ℝ}
    (hmin : ∀ ℓ, HasDerivWithinAt (fun y : ℝ ↦ min (m ℓ : ℝ) y) (d_min ℓ) s x)
    (hmean : HasDerivWithinAt (fun y : ℝ ↦ min (meanUserSamples m) y) d_mean s x)
    (hs : -(∑ ℓ, d_min ℓ) / (totalSamples m : ℝ) +
      (1 - d_mean) / (maxUserSamples m : ℝ) = slope) : HasDerivWithinAt (EBar m) slope s x := by
  have hmax := (((((hasDerivAt_id' x).hasDerivWithinAt.add_const (meanUserSamples m)).sub
      hmean).div_const (maxUserSamples m : ℝ)).congr
    (fun y _ ↦ max_div_eq_add_sub_min (meanUserSamples m) _ y (Nat.cast_nonneg _))
    (max_div_eq_add_sub_min (meanUserSamples m) _ x (Nat.cast_nonneg _)))
  convert (((HasDerivWithinAt.sum (u := Finset.univ) fun ℓ _ ↦ hmin ℓ).div_const
    (totalSamples m : ℝ)).const_sub 1).add hmax using 1 <;>
    [(ext y; simp [EBar, E2Bar, gammaSumReal_eq]); (rw [← hs]; ring)]

/-- Right and left derivatives of `\overline{E}` equal `EBarRightSlope` and `EBarLeftSlope`. -/
theorem hasDerivWithinAt_EBar_sides {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    HasDerivWithinAt (EBar m) (EBarRightSlope m x) (Set.Ici x) x ∧
    HasDerivWithinAt (EBar m) (EBarLeftSlope m x) (Set.Iic x) x :=
  ⟨hasDerivWithinAt_EBar_of_mins m (fun ℓ ↦ hasDerivWithinAt_Ici_min_const (m ℓ : ℝ) x)
      (hasDerivWithinAt_Ici_min_const (meanUserSamples m) x) (by
        rw [EBarRightSlope, gtCount, card_filter_real_eq_sum]; congr 1
        by_cases h : meanUserSamples m ≤ x <;> [simp [h, not_lt.mpr h]; simp [h, not_le.mp h]]),
   hasDerivWithinAt_EBar_of_mins m (fun ℓ ↦ hasDerivWithinAt_Iic_min_const (m ℓ : ℝ) x)
      (hasDerivWithinAt_Iic_min_const (meanUserSamples m) x) (by
        rw [EBarLeftSlope, geCount, card_filter_real_eq_sum]; congr 1
        by_cases h : meanUserSamples m < x <;> [simp [h, not_le.mpr h]; simp [h, not_lt.mp h]])⟩

/-- Differentiability of `\overline{E}` at `x` with derivative `s` iff both slopes equal `s`. -/
theorem hasDerivAt_EBar_iff {L : ℕ} (m : Fin L → ℕ) (x s : ℝ) :
    HasDerivAt (EBar m) s x ↔ EBarLeftSlope m x = s ∧ EBarRightSlope m x = s :=
  ⟨fun hs ↦ ⟨(uniqueDiffWithinAt_Iic x).eq_deriv _ (hasDerivWithinAt_EBar_sides m x).2
      hs.hasDerivWithinAt, (uniqueDiffWithinAt_Ici x).eq_deriv _
      (hasDerivWithinAt_EBar_sides m x).1 hs.hasDerivWithinAt⟩, fun ⟨hl, hr⟩ ↦ by
    have hU := (hl ▸ (hasDerivWithinAt_EBar_sides m x).2).union
      (hr ▸ (hasDerivWithinAt_EBar_sides m x).1)
    rw [Set.Iic_union_Ici] at hU; exact hasDerivWithinAt_univ.mp hU⟩

/-- Non-differentiability of `\overline{E}` at any kink where `EBarLeftSlope < EBarRightSlope`. -/
lemma not_differentiableAt_EBar_of_lt {L : ℕ} (m : Fin L → ℕ) {x : ℝ}
    (hlt : EBarLeftSlope m x < EBarRightSlope m x) : ¬ DifferentiableAt ℝ (EBar m) x := fun hd ↦
  by linarith [(hasDerivAt_EBar_iff m x (deriv (EBar m) x)).mp hd.hasDerivAt]

private lemma EBar_affine_le {L : ℕ} (m : Fin L → ℕ) (x y : ℝ) :
    (x ≤ y → EBar m x + (y - x) * EBarRightSlope m x ≤ EBar m y) ∧
    (y ≤ x → EBar m x + (y - x) * EBarLeftSlope m x ≤ EBar m y) :=
  ⟨fun hxy ↦ hxy.eq_or_lt.elim (fun h ↦ by simp [h]) fun hlt ↦ by
    have hs := (EBar_convexOn_univ m).2.1.le_slope_of_hasDerivWithinAt_Ioi (mem_univ x) (mem_univ y)
      hlt ((hasDerivWithinAt_EBar_sides m x).1.mono Ioi_subset_Ici_self)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hs; linarith,
   fun hyx ↦ hyx.eq_or_lt.elim (fun h ↦ by simp [h]) fun hlt ↦ by
    have hs := (EBar_convexOn_univ m).2.1.slope_le_of_hasDerivWithinAt_Iio (mem_univ y) (mem_univ x)
      hlt ((hasDerivWithinAt_EBar_sides m x).2.mono Iio_subset_Iic_self)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs; linarith⟩

private lemma le_EBarRightSlope_of_linear_minorant {L : ℕ} (m : Fin L → ℕ) {x b s : ℝ}
    (hxb : x < b) (hmin : ∀ y ∈ Set.Ioo x b, EBar m x + s * (y - x) ≤ EBar m y) :
    s ≤ EBarRightSlope m x :=
  ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    ((hasDerivWithinAt_EBar_sides m x).1.mono Ioi_subset_Ici_self))
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hxb) fun y hy ↦ by
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy.1)]; linarith [hmin y hy])

private lemma EBarLeftSlope_le_of_linear_minorant {L : ℕ} (m : Fin L → ℕ) {a x s : ℝ}
    (hax : a < x) (hmin : ∀ y ∈ Set.Ioo a x, EBar m x + s * (y - x) ≤ EBar m y) :
    EBarLeftSlope m x ≤ s :=
  le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    ((hasDerivWithinAt_EBar_sides m x).2.mono Iio_subset_Iic_self))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hax) fun y hy ↦ by
      rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hy.2)]; linarith [hmin y hy])

/-- Exact characterization of `TauCeti.subdifferential` of `\overline{E}` as `EBarSubdiff`. -/
theorem EBarSubdiff_eq_tauCeti_subdifferential {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun z : ℝ ↦ (EBar m z : EReal)) x =
      EBarSubdiff m x := by
  ext s; rw [TauCeti.mem_subdifferential_coe_iff, mem_EBarSubdiff_iff]; refine ⟨fun hs ↦ ?_, ?_⟩
  · have hm (y : ℝ) : EBar m x + s * (y - x) ≤ EBar m y := by
      have := hs y; simp only [LinearMap.mul_apply'] at this; linarith
    exact ⟨EBarLeftSlope_le_of_linear_minorant m (sub_one_lt x) fun y _ ↦ hm y,
      le_EBarRightSlope_of_linear_minorant m (lt_add_one x) fun y _ ↦ hm y⟩
  · rintro ⟨hsL, hsR⟩ y; simp only [LinearMap.mul_apply']
    rcases le_total x y with h | h <;>
      [linarith [mul_le_mul_of_nonneg_left hsR (sub_nonneg.mpr h), (EBar_affine_le m x y).1 h];
       linarith [mul_le_mul_of_nonpos_left hsL (sub_nonpos.mpr h), (EBar_affine_le m x y).2 h]]

/-- Global optimality: `0 \in \partial \overline{E}(x)` iff `x` minimizes `\overline{E}` on `ℝ`. -/
theorem zero_mem_EBarSubdiff_iff_isMinOn {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    (0 : ℝ) ∈ EBarSubdiff m x ↔ IsMinOn (EBar m) Set.univ x := by
  rw [← EBarSubdiff_eq_tauCeti_subdifferential, TauCeti.mem_subdifferential_coe_iff_isMinOn_sub]
  simp [IsMinOn, IsMinFilter]

/-- Constrained and indicator-subdifferential characterization on `[m_\star, m^\star]`. -/
theorem isMinOn_EBar_Icc_iff_zero_mem_EBarSubdiff {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) {x : ℝ}
    [DecidablePred (· ∈ Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ))]
    (hx : x ∈ Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) :
    (IsMinOn (EBar m) (Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) x ↔
      (0 : ℝ) ∈ EBarSubdiff m x) ∧
    (IsMinOn (EBar m) (Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) x ↔
      (0 : ℝ) ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
        (fun z : ℝ ↦ if z ∈ Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)
          then (EBar m z : EReal) else ⊤) x) :=
  ⟨⟨fun hmin ↦ (mem_EBarSubdiff_iff m x 0).mpr ⟨hx.1.eq_or_lt.elim (fun hxa ↦ by
        simp only [← hxa, EBarLeftSlope, not_lt.mpr (meanUserSamples_mem_Icc hL m).1, ↓reduceIte,
          add_zero, neg_div, neg_nonpos]; positivity)
      fun hax ↦ EBarLeftSlope_le_of_linear_minorant m hax fun y hy ↦ by
        simpa using hmin ⟨hy.1.le, hy.2.le.trans hx.2⟩,
      hx.2.eq_or_lt.elim (fun hxb ↦ by
        rw [hxb, EBarRightSlope, gtCount, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun ℓ _ ↦ not_lt.mpr (Nat.cast_le.mpr (le_maxUserSamples m ℓ)))]
        simp [(meanUserSamples_mem_Icc hL m).2])
      fun hxb ↦ le_EBarRightSlope_of_linear_minorant m hxb fun y hy ↦ by
        simpa using hmin ⟨hx.1.trans hy.1.le, hy.2.le⟩⟩,
    fun h0 y _ ↦ (zero_mem_EBarSubdiff_iff_isMinOn m x).mp h0 (mem_univ y)⟩,
   by rw [TauCeti.mem_subdifferential_ite_iff _ hx]; simp [IsMinOn, IsMinFilter]⟩

/-- Closed-form global minimizer `\max\{\overline{m}, m_{(\lceil q \rceil)}\}` of `\overline{E}`. -/
noncomputable def EBarOpt {L : ℕ} (m : Fin L → ℕ) : ℝ :=
  if hL : 0 < L then max (meanUserSamples m)
    (m (orderPermDesc m ⟨min (Nat.ceil (qRatio m) - 1) (L - 1), by omega⟩) : ℝ) else 0

/-- Feasibility `m_\star \le EBarOpt m \le m^\star`. -/
lemma EBarOpt_mem_Icc {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) :
    EBarOpt m ∈ Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ) := by
  simp only [EBarOpt, hL, ↓reduceDIte]
  exact ⟨le_max_of_le_left (meanUserSamples_mem_Icc hL m).1,
    max_le (meanUserSamples_mem_Icc hL m).2 (Nat.cast_le.mpr (le_maxUserSamples m _))⟩

private lemma card_filter_perm {α : Type*} [Fintype α] (e : Equiv.Perm α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ a, q a ↔ p (e a)) :
    (Finset.univ.filter q).card = (Finset.univ.filter p).card :=
  Finset.card_bij (fun a _ ↦ e a) (fun _ ha ↦ by simpa [hpq] using ha)
    (fun _ _ _ _ h ↦ e.injective h) (fun b hb ↦ ⟨e.symm b, by simpa [hpq] using hb, by simp⟩)

private lemma card_filter_lt_of_le {L : ℕ} (k : ℕ) (hk : k ≤ L) :
    (Finset.univ.filter fun i : Fin L ↦ (i : ℕ) < k).card = k :=
  (Finset.card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    fun j _ ↦ ⟨⟨j.1, j.2.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  ).trans (Fintype.card_fin k)

private lemma card_filter_upward_le_iff {L : ℕ} (m : Fin L → ℕ) (p : ℕ → Prop)
    [DecidablePred p] (hp : ∀ {a b}, p b → b ≤ a → p a) {k : ℕ} (hk : k < L) :
    (Finset.univ.filter fun ℓ : Fin L ↦ p (m ℓ)).card ≤ k ↔ ¬ p (m (orderPermDesc m ⟨k, hk⟩)) := by
  rw [← card_filter_perm (orderPermDesc m) (fun ℓ ↦ p (m ℓ)) _ fun _ ↦ Iff.rfl]
  refine ⟨fun hcard hp0 ↦ ?_, fun hnp ↦ (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by_contra fun hge ↦ hnp (hp (Finset.mem_filter.mp hi).2
        (orderPermDesc_antitone m (Fin.mk_le_mk.mpr (not_lt.mp hge) : ⟨k, hk⟩ ≤ i)))⟩
      ).trans_eq (card_filter_lt_of_le k hk.le)⟩
  have := (card_filter_lt_of_le (k + 1) hk).symm.trans_le (Finset.card_le_card
    (t := Finset.univ.filter fun i : Fin L ↦ p (m (orderPermDesc m i))) fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp hp0 (orderPermDesc_antitone m
        (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2)))⟩); omega

private lemma gtCount_le_iff_sorted {L : ℕ} (m : Fin L → ℕ) {k : ℕ} (hk : k < L) (x : ℝ) :
    gtCount m x ≤ k ↔ (m (orderPermDesc m ⟨k, hk⟩) : ℝ) ≤ x := by
  simpa [gtCount] using card_filter_upward_le_iff m (fun n ↦ x < (n : ℝ))
    (fun h hab ↦ lt_of_lt_of_le h (Nat.cast_le.mpr hab)) hk

private lemma le_geCount_iff_sorted {L : ℕ} (m : Fin L → ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (x : ℝ) : k ≤ geCount m x ↔ x ≤ (m (orderPermDesc m ⟨k - 1, by omega⟩) : ℝ) := by
  have h := not_congr (card_filter_upward_le_iff m (fun n ↦ x ≤ (n : ℝ))
    (fun h hab ↦ le_trans h (Nat.cast_le.mpr hab)) (by omega : k - 1 < L))
  rw [not_not] at h; rw [← h, geCount]; omega

private lemma EBarOpt_eq_max_ceil {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    1 ≤ Nat.ceil (qRatio m) ∧ Nat.ceil (qRatio m) ≤ L ∧
      ∀ hr : Nat.ceil (qRatio m) - 1 < L, EBarOpt m =
        max (meanUserSamples m) (m (orderPermDesc m ⟨Nat.ceil (qRatio m) - 1, hr⟩) : ℝ) := by
  have hq := one_le_qRatio_le_card hL hm
  refine ⟨Nat.one_le_ceil_iff.mpr (by linarith [hq.1]), Nat.ceil_le.mpr hq.2, fun hr ↦ ?_⟩
  simp only [EBarOpt, hL, ↓reduceDIte, show (⟨min (Nat.ceil (qRatio m) - 1) (L - 1), by omega⟩ :
    Fin L) = ⟨Nat.ceil (qRatio m) - 1, hr⟩ from Fin.ext (min_eq_left (by omega))]

private lemma sub_one_lt_of_ceil {q : ℝ} (hq : 1 ≤ Nat.ceil q) : ((Nat.ceil q - 1 : ℕ) : ℝ) < q :=
  by by_contra hle; have := Nat.ceil_le.mpr (not_lt.mp hle); omega

/-- Complete characterization of global minimizers of `\overline{E}`. -/
theorem isMinOn_EBar_iff {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) (x : ℝ) :
    IsMinOn (EBar m) Set.univ x ↔ meanUserSamples m ≤ x ∧ (gtCount m x : ℝ) ≤ qRatio m ∧
      (meanUserSamples m < x → qRatio m ≤ (geCount m x : ℝ)) := by
  rw [← zero_mem_EBarSubdiff_iff_isMinOn, mem_EBarSubdiff_iff]
  have htot : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have hmmax : (0 : ℝ) < maxUserSamples m := Nat.cast_pos.mpr (maxUserSamples_pos hL hm)
  have hR (hx : meanUserSamples m ≤ x) : 0 ≤ EBarRightSlope m x ↔ (gtCount m x : ℝ) ≤ qRatio m := by
    simp only [EBarRightSlope, qRatio, hx, ↓reduceIte, neg_div, ← sub_eq_neg_add, sub_nonneg,
      div_le_div_iff₀ htot hmmax, one_mul, le_div_iff₀ hmmax]
  have hL0 (hx : meanUserSamples m < x) : EBarLeftSlope m x ≤ 0 ↔ qRatio m ≤ (geCount m x : ℝ) := by
    simp only [EBarLeftSlope, qRatio, hx, ↓reduceIte, neg_div, neg_add_nonpos_iff,
      div_le_div_iff₀ hmmax htot, one_mul, div_le_iff₀ hmmax, mul_comm (geCount m x : ℝ)]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hx, hgt, hge⟩ ↦ ⟨?_, (hR hx).mpr hgt⟩⟩
  · have hx : meanUserSamples m ≤ x := by_contra fun h ↦ by
      obtain ⟨ℓmax, hℓmax⟩ := exists_eq_maxUserSamples hL m
      have hgt : 0 < gtCount m x := Finset.card_pos.mpr ⟨ℓmax, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (not_le.mp h).trans_le
          ((meanUserSamples_mem_Icc hL m).2.trans_eq (congrArg Nat.cast hℓmax.symm))⟩⟩
      simp only [EBarRightSlope, h, ↓reduceIte, add_zero] at h2
      linarith [div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr hgt)) htot]
    exact ⟨hx, (hR hx).mp h2, fun hxm ↦ (hL0 hxm).mp h1⟩
  · exact (lt_or_ge (meanUserSamples m) x).elim (fun h ↦ (hL0 h).mpr (hge h)) fun h ↦ by
      simp only [EBarLeftSlope, not_lt.mpr h, ↓reduceIte, add_zero, neg_div, neg_nonpos]; positivity

/-- Global, subdifferential, and constrained optimality of `EBarOpt m` for `\overline{E}`. -/
theorem EBarOpt_isMinOn {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    IsMinOn (EBar m) Set.univ (EBarOpt m) ∧ (0 : ℝ) ∈ EBarSubdiff m (EBarOpt m) ∧
      IsMinOn (EBar m) (Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) (EBarOpt m) := by
  obtain ⟨hr1, hrL, hopt⟩ := EBarOpt_eq_max_ceil hL hm
  have hmin : IsMinOn (EBar m) Set.univ (EBarOpt m) := (isMinOn_EBar_iff hL hm _).mpr <| by
    rw [hopt (by omega)]
    refine ⟨le_max_left _ _, (Nat.cast_le.mpr ((gtCount_le_iff_sorted m (by omega) _).mpr
        (le_max_right _ _))).trans (sub_one_lt_of_ceil hr1).le, fun hxm ↦ ?_⟩
    rw [max_eq_right (lt_max_iff.mp hxm |>.resolve_left (lt_irrefl _)).le]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_geCount_iff_sorted m hr1 hrL _).mpr le_rfl))
  exact ⟨hmin, (zero_mem_EBarSubdiff_iff_isMinOn m _).mpr hmin, fun y _ ↦ hmin (mem_univ y)⟩

/-- Uniqueness of `EBarOpt m` when `q` is not an integer. -/
theorem isMinOn_EBar_eq_EBarOpt_of_not_nat {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hnot : ¬ ∃ k : ℕ, qRatio m = (k : ℝ)) (x : ℝ) :
    IsMinOn (EBar m) Set.univ x ↔ x = EBarOpt m := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ (EBarOpt_isMinOn hL hm).1⟩
  obtain ⟨hxm, hgt, hge⟩ := (isMinOn_EBar_iff hL hm x).mp hmin
  obtain ⟨hr1, hrL, hopt⟩ := EBarOpt_eq_max_ceil hL hm
  have hv_le := (gtCount_le_iff_sorted m (by omega : Nat.ceil (qRatio m) - 1 < L) x).mp <| by
    have := Nat.cast_lt.mp (hgt.trans_lt (lt_of_le_of_ne (Nat.le_ceil _)
      fun h ↦ hnot ⟨Nat.ceil (qRatio m), h⟩)); omega
  rw [hopt (by omega)]; refine le_antisymm (by_contra fun hlt ↦ ?_) (max_le hxm hv_le)
  have hge_lt : geCount m x < Nat.ceil (qRatio m) := by_contra fun hc ↦ absurd
    ((le_geCount_iff_sorted m hr1 hrL x).mp (not_lt.mp hc))
    ((le_max_right (meanUserSamples m) _).trans_lt (not_le.mp hlt)).not_ge
  linarith [hge ((le_max_left _ _).trans_lt (not_le.mp hlt)), lt_of_le_of_lt (Nat.cast_le.mpr
    (by omega : geCount m x ≤ Nat.ceil (qRatio m) - 1)) (sub_one_lt_of_ceil hr1)]

/-- Exact minimizer interval when `q = k \in \mathbb{N}` (`1 \le k < L`). -/
theorem isMinOn_EBar_iff_mem_Icc_of_eq_nat {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k < L) (hq : qRatio m = (k : ℝ)) (x : ℝ) :
    IsMinOn (EBar m) Set.univ x ↔
      if meanUserSamples m < (m (orderPermDesc m ⟨k - 1, by omega⟩) : ℝ) then
        x ∈ Set.Icc (max (meanUserSamples m) (m (orderPermDesc m ⟨k, hkL⟩) : ℝ))
          (m (orderPermDesc m ⟨k - 1, by omega⟩) : ℝ) else x = meanUserSamples m := by
  set mk : ℝ := (m (orderPermDesc m ⟨k - 1, by omega⟩) : ℝ)
  set mk1 : ℝ := (m (orderPermDesc m ⟨k, hkL⟩) : ℝ)
  rw [isMinOn_EBar_iff hL hm, hq, (Nat.cast_le).trans (gtCount_le_iff_sorted m hkL x),
    (Nat.cast_le).trans (le_geCount_iff_sorted m hk1 hkL.le x)]
  have hmk_ge : mk1 ≤ mk := Nat.cast_le.mpr (orderPermDesc_antitone m (Fin.mk_le_mk.mpr (by omega)))
  split_ifs with hlt
  · exact ⟨fun ⟨hxm, hmk1, hge⟩ ↦ ⟨max_le hxm hmk1, hxm.eq_or_lt.elim (fun h ↦ h ▸ hlt.le) hge⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, fun _ ↦ h2⟩⟩
  · push Not at hlt; refine ⟨fun ⟨hxm, _, hge⟩ ↦ by_contra fun hne ↦ absurd (le_antisymm
      ((hge (lt_of_le_of_ne hxm (Ne.symm hne))).trans hlt) hxm) hne, ?_⟩
    rintro rfl; exact ⟨le_rfl, hmk_ge.trans hlt, fun h ↦ absurd h (lt_irrefl _)⟩

/-- Integer minimizer in `[m_\star, m^\star]`: either `⌊EBarOpt m⌋₊` or `⌈EBarOpt m⌉₊`. -/
theorem exists_nat_minimizer_EBar_Icc {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    ∃ k ∈ Finset.Icc (minUserSamples m) (maxUserSamples m),
      (k = Nat.floor (EBarOpt m) ∨ k = Nat.ceil (EBarOpt m)) ∧
      ∀ j ∈ Finset.Icc (minUserSamples m) (maxUserSamples m), EBar m (k : ℝ) ≤ EBar m (j : ℝ) := by
  let x := EBarOpt m; have hx := EBarOpt_mem_Icc hL m
  have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx.1; let k₁ := Nat.floor x; let k₂ := Nat.ceil x
  have hconv := (EBar_convexOn_univ m).2.1; have hmin := (EBarOpt_isMinOn hL hm).1
  have hL1 (j : ℕ) (hj : (j : ℝ) ≤ k₁) : EBar m (k₁ : ℝ) ≤ EBar m (j : ℝ) :=
    (eq_or_lt_of_le (Nat.floor_le hx0)).elim (fun h ↦ h ▸ hmin (mem_univ _)) fun hkx ↦
      hconv.le_left_of_right_le'' (mem_univ _) (mem_univ x) hj hkx (hmin (mem_univ _))
  have hR1 (j : ℕ) (hj : (k₂ : ℝ) ≤ j) : EBar m (k₂ : ℝ) ≤ EBar m (j : ℝ) :=
    (eq_or_lt_of_le (Nat.le_ceil x)).elim (fun h ↦ h.symm ▸ hmin (mem_univ _)) fun hxk ↦
      hconv.le_right_of_left_le'' (mem_univ x) (mem_univ _) hxk hj (hmin (mem_univ _))
  have hpart (j : ℕ) : (j : ℝ) ≤ k₁ ∨ (k₂ : ℝ) ≤ j := (le_or_gt (j : ℝ) x).imp
    (fun h ↦ Nat.cast_le.mpr (Nat.le_floor h)) (fun h ↦ Nat.cast_le.mpr (Nat.ceil_le.mpr h.le))
  exact (le_total (EBar m (k₁ : ℝ)) (EBar m (k₂ : ℝ))).elim
    (fun h ↦ ⟨k₁, Finset.mem_Icc.mpr ⟨Nat.le_floor hx.1, Nat.cast_le.mp ((Nat.floor_le hx0).trans
      hx.2)⟩, Or.inl rfl, fun j _ ↦ (hpart j).elim (hL1 j) (h.trans <| hR1 j ·)⟩)
    (fun h ↦ ⟨k₂, Finset.mem_Icc.mpr ⟨Nat.cast_le.mp (hx.1.trans (Nat.le_ceil x)), Nat.ceil_le.mpr
      hx.2⟩, Or.inr rfl, fun j _ ↦ (hpart j).elim (h.trans <| hL1 j ·) (hR1 j)⟩)

/-- Boundary values `\overline{E}(m^\star) = 1` and `\overline{E}(m_\star)`. -/
theorem EBar_boundary_values {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    EBar m (maxUserSamples m : ℝ) = 1 ∧ EBar m (minUserSamples m : ℝ) =
      (1 - (gammaSum m (minUserSamples m) : ℝ) / (totalSamples m : ℝ)) +
        meanUserSamples m / (maxUserSamples m : ℝ) ∧ EBar m (minUserSamples m : ℝ) =
      (1 - ((L : ℝ) * (minUserSamples m : ℝ)) / (totalSamples m : ℝ)) +
        meanUserSamples m / (maxUserSamples m : ℝ) := by
  have h1 : EBar m (minUserSamples m : ℝ) = (1 - gammaSumReal m (minUserSamples m : ℝ) /
      (totalSamples m : ℝ)) + meanUserSamples m / (maxUserSamples m : ℝ) := by
    rw [EBar, E2Bar, max_eq_right (div_le_div_of_nonneg_right
      (meanUserSamples_mem_Icc hL m).1 (Nat.cast_nonneg _))]
  exact ⟨by rw [EBar, (gammaSumReal_endpoints m).1 le_rfl, div_self (Nat.cast_pos.mpr
      (totalSamples_pos hL hm)).ne', sub_self, zero_add, E2Bar, max_eq_left
      (div_le_div_of_nonneg_right (meanUserSamples_mem_Icc hL m).2 (Nat.cast_nonneg _)),
      div_self (Nat.cast_pos.mpr (maxUserSamples_pos hL hm)).ne'],
    gammaSumReal_natCast_eq m _ ▸ h1, (gammaSumReal_endpoints m).2 le_rfl ▸ h1⟩

end SubdifferentialAndMinimizers

section StationaryConditionsAndCounterexamples

/-- Paper stationary conditions: `q = k \in [1, L]`, `m_k \ge \overline{m}`, and `x = m_k`. -/
def IsPaperStationaryCond {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ L),
    qRatio m = (k : ℝ) ∧ meanUserSamples m ≤ (m (orderPermDesc m ⟨k - 1, by omega⟩) : ℝ) ∧
      x = (m (orderPermDesc m ⟨k - 1, by omega⟩) : ℝ)

/-- Equivalence unfolding `IsPaperStationaryCond`. -/
@[simp, grind =]
lemma isPaperStationaryCond_iff {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    IsPaperStationaryCond m x ↔ ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ L), qRatio m = (k : ℝ) ∧
      meanUserSamples m ≤ (m (orderPermDesc m ⟨k - 1, by omega⟩) : ℝ) ∧
      x = (m (orderPermDesc m ⟨k - 1, by omega⟩) : ℝ) := Iff.rfl

/-- Mixed one-sided formula `-|\{\ell : m_\ell \ge x\}| / \sum m_\ell + (1/m^\star)\mathbf{1}\{x
\ge \overline{m}\}`. -/
noncomputable def paperSubderivFormula {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : ℝ :=
  -(geCount m x : ℝ) / (totalSamples m : ℝ) +
    if meanUserSamples m ≤ x then 1 / (maxUserSamples m : ℝ) else 0

/-- Unfolding identity for `paperSubderivFormula`. -/
lemma paperSubderivFormula_def {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    paperSubderivFormula m x = -(geCount m x : ℝ) / (totalSamples m : ℝ) +
      if meanUserSamples m ≤ x then 1 / (maxUserSamples m : ℝ) else 0 := rfl

/-- Sufficiency: `IsPaperStationaryCond m x` yields `0 \in \partial \overline{E}(x)` and
global/constrained optimality. -/
theorem isMinOn_of_isPaperStationaryCond {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {x : ℝ} (hstat : IsPaperStationaryCond m x) :
    (0 : ℝ) ∈ EBarSubdiff m x ∧ IsMinOn (EBar m) Set.univ x ∧
      IsMinOn (EBar m) (Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) x := by
  rcases hstat with ⟨k, hk1, hkL, hq, hge, rfl⟩
  have heq : EBarOpt m = (m (orderPermDesc m ⟨k - 1, by omega⟩) : ℝ) := by
    simp [EBarOpt, hL, hq, hge, min_eq_left (by omega : k - 1 ≤ L - 1)]
  exact heq ▸ ⟨(EBarOpt_isMinOn hL hm).2.1, (EBarOpt_isMinOn hL hm).1, (EBarOpt_isMinOn hL hm).2.2⟩

private lemma antitone_perm_le {L : ℕ} {f g : Fin L → ℕ} (hf : Antitone f) (hg : Antitone g)
    (hc : ∀ c, (Finset.univ.filter fun j ↦ c ≤ f j).card =
      (Finset.univ.filter fun j ↦ c ≤ g j).card) (i : Fin L) : f i ≤ g i := by
  by_contra hgt; push Not at hgt
  have h1 := (card_filter_lt_of_le (i.1 + 1) i.isLt).symm.trans_le (Finset.card_le_card
    (t := Finset.univ.filter fun j : Fin L ↦ f i ≤ f j) fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hf (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))⟩)
  have h2 := (Finset.card_le_card (s := Finset.univ.filter fun j : Fin L ↦ f i ≤ g j)
    (t := Finset.univ.filter fun j : Fin L ↦ (j : ℕ) < i.1) fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by_contra fun hji ↦ by
        have := hg (Fin.le_def.mpr (not_lt.mp hji)); have := (Finset.mem_filter.mp hj).2; omega⟩
    ).trans_eq (card_filter_lt_of_le i.1 i.isLt.le)
  rw [hc (f i)] at h1; omega

private lemma apply_orderPermDesc_eq_of_antitone {L : ℕ} {m : Fin L → ℕ} (hm : Antitone m)
    (i : Fin L) : m (orderPermDesc m i) = m i :=
  have hc (c : ℕ) := card_filter_perm (orderPermDesc m) (fun ℓ ↦ c ≤ m ℓ) _ fun _ ↦ Iff.rfl
  le_antisymm (antitone_perm_le (orderPermDesc_antitone m) hm hc i)
    (antitone_perm_le hm (orderPermDesc_antitone m) (fun c ↦ (hc c).symm) i)

private lemma isPaperStationaryCond_iff_of_q2 {L : ℕ} (m : Fin L → ℕ) (hm : Antitone m)
    (hq : qRatio m = 2) (h2 : 2 ≤ L) (x : ℝ) :
    IsPaperStationaryCond m x ↔ meanUserSamples m ≤ (m ⟨1, h2⟩ : ℝ) ∧ x = (m ⟨1, h2⟩ : ℝ) := by
  refine ⟨fun ⟨k, _, _, hkq, hge, hx⟩ ↦ ?_, fun ⟨hge, hx⟩ ↦ ⟨2, by decide, h2, hq, ?_⟩⟩
  · obtain rfl : k = 2 := Nat.cast_injective (R := ℝ) (by rw [← hkq, hq]; norm_num)
    rw [apply_orderPermDesc_eq_of_antitone hm] at hge hx; exact ⟨hge, hx⟩
  · rw [apply_orderPermDesc_eq_of_antitone hm]; exact ⟨hge, hx⟩

private lemma db_stats {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) (tot mn mx : ℕ) (h : ∑ ℓ, m ℓ = tot ∧
    (Finset.univ : Finset (Fin L)).inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ m = mn ∧
    (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ m = mx) :
    totalSamples m = tot ∧ minUserSamples m = mn ∧ maxUserSamples m = mx ∧
      meanUserSamples m = (tot : ℝ) / L ∧ qRatio m = (tot : ℝ) / mx :=
  ⟨totalSamples_def m ▸ h.1, (minUserSamples_pos_def hL m).trans h.2.1,
    (maxUserSamples_pos_def hL m).trans h.2.2, by rw [meanUserSamples, totalSamples_def, h.1],
    by rw [qRatio, totalSamples_def, h.1, (maxUserSamples_pos_def hL m).trans h.2.2]⟩

private lemma EBarSlopes_eq_sum {L : ℕ} (m : Fin L → ℕ) {tot mx : ℕ} {mean : ℝ}
    (htot : totalSamples m = tot) (hmax : maxUserSamples m = mx) (hmean : meanUserSamples m = mean)
    (x : ℝ) :
    EBarLeftSlope m x = -(∑ ℓ : Fin L, if x ≤ (m ℓ : ℝ) then (1 : ℝ) else 0) / tot +
      (if mean < x then 1 / (mx : ℝ) else 0) ∧
    EBarRightSlope m x = -(∑ ℓ : Fin L, if x < (m ℓ : ℝ) then (1 : ℝ) else 0) / tot +
      if mean ≤ x then 1 / (mx : ℝ) else 0 := by
  rw [EBarLeftSlope, EBarRightSlope, geCount, gtCount, card_filter_real_eq_sum,
    card_filter_real_eq_sum, htot, hmax, hmean]; exact ⟨rfl, rfl⟩

private lemma exampleCounts_eq : exampleCounts = ![4, 2, 1] := rfl
private abbrev db431 : Fin 3 → ℕ := ![4, 3, 1]
private abbrev db1033 : Fin 7 → ℕ := ![10, 3, 3, 1, 1, 1, 1]
private abbrev db6222 : Fin 4 → ℕ := ![6, 2, 2, 2]

/-- Counterexample `(4, 2, 1)` (`q = 7/4`): `IsPaperStationaryCond` never holds yet `7/3`
strictly uniquely minimizes `\overline{E}` and beats both boundary endpoints (as does `2`). -/
theorem exists_strict_interior_minimizer_non_int_q : ∃ (L : ℕ) (m : Fin L → ℕ) (x : ℝ),
    0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧
    (¬ ∃ k : ℕ, qRatio m = (k : ℝ)) ∧ (∀ y : ℝ, ¬ IsPaperStationaryCond m y) ∧
    x ∈ Set.Ioo (minUserSamples m : ℝ) (maxUserSamples m : ℝ) ∧ (0 : ℝ) ∈ EBarSubdiff m x ∧
    IsMinOn (EBar m) (Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) x ∧
    (∀ y : ℝ, y ≠ x → EBar m x < EBar m y) ∧
    EBar m x < min (EBar m (minUserSamples m : ℝ)) (EBar m (maxUserSamples m : ℝ)) ∧
    EBar m (2 : ℝ) < min (EBar m (minUserSamples m : ℝ)) (EBar m (maxUserSamples m : ℝ)) := by
  obtain ⟨htot, hmin, hmax, hmean, hq⟩ := db_stats (by decide) exampleCounts 7 1 4 (by decide)
  have hnot_q : ¬ ∃ k : ℕ, qRatio exampleCounts = (k : ℝ) := fun ⟨k, hk⟩ ↦ by
    rw [hq] at hk; have : 7 = k * 4 := Nat.cast_injective (R := ℝ) (by simp; linarith); omega
  have hs := EBarSlopes_eq_sum exampleCounts htot hmax hmean (7 / 3)
  have hLR : EBarLeftSlope exampleCounts (7 / 3) = -1 / 7 ∧
      EBarRightSlope exampleCounts (7 / 3) = 3 / 28 := by
    rw [hs.1, hs.2, Fin.sum_univ_three, Fin.sum_univ_three, exampleCounts_eq]
    constructor <;> norm_num
  have h0 : (0 : ℝ) ∈ EBarSubdiff exampleCounts (7 / 3) := by
    rw [mem_EBarSubdiff_iff, hLR.1, hLR.2]; norm_num
  have hE (y : ℝ) : EBar exampleCounts y =
      1 - (min 4 y + min 2 y + min 1 y) / 7 + max (y / 4) (7 / 3 / 4) := by
    rw [EBar, E2Bar, gammaSumReal_eq, Fin.sum_univ_three, htot, hmax, hmean, exampleCounts_eq]; simp
  refine ⟨3, exampleCounts, 7 / 3, by decide, fun ℓ ↦ by fin_cases ℓ <;> decide, hnot_q,
    fun _ ⟨k, _, _, hkq, _⟩ ↦ hnot_q ⟨k, hkq⟩, by rw [hmin, hmax, Set.mem_Ioo]; norm_num, h0,
    fun y _ ↦ (zero_mem_EBarSubdiff_iff_isMinOn _ _).mp h0 (mem_univ y), fun y hy ↦ hy.lt_or_gt.elim
      (fun h ↦ by have := (EBar_affine_le exampleCounts (7 / 3) y).2 h.le; nlinarith [hLR.1])
      (fun h ↦ by have := (EBar_affine_le exampleCounts (7 / 3) y).1 h.le; nlinarith [hLR.2]),
    by rw [hmin, hmax, hE, hE, hE]; norm_num, by rw [hmin, hmax, hE, hE, hE]; norm_num⟩

/-- Counterexample `(4, 3, 1)`: `m_2 = 3` satisfies `IsPaperStationaryCond` yet `\overline{E}` is
non-differentiable at `3`, while `17/6 \ne 3` has derivative `0` and minimizes `\overline{E}`. -/
theorem exists_stationary_kink_and_diff_zero_outside : ∃ (L : ℕ) (m : Fin L → ℕ) (x₁ x₂ : ℝ),
    0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧ IsPaperStationaryCond m x₁ ∧ ¬ DifferentiableAt ℝ (EBar m) x₁ ∧
    x₂ ≠ x₁ ∧ ¬ IsPaperStationaryCond m x₂ ∧
    HasDerivAt (EBar m) 0 x₂ ∧ paperSubderivFormula m x₂ = 0 ∧ IsMinOn (EBar m) Set.univ x₂ := by
  obtain ⟨htot, _, hmax, hmean, hqr⟩ := db_stats (by decide) db431 8 1 4 (by decide)
  have hstat := isPaperStationaryCond_iff_of_q2 db431 (by decide)
    (by rw [hqr]; norm_num) (by decide)
  have h0 : EBarLeftSlope db431 (17 / 6) = 0 ∧ EBarRightSlope db431 (17 / 6) = 0 := by
    have hs1 := EBarSlopes_eq_sum db431 htot hmax hmean (17 / 6)
    rw [hs1.1, hs1.2, Fin.sum_univ_three, Fin.sum_univ_three]; constructor <;> norm_num
  refine ⟨3, db431, 3, 17 / 6, by decide, by decide, (hstat 3).mpr (by rw [hmean]; norm_num),
    not_differentiableAt_EBar_of_lt db431 (by
      have hs2 := EBarSlopes_eq_sum db431 htot hmax hmean 3
      rw [hs2.1, hs2.2, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num),
    by norm_num, fun h ↦ by have := (hstat (17 / 6)).mp h; norm_num at this,
    (hasDerivAt_EBar_iff db431 (17 / 6) 0).mpr h0, by rw [paperSubderivFormula, geCount,
      card_filter_real_eq_sum, Fin.sum_univ_three, htot, hmax, hmean]; norm_num,
    by rw [← zero_mem_EBarSubdiff_iff_isMinOn, mem_EBarSubdiff_iff, h0.1, h0.2]; norm_num⟩

/-- Counterexample `(10, 3, 3, 1, 1, 1, 1)`: `IsPaperStationaryCond` holds at `3` with
`0 \in \partial \overline{E}(3)`, yet `paperSubderivFormula` fails to vanish (`-1/20 \ne 0`). -/
theorem exists_isPaperStationaryCond_paperSubderivFormula_ne_zero :
    ∃ (L : ℕ) (m : Fin L → ℕ) (x : ℝ), 0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧
      IsPaperStationaryCond m x ∧ (0 : ℝ) ∈ EBarSubdiff m x ∧ paperSubderivFormula m x ≠ 0 := by
  have hm_pos : ∀ ℓ : Fin 7, 0 < db1033 ℓ := by decide
  obtain ⟨htot, _, hmax, hmean, hqr⟩ := db_stats (by decide) db1033 20 1 10 (by decide)
  have hstat := (isPaperStationaryCond_iff_of_q2 db1033 (by decide)
    (by rw [hqr]; norm_num) (by decide) 3).mpr (by rw [hmean]; norm_num)
  have hge : geCount db1033 3 = 3 := by
    rw [geCount, Finset.filter_congr (q := fun ℓ : Fin 7 ↦ 3 ≤ db1033 ℓ) fun _ _ ↦ by norm_cast]
    decide
  exact ⟨7, db1033, 3, by decide, hm_pos, hstat, (isMinOn_of_isPaperStationaryCond (by decide)
    hm_pos hstat).1, by rw [paperSubderivFormula, hge, htot, hmax, hmean]; norm_num⟩

/-- Counterexample `(6, 2, 2, 2)`: `q = 2` is integral and `m_2 = 2 < 3 = \overline{m}`,
so `IsPaperStationaryCond` fails, yet interior `x = 3` strictly beats both endpoints. -/
theorem exists_int_q_below_mean_interior_minimizer : ∃ (L : ℕ) (m : Fin L → ℕ) (x : ℝ),
    0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧
    (∃ k : ℕ, qRatio m = (k : ℝ)) ∧ (∀ y : ℝ, ¬ IsPaperStationaryCond m y) ∧
    x ∈ Set.Ioo (minUserSamples m : ℝ) (maxUserSamples m : ℝ) ∧ IsMinOn (EBar m) Set.univ x ∧
    EBar m x < min (EBar m (minUserSamples m : ℝ)) (EBar m (maxUserSamples m : ℝ)) := by
  obtain ⟨htot, hmin, hmax, hmean, hqr⟩ := db_stats (by decide) db6222 12 2 6 (by decide)
  have hq : qRatio db6222 = 2 := by rw [hqr]; norm_num
  have hE (y : ℝ) : EBar db6222 y =
      1 - (min 6 y + min 2 y + min 2 y + min 2 y) / 12 + max (y / 6) (3 / 6) := by
    rw [EBar, E2Bar, gammaSumReal_eq, Fin.sum_univ_four, htot, hmax, hmean]; simp; norm_num
  refine ⟨4, db6222, 3, by decide, by decide, ⟨2, hq⟩, fun y hy ↦ by
      have := ((isPaperStationaryCond_iff_of_q2 db6222 (by decide) hq (by decide) y).mp hy).1
      rw [hmean] at this; norm_num at this,
    by rw [hmin, hmax, Set.mem_Ioo]; norm_num, by
      have hs := EBarSlopes_eq_sum db6222 htot hmax hmean 3
      rw [← zero_mem_EBarSubdiff_iff_isMinOn, mem_EBarSubdiff_iff, hs.1, hs.2,
        Fin.sum_univ_four, Fin.sum_univ_four]; norm_num,
    by rw [hmin, hmax, hE, hE, hE]; norm_num⟩

private lemma boundary_eval_3 (m : Fin 3 → ℕ) (tot mn mx : ℕ)
    (h : (∀ ℓ, 0 < m ℓ) ∧ ∑ ℓ, m ℓ = tot ∧
      (Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ _⟩ m = mn ∧
      (Finset.univ : Finset (Fin 3)).sup' ⟨0, Finset.mem_univ _⟩ m = mx) : (∀ ℓ, 0 < m ℓ) ∧
      EBar m (minUserSamples m : ℝ) = (1 - 3 * (mn : ℝ) / tot) + (tot : ℝ) / 3 / mx ∧
      EBar m (maxUserSamples m : ℝ) = 1 := by
  obtain ⟨htot, hm1, hm2, hm, _⟩ := db_stats (by decide) m tot mn mx h.2
  have hb := EBar_boundary_values (by decide) h.1
  exact ⟨h.1, by rw [hb.2.2, hm, htot, hm1, hm2]; norm_num, hb.1⟩

/-- All three orderings between `\overline{E}(m_\star)` and `\overline{E}(m^\star)` are realized. -/
theorem exists_EBar_boundary_orderings : (∃ (L : ℕ) (m : Fin L → ℕ), 0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧
      EBar m (minUserSamples m : ℝ) < EBar m (maxUserSamples m : ℝ)) ∧
    (∃ (L : ℕ) (m : Fin L → ℕ), 0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧
      EBar m (maxUserSamples m : ℝ) < EBar m (minUserSamples m : ℝ)) ∧
    (∃ (L : ℕ) (m : Fin L → ℕ), 0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧
      EBar m (minUserSamples m : ℝ) = EBar m (maxUserSamples m : ℝ)) :=
  have h1 := boundary_eval_3 ![5, 2, 2] 9 2 5 (by decide)
  have h2 := boundary_eval_3 ![4, 3, 2] 9 2 4 (by decide)
  have h3 := boundary_eval_3 ![4, 1, 1] 6 1 4 (by decide)
  ⟨⟨3, ![5, 2, 2], by decide, h1.1, by linarith⟩, ⟨3, ![4, 3, 2], by decide, h2.1, by linarith⟩,
   ⟨3, ![4, 1, 1], by decide, h3.1, by linarith⟩⟩

end StationaryConditionsAndCounterexamples

end Papers.arxiv_2401_15906
