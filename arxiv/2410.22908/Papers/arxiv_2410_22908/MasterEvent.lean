module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22908.ConcentrationEvents

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Azuma

/-!
# Master High-Probability Event `G(δ)` (Lemma C.1, Part 2)

This module completes **Lemma C.1** (`lem:proba_master_event`, Appendix C of `arXiv:2410.22908`)
by proving `≥ 1 - δ / 6` probability bounds for the remaining three online martingale events and
assembling the master event `masterEvent` (`G(δ)`) with probability `≥ 1 - δ`:

## Main definitions

* `eventVar` (`E^{Var}(δ)`): cumulative agent-trajectory variance concentration.
* `epGlobalCntEnd`, `epLocalCntEnd`, `epEstGlobalCnt`, `eventCount` (`E^{count}(δ)`): local
  global-counter estimation accuracy at the end of every episode.
* `zetaTerm`, `eventAzuma` (`E(δ)`): weighted (with exact unrolling weights
  `(1 + 1 / H)^{h' - h + 1} ≤ e`) and unweighted martingale-difference concentration sums.
* `masterEvent` (`G(δ)`): intersection of all six concentration events.

## Main results

* `eventVar_compl_le`: `P[(E^{Var}(δ))ᶜ] ≤ δ / 6` via `bernstein_martingale` (Theorem E.1).
* `eventCount_compl_le`: `P[(E^{count}(δ))ᶜ] ≤ δ / 6` via `bernoulli_deviation_inequality`
  (Corollary E.2) and `FederatedMDP.diff_occMeasure_le` (Lemma E.2).
* `eventAzuma_compl_le`: `P[(E(δ))ᶜ] ≤ δ / 6` via
  `TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences`.
* `masterEvent_compl_le`, `masterEvent_prob`, `masterEvent_prob_real`: **Lemma C.1**
  (`P[G(δ)] ≥ 1 - δ`).
-/

public section

namespace Papers.arxiv_2410_22908

universe u v

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

section MasterEventHelpers

/-- Variance of a `[0, B]`-valued function under a finite `PMF` is at most `B ^ 2`. -/
theorem pmfVar_le_sq_of_mem_Icc {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) {B : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 B) :
    pmfVar p f ≤ B ^ 2 := by
  have hE0 : 0 ≤ pmfExpect p f := pmfExpect_nonneg p fun x ↦ (hf x).1
  have hEB : pmfExpect p f ≤ B :=
    (pmfExpect_mono p fun x ↦ (hf x).2).trans_eq (pmfExpect_const p B)
  calc
    pmfVar p f = pmfExpect p (fun x ↦ (f x - pmfExpect p f) ^ 2) := rfl
    _ ≤ pmfExpect p (fun _ ↦ B ^ 2) := by
      refine pmfExpect_mono p fun x ↦ ?_
      have hle : |f x - pmfExpect p f| ≤ B := by
        rw [abs_le]; constructor <;> linarith [(hf x).1, (hf x).2]
      calc
        (f x - pmfExpect p f) ^ 2 = |f x - pmfExpect p f| ^ 2 := (sq_abs _).symm
        _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = B ^ 2 := pmfExpect_const p (B ^ 2)

/-- For `k ≤ H` and `0 < H`, `(1 + 1 / H) ^ k ≤ e`. -/
theorem one_add_inv_pow_le_exp {H k : ℕ} (hH : 0 < H) (hk : k ≤ H) :
    (1 + 1 / (H : ℝ)) ^ k ≤ Real.exp 1 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hstep : 1 + 1 / (H : ℝ) ≤ Real.exp (1 / (H : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (H : ℝ))]
  calc
    (1 + 1 / (H : ℝ)) ^ k ≤ (Real.exp (1 / (H : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) hstep k
    _ = Real.exp ((k : ℝ) * (1 / (H : ℝ))) := (Real.exp_nat_mul _ k).symm
    _ ≤ Real.exp 1 := by
      refine Real.exp_le_exp.mpr ?_
      rw [mul_one_div, div_le_one hHpos]
      exact_mod_cast hk

private theorem integrable_tape {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    {H M T : ℕ} (E : FederatedMDP S A H M) (φ : FedTape S A H M T → ℝ) :
    Integrable φ (tapeMeasure E T) := by
  classical
  let ω₀ : FedTape S A H M T := (tapePMF E T).support_nonempty.some
  refine Integrable.of_bound measurable_from_top.aestronglyMeasurable
    (Finset.univ.sup' ⟨ω₀, Finset.mem_univ _⟩ (fun ω ↦ ‖φ ω‖))
    (Filter.Eventually.of_forall fun ω ↦
      Finset.le_sup' (fun ω ↦ ‖φ ω‖) (Finset.mem_univ ω))

end MasterEventHelpers

section RemainingEvents

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  [DecidableEq S] [DecidableEq A] {H M T : ℕ}

/-! ### Event `E^{Var}(δ)` -/

/-- Favorable event `E^{Var}(δ)` (Lemma C.1): cumulative agent-trajectory variance concentration
across episodes `t ∈ Fin T`. -/
@[expose] def eventVar (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) : Set (FedTape S A H M T) :=
  {ω | ∀ t : Fin T,
    ∑ t' ∈ Finset.univ.filter (fun u : Fin T ↦ u.1 ≤ t.1),
      ∑ i : Fin M, ∑ h : Fin H,
        pmfVar (E.agentKernel i h
          (trajState E hH hM hT δ s₀ initPolicy ω t' i h.castSucc)
          (trajAction E hH hM hT δ s₀ initPolicy ω t' i h))
          ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') h.succ) ≤
      Real.sqrt (2 * (H : ℝ) ^ 5 * (M : ℝ) * ((t.1 + 1 : ℕ) : ℝ) * betaVar M δ (t.1 + 1)) +
        3 * (H : ℝ) ^ 3 * betaVar M δ (t.1 + 1) +
        (H : ℝ) ^ 2 * (M : ℝ) * ((t.1 + 1 : ℕ) : ℝ)}

/-- **Lemma C.1 (`E^{Var}(δ)`)**: `P[(E^{Var}(δ))ᶜ] ≤ δ / 6`. -/
theorem eventVar_compl_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    tapeMeasure E T (eventVar E hH hM hT δ s₀ initPolicy)ᶜ ≤ ENNReal.ofReal (δ / 6) := by
  let μ := tapeMeasure E T
  let ℱ := agentFiltration E hH hM hT δ s₀ initPolicy
  let Z : ℕ → FedTape S A H M T → ℝ := fun m ω ↦
    if hm : m < T * M then
      let t' : Fin T := ⟨m / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let i : Fin M := ⟨m % M, Nat.mod_lt m hM⟩
      ∑ h : Fin H,
        pmfVar (E.agentKernel i h
          (trajState E hH hM hT δ s₀ initPolicy ω t' i h.castSucc)
          (trajAction E hH hM hT δ s₀ initPolicy ω t' i h))
          ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') h.succ)
    else 0
  let V0 : ℕ → FedTape S A H M T → ℝ := fun m ω ↦
    if hm : m < T * M then
      let t' : Fin T := ⟨m / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let i : Fin M := ⟨m % M, Nat.mod_lt m hM⟩
      (E.agentMDP i).varValueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') 0 (s₀ t')
    else 0
  let Y : ℕ → FedTape S A H M T → ℝ := fun m ω ↦ Z m ω - V0 m ω
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hZ_bounds : ∀ m ω, 0 ≤ Z m ω ∧ Z m ω ≤ (H : ℝ) ^ 3 := by
    intro m ω
    dsimp only [Z]
    split_ifs with hm
    · constructor
      · exact Finset.sum_nonneg fun h _ ↦ pmfVar_nonneg _ _
      · calc
          ∑ h : Fin H, pmfVar _ _
              ≤ ∑ _h : Fin H, (H : ℝ) ^ 2 := by
                refine Finset.sum_le_sum fun h _ ↦ pmfVar_le_sq_of_mem_Icc _ _ fun s' ↦
                  ⟨(E.agentMDP _).valueFunc_nonneg _ _ _,
                    (E.agentMDP _).valueFunc_le_horizon _ _ _⟩
          _ = (H : ℝ) * (H : ℝ) ^ 2 := by simp
          _ = (H : ℝ) ^ 3 := by ring
    · exact ⟨le_rfl, by positivity⟩
  have hV0_bounds : ∀ m ω, 0 ≤ V0 m ω ∧ V0 m ω ≤ (H : ℝ) ^ 2 := by
    intro m ω
    dsimp only [V0]
    split_ifs with hm
    · exact ⟨by
        rw [← ((E.agentMDP _).bellman_variance_zero_eq _ _).1]
        exact pmfVar_nonneg _ _,
        (E.agentMDP _).varValueFunc_zero_le_sq _ _⟩
    · exact ⟨le_rfl, by positivity⟩
  have hV0_meas : ∀ m, StronglyMeasurable[ℱ m] (V0 m) := by
    intro m
    dsimp only [V0]
    split_ifs with hm
    · let t' : Fin T := ⟨m / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let i : Fin M := ⟨m % M, Nat.mod_lt m hM⟩
      have hle : t'.1 * (M * H) ≤ m * H := by
        have h1 : (m / M) * M ≤ m := Nat.div_mul_le_self m M
        have h2 : (m / M) * (M * H) = ((m / M) * M) * H := by ring
        dsimp only [t']; rw [h2]; exact Nat.mul_le_mul_right H h1
      have hsm : StronglyMeasurable[stepFiltration E hH hM hT δ s₀ initPolicy (t'.1 * (M * H))]
          (fun ω ↦ (E.agentMDP i).varValueFunc
            (epPolicy E hH hM hT δ s₀ initPolicy ω t') 0 (s₀ t')) :=
        stronglyMeasurable_comap_top (execHistory E hH hM hT δ s₀ initPolicy (t'.1 * (M * H)))
          (fun b ↦ (E.agentMDP i).varValueFunc (b ⟨t'.1 * (M * H), Nat.lt_succ_self _⟩).curPolicy
            0 (s₀ t'))
      exact hsm.mono ((stepFiltration E hH hM hT δ s₀ initPolicy).mono hle)
    · exact stronglyMeasurable_const
  have hZ_meas : ∀ m, StronglyMeasurable[ℱ (m + 1)] (Z m) := by
    intro m
    dsimp only [Z]
    split_ifs with hm
    · let t' : Fin T := ⟨m / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let i : Fin M := ⟨m % M, Nat.mod_lt m hM⟩
      have hm_eq : t'.1 * M + i.1 = m := by
        dsimp only [t', i]; rw [mul_comm]; exact Nat.div_add_mod m M
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun h _ ↦ ?_
      have hstep_le : stepIdx H M t'.1 i.1 h.1 ≤ (m + 1) * H := by
        rw [stepIdx_eq, hm_eq]; linarith [h.2]
      have hsm : StronglyMeasurable[stepFiltration E hH hM hT δ s₀ initPolicy
            (stepIdx H M t'.1 i.1 h.1)]
          (fun ω ↦ pmfVar (E.agentKernel i h
            (trajState E hH hM hT δ s₀ initPolicy ω t' i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t' i h))
            ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') h.succ)) := by
        let n := stepIdx H M t'.1 i.1 h.1
        have heq : (fun ω ↦ pmfVar (E.agentKernel i h
              (trajState E hH hM hT δ s₀ initPolicy ω t' i h.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t' i h))
              ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') h.succ)) =
            fun ω ↦
              let st := execHistory E hH hM hT δ s₀ initPolicy n ω ⟨n, Nat.lt_succ_self n⟩
              let s := currentStateAt hT s₀ n st
              pmfVar (E.agentKernel i h s (st.curPolicy h s))
                ((E.agentMDP i).valueFunc st.curPolicy h.succ) := by
          funext ω
          dsimp only
          rw [execHistory_apply, trajAction_eq,
            currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t' i h,
            execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t' i h]
        rw [heq]
        exact stronglyMeasurable_comap_top (execHistory E hH hM hT δ s₀ initPolicy n)
          (fun b ↦
            let st := b ⟨n, Nat.lt_succ_self n⟩
            let s := currentStateAt hT s₀ n st
            pmfVar (E.agentKernel i h s (st.curPolicy h s))
              ((E.agentMDP i).valueFunc st.curPolicy h.succ))
      exact hsm.mono ((stepFiltration E hH hM hT δ s₀ initPolicy).mono hstep_le)
    · exact stronglyMeasurable_const
  have hY_meas : ∀ m, StronglyMeasurable[ℱ (m + 1)] (Y m) :=
    fun m ↦ (hZ_meas m).sub ((hV0_meas m).mono (ℱ.mono (Nat.le_succ m)))
  have hY_bdd : ∀ m, ∀ᵐ ω ∂μ, |Y m ω| ≤ (H : ℝ) ^ 3 := fun m ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have hZ := hZ_bounds m ω
      have hV := hV0_bounds m ω
      have hH23 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 3 := by nlinarith
      dsimp only [Y]; rw [abs_le]; constructor <;> linarith
  have hZ_ce : ∀ m, μ[Z m | ℱ m] =ᵐ[μ] V0 m := by
    intro m
    by_cases hm : m < T * M
    · let t' : Fin T := ⟨m / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let i : Fin M := ⟨m % M, Nat.mod_lt m hM⟩
      have hm_eq : t'.1 * M + i.1 = m := by
        dsimp only [t', i]; rw [mul_comm]; exact Nat.div_add_mod m M
      have hZeq : Z m = fun ω ↦ ∑ h : Fin H,
          pmfVar (E.agentKernel i h
            (trajState E hH hM hT δ s₀ initPolicy ω t' i h.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t' i h))
            ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') h.succ) := by
        funext ω; dsimp only [Z]; simp only [hm, ↓reduceDIte]; rfl
      have hVeq : V0 m = fun ω ↦
          (E.agentMDP i).varValueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') 0 (s₀ t') := by
        funext ω; dsimp only [V0]; simp only [hm, ↓reduceDIte]; rfl
      rw [hZeq, hVeq]
      have hce := condExp_episode_agent_varSum_eq E hH hM hT hδ0 hδ1 s₀ initPolicy t' i
      rwa [hm_eq] at hce
    · have hZ0 : Z m = 0 := by funext ω; dsimp only [Z]; simp only [hm, ↓reduceDIte]; rfl
      have hV0 : V0 m = 0 := by funext ω; dsimp only [V0]; simp only [hm, ↓reduceDIte]; rfl
      rw [hZ0, hV0, condExp_zero]
  have hY_mean : ∀ m, μ[Y m | ℱ m] =ᵐ[μ] 0 := by
    intro m
    have hsub := condExp_sub (integrable_tape E (Z m)) (integrable_tape E (V0 m)) (ℱ m)
    have hVfix : μ[V0 m | ℱ m] = V0 m :=
      condExp_of_stronglyMeasurable le_top (hV0_meas m) (integrable_tape E (V0 m))
    filter_upwards [hsub, hZ_ce m] with ω hs hc
    change μ[Z m - V0 m | ℱ m] ω = 0
    rw [hs, Pi.sub_apply, hc, hVfix, sub_self]
  have hY2_le : ∀ m, μ[fun ω' ↦ (Y m ω') ^ 2 | ℱ m] ≤ᵐ[μ] fun _ ↦ (H : ℝ) ^ 5 := by
    intro m
    have hpt : (fun ω' ↦ (Y m ω') ^ 2) =
        ((fun ω' ↦ (Z m ω') ^ 2) - fun ω' ↦ 2 * V0 m ω' * Z m ω') +
          fun ω' ↦ (V0 m ω') ^ 2 := by
      funext ω'; dsimp only [Y, Pi.add_apply, Pi.sub_apply]; ring
    have hce_add := condExp_add
      ((integrable_tape E (fun ω' ↦ (Z m ω') ^ 2)).sub
        (integrable_tape E (fun ω' ↦ 2 * V0 m ω' * Z m ω')))
      (integrable_tape E (fun ω' ↦ (V0 m ω') ^ 2)) (ℱ m)
    have hce_sub := condExp_sub (integrable_tape E (fun ω' ↦ (Z m ω') ^ 2))
      (integrable_tape E (fun ω' ↦ 2 * V0 m ω' * Z m ω')) (ℱ m)
    have hce_mul := condExp_mul_of_stronglyMeasurable_left (m := ℱ m) (μ := μ)
      ((hV0_meas m).const_mul 2) (integrable_tape E (fun ω' ↦ (2 * V0 m ω') * Z m ω'))
      (integrable_tape E (Z m))
    have hce_v2 : μ[fun ω' ↦ (V0 m ω') ^ 2 | ℱ m] = fun ω' ↦ (V0 m ω') ^ 2 :=
      condExp_of_stronglyMeasurable le_top ((hV0_meas m).pow 2)
        (integrable_tape E (fun ω' ↦ (V0 m ω') ^ 2))
    have hZ2_le : μ[fun ω' ↦ (Z m ω') ^ 2 | ℱ m] ≤ᵐ[μ]
        μ[fun ω' ↦ (H : ℝ) ^ 3 * Z m ω' | ℱ m] :=
      condExp_mono (integrable_tape E _) (integrable_tape E _)
        (Filter.Eventually.of_forall fun ω' ↦ by
          have hZ := hZ_bounds m ω'; nlinarith)
    have hZ_cmul : μ[fun ω' ↦ (H : ℝ) ^ 3 * Z m ω' | ℱ m] =ᵐ[μ]
        (H : ℝ) ^ 3 • μ[Z m | ℱ m] :=
      condExp_smul ((H : ℝ) ^ 3) (Z m) (ℱ m)
    rw [hpt]
    filter_upwards [hce_add, hce_sub, hce_mul, hZ2_le, hZ_cmul, hZ_ce m] with ω ha hs hm hz hcm hc
    rw [ha, Pi.add_apply, hs, Pi.sub_apply, hce_v2]
    have hmul_val : μ[fun ω' ↦ 2 * V0 m ω' * Z m ω' | ℱ m] ω = 2 * (V0 m ω) ^ 2 := by
      have h1 : μ[fun ω' ↦ (2 * V0 m ω') * Z m ω' | ℱ m] ω = 2 * V0 m ω * μ[Z m | ℱ m] ω := hm
      rw [h1, hc]; ring
    rw [hmul_val]
    have hz_val : μ[fun ω' ↦ (Z m ω') ^ 2 | ℱ m] ω ≤ (H : ℝ) ^ 5 := by
      have h1 : μ[fun ω' ↦ (H : ℝ) ^ 3 * Z m ω' | ℱ m] ω = (H : ℝ) ^ 3 * V0 m ω := by
        rw [hcm, Pi.smul_apply, smul_eq_mul, hc]
      have hV := (hV0_bounds m ω).2
      have hH3 : (0 : ℝ) ≤ (H : ℝ) ^ 3 := by positivity
      calc
        μ[fun ω' ↦ (Z m ω') ^ 2 | ℱ m] ω ≤ (H : ℝ) ^ 3 * V0 m ω := h1 ▸ hz
        _ ≤ (H : ℝ) ^ 3 * (H : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hV hH3
        _ = (H : ℝ) ^ 5 := by ring
    nlinarith [sq_nonneg (V0 m ω)]
  have hY2_all : ∀ᵐ ω ∂μ, ∀ m < T * M, μ[fun ω' ↦ (Y m ω') ^ 2 | ℱ m] ω ≤ (H : ℝ) ^ 5 := by
    have hfin : ∀ m ∈ Finset.range (T * M),
        ∀ᵐ ω ∂μ, μ[fun ω' ↦ (Y m ω') ^ 2 | ℱ m] ω ≤ (H : ℝ) ^ 5 :=
      fun m _ ↦ hY2_le m
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range (T * M)))).mpr hfin]
      with ω hω m hm
    exact hω m (Finset.mem_range.mpr hm)
  let NullV : Set (FedTape S A H M T) :=
    {ω | ¬ ∀ m < T * M, μ[fun ω' ↦ (Y m ω') ^ 2 | ℱ m] ω ≤ (H : ℝ) ^ 5}
  have hNullV : μ NullV = 0 := by simpa [NullV, ae_iff] using hY2_all
  let w : ℕ → FedTape S A H M T → ℝ := fun _ _ ↦ 1
  have hsub : (eventVar E hH hM hT δ s₀ initPolicy)ᶜ ⊆
      {ω | ∃ k ≥ 1,
        |∑ m ∈ Finset.range k, w m ω * Y m ω| >
          Real.sqrt (2 * (∑ m ∈ Finset.range k,
              (w m ω) ^ 2 * μ[fun ω' ↦ (Y m ω') ^ 2 | ℱ m] ω) *
            Real.log (4 * Real.exp 1 * (2 * (k : ℝ) + 1) / (δ / 6))) +
          3 * (H : ℝ) ^ 3 *
            Real.log (4 * Real.exp 1 * (2 * (k : ℝ) + 1) / (δ / 6))} ∪ NullV := by
    intro ω hω
    by_cases hnv : ω ∈ NullV
    · exact Or.inr hnv
    · left
      have hv_ok : ∀ m < T * M, μ[fun ω' ↦ (Y m ω') ^ 2 | ℱ m] ω ≤ (H : ℝ) ^ 5 := by
        simpa [NullV] using hnv
      simp only [eventVar, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      rcases hω with ⟨t, ht_gt⟩
      let k : ℕ := (t.1 + 1) * M
      have hk1 : 1 ≤ k := Nat.mul_pos (Nat.succ_pos _) hM
      have hk_le : k ≤ T * M := Nat.mul_le_mul_right M t.2
      refine ⟨k, hk1, ?_⟩
      have hlog_eq : Real.log (4 * Real.exp 1 * (2 * (k : ℝ) + 1) / (δ / 6)) =
          betaVar M δ (t.1 + 1) := by
        rw [betaVar_eq]
        congr 1
        have hkR : (k : ℝ) = ((t.1 + 1 : ℕ) : ℝ) * (M : ℝ) := by dsimp [k]; push_cast; ring
        rw [hkR]; field_simp [hδ0.ne']; ring
      have hZ_sum : ∑ m ∈ Finset.range k, Z m ω =
          ∑ t' ∈ Finset.univ.filter (fun u : Fin T ↦ u.1 ≤ t.1),
            ∑ i : Fin M, ∑ h : Fin H,
              pmfVar (E.agentKernel i h
                (trajState E hH hM hT δ s₀ initPolicy ω t' i h.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t' i h))
                ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') h.succ) := by
        let fZ : Fin T → Fin M → ℝ := fun t' i ↦
          ∑ h : Fin H,
            pmfVar (E.agentKernel i h
              (trajState E hH hM hT δ s₀ initPolicy ω t' i h.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t' i h))
              ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') h.succ)
        have h1 : ∑ t' ∈ Finset.univ.filter (fun u : Fin T ↦ u.1 ≤ t.1), ∑ i : Fin M, fZ t' i =
            ∑ p ∈ (Finset.univ.filter (fun u : Fin T ↦ u.1 ≤ t.1)) ×ˢ
              (Finset.univ : Finset (Fin M)), fZ p.1 p.2 :=
          (Finset.sum_product (s := Finset.univ.filter (fun u : Fin T ↦ u.1 ≤ t.1))
            (t := (Finset.univ : Finset (Fin M))) (f := fun p ↦ fZ p.1 p.2)).symm
        rw [h1]
        refine Finset.sum_bij (fun m hm ↦
          (⟨m / M, Nat.div_lt_of_lt_mul (by
              have := lt_of_lt_of_le (Finset.mem_range.mp hm) hk_le; rwa [mul_comm])⟩,
            ⟨m % M, Nat.mod_lt m hM⟩)) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_product, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          have hlt : m < (t.1 + 1) * M := Finset.mem_range.mp hm
          have hdiv : m / M < t.1 + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          change m / M ≤ t.1; omega
        · intro m₁ _ m₂ _ heq
          have hq : m₁ / M = m₂ / M := congrArg (fun p : Fin T × Fin M ↦ p.1.1) heq
          have hr : m₁ % M = m₂ % M := congrArg (fun p : Fin T × Fin M ↦ p.2.1) heq
          have h1 := Nat.div_add_mod m₁ M
          have h2 := Nat.div_add_mod m₂ M
          rw [hq, hr] at h1; linarith
        · rintro ⟨t', i⟩ hp
          rw [Finset.mem_product, Finset.mem_filter] at hp
          dsimp only at hp
          refine ⟨t'.1 * M + i.1, Finset.mem_range.mpr ?_, ?_⟩
          · have h1 : (t'.1 + 1) * M ≤ (t.1 + 1) * M := Nat.mul_le_mul_right M (by omega)
            have h2 : t'.1 * M + i.1 < (t'.1 + 1) * M := by linarith [i.2]
            exact lt_of_lt_of_le h2 h1
          · ext
            · dsimp only
              rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt i.2, add_zero]
            · simp [Nat.mod_eq_of_lt i.2]
        · intro m hm
          have hlt : m < T * M := lt_of_lt_of_le (Finset.mem_range.mp hm) hk_le
          dsimp only [Z, fZ]
          simp only [hlt, ↓reduceDIte]
      have hV0_sum : ∑ m ∈ Finset.range k, V0 m ω ≤
          (H : ℝ) ^ 2 * (M : ℝ) * ((t.1 + 1 : ℕ) : ℝ) := by
        calc
          ∑ m ∈ Finset.range k, V0 m ω ≤ ∑ _m ∈ Finset.range k, (H : ℝ) ^ 2 :=
            Finset.sum_le_sum fun m _ ↦ (hV0_bounds m ω).2
          _ = (k : ℝ) * (H : ℝ) ^ 2 := by simp
          _ = (H : ℝ) ^ 2 * (M : ℝ) * ((t.1 + 1 : ℕ) : ℝ) := by dsimp [k]; push_cast; ring
      have hV_sum : ∑ m ∈ Finset.range k, (w m ω) ^ 2 * μ[fun ω' ↦ (Y m ω') ^ 2 | ℱ m] ω ≤
          (H : ℝ) ^ 5 * (M : ℝ) * ((t.1 + 1 : ℕ) : ℝ) := by
        calc
          ∑ m ∈ Finset.range k, (w m ω) ^ 2 * μ[fun ω' ↦ (Y m ω') ^ 2 | ℱ m] ω
              ≤ ∑ _m ∈ Finset.range k, (H : ℝ) ^ 5 := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hlt : m < T * M := lt_of_lt_of_le (Finset.mem_range.mp hm) hk_le
                simpa [w] using hv_ok m hlt
          _ = (k : ℝ) * (H : ℝ) ^ 5 := by simp
          _ = (H : ℝ) ^ 5 * (M : ℝ) * ((t.1 + 1 : ℕ) : ℝ) := by dsimp [k]; push_cast; ring
      have hbeta_nn : 0 ≤ betaVar M δ (t.1 + 1) :=
        le_trans zero_le_one (one_le_betaVar hδ0 hδ1 (t.1 + 1))
      have hsqrt_le : Real.sqrt (2 * (∑ m ∈ Finset.range k,
            (w m ω) ^ 2 * μ[fun ω' ↦ (Y m ω') ^ 2 | ℱ m] ω) * betaVar M δ (t.1 + 1)) ≤
          Real.sqrt (2 * (H : ℝ) ^ 5 * (M : ℝ) * ((t.1 + 1 : ℕ) : ℝ) *
            betaVar M δ (t.1 + 1)) := by
        refine Real.sqrt_le_sqrt ?_
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_sum
          (by norm_num : (0 : ℝ) ≤ 2)) hbeta_nn
        linarith
      have hS_eq : ∑ m ∈ Finset.range k, w m ω * Y m ω =
          (∑ m ∈ Finset.range k, Z m ω) - ∑ m ∈ Finset.range k, V0 m ω := by
        simp [w, Y, Finset.sum_sub_distrib]
      rw [hlog_eq, hS_eq, hZ_sum]
      have habs : (∑ t' ∈ Finset.univ.filter (fun u : Fin T ↦ u.1 ≤ t.1),
            ∑ i : Fin M, ∑ h : Fin H,
              pmfVar (E.agentKernel i h
                (trajState E hH hM hT δ s₀ initPolicy ω t' i h.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t' i h))
                ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') h.succ)) -
            ∑ m ∈ Finset.range k, V0 m ω ≤
          |(∑ t' ∈ Finset.univ.filter (fun u : Fin T ↦ u.1 ≤ t.1),
            ∑ i : Fin M, ∑ h : Fin H,
              pmfVar (E.agentKernel i h
                (trajState E hH hM hT δ s₀ initPolicy ω t' i h.castSucc)
                (trajAction E hH hM hT δ s₀ initPolicy ω t' i h))
                ((E.agentMDP i).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t') h.succ)) -
            ∑ m ∈ Finset.range k, V0 m ω| := le_abs_self _
      linarith
  have hbern := bernstein_martingale (show (0 : ℝ) < (H : ℝ) ^ 3 by positivity)
    (w := w) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    hY_meas hY_bdd hY_mean (show 0 < δ / 6 by linarith)
  calc
    μ (eventVar E hH hM hT δ s₀ initPolicy)ᶜ ≤ μ (_ ∪ NullV) := measure_mono hsub
    _ ≤ _ + μ NullV := measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 6) := by rw [hNullV, add_zero]; exact hbern

/-! ### Event `E^{count}(δ)` -/

/-- Cumulative global visit count `Ñ_{t, h}(s, a)` at the end of episode `t`. -/
@[expose] noncomputable def epGlobalCntEnd (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) : Fin H → S → A → ℕ :=
  (execAt E hH hM hT δ s₀ initPolicy ((t.1 + 1) * (M * H)) ω).globalCnt

/-- Cumulative local visit count `n^i_{t, h}(s, a)` at the end of episode `t`. -/
@[expose] noncomputable def epLocalCntEnd (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) : Fin M → Fin H → S → A → ℕ :=
  (execAt E hH hM hT δ s₀ initPolicy ((t.1 + 1) * (M * H)) ω).localCnt

/-- Agent `i`'s local estimator
`N̂^i_{t, h}(s, a) = N_{(r_t), h}(s, a) + M (n^i_{t, h} - n^i_{(r_t), h})` at the end of episode
`t`. -/
@[expose] noncomputable def epEstGlobalCnt (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) (i : Fin M) (h : Fin H) (s : S) (a : A) : ℕ :=
  epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a +
    M * (epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t i h s a -
      epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a)

theorem epGlobalCntEnd_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) (t : Fin T) :
    epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω t =
      (execAt E hH hM hT δ s₀ initPolicy ((t.1 + 1) * (M * H)) ω).globalCnt := rfl

theorem epLocalCntEnd_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T) (t : Fin T) :
    epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t =
      (execAt E hH hM hT δ s₀ initPolicy ((t.1 + 1) * (M * H)) ω).localCnt := rfl

theorem epEstGlobalCnt_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (i : Fin M) (h : Fin H) (s : S) (a : A) :
    epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω t i h s a =
      epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a +
        M * (epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t i h s a -
          epLocalCnt E hH hM hT δ s₀ initPolicy ω t i h s a) := rfl

/-- Favorable event `E^{count}(δ)` (Lemma C.1): at the end of every episode `t`, every agent's
local global-count estimator `N̂^i_{t, h}(s, a)` approximates `Ñ_{t, h}(s, a)` within
`(2 / 7) N̂^i + (1 / 7) ν(δ, T)`. -/
@[expose] def eventCount (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) : Set (FedTape S A H M T) :=
  {ω | ∀ (t : Fin T) (i : Fin M) (h : Fin H) (s : S) (a : A),
    |(epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω t h s a : ℝ) -
      (epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ)| ≤
      (2 / 7 : ℝ) * (epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ) +
        2 * E.epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) +
        26 * (M : ℝ) * betaCount (Fintype.card S) (Fintype.card A) H M T δ T}

/-- **Lemma C.1 (`E^{count}(δ)`)**: `P[(E^{count}(δ))ᶜ] ≤ δ / 6`. -/
theorem eventCount_compl_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    tapeMeasure E T (eventCount E hH hM hT δ s₀ initPolicy)ᶜ ≤ ENNReal.ofReal (δ / 6) := by
  let nS := Fintype.card S
  let nA := Fintype.card A
  have hS : 0 < nS := Fintype.card_pos
  have hA : 0 < nA := Fintype.card_pos
  let δ' : ℝ := δ / (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ))
  have hden_pos : (0 : ℝ) < 6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) := by positivity
  have hδ'0 : 0 < δ' := div_pos hδ0 hden_pos
  let μ := tapeMeasure E T
  let indAt : Fin T → Fin M → Fin H → S → A → FedTape S A H M T → ℝ := fun t' i h s a ω ↦
    if trajState E hH hM hT δ s₀ initPolicy ω t' i h.castSucc = s ∧
        trajAction E hH hM hT δ s₀ initPolicy ω t' i h = a then (1 : ℝ) else 0
  let occAt : Fin T → Fin M → Fin H → S → A → FedTape S A H M T → ℝ := fun t' i h s a ω ↦
    (E.agentMDP i).occMeasure (epPolicy E hH hM hT δ s₀ initPolicy ω t') (s₀ t') h s a
  let badAt : Fin T × Fin M × Fin H × S × A → Set (FedTape S A H M T) :=
    fun ⟨t₁, i, h, s, a⟩ ↦
      {ω | ∃ (t₂ : Fin T) (_ : t₁.1 ≤ t₂.1),
        |∑ t' ∈ Finset.Ico t₁.1 (t₂.1 + 1),
          (if ht' : t' < T then indAt ⟨t', ht'⟩ i h s a ω - occAt ⟨t', ht'⟩ i h s a ω
            else 0)| >
        (1 / 8 : ℝ) * (∑ t' ∈ Finset.Ico t₁.1 (t₂.1 + 1),
          if ht' : t' < T then occAt ⟨t', ht'⟩ i h s a ω else 0) +
          11 * betaCount nS nA H M T δ (t₂.1 + 1 - t₁.1)}
  have hsub : (eventCount E hH hM hT δ s₀ initPolicy)ᶜ ⊆
      ⋃ idx : Fin T × Fin M × Fin H × S × A, badAt idx := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    push Not at hnot
    apply hω
    intro t i h s a
    have hdev : ∀ (t₁ : Fin T) (j : Fin M), t₁.1 ≤ t.1 →
        |∑ t' ∈ Finset.Ico t₁.1 (t.1 + 1),
          (if ht' : t' < T then indAt ⟨t', ht'⟩ j h s a ω - occAt ⟨t', ht'⟩ j h s a ω
            else 0)| ≤
        (1 / 8 : ℝ) * (∑ t' ∈ Finset.Ico t₁.1 (t.1 + 1),
          if ht' : t' < T then occAt ⟨t', ht'⟩ j h s a ω else 0) +
          11 * betaCount nS nA H M T δ T := by
      intro t₁ j h1t
      have hgood := hnot ⟨t₁, j, h, s, a⟩
      dsimp only [badAt] at hgood
      simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hgood
      have hb := hgood t h1t
      have hmono : betaCount nS nA H M T δ (t.1 + 1 - t₁.1) ≤ betaCount nS nA H M T δ T :=
        betaCount_mono nS nA H M T δ (by omega)
      linarith
    have ht_le : t.1 * (M * H) ≤ T * (M * H) := Nat.mul_le_mul_right _ (Nat.le_of_lt t.2)
    have ht1_le : (t.1 + 1) * (M * H) ≤ T * (M * H) := Nat.mul_le_mul_right _ t.2
    have hinv_t := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω (t.1 * (M * H)) ht_le
    have hinv_e := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
      ((t.1 + 1) * (M * H)) ht1_le
    have hps_le : epStart E hH hM hT δ s₀ initPolicy ω t ≤ t.1 := by
      have h1 := hinv_t.2.2.2.2.2.2.2.2.2.2.2.1
      rwa [Nat.mul_div_cancel _ (Nat.mul_pos hM hH)] at h1
    let t₁ : Fin T := ⟨epStart E hH hM hT δ s₀ initPolicy ω t, lt_of_le_of_lt hps_le t.2⟩
    have hloc_diff : ∀ j : Fin M,
        epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t j h s a =
          epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a +
            ∑ t' ∈ Finset.Ico t₁.1 (t.1 + 1),
              if ht' : t' < T then
                if trajState E hH hM hT δ s₀ initPolicy ω ⟨t', ht'⟩ j h.castSucc = s ∧
                    trajAction E hH hM hT δ s₀ initPolicy ω ⟨t', ht'⟩ j h = a then 1 else 0
              else 0 := by
      intro j
      have hsnap := congrFun (congrFun (congrFun (congrFun
        hinv_t.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j) h) s) a
      have hdiff := localCnt_episode_diff E hH hM hT δ s₀ initPolicy ω j h s a
        (show t₁.1 ≤ t.1 + 1 by dsimp [t₁]; omega) t.2
      change (execAt E hH hM hT δ s₀ initPolicy ((t.1 + 1) * (M * H)) ω).localCnt j h s a =
        (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).epochLocalCnt j h s a + _
      rw [hsnap]
      exact hdiff
    let Δ : Fin M → ℝ := fun j ↦
      ∑ t' ∈ Finset.Ico t₁.1 (t.1 + 1), if ht' : t' < T then indAt ⟨t', ht'⟩ j h s a ω else 0
    let D : Fin M → ℝ := fun j ↦
      ∑ t' ∈ Finset.Ico t₁.1 (t.1 + 1), if ht' : t' < T then occAt ⟨t', ht'⟩ j h s a ω else 0
    have hΔ_eq : ∀ j : Fin M,
        ((epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t j h s a -
            epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a : ℕ) : ℝ) = Δ j := by
      intro j
      have hsub_nat : epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t j h s a -
            epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a =
          ∑ t' ∈ Finset.Ico t₁.1 (t.1 + 1),
            if ht' : t' < T then
              if trajState E hH hM hT δ s₀ initPolicy ω ⟨t', ht'⟩ j h.castSucc = s ∧
                  trajAction E hH hM hT δ s₀ initPolicy ω ⟨t', ht'⟩ j h = a then 1 else 0
            else 0 := by
        rw [hloc_diff j, Nat.add_sub_cancel_left]
      rw [hsub_nat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      dsimp only [indAt]
      split_ifs <;> simp
    have hglob_eq : (epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω t h s a : ℝ) =
        (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a : ℝ) + ∑ j : Fin M, Δ j := by
      have h1 : epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω t h s a =
          ∑ j : Fin M, epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t j h s a :=
        hinv_e.2.1 h s a
      have h2 : epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a =
          ∑ j : Fin M, epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a :=
        hinv_t.2.2.2.2.2.2.2.1 h s a
      rw [h1, h2, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle : epLocalCnt E hH hM hT δ s₀ initPolicy ω t j h s a ≤
          epLocalCntEnd E hH hM hT δ s₀ initPolicy ω t j h s a := by
        rw [hloc_diff j]; exact Nat.le_add_right _ _
      rw [← hΔ_eq j, Nat.cast_sub hle]; ring
    have hest_eq : (epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ) =
        (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a : ℝ) + (M : ℝ) * Δ i := by
      unfold epEstGlobalCnt
      rw [Nat.cast_add, Nat.cast_mul, hΔ_eq i]
    have hdiff_sum : (epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω t h s a : ℝ) -
        (epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ) =
        ∑ j ∈ Finset.univ.erase i, (Δ j - Δ i) := by
      rw [hglob_eq, hest_eq]
      have hMsum : (M : ℝ) * Δ i = ∑ _j : Fin M, Δ i := by simp
      rw [hMsum, show ((epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a : ℝ) + ∑ j : Fin M, Δ j) -
          ((epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a : ℝ) + ∑ _j : Fin M, Δ i) =
          ∑ j : Fin M, (Δ j - Δ i) by rw [Finset.sum_sub_distrib]; ring]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, zero_add]
    have hdev_j : ∀ j : Fin M,
        |Δ j - D j| ≤ (1 / 8 : ℝ) * D j + 11 * betaCount nS nA H M T δ T := by
      intro j
      have hdj := hdev t₁ j hps_le
      have hsub_eq : ∑ t' ∈ Finset.Ico t₁.1 (t.1 + 1),
            (if ht' : t' < T then indAt ⟨t', ht'⟩ j h s a ω - occAt ⟨t', ht'⟩ j h s a ω else 0) =
          Δ j - D j := by
        dsimp only [Δ, D]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        split_ifs <;> ring
      rwa [hsub_eq] at hdj
    have hD_diff : ∀ j : Fin M, |D j - D i| ≤ E.epsP * (H : ℝ) * (T : ℝ) := by
      intro j
      have hsub_eq : D j - D i = ∑ t' ∈ Finset.Ico t₁.1 (t.1 + 1),
          if ht' : t' < T then occAt ⟨t', ht'⟩ j h s a ω - occAt ⟨t', ht'⟩ i h s a ω else 0 := by
        dsimp only [D]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        split_ifs <;> ring
      rw [hsub_eq]
      calc
        |∑ t' ∈ Finset.Ico t₁.1 (t.1 + 1),
            if ht' : t' < T then occAt ⟨t', ht'⟩ j h s a ω - occAt ⟨t', ht'⟩ i h s a ω else 0|
            ≤ ∑ t' ∈ Finset.Ico t₁.1 (t.1 + 1),
              |if ht' : t' < T then occAt ⟨t', ht'⟩ j h s a ω - occAt ⟨t', ht'⟩ i h s a ω
                else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t' ∈ Finset.Ico t₁.1 (t.1 + 1), E.epsP * (H : ℝ) := by
          refine Finset.sum_le_sum fun t' _ ↦ ?_
          split_ifs with ht'
          · exact E.diff_occMeasure_le (epPolicy E hH hM hT δ s₀ initPolicy ω ⟨t', ht'⟩)
              (s₀ ⟨t', ht'⟩) h s a j i
          · rw [abs_zero]; exact mul_nonneg E.epsP_nonneg (Nat.cast_nonneg H)
        _ = ((t.1 + 1 - t₁.1 : ℕ) : ℝ) * (E.epsP * (H : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (T : ℝ) * (E.epsP * (H : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg E.epsP_nonneg (Nat.cast_nonneg H))
          exact_mod_cast (show t.1 + 1 - t₁.1 ≤ T by omega)
        _ = E.epsP * (H : ℝ) * (T : ℝ) := by ring
    let B : ℝ := betaCount nS nA H M T δ T
    have hB_nn : 0 ≤ B := le_trans zero_le_one (one_le_betaCount hS hA hH hM hT hδ0 hδ1 T)
    have hDi_nn : 0 ≤ D i := Finset.sum_nonneg fun t' _ ↦ by
      split_ifs with ht'
      · exact (E.agentMDP i).occMeasure_nonneg _ _ _ _ _
      · exact le_rfl
    have hDi_bound : (1 / 8 : ℝ) * D i ≤ (1 / 7 : ℝ) * Δ i + (11 / 7 : ℝ) * B := by
      have hi := hdev_j i
      rw [abs_le] at hi
      linarith
    have herase_card : ((Finset.univ.erase i : Finset (Fin M)).card : ℝ) ≤ (M : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_le M 1
    have hterm_j : ∀ j ∈ Finset.univ.erase i,
        |Δ j - Δ i| ≤ (9 / 8 : ℝ) * E.epsP * (H : ℝ) * (T : ℝ) +
          (2 / 7 : ℝ) * Δ i + (176 / 7 : ℝ) * B := by
      intro j _
      have htri : |Δ j - Δ i| ≤ |Δ j - D j| + |D j - D i| + |D i - Δ i| := by
        have h1 : Δ j - Δ i = (Δ j - D j) + (D j - D i) + (D i - Δ i) := by ring
        rw [h1]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hDj_le : D j ≤ D i + |D j - D i| := by
        linarith [le_abs_self (D j - D i)]
      have hj1 := hdev_j j
      have hi1 := hdev_j i
      rw [abs_sub_comm] at hi1
      have hdd := hD_diff j
      linarith
    have htot : |(epGlobalCntEnd E hH hM hT δ s₀ initPolicy ω t h s a : ℝ) -
          (epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ)| ≤
        ((Finset.univ.erase i : Finset (Fin M)).card : ℝ) *
          ((9 / 8 : ℝ) * E.epsP * (H : ℝ) * (T : ℝ) +
            (2 / 7 : ℝ) * Δ i + (176 / 7 : ℝ) * B) := by
      rw [hdiff_sum]
      calc
        |∑ j ∈ Finset.univ.erase i, (Δ j - Δ i)|
            ≤ ∑ j ∈ Finset.univ.erase i, |Δ j - Δ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, ((9 / 8 : ℝ) * E.epsP * (H : ℝ) * (T : ℝ) +
              (2 / 7 : ℝ) * Δ i + (176 / 7 : ℝ) * B) := Finset.sum_le_sum hterm_j
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hΔi_nn : 0 ≤ Δ i := Finset.sum_nonneg fun t' _ ↦ by
      dsimp only [indAt]; split_ifs <;> norm_num
    have hconst_nn : 0 ≤ (9 / 8 : ℝ) * E.epsP * (H : ℝ) * (T : ℝ) +
        (2 / 7 : ℝ) * Δ i + (176 / 7 : ℝ) * B := by
      have hE := E.epsP_nonneg; positivity
    have hmul_le := mul_le_mul_of_nonneg_right herase_card hconst_nn
    have hEHT_nn : 0 ≤ E.epsP * (T : ℝ) * (H : ℝ) * (M : ℝ) := by
      have hE := E.epsP_nonneg; positivity
    have hMΔ_le : (M : ℝ) * Δ i ≤ (epEstGlobalCnt E hH hM hT δ s₀ initPolicy ω t i h s a : ℝ) := by
      rw [hest_eq]; linarith [Nat.cast_nonneg (α := ℝ)
        (epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a)]
    have hBM_nn : 0 ≤ (M : ℝ) * B := by positivity
    linarith [htot.trans hmul_le]
  have hbad_le : ∀ idx : Fin T × Fin M × Fin H × S × A,
      μ (badAt idx) ≤ ENNReal.ofReal δ' := by
    rintro ⟨t₁, i, h, s, a⟩
    let 𝒢 : Filtration ℕ
        (instMeasurableSpaceFedTape (S := S) (A := A) (H := H) (M := M) (T := T)) :=
      { seq k := episodeFiltration E hH hM hT δ s₀ initPolicy (t₁.1 + k)
        mono' a b hab := (episodeFiltration E hH hM hT δ s₀ initPolicy).mono
          (Nat.add_le_add_left hab t₁.1)
        le' _ := le_top }
    let X : ℕ → FedTape S A H M T → ℝ := fun k ω ↦
      if hk : t₁.1 + k < T then indAt ⟨t₁.1 + k, hk⟩ i h s a ω else 0
    have hX_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (X k) := by
      intro k
      dsimp only [X]
      split_ifs with hk
      · let t' : Fin T := ⟨t₁.1 + k, hk⟩
        have hstep_le : stepIdx H M t'.1 i.1 h.1 ≤ (t₁.1 + (k + 1)) * (M * H) := by
          rw [stepIdx_eq]
          have h1 : t'.1 * M + i.1 + 1 ≤ (t₁.1 + (k + 1)) * M := by
            have : (t'.1 + 1) * M = (t₁.1 + (k + 1)) * M := by dsimp [t']; ring
            linarith [i.2]
          have h2 : (t'.1 * M + i.1) * H + h.1 < (t'.1 * M + i.1 + 1) * H := by
            have : (t'.1 * M + i.1 + 1) * H = (t'.1 * M + i.1) * H + H := by ring
            linarith [h.2]
          have h3 : (t'.1 * M + i.1 + 1) * H ≤ ((t₁.1 + (k + 1)) * M) * H :=
            Nat.mul_le_mul_right H h1
          have h4 : ((t₁.1 + (k + 1)) * M) * H = (t₁.1 + (k + 1)) * (M * H) := by ring
          omega
        let n := stepIdx H M t'.1 i.1 h.1
        have heq : (fun ω ↦ indAt t' i h s a ω) = fun ω ↦
            let st := execHistory E hH hM hT δ s₀ initPolicy n ω ⟨n, Nat.lt_succ_self n⟩
            let s' := currentStateAt hT s₀ n st
            if s' = s ∧ st.curPolicy h s' = a then (1 : ℝ) else 0 := by
          funext ω
          dsimp only [indAt]
          rw [execHistory_apply, trajAction_eq,
            currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t' i h,
            execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t' i h]
        rw [heq]
        exact (stronglyMeasurable_comap_top (execHistory E hH hM hT δ s₀ initPolicy n)
          (fun b ↦
            let st := b ⟨n, Nat.lt_succ_self n⟩
            let s' := currentStateAt hT s₀ n st
            if s' = s ∧ st.curPolicy h s' = a then (1 : ℝ) else 0)).mono
          ((stepFiltration E hH hM hT δ s₀ initPolicy).mono hstep_le)
      · exact stronglyMeasurable_const
    have hX_bern : ∀ k, ∀ᵐ ω ∂μ, X k ω = 0 ∨ X k ω = 1 := fun k ↦
      Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [X, indAt]; split_ifs <;> simp
    have hP_eq : ∀ k (hk : t₁.1 + k < T),
        μ[X k | 𝒢 k] =ᵐ[μ] fun ω ↦ occAt ⟨t₁.1 + k, hk⟩ i h s a ω := by
      intro k hk
      have hXeq : X k = fun ω ↦ indAt ⟨t₁.1 + k, hk⟩ i h s a ω := by
        funext ω; dsimp only [X]; simp only [hk, ↓reduceDIte]
      rw [hXeq]
      exact condExp_episode_visit_eq E hH hM hT hδ0 hδ1 s₀ initPolicy ⟨t₁.1 + k, hk⟩ i h s a
    have hP_all : ∀ᵐ ω ∂μ, ∀ k (hk : t₁.1 + k < T),
        μ[X k | 𝒢 k] ω = occAt ⟨t₁.1 + k, hk⟩ i h s a ω := by
      have hfin : ∀ k ∈ Finset.range (T - t₁.1),
          ∀ᵐ ω ∂μ, μ[X k | 𝒢 k] ω =
            if hk : t₁.1 + k < T then occAt ⟨t₁.1 + k, hk⟩ i h s a ω else 0 := by
        intro k hk
        have hlt : t₁.1 + k < T := by have := Finset.mem_range.mp hk; omega
        filter_upwards [hP_eq k hlt] with ω hω
        simp [hlt, hω]
      filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range (T - t₁.1)))).mpr hfin]
        with ω hω k hk
      have hmem : k ∈ Finset.range (T - t₁.1) := Finset.mem_range.mpr (by omega)
      simpa [hk] using hω k hmem
    let NullP : Set (FedTape S A H M T) :=
      {ω | ¬ ∀ k (hk : t₁.1 + k < T), μ[X k | 𝒢 k] ω = occAt ⟨t₁.1 + k, hk⟩ i h s a ω}
    have hNullP : μ NullP = 0 := by simpa [NullP, ae_iff] using hP_all
    have hsub_b : badAt ⟨t₁, i, h, s, a⟩ ⊆
        {ω | ∃ n ≥ 1,
          |∑ k ∈ Finset.range n, (X k ω - μ[X k | 𝒢 k] ω)| >
            (1 / 8) * (∑ k ∈ Finset.range n, μ[X k | 𝒢 k] ω) +
              11 * Real.log (4 * Real.exp 1 * (2 * (n : ℝ) + 1) / δ')} ∪ NullP := by
      intro ω hω
      by_cases hnp : ω ∈ NullP
      · exact Or.inr hnp
      · left
        have hp_ok : ∀ k (hk : t₁.1 + k < T),
            μ[X k | 𝒢 k] ω = occAt ⟨t₁.1 + k, hk⟩ i h s a ω := by
          simpa [NullP] using hnp
        rcases hω with ⟨t₂, h12, hgt⟩
        let n : ℕ := t₂.1 + 1 - t₁.1
        have hn1 : 1 ≤ n := by omega
        refine ⟨n, hn1, ?_⟩
        have hsum_diff : ∑ k ∈ Finset.range n, (X k ω - μ[X k | 𝒢 k] ω) =
            ∑ t' ∈ Finset.Ico t₁.1 (t₂.1 + 1),
              if ht' : t' < T then indAt ⟨t', ht'⟩ i h s a ω - occAt ⟨t', ht'⟩ i h s a ω
              else 0 := by
          refine Finset.sum_bij (fun k _ ↦ t₁.1 + k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hk; omega
          · intro k₁ _ k₂ _ heq; omega
          · intro t' ht'; rw [Finset.mem_Ico] at ht'
            exact ⟨t' - t₁.1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk
            have hlt : t₁.1 + k < T := by have := Finset.mem_range.mp hk; omega
            rw [hp_ok k hlt]
            dsimp only [X]
            simp only [hlt, ↓reduceDIte]
        have hsum_occ : ∑ k ∈ Finset.range n, μ[X k | 𝒢 k] ω =
            ∑ t' ∈ Finset.Ico t₁.1 (t₂.1 + 1),
              if ht' : t' < T then occAt ⟨t', ht'⟩ i h s a ω else 0 := by
          refine Finset.sum_bij (fun k _ ↦ t₁.1 + k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hk; omega
          · intro k₁ _ k₂ _ heq; omega
          · intro t' ht'; rw [Finset.mem_Ico] at ht'
            exact ⟨t' - t₁.1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk
            have hlt : t₁.1 + k < T := by have := Finset.mem_range.mp hk; omega
            simp only [hlt, ↓reduceDIte, hp_ok k hlt]
        have hlog_le : Real.log (4 * Real.exp 1 * (2 * (n : ℝ) + 1) / δ') ≤
            betaCount nS nA H M T δ n := by
          rw [betaCount_eq]
          have hmul : 4 * Real.exp 1 * (2 * (n : ℝ) + 1) / δ' =
              (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) / δ) *
                (4 * Real.exp 1 * (2 * (n : ℝ) + 1)) := by
            dsimp only [δ']; field_simp [hden_pos.ne', hδ0.ne']
          rw [hmul, Real.log_mul (by positivity) (by positivity)]
          have h46 : Real.log (4 * Real.exp 1 * (2 * (n : ℝ) + 1)) ≤
              Real.log (6 * Real.exp 1 * (2 * (n : ℝ) + 1)) := by
            refine Real.log_le_log (by positivity) ?_
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith [Real.exp_pos 1]
          linarith
        rw [hsum_diff, hsum_occ]
        linarith
    have hbern := bernoulli_deviation_inequality hX_meas hX_bern hδ'0
    calc
      μ (badAt ⟨t₁, i, h, s, a⟩) ≤ μ (_ ∪ NullP) := measure_mono hsub_b
      _ ≤ _ + μ NullP := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ' := by rw [hNullP, add_zero]; exact hbern
  have hcard : (Fintype.card (Fin T × Fin M × Fin H × S × A) : ℝ) * δ' = δ / 6 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    dsimp only [δ', nS, nA]
    field_simp [hden_pos.ne']
  calc
    μ (eventCount E hH hM hT δ s₀ initPolicy)ᶜ
        ≤ μ (⋃ idx : Fin T × Fin M × Fin H × S × A, badAt idx) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((Fintype.card (Fin T × Fin M × Fin H × S × A) : ℝ) * δ') :=
      measure_iUnion_fintype_ofReal_le μ badAt hbad_le
    _ = ENNReal.ofReal (δ / 6) := by rw [hcard]

/-! ### Event `E(δ)` (Azuma–Hoeffding Martingale Sums) -/

/-- One-step martingale difference
`ζ^i_{t, h} = P^i_h [V̂_{t, h+1} - V^{c, π_t}_{h+1}](s^i_{t, h}, a^i_{t, h}) -
[V̂_{t, h+1} - V^{c, π_t}_{h+1}](s^i_{t, h+1})`. -/
@[expose] noncomputable def zetaTerm (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) (i : Fin M) (h : Fin H) : ℝ :=
  let π := epPolicy E hH hM hT δ s₀ initPolicy ω t
  let f : S → ℝ := fun s' ↦
    epV E hH hM hT δ s₀ initPolicy ω t h.succ s' - (E.commonMDP hM).valueFunc π h.succ s'
  pmfExpect (E.agentKernel i h
    (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
    (trajAction E hH hM hT δ s₀ initPolicy ω t i h)) f -
  f (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ)

theorem zetaTerm_eq (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) (ω : FedTape S A H M T)
    (t : Fin T) (i : Fin M) (h : Fin H) :
    zetaTerm E hH hM hT δ s₀ initPolicy ω t i h =
      pmfExpect (E.agentKernel i h
        (trajState E hH hM hT δ s₀ initPolicy ω t i h.castSucc)
        (trajAction E hH hM hT δ s₀ initPolicy ω t i h))
        (fun s' ↦ epV E hH hM hT δ s₀ initPolicy ω t h.succ s' -
          (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ s') -
      (epV E hH hM hT δ s₀ initPolicy ω t h.succ
          (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ) -
        (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h.succ
          (trajState E hH hM hT δ s₀ initPolicy ω t i h.succ)) := rfl

/-- Favorable event `E(δ)` (Lemma C.1): weighted (with exact unrolling weights
`(1 + 1 / H)^{h' - h + 1} ≤ e`) and unweighted martingale-difference concentration sums for every
starting horizon `h : Fin H`. -/
@[expose] def eventAzuma (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) : Set (FedTape S A H M T) :=
  {ω | ∀ h : Fin H,
    (∑ t : Fin T, ∑ i : Fin M, ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
      (1 + 1 / (H : ℝ)) ^ (h'.1 - h.1 + 1) *
        zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' ≤
      Real.sqrt (8 * (Real.exp 1) ^ 2 * (H : ℝ) ^ 2 * ((T : ℝ) * (H : ℝ) * (M : ℝ)) *
        betaAzuma H δ)) ∧
    (∑ t : Fin T, ∑ i : Fin M, ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
      zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' ≤
      Real.sqrt (8 * (H : ℝ) ^ 2 * ((T : ℝ) * (H : ℝ) * (M : ℝ)) *
        betaAzuma H δ))}

/-- **Lemma C.1 (`E(δ)`)**: `P[(E(δ))ᶜ] ≤ δ / 6`. -/
theorem eventAzuma_compl_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    tapeMeasure E T (eventAzuma E hH hM hT δ s₀ initPolicy)ᶜ ≤ ENNReal.ofReal (δ / 6) := by
  let μ := tapeMeasure E T
  let Ntot : ℕ := T * (M * H)
  let 𝒢 : Filtration ℕ
      (instMeasurableSpaceFedTape (S := S) (A := A) (H := H) (M := M) (T := T)) :=
    { seq k := stepFiltration E hH hM hT δ s₀ initPolicy (k + 1)
      mono' a b hab := (stepFiltration E hH hM hT δ s₀ initPolicy).mono
        (Nat.add_le_add_right hab 1)
      le' _ := le_top }
  -- Helper proving the Azuma upper-tail bound for any horizon-dependent weight function
  -- `w : Fin H → ℝ` bounded in `[0, c]` (`0 < c`).
  have hazuma_weight : ∀ (w : Fin H → ℝ) (c : ℝ), 0 < c → (∀ h', 0 ≤ w h' ∧ w h' ≤ c) →
      μ {ω | Real.sqrt (8 * c ^ 2 * (H : ℝ) ^ 2 * ((T : ℝ) * (H : ℝ) * (M : ℝ)) *
          betaAzuma H δ) <
        ∑ t : Fin T, ∑ i : Fin M, ∑ h' : Fin H,
          w h' * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h'} ≤
        ENNReal.ofReal (δ / (48 * (H : ℝ))) := by
    intro w c hc hw
    let Y : ℕ → FedTape S A H M T → ℝ := fun k ω ↦
      if hk : k < Ntot then
        let t : Fin T := ⟨k / (M * H), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        let i : Fin M := ⟨(k / H) % M, Nat.mod_lt _ hM⟩
        let h' : Fin H := ⟨k % H, Nat.mod_lt _ hH⟩
        w h' * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h'
      else 0
    have hk_decomp : ∀ k (hk : k < Ntot),
        stepIdx H M (k / (M * H)) ((k / H) % M) (k % H) = k := by
      intro k _
      rw [stepIdx_eq]
      have h1 : k / H / M = k / (M * H) := by rw [Nat.div_div_eq_div_mul, mul_comm H M]
      have h2 := Nat.div_add_mod (k / H) M
      have h3 := Nat.div_add_mod k H
      rw [h1, mul_comm M] at h2
      rw [← h2, mul_comm H] at h3
      exact h3
    have h_adapted : StronglyAdapted 𝒢 Y := by
      intro k
      dsimp only [Y]
      split_ifs with hk
      · let t : Fin T := ⟨k / (M * H), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        let i : Fin M := ⟨(k / H) % M, Nat.mod_lt _ hM⟩
        let h' : Fin H := ⟨k % H, Nat.mod_lt _ hH⟩
        have hk_eq : stepIdx H M t.1 i.1 h'.1 = k := hk_decomp k hk
        have hheq : (fun ω ↦ w h' * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h') =
            fun ω ↦
              let hist := execHistory E hH hM hT δ s₀ initPolicy (k + 1) ω
              let st_k := hist ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
              let st_k1 := hist ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
              let s := currentStateAt hT s₀ k st_k
              let a := st_k.curPolicy h' s
              let f : S → ℝ := fun s' ↦
                st_k.curV h'.succ s' - (E.commonMDP hM).valueFunc st_k.curPolicy h'.succ s'
              w h' * (pmfExpect (E.agentKernel i h' s a) f - f st_k1.curState) := by
          funext ω
          dsimp only [zetaTerm]
          rw [execHistory_apply, execHistory_apply, trajAction_eq]
          have hst_pol : (execAt E hH hM hT δ s₀ initPolicy k ω).curPolicy =
              epPolicy E hH hM hT δ s₀ initPolicy ω t := by
            rw [← hk_eq]; exact execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h'
          have hst_V : (execAt E hH hM hT δ s₀ initPolicy k ω).curV =
              epV E hH hM hT δ s₀ initPolicy ω t := by
            have hconst := execAt_epoch_const_in_episode E hH hM hT δ s₀ initPolicy ω t
              (k % (M * H)) (Nat.mod_lt k (Nat.mul_pos hM hH))
            have hadd : t.1 * (M * H) + k % (M * H) = k := by
              dsimp only [t]; rw [mul_comm]; exact Nat.div_add_mod k (M * H)
            rw [hadd] at hconst
            exact hconst.2.2.1
          have hs_eq : currentStateAt hT s₀ k (execAt E hH hM hT δ s₀ initPolicy k ω) =
              trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc := by
            rw [← hk_eq]; exact currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t i h'
          have hsnext : (execAt E hH hM hT δ s₀ initPolicy (k + 1) ω).curState =
              trajState E hH hM hT δ s₀ initPolicy ω t i h'.succ := by
            have heq_idx : (t.1 * M + i.1) * H + (h'.1 + 1) = k + 1 := by
              have : (t.1 * M + i.1) * H + h'.1 = k := hk_eq
              omega
            rw [trajState_eq]
            simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
            rw [heq_idx]
          rw [hst_pol, hst_V, hs_eq, hsnext]
        rw [hheq]
        exact stronglyMeasurable_comap_top (execHistory E hH hM hT δ s₀ initPolicy (k + 1))
          (fun hist ↦
            let st_k := hist ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
            let st_k1 := hist ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
            let s := currentStateAt hT s₀ k st_k
            let a := st_k.curPolicy h' s
            let f : S → ℝ := fun s' ↦
              st_k.curV h'.succ s' - (E.commonMDP hM).valueFunc st_k.curPolicy h'.succ s'
            w h' * (pmfExpect (E.agentKernel i h' s a) f - f st_k1.curState))
      · exact stronglyMeasurable_const
    have hce_zero : ∀ k < Ntot, μ[Y k | stepFiltration E hH hM hT δ s₀ initPolicy k] =ᵐ[μ] 0 := by
      intro k hk
      let t : Fin T := ⟨k / (M * H), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let i : Fin M := ⟨(k / H) % M, Nat.mod_lt _ hM⟩
      let h' : Fin H := ⟨k % H, Nat.mod_lt _ hH⟩
      have hk_eq : stepIdx H M t.1 i.1 h'.1 = k := hk_decomp k hk
      have hYeq : Y k = fun ω ↦ w h' * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' := by
        funext ω; dsimp only [Y]; simp only [hk, ↓reduceDIte]; rfl
      rw [hYeq]
      let φ : (Fin (stepIdx H M t.1 i.1 h'.1 + 1) → ExecState S A H M) → S → ℝ := fun b s' ↦
        let st := b ⟨stepIdx H M t.1 i.1 h'.1, Nat.lt_succ_self _⟩
        st.curV h'.succ s' - (E.commonMDP hM).valueFunc st.curPolicy h'.succ s'
      have hstep := condExp_step_eq E hH hM hT hδ0 hδ1 s₀ initPolicy t i h' φ
      have hφ_eq : ∀ ω, φ (execHistory E hH hM hT δ s₀ initPolicy
            (stepIdx H M t.1 i.1 h'.1) ω) = fun s' ↦
          epV E hH hM hT δ s₀ initPolicy ω t h'.succ s' -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'.succ s' := by
        intro ω; funext s'
        dsimp only [φ]
        rw [execHistory_apply]
        have hpol := execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h'
        have hV : (execAt E hH hM hT δ s₀ initPolicy (stepIdx H M t.1 i.1 h'.1) ω).curV =
            epV E hH hM hT δ s₀ initPolicy ω t := by
          have hconst := execAt_epoch_const_in_episode E hH hM hT δ s₀ initPolicy ω t
            (i.1 * H + h'.1) (by
              have h1 : (i.1 + 1) * H ≤ M * H := Nat.mul_le_mul_right H i.2
              linarith [h'.2])
          have hadd : t.1 * (M * H) + (i.1 * H + h'.1) = stepIdx H M t.1 i.1 h'.1 := by
            rw [stepIdx_eq]; ring
          rw [hadd] at hconst
          exact hconst.2.2.1
        rw [hpol, hV]
      have hstep_clean : μ[fun ω ↦
            epV E hH hM hT δ s₀ initPolicy ω t h'.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.succ) -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'.succ
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.succ) |
            stepFiltration E hH hM hT δ s₀ initPolicy k] =ᵐ[μ]
          fun ω ↦ pmfExpect (E.agentKernel i h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
            (fun s' ↦ epV E hH hM hT δ s₀ initPolicy ω t h'.succ s' -
              (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'.succ s') := by
        dsimp only at hstep
        simp_rw [hφ_eq, hk_eq] at hstep
        exact hstep
      have hsm_exp : StronglyMeasurable[stepFiltration E hH hM hT δ s₀ initPolicy k]
          (fun ω ↦ pmfExpect (E.agentKernel i h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
            (fun s' ↦ epV E hH hM hT δ s₀ initPolicy ω t h'.succ s' -
              (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t)
                h'.succ s')) := by
        have heq : (fun ω ↦ pmfExpect (E.agentKernel i h'
              (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
              (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
              (fun s' ↦ epV E hH hM hT δ s₀ initPolicy ω t h'.succ s' -
                (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t)
                  h'.succ s')) =
            fun ω ↦
              let st := execHistory E hH hM hT δ s₀ initPolicy k ω ⟨k, Nat.lt_succ_self k⟩
              let s := currentStateAt hT s₀ k st
              pmfExpect (E.agentKernel i h' s (st.curPolicy h' s))
                (fun s' ↦ st.curV h'.succ s' -
                  (E.commonMDP hM).valueFunc st.curPolicy h'.succ s') := by
          funext ω
          dsimp only
          rw [execHistory_apply, trajAction_eq]
          have hpol := execAt_stepIdx_policy E hH hM hT δ s₀ initPolicy ω t i h'
          have hV : (execAt E hH hM hT δ s₀ initPolicy k ω).curV =
              epV E hH hM hT δ s₀ initPolicy ω t := by
            have hconst := execAt_epoch_const_in_episode E hH hM hT δ s₀ initPolicy ω t
              (i.1 * H + h'.1) (by
                have h1 : (i.1 + 1) * H ≤ M * H := Nat.mul_le_mul_right H i.2
                linarith [h'.2])
            have hadd : t.1 * (M * H) + (i.1 * H + h'.1) = k := by
              rw [← hk_eq, stepIdx_eq]; ring
            rw [hadd] at hconst
            exact hconst.2.2.1
          have hs := currentStateAt_stepIdx E hH hM hT δ s₀ initPolicy ω t i h'
          rw [hk_eq] at hpol hs
          rw [hpol, hV, hs]
        rw [heq]
        exact stronglyMeasurable_comap_top (execHistory E hH hM hT δ s₀ initPolicy k)
          (fun b ↦
            let st := b ⟨k, Nat.lt_succ_self k⟩
            let s := currentStateAt hT s₀ k st
            pmfExpect (E.agentKernel i h' s (st.curPolicy h' s))
              (fun s' ↦ st.curV h'.succ s' -
                (E.commonMDP hM).valueFunc st.curPolicy h'.succ s'))
      let f1 : FedTape S A H M T → ℝ := fun ω ↦ pmfExpect (E.agentKernel i h'
        (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
        (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
        (fun s' ↦ epV E hH hM hT δ s₀ initPolicy ω t h'.succ s' -
          (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'.succ s')
      let f2 : FedTape S A H M T → ℝ := fun ω ↦
        epV E hH hM hT δ s₀ initPolicy ω t h'.succ
          (trajState E hH hM hT δ s₀ initPolicy ω t i h'.succ) -
        (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'.succ
          (trajState E hH hM hT δ s₀ initPolicy ω t i h'.succ)
      have hfix : μ[f1 | stepFiltration E hH hM hT δ s₀ initPolicy k] = f1 :=
        condExp_of_stronglyMeasurable le_top hsm_exp (integrable_tape E f1)
      have hsub := condExp_sub (integrable_tape E f1) (integrable_tape E f2)
        (stepFiltration E hH hM hT δ s₀ initPolicy k)
      have hcmul : μ[fun ω ↦ w h' * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' |
            stepFiltration E hH hM hT δ s₀ initPolicy k] =ᵐ[μ]
          w h' • μ[fun ω ↦ zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' |
            stepFiltration E hH hM hT δ s₀ initPolicy k] :=
        condExp_smul (w h') (fun ω ↦ zetaTerm E hH hM hT δ s₀ initPolicy ω t i h')
          (stepFiltration E hH hM hT δ s₀ initPolicy k)
      filter_upwards [hcmul, hsub, hstep_clean] with ω hcm hs hst
      rw [hcm, Pi.smul_apply, smul_eq_mul]
      change w h' * μ[f1 - f2 | stepFiltration E hH hM hT δ s₀ initPolicy k] ω = 0
      rw [hs, Pi.sub_apply, hfix, hst, sub_self, mul_zero]
    have hmean0 : ∫ ω, Y 0 ω ∂μ = 0 := by
      have h0 : 0 < Ntot := Nat.mul_pos hT (Nat.mul_pos hM hH)
      have hc0 := hce_zero 0 h0
      rw [← integral_condExp (m := stepFiltration E hH hM hT δ s₀ initPolicy 0) le_top,
        integral_congr_ae hc0]
      simp [integral_zero]
    have hmean : ∀ k < Ntot - 1, μ[Y (k + 1) | 𝒢 k] =ᵐ[μ] 0 :=
      fun k hk ↦ hce_zero (k + 1) (by omega)
    let b : ℕ → ℝ≥0 := fun _ ↦ ⟨2 * c * (H : ℝ), by positivity⟩
    have hbound : ∀ k < Ntot, ∀ᵐ ω ∂μ, |Y k ω| ≤ (b k : ℝ) := by
      intro k hk
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only [Y, b]
      simp only [hk, ↓reduceDIte]
      let t : Fin T := ⟨k / (M * H), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let i : Fin M := ⟨(k / H) % M, Nat.mod_lt _ hM⟩
      let h' : Fin H := ⟨k % H, Nat.mod_lt _ hH⟩
      have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω
        (t.1 * (M * H)) (Nat.mul_le_mul_right _ (Nat.le_of_lt t.2))
      have hf_bdd : ∀ s' : S,
          |epV E hH hM hT δ s₀ initPolicy ω t h'.succ s' -
            (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'.succ s'| ≤
            (H : ℝ) := by
        intro s'
        have hv1 := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h'.succ s'
        have hv20 := (E.commonMDP hM).valueFunc_nonneg (epPolicy E hH hM hT δ s₀ initPolicy ω t)
          h'.succ s'
        have hv2H := (E.commonMDP hM).valueFunc_le_horizon
          (epPolicy E hH hM hT δ s₀ initPolicy ω t) h'.succ s'
        rw [epV_eq, abs_le]; constructor <;> linarith
      have hexp_bdd : |pmfExpect (E.agentKernel i h'
            (trajState E hH hM hT δ s₀ initPolicy ω t i h'.castSucc)
            (trajAction E hH hM hT δ s₀ initPolicy ω t i h'))
            (fun s' ↦ epV E hH hM hT δ s₀ initPolicy ω t h'.succ s' -
              (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t)
                h'.succ s')| ≤ (H : ℝ) := by
        calc
          |pmfExpect _ _| ≤ pmfExpect _ (fun s' ↦ |epV E hH hM hT δ s₀ initPolicy ω t h'.succ s' -
                (E.commonMDP hM).valueFunc (epPolicy E hH hM hT δ s₀ initPolicy ω t)
                  h'.succ s'|) := by
              rw [pmfExpect_eq_sum]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ pmfExpect _ (fun _ ↦ (H : ℝ)) := pmfExpect_mono _ hf_bdd
          _ = (H : ℝ) := pmfExpect_const _ _
      have hzeta : |zetaTerm E hH hM hT δ s₀ initPolicy ω t i h'| ≤ 2 * (H : ℝ) := by
        unfold zetaTerm
        have h1 := add_le_add hexp_bdd (hf_bdd (trajState E hH hM hT δ s₀ initPolicy ω t i h'.succ))
        exact (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_of_nonneg (hw h').1]
      have hmul : w h' * |zetaTerm E hH hM hT δ s₀ initPolicy ω t i h'| ≤ c * (2 * (H : ℝ)) :=
        mul_le_mul (hw h').2 hzeta (abs_nonneg _) hc.le
      change w h' * |zetaTerm E hH hM hT δ s₀ initPolicy ω t i h'| ≤ 2 * c * (H : ℝ)
      linarith
    have hsum_eq : ∀ ω, ∑ k ∈ Finset.range Ntot, Y k ω =
        ∑ t : Fin T, ∑ i : Fin M, ∑ h' : Fin H,
          w h' * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' := by
      intro ω
      have h1 : ∑ t : Fin T, ∑ i : Fin M, ∑ h' : Fin H,
            w h' * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' =
          ∑ p : Fin T × Fin M × Fin H,
            w p.2.2 * zetaTerm E hH hM hT δ s₀ initPolicy ω p.1 p.2.1 p.2.2 := by
        simp_rw [Fintype.sum_prod_type]
      rw [h1]
      refine Finset.sum_bij (fun k hk ↦
        (⟨k / (M * H), Nat.div_lt_of_lt_mul (by
            have := Finset.mem_range.mp hk; rwa [mul_comm])⟩,
         ⟨(k / H) % M, Nat.mod_lt _ hM⟩,
         ⟨k % H, Nat.mod_lt _ hH⟩)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        have ht : k₁ / (M * H) = k₂ / (M * H) :=
          congrArg (fun p : Fin T × Fin M × Fin H ↦ p.1.1) heq
        have hi : (k₁ / H) % M = (k₂ / H) % M :=
          congrArg (fun p : Fin T × Fin M × Fin H ↦ p.2.1.1) heq
        have hh : k₁ % H = k₂ % H :=
          congrArg (fun p : Fin T × Fin M × Fin H ↦ p.2.2.1) heq
        rw [← hk_decomp k₁ (Finset.mem_range.mp hk₁), ← hk_decomp k₂ (Finset.mem_range.mp hk₂),
          ht, hi, hh]
      · rintro ⟨t, i, h'⟩ _
        refine ⟨stepIdx H M t.1 i.1 h'.1, Finset.mem_range.mpr (stepIdx_lt t i h'), ?_⟩
        ext
        · exact stepIdx_div_mul hH hM t.1 i.2 h'.2
        · exact stepIdx_div_mod hH i.2 h'.2
        · exact stepIdx_mod h'.2
      · intro k hk
        have hlt : k < Ntot := Finset.mem_range.mp hk
        dsimp only [Y]; simp only [hlt, ↓reduceDIte]
    let ε : ℝ := Real.sqrt (8 * c ^ 2 * (H : ℝ) ^ 2 * ((T : ℝ) * (H : ℝ) * (M : ℝ)) *
      betaAzuma H δ)
    have hε : 0 ≤ ε := Real.sqrt_nonneg _
    have haz := TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences
      (μ := μ) (ℱ := 𝒢) (Y := Y) (b := b) h_adapted Ntot hbound hmean0 hmean hε
    have hden_eq : 2 * ∑ k ∈ Finset.range Ntot, (b k : ℝ) ^ 2 =
        8 * c ^ 2 * (H : ℝ) ^ 2 * ((T : ℝ) * (H : ℝ) * (M : ℝ)) := by
      have hb_coe : ∀ k, (b k : ℝ) = 2 * c * (H : ℝ) := fun _ ↦ rfl
      simp_rw [hb_coe]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Ntot]
      push_cast; ring
    have hden_pos : 0 < 8 * c ^ 2 * (H : ℝ) ^ 2 * ((T : ℝ) * (H : ℝ) * (M : ℝ)) := by
      have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      positivity
    have hbeta_nn : 0 ≤ betaAzuma H δ := le_trans zero_le_one (one_le_betaAzuma hH hδ0 hδ1)
    have hexp_eq : Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.range Ntot, (b k : ℝ) ^ 2)) =
        δ / (48 * (H : ℝ)) := by
      rw [hden_eq, Real.sq_sqrt (mul_nonneg hden_pos.le hbeta_nn),
        show -(8 * c ^ 2 * (H : ℝ) ^ 2 * ((T : ℝ) * (H : ℝ) * (M : ℝ)) * betaAzuma H δ) /
          (8 * c ^ 2 * (H : ℝ) ^ 2 * ((T : ℝ) * (H : ℝ) * (M : ℝ))) = -betaAzuma H δ by
            field_simp [hden_pos.ne']]
      rw [betaAzuma_eq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [hexp_eq] at haz
    have hsub_ge : {ω | ε < ∑ t : Fin T, ∑ i : Fin M, ∑ h' : Fin H,
          w h' * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h'} ⊆
        {ω | ε ≤ ∑ k ∈ Finset.range Ntot, Y k ω} := by
      intro ω hω
      change ε ≤ ∑ k ∈ Finset.range Ntot, Y k ω
      rw [hsum_eq ω]
      exact le_of_lt hω
    calc
      μ {ω | ε < ∑ t : Fin T, ∑ i : Fin M, ∑ h' : Fin H,
            w h' * zetaTerm E hH hM hT δ s₀ initPolicy ω t i h'}
          ≤ μ {ω | ε ≤ ∑ k ∈ Finset.range Ntot, Y k ω} := measure_mono hsub_ge
      _ = ENNReal.ofReal (μ.real {ω | ε ≤ ∑ k ∈ Finset.range Ntot, Y k ω}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (δ / (48 * (H : ℝ))) := ENNReal.ofReal_le_ofReal haz
  let badAt : Fin H × Bool → Set (FedTape S A H M T) := fun ⟨h, isWeighted⟩ ↦
    if isWeighted then
      {ω | Real.sqrt (8 * (Real.exp 1) ^ 2 * (H : ℝ) ^ 2 * ((T : ℝ) * (H : ℝ) * (M : ℝ)) *
          betaAzuma H δ) <
        ∑ t : Fin T, ∑ i : Fin M, ∑ h' : Fin H,
          (if h.1 ≤ h'.1 then (1 + 1 / (H : ℝ)) ^ (h'.1 - h.1 + 1) else 0) *
            zetaTerm E hH hM hT δ s₀ initPolicy ω t i h'}
    else
      {ω | Real.sqrt (8 * (H : ℝ) ^ 2 * ((T : ℝ) * (H : ℝ) * (M : ℝ)) * betaAzuma H δ) <
        ∑ t : Fin T, ∑ i : Fin M, ∑ h' : Fin H,
          (if h.1 ≤ h'.1 then (1 : ℝ) else 0) *
            zetaTerm E hH hM hT δ s₀ initPolicy ω t i h'}
  have hsub : (eventAzuma E hH hM hT δ s₀ initPolicy)ᶜ ⊆ ⋃ idx : Fin H × Bool, badAt idx := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    push Not at hnot
    apply hω
    intro h
    have h1 := hnot ⟨h, true⟩
    have h2 := hnot ⟨h, false⟩
    dsimp only [badAt] at h1 h2
    simp only [↓reduceIte, Bool.false_eq_true, Set.mem_ofPred_eq, not_lt] at h1 h2
    have hrew1 : ∑ t : Fin T, ∑ i : Fin M, ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
          (1 + 1 / (H : ℝ)) ^ (h'.1 - h.1 + 1) *
            zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' =
        ∑ t : Fin T, ∑ i : Fin M, ∑ h' : Fin H,
          (if h.1 ≤ h'.1 then (1 + 1 / (H : ℝ)) ^ (h'.1 - h.1 + 1) else 0) *
            zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' := by
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h' _ ↦ by split_ifs <;> ring
    have hrew2 : ∑ t : Fin T, ∑ i : Fin M, ∑ h' ∈ Finset.univ.filter (fun u : Fin H ↦ h.1 ≤ u.1),
          zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' =
        ∑ t : Fin T, ∑ i : Fin M, ∑ h' : Fin H,
          (if h.1 ≤ h'.1 then (1 : ℝ) else 0) *
            zetaTerm E hH hM hT δ s₀ initPolicy ω t i h' := by
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h' _ ↦ by split_ifs <;> ring
    exact ⟨hrew1.symm ▸ h1, hrew2.symm ▸ h2⟩
  have hbad_le : ∀ idx : Fin H × Bool, μ (badAt idx) ≤ ENNReal.ofReal (δ / (48 * (H : ℝ))) := by
    rintro ⟨h, b⟩
    cases b
    · simpa [badAt] using hazuma_weight (fun h' ↦ if h.1 ≤ h'.1 then (1 : ℝ) else 0) 1 one_pos
        (fun h' ↦ by split_ifs <;> norm_num)
    · refine hazuma_weight (fun h' ↦ if h.1 ≤ h'.1 then
          (1 + 1 / (H : ℝ)) ^ (h'.1 - h.1 + 1) else 0) (Real.exp 1) (Real.exp_pos 1) fun h' ↦ ?_
      split_ifs with hle
      · exact ⟨by positivity, one_add_inv_pow_le_exp hH (by omega)⟩
      · exact ⟨le_rfl, (Real.exp_pos 1).le⟩
  have hcard : (Fintype.card (Fin H × Bool) : ℝ) * (δ / (48 * (H : ℝ))) ≤ δ / 6 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    have heq : (H : ℝ) * 2 * (δ / (48 * (H : ℝ))) = δ / 24 := by
      field_simp [hHpos.ne']; ring
    linarith
  calc
    μ (eventAzuma E hH hM hT δ s₀ initPolicy)ᶜ
        ≤ μ (⋃ idx : Fin H × Bool, badAt idx) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((Fintype.card (Fin H × Bool) : ℝ) * (δ / (48 * (H : ℝ)))) :=
      measure_iUnion_fintype_ofReal_le μ badAt hbad_le
    _ ≤ ENNReal.ofReal (δ / 6) := ENNReal.ofReal_le_ofReal hcard

/-! ### Master High-Probability Event `G(δ)` (Lemma C.1) -/

/-- Master favorable event `G(δ) = E^{KL} ∩ E^c ∩ E^⋆ ∩ E^{Var} ∩ E^{count} ∩ E(δ)`
(Lemma C.1, `lem:proba_master_event`). -/
@[expose] def masterEvent (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) : Set (FedTape S A H M T) :=
  eventKL E hH hM hT δ s₀ initPolicy ∩
  eventCommon E hH hM hT δ s₀ initPolicy ∩
  eventStar E hH hM hT δ s₀ initPolicy ∩
  eventVar E hH hM hT δ s₀ initPolicy ∩
  eventCount E hH hM hT δ s₀ initPolicy ∩
  eventAzuma E hH hM hT δ s₀ initPolicy

/-- Complement bound for **Lemma C.1 (`lem:proba_master_event`)**: `P[(G(δ))ᶜ] ≤ δ`. -/
theorem masterEvent_compl_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    tapeMeasure E T (masterEvent E hH hM hT δ s₀ initPolicy)ᶜ ≤ ENNReal.ofReal δ := by
  let μ := tapeMeasure E T
  have h1 := eventKL_compl_le E hH hM hT hδ0 hδ1 s₀ initPolicy
  have h2 := eventCommon_compl_le E hH hM hT hδ0 hδ1 s₀ initPolicy
  have h3 := eventStar_compl_le E hH hM hT hδ0 hδ1 s₀ initPolicy
  have h4 := eventVar_compl_le E hH hM hT hδ0 hδ1 s₀ initPolicy
  have h5 := eventCount_compl_le E hH hM hT hδ0 hδ1 s₀ initPolicy
  have h6 := eventAzuma_compl_le E hH hM hT hδ0 hδ1 s₀ initPolicy
  have hcompl : (masterEvent E hH hM hT δ s₀ initPolicy)ᶜ =
      (eventKL E hH hM hT δ s₀ initPolicy)ᶜ ∪
      (eventCommon E hH hM hT δ s₀ initPolicy)ᶜ ∪
      (eventStar E hH hM hT δ s₀ initPolicy)ᶜ ∪
      (eventVar E hH hM hT δ s₀ initPolicy)ᶜ ∪
      (eventCount E hH hM hT δ s₀ initPolicy)ᶜ ∪
      (eventAzuma E hH hM hT δ s₀ initPolicy)ᶜ := by
    unfold masterEvent
    simp only [Set.compl_inter]
  have hsum6 : ENNReal.ofReal (δ / 6) + ENNReal.ofReal (δ / 6) + ENNReal.ofReal (δ / 6) +
      ENNReal.ofReal (δ / 6) + ENNReal.ofReal (δ / 6) + ENNReal.ofReal (δ / 6) =
      ENNReal.ofReal δ := by
    have hd6 : 0 ≤ δ / 6 := by linarith
    simp only [← ENNReal.ofReal_add hd6 hd6]
    rw [← ENNReal.ofReal_add (by linarith) hd6, ← ENNReal.ofReal_add (by linarith) hd6,
      ← ENNReal.ofReal_add (by linarith) hd6, ← ENNReal.ofReal_add (by linarith) hd6]
    congr 1; ring
  calc
    μ (masterEvent E hH hM hT δ s₀ initPolicy)ᶜ
        = μ ((eventKL E hH hM hT δ s₀ initPolicy)ᶜ ∪
            (eventCommon E hH hM hT δ s₀ initPolicy)ᶜ ∪
            (eventStar E hH hM hT δ s₀ initPolicy)ᶜ ∪
            (eventVar E hH hM hT δ s₀ initPolicy)ᶜ ∪
            (eventCount E hH hM hT δ s₀ initPolicy)ᶜ ∪
            (eventAzuma E hH hM hT δ s₀ initPolicy)ᶜ) := by rw [hcompl]
    _ ≤ μ (eventKL E hH hM hT δ s₀ initPolicy)ᶜ +
          μ (eventCommon E hH hM hT δ s₀ initPolicy)ᶜ +
          μ (eventStar E hH hM hT δ s₀ initPolicy)ᶜ +
          μ (eventVar E hH hM hT δ s₀ initPolicy)ᶜ +
          μ (eventCount E hH hM hT δ s₀ initPolicy)ᶜ +
          μ (eventAzuma E hH hM hT δ s₀ initPolicy)ᶜ := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 6) + ENNReal.ofReal (δ / 6) + ENNReal.ofReal (δ / 6) +
          ENNReal.ofReal (δ / 6) + ENNReal.ofReal (δ / 6) + ENNReal.ofReal (δ / 6) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5) h6
    _ = ENNReal.ofReal δ := hsum6

/-- **Lemma C.1 (`lem:proba_master_event`)**: `P[G(δ)] ≥ 1 - δ` (in `ℝ≥0∞`). -/
theorem masterEvent_prob (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    1 - ENNReal.ofReal δ ≤ tapeMeasure E T (masterEvent E hH hM hT δ s₀ initPolicy) := by
  have hcompl := masterEvent_compl_le E hH hM hT hδ0 hδ1 s₀ initPolicy
  have hadd : tapeMeasure E T (masterEvent E hH hM hT δ s₀ initPolicy) +
      tapeMeasure E T (masterEvent E hH hM hT δ s₀ initPolicy)ᶜ = 1 := by
    rw [← measure_union disjoint_compl_right MeasurableSpace.measurableSet_top,
      Set.union_compl_self, measure_univ]
  have hge : 1 ≤ tapeMeasure E T (masterEvent E hH hM hT δ s₀ initPolicy) + ENNReal.ofReal δ := by
    rw [← hadd]; exact add_le_add le_rfl hcompl
  exact tsub_le_iff_right.mpr hge

/-- **Lemma C.1 (`lem:proba_master_event`, real-valued form)**: `1 - δ ≤ P.real[G(δ)]`. -/
theorem masterEvent_prob_real (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    1 - δ ≤ (tapeMeasure E T).real (masterEvent E hH hM hT δ s₀ initPolicy) := by
  have h := masterEvent_prob E hH hM hT hδ0 hδ1 s₀ initPolicy
  have h1 : 1 - ENNReal.ofReal δ = ENNReal.ofReal (1 - δ) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hδ0.le]
  rw [h1] at h
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h
  rwa [ENNReal.toReal_ofReal (by linarith)] at h2

end RemainingEvents

end Papers.arxiv_2410_22908
