module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Couthures, Thomas Mongaillard,
   Vineeth S. Varma, Samson Lasaulce, Irinel-Constantin Morărescu, "Analysis of a continuous
   opinion and discrete action dynamics model coupled with an external dynamics" (compiled title:
   "Analysis of a continuous opinion and discrete action dynamics model coupled with an external
   observation dynamics"), arXiv:2403.09473v3, https://arxiv.org/abs/2403.09473, DOI:
   https://doi.org/10.23919/ECC64448.2024.10591291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09473.OpinionAsymptotics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coupled CODA and External Observation Dynamics: Limit Cycles

Formalization of Corollary 1 in Section 3.1 of `arXiv:2403.09473v3`
(`main_arxiv.tex`), under standard Lean axioms.

## Main declarations

- **Periodic target iteration**: `Dynamics.iterateFieldMap`, `Dynamics.iterateFieldMap_def`,
  `Dynamics.iterateFieldMap_zero`, `Dynamics.iterateFieldMap_succ`.
- **Sound subsequence recurrence and limit-cycle equations**:
  `Dynamics.decoupledOpinion_subseq_step_of_limitCycle`,
  `Dynamics.coupledOpinion_subseq_step_of_limitCycle`,
  `Dynamics.decoupledOpinion_limitCycle_equations`,
  `Dynamics.coupledOpinion_limitCycle_equations`.
- **Counterexamples to the unqualified Corollary 1 claims**:
  `Dynamics.corollary_period_doubling_counterexample`,
  `Dynamics.corollary_rational_span_counterexample`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2403.09473v3`), Section 3.1:
  - Limit-cycle subsequence recurrence and periodic orbit equations (Corollary 1, lines 208–212):
    `Dynamics.iterateFieldMap`, `Dynamics.decoupledOpinion_subseq_step_of_limitCycle`,
    `Dynamics.coupledOpinion_subseq_step_of_limitCycle`,
    `Dynamics.decoupledOpinion_limitCycle_equations`,
    `Dynamics.coupledOpinion_limitCycle_equations`.

## Formalization Notes

- Corollary 1 (`main_arxiv.tex`, lines 210–212) states without proof that limit-cycle
  convergence of `(n_i^+(k))` implies limit-cycle convergence of `(θ_i(k))` of the same length
  `m` inside `ℚ + β ℚ + ... + β^m ℚ`. Both claims fail in general: period doubling can prevent
  `m`-cycle convergence (`Dynamics.corollary_period_doubling_counterexample`), and a 2-cycle root
  for `β = 1 / 2` can be irrational (`Dynamics.corollary_rational_span_counterexample`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_09473

namespace Dynamics

private lemma inDegree_eq_card_filter_lc {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    G.inDegree i = (Finset.univ.filter fun u ↦ G.Adj u i).card := by
  rw [← card_inNeighborFinset]; congr 1; ext u; simp

private lemma posNeighborCount_eq_card_filter_lc {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (q : V → ℝ) (i : V) :
    posNeighborCount G q i = (Finset.univ.filter fun u ↦ G.Adj u i ∧ q u = 1).card := by
  rw [posNeighborCount_def]; congr 1; ext u; simp

private lemma card_filter_fin5_singleton {p : Fin 5 → Prop} [DecidablePred p] (x : Fin 5)
    (h : ∀ u : Fin 5, p u ↔ u = x) : (Finset.univ.filter p).card = 1 := by
  rw [show Finset.univ.filter p = {x} from by ext u; simp [h], Finset.card_singleton]

private lemma card_filter_fin5_pair {p : Fin 5 → Prop} [DecidablePred p] (x y : Fin 5) (hxy : x ≠ y)
    (h : ∀ u : Fin 5, p u ↔ u = x ∨ u = y) : (Finset.univ.filter p).card = 2 := by
  rw [show Finset.univ.filter p = {x, y} from by ext u; simp [h],
    Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]

private lemma card_filter_fin5_empty {p : Fin 5 → Prop} [DecidablePred p]
    (h : ∀ u : Fin 5, ¬ p u) : (Finset.univ.filter p).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro u hu; simp [h] at hu

section CorollaryOneLimitCycles

/-- `s`-step composition of `cubicOpinionMap` along an `m`-periodic sequence of effective target
fields `fBar : Fin m → ℝ`, starting at residue `r : Fin m`. -/
@[expose] def iterateFieldMap {m : ℕ} (hm : 0 < m) (fBar : Fin m → ℝ) (r : Fin m) : ℕ → ℝ → ℝ
  | 0, x => x
  | s + 1, x =>
    cubicOpinionMap (fBar ⟨(r.1 + s) % m, Nat.mod_lt _ hm⟩) (iterateFieldMap hm fBar r s x)

/-- Definitional unfolding of `Dynamics.iterateFieldMap`. -/
lemma iterateFieldMap_def {m : ℕ} (hm : 0 < m) (fBar : Fin m → ℝ) (r : Fin m) (s : ℕ) (x : ℝ) :
    iterateFieldMap hm fBar r s x = match s with
      | 0 => x
      | s + 1 => cubicOpinionMap (fBar ⟨(r.1 + s) % m, Nat.mod_lt _ hm⟩)
          (iterateFieldMap hm fBar r s x) := by cases s <;> rfl

@[simp] theorem iterateFieldMap_zero {m : ℕ} (hm : 0 < m) (fBar : Fin m → ℝ) (r : Fin m)
    (x : ℝ) : iterateFieldMap hm fBar r 0 x = x := rfl

@[simp] theorem iterateFieldMap_succ {m : ℕ} (hm : 0 < m) (fBar : Fin m → ℝ) (r : Fin m)
    (s : ℕ) (x : ℝ) :
    iterateFieldMap hm fBar r (s + 1) x =
      cubicOpinionMap (fBar ⟨(r.1 + s) % m, Nat.mod_lt _ hm⟩)
        (iterateFieldMap hm fBar r s x) := rfl

private lemma continuous_iterateFieldMap {m : ℕ} (hm : 0 < m) (fBar : Fin m → ℝ) (r : Fin m)
    (s : ℕ) : Continuous (iterateFieldMap hm fBar r s) := by
  induction s with
  | zero => exact continuous_id
  | succ s ih =>
    rw [show iterateFieldMap hm fBar r (s + 1) =
        fun x ↦ cubicOpinionMap (fBar ⟨(r.1 + s) % m, Nat.mod_lt _ hm⟩)
          (iterateFieldMap hm fBar r s x) from funext fun x ↦ iterateFieldMap_succ hm fBar r s x]
    exact (continuous_cubicOpinionMap _).comp ih

section LimitCycleTheorems

variable {V : Type*} [Fintype V]

/-- Sound residue-subsequence recurrence for Corollary 1 (decoupled dynamics). -/
theorem decoupledOpinion_subseq_step_of_limitCycle (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ)
    (θ₀ : V → ℝ) {i : V} (hdeg : 0 < G.inDegree i) {qpStar : ℝ}
    (hqpBin : IsBinaryAction qpStar) (hqp : IsEventuallyConstant qp qpStar)
    {m : ℕ} (hm : 0 < m) {c : Fin m → ℝ}
    (hc : ConvergesToLimitCycle
      (fun k ↦ (posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) m c) :
    ∃ (nPosBar : Fin m → ℕ) (fBar : Fin m → ℝ) (K : ℕ),
      (∀ r : Fin m,
        IsEventuallyConstant
          (fun k ↦ posNeighborCount G (decoupledAction G β qp θ₀ (m * k + r.1)) i)
          (nPosBar r) ∧
        c r = (nPosBar r : ℝ) ∧
        fBar r =
          (1 - β) * ((2 * (nPosBar r : ℝ) - (G.inDegree i : ℝ)) / (G.inDegree i : ℝ)) +
            β * qpStar ∧
        (∃ a b : ℚ, fBar r = (a : ℝ) + β * (b : ℝ))) ∧
      (∀ k ≥ K, ∀ r : Fin m,
        decoupledEffectiveField G β qp θ₀ (m * k + r.1) i = fBar r ∧
        decoupledOpinion G β qp θ₀ (m * (k + 1) + r.1) i =
          iterateFieldMap hm fBar r m (decoupledOpinion G β qp θ₀ (m * k + r.1) i)) := by
  choose nPosBar hnPosBar hc_eq using fun r ↦
    natCast_tendsto_imp_eventuallyConstant (convergesToLimitCycle_iff.mp hc r)
  let fBar : Fin m → ℝ := fun r ↦
    (1 - β) * ((2 * (nPosBar r : ℝ) - (G.inDegree i : ℝ)) / (G.inDegree i : ℝ)) + β * qpStar
  obtain ⟨K_qp, hK_qp⟩ := isEventuallyConstant_iff_exists_forall_ge.mp hqp
  choose K_res hK_res using fun r ↦ isEventuallyConstant_iff_exists_forall_ge.mp (hnPosBar r)
  let K := max K_qp (Finset.univ.sup K_res)
  have hf_res : ∀ k ≥ K, ∀ r : Fin m,
      decoupledEffectiveField G β qp θ₀ (m * k + r.1) i = fBar r := fun k hk r ↦ by
    rw [decoupledEffectiveField_eq,
      effectiveField_eq_two_mul_posNeighborCount G β (qp (m * k + r.1)) i
        (fun j _ ↦ isBinaryAction_decoupledAction G β qp θ₀ (m * k + r.1) j),
      hK_res r k (le_trans (Finset.le_sup (Finset.mem_univ r)) (le_trans (le_max_right _ _) hk)),
      hK_qp (m * k + r.1) (le_trans (le_trans (le_max_left _ _) hk)
        (le_trans (Nat.le_mul_of_pos_left k hm) (Nat.le_add_right _ _)))]
  have hiter : ∀ k ≥ K, ∀ r : Fin m, ∀ s : ℕ,
      decoupledOpinion G β qp θ₀ (m * k + r.1 + s) i =
        iterateFieldMap hm fBar r s (decoupledOpinion G β qp θ₀ (m * k + r.1) i) := by
    intro k hk r s; induction s with
    | zero => simp
    | succ s ih =>
      rw [← add_assoc, decoupledOpinion_succ_eq_cubicOpinionMap G β qp θ₀ (m * k + r.1 + s) hdeg,
        ih, iterateFieldMap_succ]
      congr 1
      rw [show m * k + r.1 + s = m * (k + (r.1 + s) / m) + (r.1 + s) % m by
        calc m * k + r.1 + s = m * k + (r.1 + s) := by ring
          _ = m * k + (m * ((r.1 + s) / m) + (r.1 + s) % m) := by rw [Nat.div_add_mod]
          _ = m * (k + (r.1 + s) / m) + (r.1 + s) % m := by ring]
      exact hf_res (k + (r.1 + s) / m) (le_trans hk (Nat.le_add_right _ _))
        ⟨(r.1 + s) % m, Nat.mod_lt _ hm⟩
  refine ⟨nPosBar, fBar, K,
    fun r ↦ ⟨hnPosBar r, hc_eq r, rfl,
      effectiveField_mem_ratAffineSpan G β i (nPosBar r) hqpBin⟩,
    fun k hk r ↦ ⟨hf_res k hk r, by
      rw [show m * (k + 1) + r.1 = m * k + r.1 + m by ring]; exact hiter k hk r m⟩⟩

/-- Sound residue-subsequence recurrence for Corollary 1 (coupled dynamics). -/
theorem coupledOpinion_subseq_step_of_limitCycle (G : Digraph V) (β γ emin emax pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ) {i : V} (hdeg : 0 < G.inDegree i) {qpStar : ℝ}
    (hqp : IsEventuallyConstant (coupledEnvAction G β γ emin emax pbar θ₀ p₀) qpStar)
    {m : ℕ} (hm : 0 < m) {c : Fin m → ℝ}
    (hc : ConvergesToLimitCycle
      (fun k ↦ (posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) i : ℝ)) m c) :
    ∃ (nPosBar : Fin m → ℕ) (fBar : Fin m → ℝ) (K : ℕ),
      (∀ r : Fin m,
        IsEventuallyConstant
          (fun k ↦ posNeighborCount G
            (coupledAction G β γ emin emax pbar θ₀ p₀ (m * k + r.1)) i)
          (nPosBar r) ∧
        c r = (nPosBar r : ℝ) ∧
        fBar r =
          (1 - β) * ((2 * (nPosBar r : ℝ) - (G.inDegree i : ℝ)) / (G.inDegree i : ℝ)) +
            β * qpStar ∧
        (∃ a b : ℚ, fBar r = (a : ℝ) + β * (b : ℝ))) ∧
      (∀ k ≥ K, ∀ r : Fin m,
        coupledEffectiveField G β γ emin emax pbar θ₀ p₀ (m * k + r.1) i = fBar r ∧
        coupledOpinion G β γ emin emax pbar θ₀ p₀ (m * (k + 1) + r.1) i =
          iterateFieldMap hm fBar r m
            (coupledOpinion G β γ emin emax pbar θ₀ p₀ (m * k + r.1) i)) := by
  obtain ⟨K_qp, hK_qp⟩ := isEventuallyConstant_iff_exists_forall_ge.mp hqp
  have hqpStarBin : IsBinaryAction qpStar := by
    rw [← hK_qp K_qp le_rfl]; exact isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀ K_qp
  simpa only [coupledAction_eq_decoupledAction, coupledEffectiveField_eq_decoupledEffectiveField,
    coupledOpinion_eq_decoupledOpinion] using
    decoupledOpinion_subseq_step_of_limitCycle G β
      (coupledEnvAction G β γ emin emax pbar θ₀ p₀) θ₀ hdeg hqpStarBin hqp hm
      (by simpa only [coupledAction_eq_decoupledAction] using hc)

/-- Periodic orbit characterization (decoupled dynamics). -/
theorem decoupledOpinion_limitCycle_equations (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ)
    (θ₀ : V → ℝ) {i : V} (hdeg : 0 < G.inDegree i) {qpStar : ℝ}
    (hqpBin : IsBinaryAction qpStar) (hqp : IsEventuallyConstant qp qpStar)
    {m : ℕ} (hm : 0 < m) {c θBar : Fin m → ℝ}
    (hc : ConvergesToLimitCycle
      (fun k ↦ (posNeighborCount G (decoupledAction G β qp θ₀ k) i : ℝ)) m c)
    (hθBar : ConvergesToLimitCycle (fun k ↦ decoupledOpinion G β qp θ₀ k i) m θBar) :
    ∃ (nPosBar : Fin m → ℕ) (fBar : Fin m → ℝ),
      ∀ r : Fin m,
        c r = (nPosBar r : ℝ) ∧
        fBar r =
          (1 - β) * ((2 * (nPosBar r : ℝ) - (G.inDegree i : ℝ)) / (G.inDegree i : ℝ)) +
            β * qpStar ∧
        (∃ a b : ℚ, fBar r = (a : ℝ) + β * (b : ℝ)) ∧
        θBar ⟨(r.1 + 1) % m, Nat.mod_lt _ hm⟩ = cubicOpinionMap (fBar r) (θBar r) ∧
        iterateFieldMap hm fBar r m (θBar r) = θBar r := by
  obtain ⟨nPosBar, fBar, K, hspec, hstep⟩ :=
    decoupledOpinion_subseq_step_of_limitCycle G β qp θ₀ hdeg hqpBin hqp hm hc
  refine ⟨nPosBar, fBar, fun r ↦ ?_⟩
  obtain ⟨_, hc_eq, hf_eq, hrat⟩ := hspec r
  have hlim_r := convergesToLimitCycle_iff.mp hθBar r
  let rNext : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ hm⟩
  have hlim_next : Filter.Tendsto (fun k ↦ decoupledOpinion G β qp θ₀ (m * k + r.1 + 1) i)
      Filter.atTop (nhds (θBar rNext)) :=
    ((convergesToLimitCycle_iff.mp hθBar rNext).comp
      (Filter.tendsto_add_atTop_nat ((r.1 + 1) / m))).congr' (Filter.Eventually.of_forall fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [show m * k + r.1 + 1 = m * (k + (r.1 + 1) / m) + rNext.1 by
          calc m * k + r.1 + 1 = m * k + (r.1 + 1) := by ring
            _ = m * k + (m * ((r.1 + 1) / m) + (r.1 + 1) % m) := by rw [Nat.div_add_mod]
            _ = m * (k + (r.1 + 1) / m) + rNext.1 := by dsimp [rNext]; ring])
  refine ⟨hc_eq, hf_eq, hrat,
    tendsto_nhds_unique (hlim_next.congr' (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ by
      dsimp only [Function.comp_apply]
      rw [decoupledOpinion_succ_eq_cubicOpinionMap G β qp θ₀ (m * k + r.1) hdeg,
        (hstep k hk r).1]⟩)) (((continuous_cubicOpinionMap (fBar r)).tendsto (θBar r)).comp hlim_r),
    tendsto_nhds_unique (((continuous_iterateFieldMap hm fBar r m).tendsto (θBar r)).comp hlim_r)
      ((hlim_r.comp (Filter.tendsto_add_atTop_nat 1)).congr'
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr'
        (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ (hstep k hk r).2⟩))⟩

/-- Periodic orbit characterization (coupled dynamics). -/
theorem coupledOpinion_limitCycle_equations (G : Digraph V) (β γ emin emax pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ) {i : V} (hdeg : 0 < G.inDegree i) {qpStar : ℝ}
    (hqp : IsEventuallyConstant (coupledEnvAction G β γ emin emax pbar θ₀ p₀) qpStar)
    {m : ℕ} (hm : 0 < m) {c θBar : Fin m → ℝ}
    (hc : ConvergesToLimitCycle
      (fun k ↦ (posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) i : ℝ)) m c)
    (hθBar : ConvergesToLimitCycle
      (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) m θBar) :
    ∃ (nPosBar : Fin m → ℕ) (fBar : Fin m → ℝ),
      ∀ r : Fin m,
        c r = (nPosBar r : ℝ) ∧
        fBar r =
          (1 - β) * ((2 * (nPosBar r : ℝ) - (G.inDegree i : ℝ)) / (G.inDegree i : ℝ)) +
            β * qpStar ∧
        (∃ a b : ℚ, fBar r = (a : ℝ) + β * (b : ℝ)) ∧
        θBar ⟨(r.1 + 1) % m, Nat.mod_lt _ hm⟩ = cubicOpinionMap (fBar r) (θBar r) ∧
        iterateFieldMap hm fBar r m (θBar r) = θBar r := by
  obtain ⟨K_qp, hK_qp⟩ := isEventuallyConstant_iff_exists_forall_ge.mp hqp
  have hqpStarBin : IsBinaryAction qpStar := by
    rw [← hK_qp K_qp le_rfl]; exact isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀ K_qp
  exact decoupledOpinion_limitCycle_equations G β
    (coupledEnvAction G β γ emin emax pbar θ₀ p₀) θ₀ hdeg hqpStarBin hqp hm
    (by simpa only [coupledAction_eq_decoupledAction] using hc)
    (by simpa only [coupledOpinion_eq_decoupledOpinion] using hθBar)

end LimitCycleTheorems

private def negCubicOne (x : ℝ) : ℝ := -cubicOpinionMap 1 x

private lemma negCubicOne_eq (x : ℝ) : negCubicOne x = x ^ 2 - x ^ 3 - 1 := by
  dsimp [negCubicOne]; rw [cubicOpinionMap_def]; ring

private lemma exists_period_two_orbit_two_step :
    ∃ a b : ℝ,
      a ∈ Set.Ioo (-1 : ℝ) 1 ∧ a ≠ 0 ∧ b ∈ Set.Ioo (-1 : ℝ) 1 ∧ a ≠ b ∧
      cubicOpinionMap (-1) (cubicOpinionMap 1 a) = b ∧
      cubicOpinionMap (-1) (cubicOpinionMap 1 b) = a := by
  let F0 : ℝ → ℝ := fun x ↦ cubicOpinionMap (-1) (cubicOpinionMap 1 x)
  have hF0_eq : ∀ x, F0 x = negCubicOne (negCubicOne x) := fun x ↦ by
    simp only [F0, negCubicOne, cubicOpinionMap_def]; ring
  have hcont_h : Continuous negCubicOne := by
    rw [show negCubicOne = fun x ↦ x ^ 2 - x ^ 3 - 1 from funext negCubicOne_eq]; fun_prop
  have hcont_F0 : Continuous F0 := by
    rw [show F0 = fun x ↦ negCubicOne (negCubicOne x) from funext hF0_eq]
    exact hcont_h.comp hcont_h
  have hg_lo : 0 < F0 (F0 (1 / 2)) - (1 / 2) := by
    have hy1 : negCubicOne (1 / 2) = -7 / 8 := by rw [negCubicOne_eq]; norm_num
    have hy2 : negCubicOne (-7 / 8) = 223 / 512 := by rw [negCubicOne_eq]; norm_num
    set y3 := negCubicOne (223 / 512)
    have hy3_lo : (-9 / 10 : ℝ) < y3 := by dsimp [y3]; rw [negCubicOne_eq]; norm_num
    have hy3_hi : y3 < -223 / 250 := by dsimp [y3]; rw [negCubicOne_eq]; norm_num
    have hy4_gt : (7896817 / 15625000 : ℝ) < negCubicOne y3 := by
      have hpos : 0 < -(y3 + 223 / 250) * (y3 ^ 2 - 473 / 250 * y3 + 105479 / 62500) :=
        mul_pos (by linarith) (by nlinarith [sq_nonneg y3])
      linarith [show negCubicOne y3 - 7896817 / 15625000 =
        -(y3 + 223 / 250) * (y3 ^ 2 - 473 / 250 * y3 + 105479 / 62500) by rw [negCubicOne_eq]; ring]
    simp only [hF0_eq, hy1, hy2]; linarith
  have hg_hi : F0 (F0 (3 / 4)) - (3 / 4) < 0 := by
    have hy1 : negCubicOne (3 / 4) = -55 / 64 := by rw [negCubicOne_eq]; norm_num
    have hy2 : negCubicOne (-55 / 64) = 97831 / 262144 := by rw [negCubicOne_eq]; norm_num
    set y3 := negCubicOne (97831 / 262144)
    have hy3_lo : (-23 / 25 : ℝ) < y3 := by dsimp [y3]; rw [negCubicOne_eq]; norm_num
    have hy3_hi : y3 < -91 / 100 := by dsimp [y3]; rw [negCubicOne_eq]; norm_num
    have hy4_lt : negCubicOne y3 < 9767 / 15625 := by
      have hneg : -(y3 + 23 / 25) * (y3 ^ 2 - 48 / 25 * y3 + 1104 / 625) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by nlinarith [sq_nonneg y3])
      linarith [show negCubicOne y3 - 9767 / 15625 =
        -(y3 + 23 / 25) * (y3 ^ 2 - 48 / 25 * y3 + 1104 / 625) by rw [negCubicOne_eq]; ring]
    simp only [hF0_eq, hy1, hy2]; linarith
  obtain ⟨a, ha_mem, ha_root⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    ((hcont_F0.comp hcont_F0).sub continuous_id).continuousOn ⟨hg_hi.le, hg_lo.le⟩
  have ha_neg1 : negCubicOne a < 0 := by
    rw [negCubicOne_eq]; nlinarith [ha_mem.1, ha_mem.2, sq_nonneg a]
  have hF0_lt : F0 a < a := by
    have hp : 0 < a ^ 2 * (a - 1) ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith [ha_mem.1])) (sq_pos_of_ne_zero (by linarith [ha_mem.2]))
    have h2 : 0 < (1 + a) * (1 - a) * (a ^ 2 * (a - 1) ^ 2 + 2 * a - 1) :=
      mul_pos (mul_pos (by linarith [ha_mem.1]) (by linarith [ha_mem.2])) (by linarith [ha_mem.1])
    have hfac : F0 a - a =
        (negCubicOne a - a) * ((1 + a) * (1 - a) * (a ^ 2 * (a - 1) ^ 2 + 2 * a - 1)) := by
      rw [hF0_eq]; simp only [negCubicOne_eq]; ring
    nlinarith [ha_mem.1]
  have ha_Ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha_mem.1], by linarith [ha_mem.2]⟩
  have hcub1_ne : cubicOpinionMap 1 a ≠ 0 := by
    linarith [show cubicOpinionMap 1 a = -negCubicOne a by simp [negCubicOne]]
  exact ⟨a, F0 a, ha_Ioo, by linarith [ha_mem.1],
    cubicOpinionMap_mem_Ioo_of_ne_zero ⟨by norm_num, by norm_num⟩
      (cubicOpinionMap_mem_Ioo_of_ne_zero ⟨by norm_num, by norm_num⟩
        ha_Ioo (by linarith [ha_mem.1])) hcub1_ne,
    hF0_lt.ne', rfl, sub_eq_zero.mp (by simpa using ha_root)⟩

private def periodDoublingDigraph : Digraph (Fin 5) :=
  ⟨fun u v ↦ (u = 2 ∧ v = 2) ∨ (u = 3 ∧ v = 3) ∨ ((u = 1 ∨ u = 2 ∨ u = 3) ∧ v = 0) ∨
    ((u = 0 ∨ u = 2 ∨ u = 3) ∧ v = 1) ∨ (u = 0 ∧ v = 4)⟩

private instance instDecidableRelPeriodDoubling : DecidableRel periodDoublingDigraph.Adj :=
  fun _ _ ↦ by dsimp [periodDoublingDigraph]; infer_instance

private lemma exists_period_doubling_trajectory {a b : ℝ}
    (ha_Ioo : a ∈ Set.Ioo (-1 : ℝ) 1) (ha0 : a ≠ 0) (hab : a ≠ b)
    (hFab : cubicOpinionMap (-1) (cubicOpinionMap 1 a) = b)
    (hFba : cubicOpinionMap (-1) (cubicOpinionMap 1 b) = a) :
    ∃ (G : Digraph (Fin 5)) (qp : ℕ → ℝ) (θInit : Fin 5 → ℝ) (pbar p₀ : ℝ)
      (c : Fin 2 → ℝ),
      (∀ k, IsBinaryAction (qp k)) ∧ IsOffBorderInitial pbar θInit p₀ ∧ 0 < G.inDegree 4 ∧
      IsEventuallyConstant qp 1 ∧
      ConvergesToLimitCycle
        (fun k ↦ (posNeighborCount G (decoupledAction G 0 qp θInit k) 4 : ℝ)) 2 c ∧
      ¬ ∃ θBar : Fin 2 → ℝ,
        ConvergesToLimitCycle (fun k ↦ decoupledOpinion G 0 qp θInit k 4) 2 θBar := by
  let G := periodDoublingDigraph
  let qp : ℕ → ℝ := fun _ ↦ 1
  let θInit : Fin 5 → ℝ := ![(1 / 3 : ℝ), (-1 / 3 : ℝ), (1 / 2 : ℝ), (-1 / 2 : ℝ), a]
  have hadj : ∀ u v : Fin 5, G.Adj u v ↔
      (u = 2 ∧ v = 2) ∨ (u = 3 ∧ v = 3) ∨ ((u = 1 ∨ u = 2 ∨ u = 3) ∧ v = 0) ∨
      ((u = 0 ∨ u = 2 ∨ u = 3) ∧ v = 1) ∨ (u = 0 ∧ v = 4) := fun _ _ ↦ Iff.rfl
  have hcard : ∀ v : Fin 5, G.inDegree v = ![3, 3, 1, 1, 1] v := fun v ↦ by
    rw [inDegree_eq_card_filter_lc]; fin_cases v <;> decide
  have hdeg : ∀ v : Fin 5, 0 < G.inDegree v := fun v ↦ by rw [hcard v]; fin_cases v <;> norm_num
  have hanchors : ∀ k : ℕ,
      decoupledAction G 0 qp θInit k 2 = 1 ∧ decoupledAction G 0 qp θInit k 3 = -1 := fun k ↦ by
    induction k with
    | zero =>
      simp only [decoupledAction_zero, θInit, Matrix.cons_val_two, Matrix.cons_val_three]
      exact ⟨initOpinionAction_of_pos (by norm_num), initOpinionAction_of_neg (by norm_num)⟩
    | succ k ih =>
      have hpos2 : posNeighborCount G (decoupledAction G 0 qp θInit k) 2 = 1 := by
        rw [posNeighborCount_eq_card_filter_lc]
        exact card_filter_fin5_singleton 2 fun u ↦ by
          fin_cases u <;> dsimp only <;> simp [hadj, ih.1]
      have hpos3 : posNeighborCount G (decoupledAction G 0 qp θInit k) 3 = 0 := by
        rw [posNeighborCount_eq_card_filter_lc]
        exact card_filter_fin5_empty fun u ↦ by
          fin_cases u <;> dsimp only <;> simp [hadj, ih.2]; norm_num
      have hf2 : decoupledEffectiveField G 0 qp θInit k 2 = 1 := by
        rw [decoupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G 0 (qp k) 2
          (fun j _ ↦ isBinaryAction_decoupledAction G 0 qp θInit k j), hpos2, hcard 2]; norm_num
      have hf3 : decoupledEffectiveField G 0 qp θInit k 3 = -1 := by
        rw [decoupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G 0 (qp k) 3
          (fun j _ ↦ isBinaryAction_decoupledAction G 0 qp θInit k j), hpos3, hcard 3]; norm_num
      refine ⟨decoupledAction_eq_one_of_pos ?_, decoupledAction_eq_neg_one_of_neg ?_⟩
      · have h0 := decoupledAction_eq_one_imp_nonneg ih.1
        rw [decoupledOpinion_succ_eq_cubicOpinionMap G 0 qp θInit k (hdeg 2), hf2,
          cubicOpinionMap_def]
        set x := decoupledOpinion G 0 qp θInit k 2
        have hsq : 0 ≤ (1 + x) * (1 - x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        rcases eq_or_lt_of_le h0 with h0' | h0'
        · rw [← h0']; norm_num
        · linarith [show x + (1 - x ^ 2) * (1 - x) = x + (1 + x) * (1 - x) ^ 2 by ring]
      · have h0 := decoupledAction_eq_neg_one_imp_nonpos ih.2
        rw [decoupledOpinion_succ_eq_cubicOpinionMap G 0 qp θInit k (hdeg 3), hf3,
          cubicOpinionMap_def]
        set x := decoupledOpinion G 0 qp θInit k 3
        have hsq : 0 ≤ (1 - x) * (1 + x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        rcases lt_or_eq_of_le h0 with h0' | h0'
        · linarith [show x + (1 - x ^ 2) * (-1 - x) = x - (1 - x) * (1 + x) ^ 2 by ring]
        · rw [h0']; norm_num
  have hpair : ∀ k : ℕ,
      decoupledOpinion G 0 qp θInit k 1 = -decoupledOpinion G 0 qp θInit k 0 ∧
      decoupledAction G 0 qp θInit k 0 = (if Even k then 1 else -1) ∧
      decoupledAction G 0 qp θInit k 1 = (if Even k then -1 else 1) ∧
      (if Even k then
        0 < decoupledOpinion G 0 qp θInit k 0 ∧ decoupledOpinion G 0 qp θInit k 0 ≤ 1 / 3
      else
        -1 / 3 ≤ decoupledOpinion G 0 qp θInit k 0 ∧ decoupledOpinion G 0 qp θInit k 0 < 0) := by
    intro k; induction k with
    | zero =>
      have hev0 : Even (0 : ℕ) := Even.zero
      simp only [decoupledOpinion_zero, decoupledAction_zero, hev0, ↓reduceIte,
        θInit, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by norm_num, initOpinionAction_of_pos (by norm_num),
        initOpinionAction_of_neg (by norm_num), by norm_num, by norm_num⟩
    | succ k ih =>
      obtain ⟨hopp, hq0, hq1, hbox⟩ := ih; obtain ⟨hq2, hq3⟩ := hanchors k
      have hpos0 : posNeighborCount G (decoupledAction G 0 qp θInit k) 0 =
          if Even k then 1 else 2 := by
        rw [posNeighborCount_eq_card_filter_lc]; split_ifs with hev
        · exact card_filter_fin5_singleton 2 fun u ↦ by
            fin_cases u <;> dsimp only <;> simp [hadj, hq1, hq2, hq3, hev] <;> norm_num
        · exact card_filter_fin5_pair 1 2 (by decide) fun u ↦ by
            fin_cases u <;> dsimp only <;> simp [hadj, hq1, hq2, hq3, hev]; norm_num
      have hpos1 : posNeighborCount G (decoupledAction G 0 qp θInit k) 1 =
          if Even k then 2 else 1 := by
        rw [posNeighborCount_eq_card_filter_lc]; split_ifs with hev
        · exact card_filter_fin5_pair 0 2 (by decide) fun u ↦ by
            fin_cases u <;> dsimp only <;> simp [hadj, hq0, hq2, hq3, hev]; norm_num
        · exact card_filter_fin5_singleton 2 fun u ↦ by
            fin_cases u <;> dsimp only <;> simp [hadj, hq0, hq2, hq3, hev] <;> norm_num
      have hf0 : decoupledEffectiveField G 0 qp θInit k 0 = if Even k then -1 / 3 else 1 / 3 := by
        rw [decoupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G 0 (qp k) 0
          (fun j _ ↦ isBinaryAction_decoupledAction G 0 qp θInit k j), hpos0, hcard 0]
        split_ifs <;> norm_num
      have hf1 : decoupledEffectiveField G 0 qp θInit k 1 = if Even k then 1 / 3 else -1 / 3 := by
        rw [decoupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G 0 (qp k) 1
          (fun j _ ↦ isBinaryAction_decoupledAction G 0 qp θInit k j), hpos1, hcard 1]
        split_ifs <;> norm_num
      have hθ0_succ : decoupledOpinion G 0 qp θInit (k + 1) 0 =
          cubicOpinionMap (if Even k then -1 / 3 else 1 / 3)
            (decoupledOpinion G 0 qp θInit k 0) := by
        rw [decoupledOpinion_succ_eq_cubicOpinionMap G 0 qp θInit k (hdeg 0), hf0]
      have hneg_f : (if Even k then (1 / 3 : ℝ) else -1 / 3) =
          -(if Even k then -1 / 3 else 1 / 3) := by split_ifs <;> norm_num
      have hθ1_succ : decoupledOpinion G 0 qp θInit (k + 1) 1 =
          -decoupledOpinion G 0 qp θInit (k + 1) 0 := by
        rw [decoupledOpinion_succ_eq_cubicOpinionMap G 0 qp θInit k (hdeg 1), hf1, hopp,
          hneg_f, cubicOpinionMap_neg, hθ0_succ]
      by_cases hev : Even k
      · have hodd : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
        simp only [hev, ↓reduceIte] at hbox
        have hstep_eq : decoupledOpinion G 0 qp θInit (k + 1) 0 =
            -1 / 3 + (decoupledOpinion G 0 qp θInit k 0) ^ 2 / 3 +
              (decoupledOpinion G 0 qp θInit k 0) ^ 3 := by
          rw [hθ0_succ]; simp only [hev, ↓reduceIte]; rw [cubicOpinionMap_def]; ring
        have hbox' : -1 / 3 ≤ decoupledOpinion G 0 qp θInit (k + 1) 0 ∧
            decoupledOpinion G 0 qp θInit (k + 1) 0 < 0 := by
          rw [hstep_eq]
          constructor <;> nlinarith [hbox.1, hbox.2, sq_nonneg (decoupledOpinion G 0 qp θInit k 0)]
        simp only [hodd, ↓reduceIte]
        exact ⟨hθ1_succ, decoupledAction_eq_neg_one_of_neg hbox'.2,
          decoupledAction_eq_one_of_pos (by rw [hθ1_succ]; linarith), hbox'⟩
      · have hev1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hev
        simp only [hev, ↓reduceIte] at hbox
        have hstep_eq : decoupledOpinion G 0 qp θInit (k + 1) 0 =
            1 / 3 - (decoupledOpinion G 0 qp θInit k 0) ^ 2 / 3 +
              (decoupledOpinion G 0 qp θInit k 0) ^ 3 := by
          rw [hθ0_succ]; simp only [hev, ↓reduceIte]; rw [cubicOpinionMap_def]; ring
        have hbox' : 0 < decoupledOpinion G 0 qp θInit (k + 1) 0 ∧
            decoupledOpinion G 0 qp θInit (k + 1) 0 ≤ 1 / 3 := by
          rw [hstep_eq]
          constructor <;> nlinarith [hbox.1, hbox.2, sq_nonneg (decoupledOpinion G 0 qp θInit k 0)]
        simp only [hev1, ↓reduceIte]
        exact ⟨hθ1_succ, decoupledAction_eq_one_of_pos hbox'.1,
          decoupledAction_eq_neg_one_of_neg (by rw [hθ1_succ]; linarith), hbox'⟩
  have hpos4 : ∀ k : ℕ,
      posNeighborCount G (decoupledAction G 0 qp θInit k) 4 = if Even k then 1 else 0 := fun k ↦ by
    have hq0 := (hpair k).2.1; rw [posNeighborCount_eq_card_filter_lc]; split_ifs with hev
    · exact card_filter_fin5_singleton 0 fun u ↦ by
        fin_cases u <;> dsimp only <;> simp [hadj, hq0, hev]
    · exact card_filter_fin5_empty fun u ↦ by
        fin_cases u <;> dsimp only <;> simp [hadj, hq0, hev]; norm_num
  have hf4 : ∀ k : ℕ, decoupledEffectiveField G 0 qp θInit k 4 = if Even k then 1 else -1 :=
    fun k ↦ by
      rw [decoupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G 0 (qp k) 4
        (fun j _ ↦ isBinaryAction_decoupledAction G 0 qp θInit k j), hpos4 k, hcard 4]
      split_ifs <;> norm_num
  have heven_orbit : ∀ k : ℕ, decoupledOpinion G 0 qp θInit (2 * k) 4 = if Even k then a else b :=
    fun k ↦ by
      induction k with
    | zero => simp [θInit]
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        decoupledOpinion_succ_eq_cubicOpinionMap G 0 qp θInit (2 * k + 1) (hdeg 4),
        decoupledOpinion_succ_eq_cubicOpinionMap G 0 qp θInit (2 * k) (hdeg 4), hf4 (2 * k + 1),
        hf4 (2 * k), ih]
      simp only [even_two_mul, ↓reduceIte, Nat.not_even_bit1]
      by_cases hev : Even k
      · have hodd : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
        simp only [hev, hodd, ↓reduceIte, hFab]
      · have hev1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hev
        simp only [hev, hev1, ↓reduceIte, hFba]
  refine ⟨G, qp, θInit, 0, 1, ![(1 : ℝ), (0 : ℝ)], fun _ ↦ isBinaryAction_one, ?_, hdeg 4,
    isEventuallyConstant_iff.mpr (Filter.Eventually.of_forall fun _ ↦ rfl), ?_, ?_⟩
  · rw [isOffBorderInitial_iff]
    refine ⟨fun i ↦ ?_, by norm_num⟩
    fin_cases i
    · constructor <;> norm_num [θInit]
    · constructor <;> norm_num [θInit]
    · constructor <;> norm_num [θInit]
    · constructor <;> norm_num [θInit]
    · simp only [θInit]; exact ⟨ha_Ioo, ha0⟩
  · rw [convergesToLimitCycle_iff]; intro r; fin_cases r
    · rw [show (fun k ↦ (posNeighborCount G (decoupledAction G 0 qp θInit (2 * k + 0)) 4 : ℝ)) =
        fun _ ↦ (1 : ℝ) from funext fun k ↦ by rw [add_zero, hpos4 (2 * k)]; simp]
      exact tendsto_const_nhds
    · rw [show (fun k ↦ (posNeighborCount G (decoupledAction G 0 qp θInit (2 * k + 1)) 4 : ℝ)) =
        fun _ ↦ (0 : ℝ) from funext fun k ↦ by rw [hpos4 (2 * k + 1)]; simp [Nat.not_even_bit1]]
      exact tendsto_const_nhds
  · rintro ⟨θBar, hθBar⟩
    have hlim0 := convergesToLimitCycle_iff.mp hθBar ⟨0, by norm_num⟩; simp only [add_zero] at hlim0
    have hmul2 : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
    have hlim_even : Filter.Tendsto (fun m ↦ decoupledOpinion G 0 qp θInit (2 * (2 * m)) 4)
        Filter.atTop (nhds (θBar ⟨0, by norm_num⟩)) := hlim0.comp hmul2
    have hlim_odd : Filter.Tendsto (fun m ↦ decoupledOpinion G 0 qp θInit (2 * (2 * m + 1)) 4)
        Filter.atTop (nhds (θBar ⟨0, by norm_num⟩)) :=
      hlim0.comp ((Filter.tendsto_add_atTop_nat 1).comp hmul2)
    rw [show (fun m ↦ decoupledOpinion G 0 qp θInit (2 * (2 * m)) 4) = fun _ ↦ a from
      funext fun m ↦ by rw [heven_orbit (2 * m)]; simp] at hlim_even
    rw [show (fun m ↦ decoupledOpinion G 0 qp θInit (2 * (2 * m + 1)) 4) = fun _ ↦ b from
      funext fun m ↦ by rw [heven_orbit (2 * m + 1)]; simp [Nat.not_even_bit1]] at hlim_odd
    exact hab ((tendsto_nhds_unique tendsto_const_nhds hlim_even).trans
      (tendsto_nhds_unique tendsto_const_nhds hlim_odd).symm)

/-- Erratum counterexample (a) for Corollary 1 (period doubling). -/
theorem corollary_period_doubling_counterexample :
    let F0 : ℝ → ℝ := fun x ↦ cubicOpinionMap (-1) (cubicOpinionMap 1 x)
    ∃ a b : ℝ,
      a ∈ Set.Ioo (-1 : ℝ) 1 ∧ a ≠ 0 ∧ b ∈ Set.Ioo (-1 : ℝ) 1 ∧ a ≠ b ∧
      F0 a = b ∧ F0 b = a ∧
      ∃ (G : Digraph (Fin 5)) (qp : ℕ → ℝ) (θInit : Fin 5 → ℝ) (pbar p₀ : ℝ)
        (c : Fin 2 → ℝ),
        (∀ k, IsBinaryAction (qp k)) ∧ IsOffBorderInitial pbar θInit p₀ ∧ 0 < G.inDegree 4 ∧
        IsEventuallyConstant qp 1 ∧
        ConvergesToLimitCycle
          (fun k ↦ (posNeighborCount G (decoupledAction G 0 qp θInit k) 4 : ℝ)) 2 c ∧
        ¬ ∃ θBar : Fin 2 → ℝ,
          ConvergesToLimitCycle (fun k ↦ decoupledOpinion G 0 qp θInit k 4) 2 θBar := by
  obtain ⟨a, b, ha_Ioo, ha0, hb_Ioo, hab, hFab, hFba⟩ := exists_period_two_orbit_two_step
  exact ⟨a, b, ha_Ioo, ha0, hb_Ioo, hab, hFab, hFba,
    exists_period_doubling_trajectory ha_Ioo ha0 hab hFab hFba⟩

private lemma not_rat_cubic_cycle_root {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    (heq : (2 * r ^ 3 - r ^ 2 + 1) ^ 3 = 8 * r) : False := by
  let p : ℤ := r.num; let q : ℤ := (r.den : ℤ)
  have hq_pos : (0 : ℤ) < q := Int.natCast_pos.mpr r.pos
  have hq_ne : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq_pos.ne'
  have hr_eq : r = (p : ℚ) / (q : ℚ) := (Rat.num_div_den r).symm
  have hp_pos : (0 : ℤ) < p := by
    rw [hr_eq, div_pos_iff_of_pos_right (Int.cast_pos.mpr hq_pos)] at hr0
    exact Int.cast_pos.mp hr0
  have hint_eq : (2 * p ^ 3 - p ^ 2 * q + q ^ 3) ^ 3 = 8 * p * q ^ 8 := by
    exact_mod_cast show ((2 * p ^ 3 - p ^ 2 * q + q ^ 3) ^ 3 : ℚ) = (8 * p * q ^ 8 : ℚ) by
      rw [hr_eq] at heq; field_simp [hq_ne] at heq; linarith
  have hq_dvd_8 : q ∣ 8 := by
    have h1 : q ∣ (2 * p ^ 3 - p ^ 2 * q + q ^ 3) ^ 3 := hint_eq ▸ ⟨8 * p * q ^ 7, by ring⟩
    have h2 : q ∣ (2 * p ^ 3) ^ 3 - (2 * p ^ 3 - p ^ 2 * q + q ^ 3) ^ 3 :=
      ⟨(p ^ 2 - q ^ 2) * ((2 * p ^ 3) ^ 2 + 2 * p ^ 3 * (2 * p ^ 3 - p ^ 2 * q + q ^ 3) +
        (2 * p ^ 3 - p ^ 2 * q + q ^ 3) ^ 2), by ring⟩
    have h3 : q ∣ 8 * p ^ 9 := by
      have h := (dvd_sub_left h1).mp h2; rwa [show (2 * p ^ 3) ^ 3 = 8 * p ^ 9 by ring] at h
    have hd8 : (r.den : ℤ) ∣ (8 : ℤ) := by
      exact_mod_cast (r.reduced.symm.pow_right 9).dvd_of_dvd_mul_right (by
        simpa [q, Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h3)
    exact hd8
  have hp_dvd_1 : p ∣ 1 := by
    have h1 : p ∣ (2 * p ^ 3 - p ^ 2 * q + q ^ 3) ^ 3 := hint_eq ▸ ⟨8 * q ^ 8, by ring⟩
    have h2 : p ∣ (q ^ 3) ^ 3 - (2 * p ^ 3 - p ^ 2 * q + q ^ 3) ^ 3 :=
      ⟨p * (q - 2 * p) * ((q ^ 3) ^ 2 + q ^ 3 * (2 * p ^ 3 - p ^ 2 * q + q ^ 3) +
        (2 * p ^ 3 - p ^ 2 * q + q ^ 3) ^ 2), by ring⟩
    have h3 : p ∣ q ^ 9 := by
      have h := (dvd_sub_left h1).mp h2; rwa [show (q ^ 3) ^ 3 = q ^ 9 by ring] at h
    exact Int.natAbs_dvd.mp (by
      exact_mod_cast (r.reduced.pow_right 9).dvd_of_dvd_mul_left (by
        simpa [q, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h3))
  have hp1 : p = 1 := le_antisymm (Int.le_of_dvd zero_lt_one hp_dvd_1) hp_pos
  have hq_gt2 : 2 < q := by
    rw [hr_eq, hp1, div_lt_div_iff₀ (Int.cast_pos.mpr hq_pos) (by norm_num : (0 : ℚ) < 2)] at hr1
    exact_mod_cast (by push_cast at hr1; linarith : (2 : ℚ) < (q : ℚ))
  obtain ⟨c, hc⟩ := hq_dvd_8
  have hc_pos : 0 < c := by nlinarith
  have hc_lt4 : c < 4 := by nlinarith
  interval_cases c
  · rw [hr_eq, hp1, show q = 8 by omega] at heq; norm_num at heq
  · rw [hr_eq, hp1, show q = 4 by omega] at heq; norm_num at heq
  · omega

/-- Erratum counterexample (b) for Corollary 1 (rational-polynomial span). -/
theorem corollary_rational_span_counterexample :
    let β : ℝ := 1 / 2
    let fBar : Fin 2 → ℝ := ![(1 / 2 : ℝ), (0 : ℝ)]
    ∃ θBar : Fin 2 → ℝ,
      θBar 0 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      θBar 1 = cubicOpinionMap (fBar 0) (θBar 0) ∧
      θBar 0 = cubicOpinionMap (fBar 1) (θBar 1) ∧
      (2 * (θBar 0) ^ 3 - (θBar 0) ^ 2 + 1) ^ 3 = 8 * θBar 0 ∧
      ¬ ∃ a b c : ℚ, θBar 0 = (a : ℝ) + β * (b : ℝ) + β ^ 2 * (c : ℝ) := by
  intro β fBar
  let F0 : ℝ → ℝ := fun x ↦ cubicOpinionMap 0 (cubicOpinionMap (1 / 2) x)
  have hcont_F0 : Continuous F0 := by
    rw [show F0 = fun x ↦ let y := x + (1 - x ^ 2) * (1 / 2 - x); y + (1 - y ^ 2) * (0 - y) from
      funext fun x ↦ by simp only [F0, cubicOpinionMap_def]]; fun_prop
  have hg0 : 0 < F0 0 - 0 := by dsimp [F0]; rw [cubicOpinionMap_def, cubicOpinionMap_def]; norm_num
  have hg_half : F0 (1 / 2) - 1 / 2 < 0 := by
    dsimp [F0]; rw [cubicOpinionMap_def, cubicOpinionMap_def]; norm_num
  obtain ⟨xStar, hx_mem, hx_root⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (hcont_F0.sub continuous_id).continuousOn ⟨hg_half.le, hg0.le⟩
  have hx_fix : F0 xStar = xStar := sub_eq_zero.mp hx_root
  have hx0 : 0 < xStar := lt_of_le_of_ne hx_mem.1 (by rintro rfl; linarith)
  have hx1 : xStar < 1 / 2 := lt_of_le_of_ne hx_mem.2 (by rintro rfl; linarith)
  have hpoly : (2 * xStar ^ 3 - xStar ^ 2 + 1) ^ 3 = 8 * xStar := by
    have hF : F0 xStar = ((2 * xStar ^ 3 - xStar ^ 2 + 1) / 2) ^ 3 := by
      dsimp [F0]; rw [cubicOpinionMap_def, cubicOpinionMap_def]; ring
    linarith
  let θBar : Fin 2 → ℝ := ![xStar, cubicOpinionMap (1 / 2) xStar]
  refine ⟨θBar, ⟨hx0, hx1⟩, rfl, hx_fix.symm, hpoly, ?_⟩
  rintro ⟨a, b, c, hrat⟩
  let r : ℚ := a + (1 / 2 : ℚ) * b + (1 / 2 : ℚ) ^ 2 * c
  have hxr : xStar = (r : ℝ) := by dsimp [θBar, r, β] at hrat ⊢; push_cast; linarith
  have hr0 : (0 : ℚ) < r := by exact_mod_cast (hxr ▸ hx0 : (0 : ℝ) < (r : ℝ))
  have hr1 : r < 1 / 2 := by exact_mod_cast (by push_cast; linarith : (r : ℝ) < ((1 / 2 : ℚ) : ℝ))
  have hpoly_q : (2 * r ^ 3 - r ^ 2 + 1) ^ 3 = 8 * r := by
    exact_mod_cast (by push_cast; rw [← hxr]; exact hpoly :
      (((2 * r ^ 3 - r ^ 2 + 1) ^ 3 : ℚ) : ℝ) = ((8 * r : ℚ) : ℝ))
  exact not_rat_cubic_cycle_root hr0 hr1 hpoly_q

end CorollaryOneLimitCycles

end Dynamics

end Papers.arxiv_2403_09473
