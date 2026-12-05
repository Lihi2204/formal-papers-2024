module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Qiongxiu Li, Milan
   Lopuhaä-Zwakenberg, Mads Græsbøll Christensen, Richard Heusdens, "Provable Privacy Advantages
   of Decentralized Federated Learning via Distributed Optimization", arXiv:2407.09324 (v1),
   https://arxiv.org/abs/2407.09324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09324.AdversaryKnowledge
public import Papers.arxiv_2407_09324.ApplicationsAndErrata

import Mathlib.Data.Finset.Basic
/-!
# DFL Privacy Bounds: Theorem 1 (`thm_pas2`)

Formalizes Theorem 1 (`\label{thm_pas2}` and Appendix B `\label{pf.thm_pas2}`) from
`main.tex` under standard Lean axioms: intermediate observation
equivalence (`thm_pas2_inter_eq`), data-processing upper bound (`thm_pas2_upper_bound`),
zero-noise equality (`thm_pas2_eq_of_zero_noise`), lower bound (`thm_pas2_lower_bound`), and
zero-leakage / multi-component linear-noise equality (`lm_linear_with_aux`,
`lm_linear_components`, `thm_pas2_lower_eq_of_zero_leakage`).

## Source correspondence

* `\label{thm_pas2}`, `\label{pf.thm_pas2}`
  (`main.tex:398-412, 719-760`): `thm_pas2_inter_eq`, `recDflAux`, `recDflDeltaZ`,
  `recDflWeights`, `thm_pas2_upper_bound_of_factor`, `thm_pas2_upper_bound`,
  `thm_pas2_eq_of_zero_noise`, `thm_pas2_inter_ge_lower`, `thm_pas2_lower_bound`,
  `lm_linear_with_aux`, `lm_linear_components`, `thm_pas2_lower_eq_of_zero_leakage`.

## Formalization Notes

None (uses the repaired observation and index conventions from `Protocol` and
`AdversaryKnowledge`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_09324

section PrivateUtils

private lemma dflInterObs_congr_gradVal {V D E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [Module ℝ E] (X : V → D) (W : ℕ → V → E) {g₁ g₂ : ℕ → V → E}
    (hg : ∀ t ≤ tMax, ∀ j, g₁ t j = g₂ t j) (Z : ℕ → V → V → E) :
    dflInterObs G honest tMax X W g₁ Z = dflInterObs G honest tMax X W g₂ Z := by
  rw [dflInterObs_def, dflInterObs_def]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))))
  · ext t j; exact hg t.1 (Nat.le_of_lt_succ t.isLt) j.1
  · ext t j; simp [hg t.1 (Nat.le_of_lt_succ t.isLt) j.1]

private lemma cflObs_congr_gradVal {V D E : Type*} (honest : Finset V) (tMax : ℕ)
    (X : V → D) (W : ℕ → V → E) {g₁ g₂ : ℕ → V → E}
    (hg : ∀ t ≤ tMax, ∀ j, g₁ t j = g₂ t j) :
    cflObs honest tMax X W g₁ = cflObs honest tMax X W g₂ := by
  rw [cflObs_def, cflObs_def]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext t j; exact hg t.1 (Nat.le_of_lt_succ t.isLt) j

end PrivateUtils

section InterEquivAndUpperBound

/-- Intermediate DFL observation equivalence: under the differential A/PDMM update, stationarity,
connectedness, final consensus, and a corrupt node, `dflObs` and `dflInterObs` have identical
mutual information with node `i`'s private data `X_i`. -/
theorem thm_pas2_inter_eq {Ω V D E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableNeg E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ ρ : ℝ}
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {Z : Ω → ℕ → V → V → E}
    (gradFn : V → D → E → E)
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z)
    (haux : ∀ᵐ ω ∂P, IsDflAuxUpdate G θ ρ (W ω) (Z ω))
    (hstat : ∀ᵐ ω ∂P, IsDflStationary G ρ (fun j w ↦ gradFn j (X ω j) w) (W ω) (Z ω))
    (hgrad : ∀ᵐ ω ∂P, ∀ t ≤ tMax, ∀ j, gradVal ω t j = gradFn j (X ω j) (W ω t j))
    (hθ : θ ≠ 0) (hρ : ρ ≠ 0) (hG : G.Connected)
    (hcons : ∀ᵐ ω ∂P, IsConsensusConstraints G (W ω tMax))
    (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest) (i : V) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflObs G honest tMax (X ω) (W ω) (Z ω)) P =
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω) (Z ω)) P := by
  refine (mutualInfoRV_eq_of_ae_factors ((measurable_pi_apply i).comp hX).aemeasurable
    (Measurable.dflObs hX hW hZ).aemeasurable (Measurable.dflInterObs hX hW hg hZ).aemeasurable
    (measurable_dflObsToInter G honest tMax θ ρ c hc)
    (measurable_dflInterToObs G honest tMax θ ρ) ?_ ?_).symm
  · filter_upwards [haux, hstat, hgrad, hcons] with ω hω_aux hω_stat hω_grad hω_cons
    dsimp only [Function.comp_apply]
    rw [dflObsToInter_eq honest (X ω) (W ω) (Z ω) hω_aux hω_stat hθ hρ hG hω_cons hhon hc]
    exact dflInterObs_congr_gradVal G honest tMax (X ω) (W ω) hω_grad (Z ω)
  · filter_upwards [haux] with ω hω_aux
    exact (dflInterToObs_eq honest (X ω) (W ω) (gradVal ω) (Z ω) hω_aux).symm

/-- Recursive reconstruction of the auxiliary variables `Z t` from the weight sequence
`W : Fin (tMax + 1) → V → E` and initial state `z0 : V → V → E`. -/
def recDflAux {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    (θ ρ : ℝ) (tMax : ℕ) (W : Fin (tMax + 1) → V → E) (z0 : V → V → E) : ℕ → V → V → E
  | 0 => z0
  | t + 1 =>
    let zPrev := recDflAux θ ρ tMax W z0 t
    let wt := W ⟨min t tMax, Nat.lt_succ_of_le (min_le_right _ _)⟩
    fun j i ↦ (1 - θ) • zPrev j i + θ • (zPrev i j + (2 * ρ * edgeSign i j) • wt i)

/-- Base-case evaluation of `recDflAux` at `t = 0`. -/
@[simp] theorem recDflAux_zero {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    (θ ρ : ℝ) (tMax : ℕ) (W : Fin (tMax + 1) → V → E) (z0 : V → V → E) :
    recDflAux θ ρ tMax W z0 0 = z0 := by rfl

/-- Recursive step evaluation of `recDflAux` at `t + 1`. -/
@[simp] theorem recDflAux_succ {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    (θ ρ : ℝ) (tMax : ℕ) (W : Fin (tMax + 1) → V → E) (z0 : V → V → E) (t : ℕ) :
    recDflAux θ ρ tMax W z0 (t + 1) =
      let zPrev := recDflAux θ ρ tMax W z0 t
      let wt := W ⟨min t tMax, Nat.lt_succ_of_le (min_le_right _ _)⟩
      fun j i ↦ (1 - θ) • zPrev j i + θ • (zPrev i j + (2 * ρ * edgeSign i j) • wt i) := by rfl

/-- Definition of `recDflAux` via `Nat.rec`. -/
theorem recDflAux_def {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    (θ ρ : ℝ) (tMax : ℕ) (W : Fin (tMax + 1) → V → E) (z0 : V → V → E) :
    recDflAux θ ρ tMax W z0 = fun t ↦ Nat.rec z0
      (fun s zPrev j i ↦
        let wt := W ⟨min s tMax, Nat.lt_succ_of_le (min_le_right _ _)⟩
        (1 - θ) • zPrev j i + θ • (zPrev i j + (2 * ρ * edgeSign i j) • wt i)) t := by
  ext t j i; induction t generalizing j i with
  | zero => rfl
  | succ t ih => simp only [recDflAux_succ]; simp_rw [ih]

/-- Measurability of `recDflAux` in `(W, z0)` at every iteration `t`. -/
@[fun_prop] theorem measurable_recDflAux {V E : Type*} [LinearOrder V] [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E]
    (θ ρ : ℝ) (tMax t : ℕ) :
    Measurable fun p : (Fin (tMax + 1) → V → E) × (V → V → E) ↦
      recDflAux θ ρ tMax p.1 p.2 t := by
  induction t with
  | zero => simpa [recDflAux_zero] using measurable_snd
  | succ t ih =>
    simp_rw [recDflAux_succ]
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ ?_
    have hz : ∀ a b, Measurable fun p : (Fin (tMax + 1) → V → E) × (V → V → E) ↦
        recDflAux θ ρ tMax p.1 p.2 t a b :=
      fun a b ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp ih)
    fun_prop

/-- Exactness of `recDflAux` along every graph edge for all `t ≤ tMax + 1`. -/
theorem recDflAux_eq {V E : Type*} [LinearOrder V] {G : SimpleGraph V} [AddCommGroup E]
    [Module ℝ E] {θ ρ : ℝ} {tMax : ℕ} {w : ℕ → V → E} {z : ℕ → V → V → E}
    (haux : IsDflAuxUpdate G θ ρ w z) {t : ℕ} (ht : t ≤ tMax + 1) {j i : V} (hadj : G.Adj j i) :
    recDflAux θ ρ tMax (fun s ↦ w s.1) (z 0) t j i = z t j i := by
  rw [isDflAuxUpdate_def] at haux
  induction t generalizing j i with
  | zero => rfl
  | succ t ih =>
    have ht_le : t ≤ tMax := Nat.le_of_succ_le_succ ht
    rw [recDflAux_succ]; dsimp only
    rw [min_eq_left ht_le, ih (Nat.le_succ_of_le ht_le) hadj,
      ih (Nat.le_succ_of_le ht_le) (G.adj_symm hadj), haux t i j (G.adj_symm hadj)]

/-- Recursive reconstruction of `deltaZ Z t e` from `(W, Z 0)` via `recDflAux`. -/
def recDflDeltaZ {V E : Type*} [LinearOrder V] (G : SimpleGraph V) [AddCommGroup E]
    [Module ℝ E] (θ ρ : ℝ) (tMax : ℕ) (W : Fin (tMax + 1) → V → E) (z0 : V → V → E)
    (t : Fin (tMax + 1)) (e : G.Dart) : E :=
  recDflAux θ ρ tMax W z0 (t.1 + 1) e.fst e.snd - recDflAux θ ρ tMax W z0 t.1 e.fst e.snd

/-- Definition of `recDflDeltaZ`. -/
theorem recDflDeltaZ_def {V E : Type*} [LinearOrder V] (G : SimpleGraph V) [AddCommGroup E]
    [Module ℝ E] (θ ρ : ℝ) (tMax : ℕ) :
    recDflDeltaZ G θ ρ tMax (E := E) = fun W z0 t e ↦
      recDflAux θ ρ tMax W z0 (t.1 + 1) e.fst e.snd -
        recDflAux θ ρ tMax W z0 t.1 e.fst e.snd := by rfl

/-- Evaluation of `recDflDeltaZ`. -/
@[simp] theorem recDflDeltaZ_apply {V E : Type*} [LinearOrder V] (G : SimpleGraph V)
    [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ) (tMax : ℕ) (W : Fin (tMax + 1) → V → E)
    (z0 : V → V → E) (t : Fin (tMax + 1)) (e : G.Dart) :
    recDflDeltaZ G θ ρ tMax W z0 t e =
      recDflAux θ ρ tMax W z0 (t.1 + 1) e.fst e.snd -
        recDflAux θ ρ tMax W z0 t.1 e.fst e.snd := by rfl

/-- Measurability of `recDflDeltaZ` in `(W, z0)`. -/
@[fun_prop] theorem measurable_recDflDeltaZ {V E : Type*} [LinearOrder V] (G : SimpleGraph V)
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableConstSMul ℝ E] (θ ρ : ℝ) (tMax : ℕ) :
    Measurable fun p : (Fin (tMax + 1) → V → E) × (V → V → E) ↦
      recDflDeltaZ G θ ρ tMax p.1 p.2 := by
  simp_rw [recDflDeltaZ_def]
  exact measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun e ↦ by fun_prop

/-- Exactness of `recDflDeltaZ`: recovers `deltaZ z t e.fst e.snd` under `IsDflAuxUpdate`. -/
theorem recDflDeltaZ_eq {V E : Type*} [LinearOrder V] {G : SimpleGraph V} [AddCommGroup E]
    [Module ℝ E] {θ ρ : ℝ} {tMax : ℕ} {w : ℕ → V → E} {z : ℕ → V → V → E}
    (haux : IsDflAuxUpdate G θ ρ w z) (t : Fin (tMax + 1)) (e : G.Dart) :
    recDflDeltaZ G θ ρ tMax (fun s ↦ w s.1) (z 0) t e = deltaZ z t.1 e.fst e.snd := by
  rw [recDflDeltaZ_apply, deltaZ_apply,
    recDflAux_eq haux (Nat.succ_le_succ (Nat.le_of_lt_succ t.isLt)) e.adj,
    recDflAux_eq haux (Nat.le_succ_of_le (Nat.le_of_lt_succ t.isLt)) e.adj]

/-- Deterministic map computing `dflObs` from `(cflObs, Z 0)`. -/
def cflObsZ0ToDflObs {V D E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E]
    (θ ρ : ℝ) (p : CflObsSpace V D E honest tMax × (V → V → E)) :
    DflObsSpace G D E honest tMax :=
  (p.1.1, fun e ↦ p.2 e.1.fst e.1.snd, recDflDeltaZ G θ ρ tMax p.1.2.1 p.2,
    fun j ↦ p.1.2.1 ⟨tMax, Nat.lt_succ_self tMax⟩ j.1)

/-- Definition of `cflObsZ0ToDflObs`. -/
theorem cflObsZ0ToDflObs_def {V D E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E]
    (θ ρ : ℝ) :
    cflObsZ0ToDflObs (D := D) (E := E) G honest tMax θ ρ = fun p ↦
      (p.1.1, fun e ↦ p.2 e.1.fst e.1.snd, recDflDeltaZ G θ ρ tMax p.1.2.1 p.2,
        fun j ↦ p.1.2.1 ⟨tMax, Nat.lt_succ_self tMax⟩ j.1) := by rfl

/-- Measurability of `cflObsZ0ToDflObs`. -/
@[fun_prop] theorem measurable_cflObsZ0ToDflObs {V D E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableConstSMul ℝ E] (θ ρ : ℝ) :
    Measurable (cflObsZ0ToDflObs (D := D) (E := E) G honest tMax θ ρ) := by
  rw [cflObsZ0ToDflObs_def]
  exact (measurable_fst.comp measurable_fst).prodMk
    ((measurable_pi_iff.mpr fun e ↦ by fun_prop).prodMk
      (((measurable_recDflDeltaZ G θ ρ tMax).comp
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).prodMk
        (measurable_pi_iff.mpr fun j ↦ by fun_prop)))

/-- Correctness of `cflObsZ0ToDflObs` under `IsDflAuxUpdate`. -/
theorem cflObsZ0ToDflObs_eq {V D E : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E]
    {θ ρ : ℝ} (X : V → D) (W gradVal : ℕ → V → E) (Z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ W Z) :
    cflObsZ0ToDflObs G honest tMax θ ρ (cflObs honest tMax X W gradVal, Z 0) =
      dflObs G honest tMax X W Z := by
  rw [cflObsZ0ToDflObs_def, cflObs_def, dflObs_def]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun t ↦ funext fun e ↦ ?_) rfl))
  exact recDflDeltaZ_eq haux t e

/-- Recursive propagation of the node-wise auxiliary sums `(S_t, T_t)` driven by `localUpdate`. -/
def recDflState {V D E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ)
    (localUpdate : (V → D) → (V → E) → (V → E)) (X : V → D)
    (st0 : (V → E) × (V → E)) : ℕ → (V → E) × (V → E)
  | 0 => st0
  | t + 1 =>
    let prev := recDflState G θ ρ localUpdate X st0 t
    let wt := localUpdate X prev.1
    (fun j ↦ (1 - θ) • prev.1 j + θ • prev.2 j -
        (2 * ρ * θ) • ∑ k ∈ G.neighborFinset j, wt k,
     fun j ↦ (1 - θ) • prev.2 j + θ • prev.1 j +
        (2 * ρ * θ * (G.degree j : ℝ)) • wt j)

@[simp] private lemma recDflState_zero {V D E : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ)
    (localUpdate : (V → D) → (V → E) → (V → E)) (X : V → D) (st0 : (V → E) × (V → E)) :
    recDflState G θ ρ localUpdate X st0 0 = st0 := by rfl

@[simp] private lemma recDflState_succ {V D E : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ)
    (localUpdate : (V → D) → (V → E) → (V → E)) (X : V → D) (st0 : (V → E) × (V → E))
    (t : ℕ) :
    recDflState G θ ρ localUpdate X st0 (t + 1) =
      let prev := recDflState G θ ρ localUpdate X st0 t
      let wt := localUpdate X prev.1
      (fun j ↦ (1 - θ) • prev.1 j + θ • prev.2 j -
          (2 * ρ * θ) • ∑ k ∈ G.neighborFinset j, wt k,
       fun j ↦ (1 - θ) • prev.2 j + θ • prev.1 j +
          (2 * ρ * θ * (G.degree j : ℝ)) • wt j) := by rfl

private lemma measurable_recDflState {V D E : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ)
    (localUpdate : (V → D) → (V → E) → (V → E))
    (hloc : Measurable (Function.uncurry localUpdate)) (t : ℕ) :
    Measurable fun p : (V → D) × ((V → E) × (V → E)) ↦
      recDflState G θ ρ localUpdate p.1 p.2 t := by
  induction t with
  | zero => simp only [recDflState_zero]; exact measurable_snd
  | succ t ih =>
    simp_rw [recDflState_succ]
    have hwt : Measurable fun p : (V → D) × ((V → E) × (V → E)) ↦
        localUpdate p.1 (recDflState G θ ρ localUpdate p.1 p.2 t).1 :=
      hloc.comp (measurable_fst.prodMk (measurable_fst.comp ih))
    refine (measurable_pi_iff.mpr fun j ↦ ?_).prodMk (measurable_pi_iff.mpr fun j ↦ ?_) <;>
      fun_prop

private lemma auxInitNodeSums_succ {V E : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] {θ ρ : ℝ}
    {w : ℕ → V → E} {z : ℕ → V → V → E} (haux : IsDflAuxUpdate G θ ρ w z) (t : ℕ) :
    auxInitNodeSums G (z (t + 1)) =
      (fun j ↦ (1 - θ) • (auxInitNodeSums G (z t)).1 j + θ • (auxInitNodeSums G (z t)).2 j -
          (2 * ρ * θ) • ∑ k ∈ G.neighborFinset j, w t k,
       fun j ↦ (1 - θ) • (auxInitNodeSums G (z t)).2 j + θ • (auxInitNodeSums G (z t)).1 j +
          (2 * ρ * θ * (G.degree j : ℝ)) • w t j) := by
  rw [isDflAuxUpdate_def] at haux
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
    simp only [auxInitNodeSums_fst_apply, auxInitNodeSums_snd_apply]
  · have hterm : ∀ k ∈ G.neighborFinset j, edgeSign j k • z (t + 1) j k =
        (1 - θ) • (edgeSign j k • z t j k) + θ • (edgeSign j k • z t k j) -
          (2 * ρ * θ) • w t k := fun k hk ↦ by
      have hadj : G.Adj j k := (G.mem_neighborFinset j k).mp hk
      rw [haux t k j (G.adj_symm hadj)]; simp only [smul_add, smul_smul]
      have hmul : edgeSign j k * (θ * (2 * ρ * edgeSign k j)) = -(2 * ρ * θ) := by
        calc edgeSign j k * (θ * (2 * ρ * edgeSign k j))
            = 2 * ρ * θ * (edgeSign j k * edgeSign k j) := by ring
          _ = -(2 * ρ * θ) := by rw [edgeSign_mul_edgeSign_of_ne hadj.ne]; ring
      rw [mul_comm (edgeSign j k) (1 - θ), mul_comm (edgeSign j k) θ, hmul, neg_smul]; abel
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
  · have hterm : ∀ k ∈ G.neighborFinset j, edgeSign j k • z (t + 1) k j =
        (1 - θ) • (edgeSign j k • z t k j) + θ • (edgeSign j k • z t j k) +
          (2 * ρ * θ) • w t j := fun k hk ↦ by
      have hadj : G.Adj j k := (G.mem_neighborFinset j k).mp hk
      rw [haux t j k hadj]; simp only [smul_add, smul_smul]
      have hmul : edgeSign j k * (θ * (2 * ρ * edgeSign j k)) = 2 * ρ * θ := by
        calc edgeSign j k * (θ * (2 * ρ * edgeSign j k))
            = 2 * ρ * θ * (edgeSign j k * edgeSign j k) := by ring
          _ = 2 * ρ * θ := by rw [edgeSign_sq_of_ne hadj.ne]; ring
      rw [mul_comm (edgeSign j k) (1 - θ), mul_comm (edgeSign j k) θ, hmul]; abel
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, ← Nat.cast_smul_eq_nsmul ℝ (G.degree j),
      smul_smul, mul_comm (G.degree j : ℝ)]

private lemma recDflState_eq {V D E : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] {θ ρ : ℝ}
    (localUpdate : (V → D) → (V → E) → (V → E))
    (X : V → D) (w : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z)
    {tMax : ℕ} (hloc : ∀ t ≤ tMax, w t = localUpdate X (auxInitNodeSums G (z t)).1)
    {t : ℕ} (ht : t ≤ tMax) :
    recDflState G θ ρ localUpdate X (auxInitNodeSums G (z 0)) t = auxInitNodeSums G (z t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht_le : t ≤ tMax := Nat.le_of_succ_le ht
    rw [recDflState_succ]; dsimp only
    rw [ih ht_le, ← hloc t ht_le, auxInitNodeSums_succ haux t]

/-- Recursive reconstruction of the primal weights `W t` from `(X, auxInitNodeSums G (Z 0))` for
a deterministic local update `localUpdate : (V → D) → (V → E) → (V → E)`. -/
def recDflWeights {V D E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ)
    (localUpdate : (V → D) → (V → E) → (V → E)) (X : V → D)
    (st0 : (V → E) × (V → E)) (t : ℕ) : V → E :=
  localUpdate X (recDflState G θ ρ localUpdate X st0 t).1

/-- Definitional unfolding of `recDflWeights`. -/
theorem recDflWeights_def {V D E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ)
    (localUpdate : (V → D) → (V → E) → (V → E)) (X : V → D) (st0 : (V → E) × (V → E)) :
    recDflWeights G θ ρ localUpdate X st0 =
      fun t ↦ localUpdate X (recDflState G θ ρ localUpdate X st0 t).1 := by rfl

/-- Evaluation of `recDflWeights` at `t = 0`: depends only on `X` and `st0.1`. -/
@[simp] theorem recDflWeights_zero {V D E : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ)
    (localUpdate : (V → D) → (V → E) → (V → E)) (X : V → D)
    (st0 : (V → E) × (V → E)) :
    recDflWeights G θ ρ localUpdate X st0 0 = localUpdate X st0.1 := by rfl

/-- Measurability of `recDflWeights` in `(X, st0)` at every iteration `t`. -/
@[fun_prop] theorem measurable_recDflWeights {V D E : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ)
    (localUpdate : (V → D) → (V → E) → (V → E))
    (hloc : Measurable (Function.uncurry localUpdate)) (t : ℕ) :
    Measurable fun p : (V → D) × ((V → E) × (V → E)) ↦
      recDflWeights G θ ρ localUpdate p.1 p.2 t :=
  hloc.comp (measurable_fst.prodMk
    (measurable_fst.comp (measurable_recDflState G θ ρ localUpdate hloc t)))

/-- Correctness of `recDflWeights`: recovers `w t` for all `t ≤ tMax`. -/
theorem recDflWeights_eq {V D E : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] {θ ρ : ℝ}
    (localUpdate : (V → D) → (V → E) → (V → E)) (X : V → D) (w : ℕ → V → E)
    (z : ℕ → V → V → E) (haux : IsDflAuxUpdate G θ ρ w z)
    {tMax : ℕ} (hloc : ∀ t ≤ tMax, w t = localUpdate X (auxInitNodeSums G (z t)).1)
    {t : ℕ} (ht : t ≤ tMax) :
    recDflWeights G θ ρ localUpdate X (auxInitNodeSums G (z 0)) t = w t := by
  rw [recDflWeights_def]; dsimp only
  rw [recDflState_eq localUpdate X w z haux hloc ht, ← hloc t ht]

/-- **Theorem 1(a) (general factorization form)**: if `Z 0 ⟂ᵢ[P] X`, `θ ≠ 0`, `IsDflAuxUpdate`,
`IsDflStationary`, and `(W, gradVal)` factors measurably through `(X, auxInitNodeSums G (Z 0))`
(using only `(auxInitNodeSums G (Z 0)).1` when `tMax = 0`), then
`I(X_i; O_DFL) ≤ I(X_i; O_CFL)`. -/
theorem thm_pas2_upper_bound_of_factor {Ω V D E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D]
    [Nonempty D] [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableNeg E] [MeasurableConstSMul ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ ρ : ℝ} {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {Z : Ω → ℕ → V → V → E}
    (gradFn : V → D → E → E)
    (hX : Measurable X) (hZ : Measurable Z)
    (hind : (fun ω ↦ Z ω 0) ⟂ᵢ[P] X) (hθ : θ ≠ 0)
    (haux : ∀ᵐ ω ∂P, IsDflAuxUpdate G θ ρ (W ω) (Z ω))
    (hstat : ∀ᵐ ω ∂P, IsDflStationary G ρ (fun j w ↦ gradFn j (X ω j) w) (W ω) (Z ω))
    (hgrad : ∀ᵐ ω ∂P, ∀ t ≤ tMax, ∀ j, gradVal ω t j = gradFn j (X ω j) (W ω t j))
    (φW φG : (V → D) × ((V → E) × (V → E)) → Fin (tMax + 1) → V → E)
    (hφW : Measurable φW) (hφG : Measurable φG)
    (hW_fac : ∀ᵐ ω ∂P, ∀ t : Fin (tMax + 1), W ω t.1 = φW (X ω, auxInitNodeSums G (Z ω 0)) t)
    (hG_fac : ∀ᵐ ω ∂P,
      ∀ t : Fin (tMax + 1), gradVal ω t.1 = φG (X ω, auxInitNodeSums G (Z ω 0)) t)
    (ht0 : tMax = 0 → ∀ x s t₁ t₂,
      φW (x, (s, t₁)) = φW (x, (s, t₂)) ∧ φG (x, (s, t₁)) = φG (x, (s, t₂)))
    (i : V) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflObs G honest tMax (X ω) (W ω) (Z ω)) P ≤
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P := by
  let Z0 : Ω → V → V → E := fun ω ↦ Z ω 0
  have hZ0 : AEMeasurable Z0 P := ((measurable_pi_apply 0).comp hZ).aemeasurable
  let C : Ω → CflObsSpace V D E honest tMax :=
    fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)
  have hD_eq : (fun ω ↦ dflObs G honest tMax (X ω) (W ω) (Z ω)) =ᵐ[P]
      fun ω ↦ cflObsZ0ToDflObs G honest tMax θ ρ (C ω, Z0 ω) :=
    haux.mono fun ω hω ↦ (cflObsZ0ToDflObs_eq honest tMax (X ω) (W ω) (gradVal ω) (Z ω) hω).symm
  have hφ_cfl : Measurable (fun p : (V → D) × ((V → E) × (V → E)) ↦
      ((fun j : {j : V // j ∉ honest} ↦ p.1 j.1, φW p, φG p) :
        CflObsSpace V D E honest tMax)) :=
    (measurable_pi_iff.mpr fun j ↦ by fun_prop).prodMk (hφW.prodMk hφG)
  by_cases htm : tMax = 0
  · have hC_eq : C =ᵐ[P] fun ω ↦
        (fun p : (V → D) × (V → E) ↦ (fun j : {j : V // j ∉ honest} ↦ p.1 j.1,
          φW (p.1, (p.2, 0)), φG (p.1, (p.2, 0)))) (X ω, (auxInitNodeSums G (Z0 ω)).1) := by
      filter_upwards [hW_fac, hG_fac] with ω hωW hωG
      dsimp only [C]; rw [cflObs_def]; refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext t j
        have h := (ht0 htm (X ω) (auxInitNodeSums G (Z0 ω)).1 (auxInitNodeSums G (Z0 ω)).2 0).1
        exact (congrFun (hωW t) j).trans (congrFun (congrFun h t) j)
      · ext t j
        have h := (ht0 htm (X ω) (auxInitNodeSums G (Z0 ω)).1 (auxInitNodeSums G (Z0 ω)).2 0).2
        exact (congrFun (hωG t) j).trans (congrFun (congrFun h t) j)
    have hST_C : (fun ω ↦ (auxInitNodeSums G (Z0 ω)).1) =ᵐ[P]
        recoverInitNodeSumS G honest tMax ρ ∘ C := by
      filter_upwards [haux, hstat, hgrad] with ω hω_aux hω_stat hω_grad
      dsimp only [Function.comp_apply, C, Z0]
      rw [(auxInitNodeSums_eq_of_stationary_auxUpdate honest tMax (X ω) (W ω) (Z ω) hω_stat
        hω_aux hθ).1]
      exact congrArg _ (cflObs_congr_gradVal honest tMax (X ω) (W ω)
        fun t ht j ↦ (hω_grad t ht j).symm)
    exact mutualInfoRV_comp_le_of_indepFun_factor hX.aemeasurable hZ0 (measurable_pi_apply i)
      (measurable_fst.comp (measurable_auxInitNodeSums G))
      (hφ_cfl.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      (measurable_recoverInitNodeSumS G honest tMax ρ)
      (measurable_cflObsZ0ToDflObs G honest tMax θ ρ) hind Filter.EventuallyEq.rfl
      Filter.EventuallyEq.rfl hC_eq hST_C hD_eq
  · have h1 : 1 ≤ tMax := Nat.one_le_iff_ne_zero.mpr htm
    have hC_eq : C =ᵐ[P] fun ω ↦
        ((fun j : {j : V // j ∉ honest} ↦ (X ω) j.1,
          φW (X ω, auxInitNodeSums G (Z0 ω)), φG (X ω, auxInitNodeSums G (Z0 ω))) :
          CflObsSpace V D E honest tMax) := by
      filter_upwards [hW_fac, hG_fac] with ω hωW hωG
      dsimp only [C]; rw [cflObs_def]; exact Prod.ext rfl (Prod.ext (funext hωW) (funext hωG))
    have hST_C : (fun ω ↦ auxInitNodeSums G (Z0 ω)) =ᵐ[P]
        (fun c ↦ (recoverInitNodeSumS G honest tMax ρ c,
          recoverInitNodeSumT G honest tMax θ ρ c)) ∘ C := by
      filter_upwards [haux, hstat, hgrad] with ω hω_aux hω_stat hω_grad
      have hfac := auxInitNodeSums_eq_of_stationary_auxUpdate honest tMax (X ω) (W ω) (Z ω)
        hω_stat hω_aux hθ
      have hgrad_cfl : cflObs honest tMax (X ω) (W ω)
          (fun t j ↦ gradFn j (X ω j) (W ω t j)) = C ω :=
        cflObs_congr_gradVal honest tMax (X ω) (W ω) fun t ht j ↦ (hω_grad t ht j).symm
      dsimp only [Function.comp_apply, Z0]; rw [← hgrad_cfl]; exact Prod.ext hfac.1 (hfac.2.1 h1)
    exact mutualInfoRV_comp_le_of_indepFun_factor hX.aemeasurable hZ0 (measurable_pi_apply i)
      (measurable_auxInitNodeSums G) hφ_cfl
      ((measurable_recoverInitNodeSumS G honest tMax ρ).prodMk
        (measurable_recoverInitNodeSumT G honest tMax θ ρ))
      (measurable_cflObsZ0ToDflObs G honest tMax θ ρ) hind Filter.EventuallyEq.rfl
      Filter.EventuallyEq.rfl hC_eq hST_C hD_eq

/-- **Theorem 1(a) (`thm_pas2`)**: when primal updates are generated by a measurable local update
`localUpdate : (V → D) → (V → E) → (V → E)` (`W t = localUpdate X (auxInitNodeSums G (Z t)).1`)
and `Z 0 ⟂ᵢ[P] X`, the privacy loss of DFL never exceeds that of CFL. -/
theorem thm_pas2_upper_bound {Ω V D E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D]
    [Nonempty D] [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableNeg E] [MeasurableConstSMul ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ ρ : ℝ} {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {Z : Ω → ℕ → V → V → E}
    (localUpdate : (V → D) → (V → E) → (V → E)) (gradFn : V → D → E → E)
    (hX : Measurable X) (hZ : Measurable Z)
    (hloc_meas : Measurable (Function.uncurry localUpdate))
    (hgradFn_meas : ∀ j, Measurable (Function.uncurry (gradFn j)))
    (hind : (fun ω ↦ Z ω 0) ⟂ᵢ[P] X) (hθ : θ ≠ 0)
    (haux : ∀ᵐ ω ∂P, IsDflAuxUpdate G θ ρ (W ω) (Z ω))
    (hstat : ∀ᵐ ω ∂P, IsDflStationary G ρ (fun j w ↦ gradFn j (X ω j) w) (W ω) (Z ω))
    (hloc_eq : ∀ᵐ ω ∂P, ∀ t ≤ tMax, W ω t = localUpdate (X ω) (auxInitNodeSums G (Z ω t)).1)
    (hgrad_eq : ∀ᵐ ω ∂P, ∀ t ≤ tMax, ∀ j, gradVal ω t j = gradFn j (X ω j) (W ω t j))
    (i : V) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflObs G honest tMax (X ω) (W ω) (Z ω)) P ≤
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P := by
  let φW : (V → D) × ((V → E) × (V → E)) → Fin (tMax + 1) → V → E :=
    fun p t ↦ recDflWeights G θ ρ localUpdate p.1 p.2 t.1
  let φG : (V → D) × ((V → E) × (V → E)) → Fin (tMax + 1) → V → E :=
    fun p t j ↦ gradFn j (p.1 j) (φW p t j)
  have hφW : Measurable φW :=
    measurable_pi_iff.mpr fun t ↦ measurable_recDflWeights G θ ρ localUpdate hloc_meas t.1
  have hφG : Measurable φG := measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
    (hgradFn_meas j).comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp hφW)))
  have hW_fac : ∀ᵐ ω ∂P, ∀ t : Fin (tMax + 1),
      W ω t.1 = φW (X ω, auxInitNodeSums G (Z ω 0)) t := by
    filter_upwards [haux, hloc_eq] with ω hω_aux hω_loc t
    exact (recDflWeights_eq localUpdate (X ω) (W ω) (Z ω) hω_aux hω_loc
      (Nat.le_of_lt_succ t.isLt)).symm
  have hG_fac : ∀ᵐ ω ∂P, ∀ t : Fin (tMax + 1),
      gradVal ω t.1 = φG (X ω, auxInitNodeSums G (Z ω 0)) t := by
    filter_upwards [haux, hloc_eq, hgrad_eq] with ω hω_aux hω_loc hω_grad t
    ext j; rw [hω_grad t.1 (Nat.le_of_lt_succ t.isLt) j]
    exact congrArg (fun u : V → E ↦ gradFn j (X ω j) (u j))
      (recDflWeights_eq localUpdate (X ω) (W ω) (Z ω) hω_aux hω_loc
        (Nat.le_of_lt_succ t.isLt)).symm
  refine thm_pas2_upper_bound_of_factor G honest tMax gradFn hX hZ hind hθ haux hstat
    hgrad_eq φW φG hφW hφG hW_fac hG_fac (fun htm x s t₁ t₂ ↦ ?_) i
  have hW0 : φW (x, (s, t₁)) = φW (x, (s, t₂)) := by
    ext t j; have hz : t.1 = 0 := by omega
    dsimp only [φW]; rw [hz, recDflWeights_zero, recDflWeights_zero]
  exact ⟨hW0, by ext t j; dsimp only [φG]; rw [hW0]⟩

/-- Zero-noise equality in Theorem 1(a): when `Z 0 =ᵐ[P] 0`, `cflObs` and `dflObs` have equal
mutual information with `X_i`. -/
theorem thm_pas2_eq_of_zero_noise {Ω V D E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableNeg E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ ρ : ℝ}
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {Z : Ω → ℕ → V → V → E}
    (gradFn : V → D → E → E)
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z)
    (hZ0_zero : (fun ω ↦ Z ω 0) =ᵐ[P] 0)
    (haux : ∀ᵐ ω ∂P, IsDflAuxUpdate G θ ρ (W ω) (Z ω))
    (hstat : ∀ᵐ ω ∂P, IsDflStationary G ρ (fun j w ↦ gradFn j (X ω j) w) (W ω) (Z ω))
    (hgrad : ∀ᵐ ω ∂P, ∀ t ≤ tMax, ∀ j, gradVal ω t j = gradFn j (X ω j) (W ω t j))
    (hθ : θ ≠ 0) (hρ : ρ ≠ 0) (hG : G.Connected)
    (hcons : ∀ᵐ ω ∂P, IsConsensusConstraints G (W ω tMax))
    (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest) (i : V) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflObs G honest tMax (X ω) (W ω) (Z ω)) P := by
  classical
  rw [thm_pas2_inter_eq G honest tMax gradFn hX hW hg hZ haux hstat hgrad hθ hρ hG hcons hhon hc i]
  let φ₁ : CflObsSpace V D E honest tMax → DflInterObsSpace G D E honest tMax :=
    fun c ↦ (c.1, fun _ ↦ 0, c.2.1, fun t j ↦ c.2.2 t j.1, fun _ ↦ 0, fun t j ↦ c.2.2 t j.1)
  let φ₂ : DflInterObsSpace G D E honest tMax → CflObsSpace V D E honest tMax :=
    fun d ↦ (d.1, d.2.2.1, fun t j ↦
      if hj : j ∈ honest then d.2.2.2.2.2 t ⟨j, hj⟩ else d.2.2.2.1 t ⟨j, hj⟩)
  have hφ₁ : Measurable φ₁ :=
    measurable_fst.prodMk ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by fun_prop).prodMk
          ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk
            (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by fun_prop)))))
  have hφ₂ : Measurable φ₂ :=
    measurable_fst.prodMk ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ by
        by_cases hj : j ∈ honest <;> simp only [hj, ↓reduceDIte] <;> fun_prop))
  refine mutualInfoRV_eq_of_ae_factors (P := P) ((measurable_pi_apply i).comp hX).aemeasurable
    (Measurable.dflInterObs hX hW hg hZ).aemeasurable
    (Measurable.cflObs hX hW hg).aemeasurable hφ₂ hφ₁ ?_ ?_
  · filter_upwards [hZ0_zero] with ω hω
    dsimp only [Function.comp_apply, φ₂]; rw [cflObs_def, dflInterObs_def]
    refine Prod.ext rfl (Prod.ext rfl ?_); ext t j; dsimp only
    by_cases hj : j ∈ honest <;> simp [hj, hω]
  · filter_upwards [hZ0_zero] with ω hω
    dsimp only [Function.comp_apply, φ₁]; rw [cflObs_def, dflInterObs_def]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))))
    · ext e; simp [hω]
    · ext e; simp [hω]
    · ext t j; simp [hω]

/-- Unconditional intermediate-to-lower data-processing inequality for Theorem 1(b). -/
theorem thm_pas2_inter_ge_lower {Ω V D E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {Z : Ω → ℕ → V → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z)
    (i : V) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P ≤
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω) (Z ω)) P := by
  have heq : (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) =
      dflInterToLower G honest tMax ∘
        fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω) (Z ω) :=
    funext fun ω ↦ (dflInterToLower_eq G honest tMax (X ω) (W ω) (gradVal ω) (Z ω)).symm
  rw [heq]
  exact mutualInfoRV_comp_le ((measurable_pi_apply i).comp hX).aemeasurable
    (Measurable.dflInterObs hX hW hg hZ).aemeasurable measurable_id
    (measurable_dflInterToLower G honest tMax)

/-- **Theorem 1(b) (`thm_pas2`)**: lower bound `I(X_i; O_lower) ≤ I(X_i; O_DFL)`. -/
theorem thm_pas2_lower_bound {Ω V D E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableNeg E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ ρ : ℝ}
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {Z : Ω → ℕ → V → V → E}
    (gradFn : V → D → E → E)
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z)
    (haux : ∀ᵐ ω ∂P, IsDflAuxUpdate G θ ρ (W ω) (Z ω))
    (hstat : ∀ᵐ ω ∂P, IsDflStationary G ρ (fun j w ↦ gradFn j (X ω j) w) (W ω) (Z ω))
    (hgrad : ∀ᵐ ω ∂P, ∀ t ≤ tMax, ∀ j, gradVal ω t j = gradFn j (X ω j) (W ω t j))
    (hθ : θ ≠ 0) (hρ : ρ ≠ 0) (hG : G.Connected)
    (hcons : ∀ᵐ ω ∂P, IsConsensusConstraints G (W ω tMax))
    (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest) (i : V) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P ≤
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflObs G honest tMax (X ω) (W ω) (Z ω)) P := by
  rw [thm_pas2_inter_eq G honest tMax gradFn hX hW hg hZ haux hstat hgrad hθ hρ hG hcons hhon hc i]
  exact thm_pas2_inter_ge_lower G honest tMax hX hW hg hZ i

end InterEquivAndUpperBound

section ZeroLeakageAndComponents

private def prefixStepEquiv' (m : ℕ) (E : Type*) [AddCommGroup E] [MeasurableSpace E]
    [MeasurableSub₂ E] :
    ((Fin (m + 1) → E) × E) ≃ᵐ (Fin (m + 2) → E) where
  toEquiv :=
    { toFun := fun p ↦ Fin.snoc p.1 (p.1 (Fin.last m) - p.2)
      invFun := fun w ↦ (Fin.init w, w (Fin.last m).castSucc - w (Fin.last (m + 1)))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_castSucc]
      right_inv := fun w ↦ by
        ext r; refine Fin.lastCases ?_ (fun j ↦ ?_) r <;>
          simp [Fin.init, Fin.snoc_last, Fin.snoc_castSucc] }
  measurable_toFun := measurable_pi_iff.mpr fun r ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) r
    · simp only [Equiv.coe_fn_mk, Fin.snoc_last]; fun_prop
    · simp only [Equiv.coe_fn_mk, Fin.snoc_castSucc]; fun_prop
  measurable_invFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk (by fun_prop)

private lemma lm_linear_fin_with_aux {Ω τ β E : Type*} {n : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace τ] [MeasurableSpace β]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableNeg E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → τ} {B : Ω → β} {G R : Fin n → Ω → E}
    (hT : Measurable T) (hB : Measurable B)
    (hG : ∀ j, Measurable (G j)) (hR : ∀ j, Measurable (R j))
    (hind : ∀ k : Fin n, (fun ω ↦ G k ω + R k ω) ⟂ᵢ[P]
      (fun ω ↦ (T ω, B ω, (fun j ↦ G j ω), (fun j : {j : Fin n // j ≠ k} ↦ R j.1 ω)))) :
    mutualInfoRV T (fun ω ↦ (B ω, fun j ↦ G j ω + R j ω, ∑ j, R j ω)) P =
      mutualInfoRV T (fun ω ↦ (B ω, ∑ j, G j ω)) P := by
  let gId : ∀ _ : Fin n, E → E := fun _ x ↦ x
  have hgId : ∀ j : Fin n, Measurable (gId j) := fun _ ↦ measurable_id
  have hprefix_eq : ∀ (m : ℕ) (hm : m ≤ n),
      mutualInfoRV T (fun ω ↦ (B ω, linearNoisePrefix G R gId hm ω)) P =
        mutualInfoRV T (fun ω ↦ (B ω, ∑ j, G j ω)) P := by
    intro m; induction m with
    | zero =>
      intro h0
      let e0 : (β × (Fin 1 → E)) ≃ᵐ (β × E) :=
        (MeasurableEquiv.refl β).prodCongr (MeasurableEquiv.funUnique (Fin 1) E)
      have h0eq : (e0 ∘ fun ω ↦ (B ω, linearNoisePrefix G R gId h0 ω)) =
          fun ω ↦ (B ω, ∑ j, G j ω) :=
        funext fun ω ↦ Prod.ext rfl (by
          change linearNoisePrefix G R gId h0 ω 0 = ∑ j, G j ω
          rw [linearNoisePrefix_apply]; exact linearNoiseRow_zero G R gId ω)
      rw [← h0eq]
      exact (mutualInfoRV_comp_equiv_right hT.aemeasurable
        (hB.prodMk (measurable_linearNoisePrefix hG hR hgId h0)).aemeasurable e0).symm
    | succ m ih =>
      intro hm
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      let k : Fin n := ⟨m, hm⟩
      let N : Ω → E := fun ω ↦ G k ω + R k ω
      have hN : Measurable N := (hG k).add (hR k)
      let Φ : τ × β × (Fin n → E) × ({j : Fin n // j ≠ k} → E) →
          τ × β × (Fin (m + 1) → E) := fun p ↦ (p.1, p.2.1, fun r ↦
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (r : ℕ) ≤ (j : ℕ), p.2.2.1 j) -
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (r : ℕ),
            if hj : j = k then 0 else p.2.2.2 ⟨j, hj⟩)
      have hΦ : Measurable Φ := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_pi_iff.mpr fun r ↦ (Finset.measurable_sum _ fun j _ ↦ by fun_prop).sub
          (Finset.measurable_sum _ fun j _ ↦ by
            by_cases hj : j = k <;> simp only [hj, ↓reduceDIte] <;> fun_prop)))
      have hind_step : N ⟂ᵢ[P] fun ω ↦ (T ω, (B ω, linearNoisePrefix G R gId hm_le ω)) := by
        have hcomp : Φ ∘ (fun ω ↦ (T ω, B ω, (fun j ↦ G j ω),
            (fun j : {j : Fin n // j ≠ k} ↦ R j.1 ω))) =
            fun ω ↦ (T ω, B ω, linearNoisePrefix G R gId hm_le ω) := by
          refine funext fun ω ↦ Prod.ext rfl (Prod.ext rfl (funext fun r ↦ ?_))
          simp only [Function.comp_apply, Φ, linearNoisePrefix_apply, linearNoiseRow_apply, gId]
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hr : (j : ℕ) < (r : ℕ) := (Finset.mem_filter.mp hj).2
          have hjk : j ≠ k := fun heq ↦ by
            have hle : (r : ℕ) ≤ m := Nat.le_of_lt_succ r.isLt
            have hjk' : (j : ℕ) = m := congrArg Fin.val heq; omega
          simp [hjk]
        rw [← hcomp]; exact (hind k).comp measurable_id hΦ
      have hdrop := mutualInfoRV_prod_eq_left_of_indepFun hT.aemeasurable
        (hB.prodMk (measurable_linearNoisePrefix hG hR hgId hm_le)).aemeasurable
        hN.aemeasurable hind_step
      let eqvStep : ((β × (Fin (m + 1) → E)) × E) ≃ᵐ (β × (Fin (m + 2) → E)) :=
        MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl β).prodCongr (prefixStepEquiv' m E))
      have heq_step : (eqvStep ∘ fun ω ↦ ((B ω, linearNoisePrefix G R gId hm_le ω), N ω)) =
          fun ω ↦ (B ω, linearNoisePrefix G R gId hm ω) := by
        refine funext fun ω ↦ Prod.ext rfl (funext fun r ↦ ?_)
        have h2 : (eqvStep ((B ω, linearNoisePrefix G R gId hm_le ω), N ω)).2 =
            Fin.snoc (linearNoisePrefix G R gId hm_le ω)
              ((linearNoisePrefix G R gId hm_le ω) (Fin.last m) - N ω) := rfl
        dsimp only [Function.comp_apply]
        rw [h2]
        refine Fin.lastCases ?_ (fun j ↦ ?_) r
        · rw [Fin.snoc_last, linearNoisePrefix_apply, linearNoisePrefix_apply]
          have hdiff := linearNoiseRow_castSucc_sub_succ G R gId k ω
          have h1 : (⟨(Fin.last m).1, by omega⟩ : Fin (n + 1)) = k.castSucc := Fin.ext (by simp [k])
          have h2' : (⟨(Fin.last (m + 1)).1, by omega⟩ : Fin (n + 1)) = k.succ :=
            Fin.ext (by simp [k])
          rw [h1, h2']; refine sub_eq_iff_eq_add.mpr ?_
          dsimp only [N, gId]; rw [← hdiff]; abel
        · rw [Fin.snoc_castSucc, linearNoisePrefix_apply, linearNoisePrefix_apply]
          exact congrArg (fun idx ↦ linearNoiseRow G R gId idx ω) (Fin.ext (by simp))
      rw [← heq_step, mutualInfoRV_comp_equiv_right hT.aemeasurable
        ((hB.prodMk (measurable_linearNoisePrefix hG hR hgId hm_le)).prodMk hN).aemeasurable
        eqvStep, hdrop, ih hm_le]
  let e : (β × ((Fin n → E) × E)) ≃ᵐ (β × (Fin (n + 1) → E)) :=
    (MeasurableEquiv.refl β).prodCongr ((snocNegSumEquiv n E).trans (upperTriSumEquiv n E))
  have hcomp : (e ∘ fun ω ↦ (B ω, fun j ↦ G j ω + R j ω, ∑ j, R j ω)) =
      fun ω ↦ (B ω, linearNoisePrefix G R gId le_rfl ω) := by
    refine funext fun ω ↦ Prod.ext rfl (funext fun r ↦ ?_)
    have he : (e (B ω, fun j ↦ G j ω + R j ω, ∑ j, R j ω)).2 r =
        (upperTriSumEquiv n E (snocNegSumEquiv n E (fun j ↦ G j ω + R j ω, ∑ j, R j ω))) r := rfl
    dsimp only [Function.comp_apply]
    rw [he, upperTriSumEquiv_apply, snocNegSumEquiv_apply, linearNoisePrefix_apply]
    simpa [gId] using
      congrFun (upperTriSumEquiv_snoc_linearNoise (fun j ω ↦ G j ω) R gId ω) r
  have hmeas_obs : Measurable fun ω ↦ (B ω, fun j ↦ G j ω + R j ω, ∑ j, R j ω) :=
    hB.prodMk ((measurable_pi_iff.mpr fun j ↦ (hG j).add (hR j)).prodMk
      (Finset.measurable_sum Finset.univ fun j _ ↦ hR j))
  rw [← hprefix_eq n le_rfl, ← hcomp]
  exact (mutualInfoRV_comp_equiv_right hT.aemeasurable hmeas_obs.aemeasurable e).symm

private lemma indepFun_noisy_of_pair_aux {Ω I β E : Type*} [Finite I] [MeasurableSpace Ω]
    {α : I → Type*} [∀ j, MeasurableSpace (α j)] [MeasurableSpace β]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ j : I, Ω → α j} {R : I → Ω → E} {g : ∀ j : I, α j → E} {B : Ω → β}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : ∀ j, Measurable (g j))
    (hB : Measurable B) (hind_pair : iIndepFun (fun j ω ↦ (X j ω, R j ω)) P)
    (hind_B : B ⟂ᵢ[P] (fun ω ↦ fun j : I ↦ (X j ω, R j ω)))
    (hzero : ∀ j, mutualInfoRV (X j) (fun ω ↦ g j (X j ω) + R j ω) P = 0) (i k : I) :
    (fun ω ↦ g k (X k ω) + R k ω) ⟂ᵢ[P]
      (fun ω ↦ (X i ω, B ω, (fun j ↦ g j (X j ω)),
        (fun j : {j : I // j ≠ k} ↦ R j.1 ω))) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let N : Ω → E := fun ω ↦ g k (X k ω) + R k ω
  have hN : Measurable N := ((hg k).comp (hX k)).add (hR k)
  have hXkN : X k ⟂ᵢ[P] N :=
    (mutualInfoRV_eq_zero_iff_indepFun (hX k).aemeasurable hN.aemeasurable).1 (hzero k)
  let rest : Ω → (j : {j : I // j ≠ k}) → α j.1 × E := fun ω j ↦ (X j.1 ω, R j.1 ω)
  have hrest : Measurable rest := measurable_pi_iff.mpr fun j ↦ (hX j.1).prodMk (hR j.1)
  have hind_split := hind_pair.indepFun_finset {k} (Finset.univ.erase k)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k _)) (fun j ↦ (hX j).prodMk (hR j))
  let mapL : (∀ j : ({k} : Finset I), α j.1 × E) → α k × E := fun p ↦
    let xr := p ⟨k, Finset.mem_singleton_self k⟩
    (xr.1, g k xr.1 + xr.2)
  have hmapL : Measurable mapL :=
    have hbase : Measurable fun p : (∀ j : ({k} : Finset I), α j.1 × E) ↦
        p ⟨k, Finset.mem_singleton_self k⟩ := measurable_pi_apply _
    (measurable_fst.comp hbase).prodMk
      (((hg k).comp (measurable_fst.comp hbase)).add (measurable_snd.comp hbase))
  let mapR : (∀ j : (Finset.univ.erase k : Finset I), α j.1 × E) →
      (j : {j : I // j ≠ k}) → α j.1 × E := fun q j ↦
    q ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
  have hmapR : Measurable mapR :=
    measurable_pi_iff.mpr fun j ↦
      measurable_pi_apply (⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩ :
        (Finset.univ.erase k : Finset I))
  have hN_pair : N ⟂ᵢ[P] (fun ω ↦ (X k ω, rest ω)) :=
    indepFun_snd_prod_of_indepFun (hX k).aemeasurable hN.aemeasurable hrest.aemeasurable hXkN
      (hind_split.comp hmapL hmapR)
  let ψB : (∀ j : I, α j × E) → (α k × ((j : {j : I // j ≠ k}) → α j.1 × E)) × E :=
    fun p ↦ (((p k).1, fun j ↦ p j.1), g k (p k).1 + (p k).2)
  have hψB : Measurable ψB :=
    ((measurable_fst.comp (measurable_pi_apply k)).prodMk
      (measurable_pi_iff.mpr fun (j : {j : I // j ≠ k}) ↦ measurable_pi_apply j.1)).prodMk
      (((hg k).comp (measurable_fst.comp (measurable_pi_apply k))).add
        (measurable_snd.comp (measurable_pi_apply k)))
  have hN_B : N ⟂ᵢ[P] (fun ω ↦ ((X k ω, rest ω), B ω)) :=
    indepFun_snd_prod_of_indepFun ((hX k).prodMk hrest).aemeasurable hN.aemeasurable
      hB.aemeasurable hN_pair.symm (hind_B.symm.comp hψB measurable_id)
  let Φ : (α k × ((j : {j : I // j ≠ k}) → α j.1 × E)) × β →
      α i × β × (I → E) × ({j : I // j ≠ k} → E) := fun q ↦
    let xOf : ∀ j : I, α j := fun j ↦ if h : j = k then h ▸ q.1.1 else (q.1.2 ⟨j, h⟩).1
    (xOf i, q.2, fun j ↦ g j (xOf j), fun j ↦ (q.1.2 j).2)
  have hxOf : ∀ j : I, Measurable fun q : (α k × ((j : {j : I // j ≠ k}) → α j.1 × E)) × β ↦
      if h : j = k then h ▸ q.1.1 else (q.1.2 ⟨j, h⟩).1 := fun j ↦ by
    by_cases h : j = k
    · subst h; simp only [↓reduceDIte]; fun_prop
    · simp only [h, ↓reduceDIte]; fun_prop
  have hΦ : Measurable Φ := (hxOf i).prodMk (measurable_snd.prodMk
    ((measurable_pi_iff.mpr fun j ↦ (hg j).comp (hxOf j)).prodMk (by fun_prop)))
  have hcomp : Φ ∘ (fun ω ↦ ((X k ω, rest ω), B ω)) =
      fun ω ↦ (X i ω, B ω, (fun j ↦ g j (X j ω)), (fun j : {j : I // j ≠ k} ↦ R j.1 ω)) := by
    refine funext fun ω ↦ Prod.ext ?_ (Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) rfl))
    · dsimp only [Function.comp_apply, Φ]
      by_cases hi : i = k
      · subst hi; simp
      · simp [hi, rest]
    · dsimp only [Function.comp_apply, Φ]
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj, rest]
  rw [← hcomp]; exact hN_B.comp measurable_id hΦ

/-- Linear noise lemma with auxiliary observation `B` under conditional independence of each
noisy summand `G k + R k` from `(T, B, G, R_{-k})`. -/
theorem lm_linear_with_aux_of_indep {Ω I τ β E : Type*} [Fintype I]
    [MeasurableSpace Ω] [MeasurableSpace τ] [MeasurableSpace β]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableNeg E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → τ} {B : Ω → β} {G R : I → Ω → E}
    (hT : Measurable T) (hB : Measurable B)
    (hG : ∀ j, Measurable (G j)) (hR : ∀ j, Measurable (R j))
    (hind : ∀ k : I, (fun ω ↦ G k ω + R k ω) ⟂ᵢ[P]
      (fun ω ↦ (T ω, B ω, (fun j ↦ G j ω), (fun j : {j : I // j ≠ k} ↦ R j.1 ω)))) :
    mutualInfoRV T (fun ω ↦ (B ω, fun j ↦ G j ω + R j ω, ∑ j, R j ω)) P =
      mutualInfoRV T (fun ω ↦ (B ω, ∑ j, G j ω)) P := by
  let n := Fintype.card I; let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let G' : Fin n → Ω → E := fun k ω ↦ G (e k) ω; let R' : Fin n → Ω → E := fun k ω ↦ R (e k) ω
  have hind' : ∀ k : Fin n, (fun ω ↦ G' k ω + R' k ω) ⟂ᵢ[P]
      (fun ω ↦ (T ω, B ω, (fun j ↦ G' j ω), (fun j : {j : Fin n // j ≠ k} ↦ R' j.1 ω))) := by
    intro k
    let ψk : τ × β × (I → E) × ({j : I // j ≠ e k} → E) →
        τ × β × (Fin n → E) × ({j : Fin n // j ≠ k} → E) := fun p ↦
      (p.1, p.2.1, fun j ↦ p.2.2.1 (e j),
        fun j : {j : Fin n // j ≠ k} ↦ p.2.2.2 ⟨e j.1, fun h ↦ j.2 (e.injective h)⟩)
    have hψk : Measurable ψk := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (e j)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply
          (⟨e j.1, fun h ↦ j.2 (e.injective h)⟩ : {j : I // j ≠ e k})).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    exact (hind (e k)).comp measurable_id hψk
  have hfin := lm_linear_fin_with_aux hT hB (fun k ↦ hG (e k)) (fun k ↦ hR (e k)) hind'
  let eFun : (Fin n → E) ≃ᵐ (I → E) :=
    { toEquiv :=
        { toFun := fun v j ↦ v (e.symm j), invFun := fun w k ↦ w (e k)
          left_inv := fun v ↦ by ext k; simp, right_inv := fun w ↦ by ext j; simp }
      measurable_toFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e.symm j)
      measurable_invFun := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k) }
  let eqv : (β × ((Fin n → E) × E)) ≃ᵐ (β × ((I → E) × E)) :=
    (MeasurableEquiv.refl β).prodCongr (eFun.prodCongr (MeasurableEquiv.refl E))
  have heqv : (eqv ∘ fun ω ↦ (B ω, fun k ↦ G' k ω + R' k ω, ∑ k, R' k ω)) =
      fun ω ↦ (B ω, fun j ↦ G j ω + R j ω, ∑ j, R j ω) :=
    funext fun ω ↦ Prod.ext rfl (Prod.ext (funext fun j ↦ by
      change (eFun fun k ↦ G' k ω + R' k ω) j = G j ω + R j ω
      simp [eFun, G', R']) (e.sum_comp fun j ↦ R j ω))
  have hsumG : (fun ω ↦ (B ω, ∑ k : Fin n, G' k ω)) = fun ω ↦ (B ω, ∑ j : I, G j ω) :=
    funext fun ω ↦ Prod.ext rfl (e.sum_comp fun j ↦ G j ω)
  have hmeas_obs' : Measurable fun ω ↦ (B ω, fun k ↦ G' k ω + R' k ω, ∑ k, R' k ω) :=
    hB.prodMk ((measurable_pi_iff.mpr fun k ↦ (hG (e k)).add (hR (e k))).prodMk
      (Finset.measurable_sum Finset.univ fun k _ ↦ hR (e k)))
  rw [← heqv, mutualInfoRV_comp_equiv_right hT.aemeasurable hmeas_obs'.aemeasurable eqv, hfin,
    hsumG]

/-- **Linear noise lemma with independent auxiliary variable `B`**: extends `lm_linear` by
including an observation `B` independent of `(X, R)`. -/
theorem lm_linear_with_aux {Ω I β E : Type*} [Fintype I] [MeasurableSpace Ω]
    {α : I → Type*} [∀ j, MeasurableSpace (α j)] [MeasurableSpace β]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableNeg E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ j : I, Ω → α j} {R : I → Ω → E} {g : ∀ j : I, α j → E} {B : Ω → β}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : ∀ j, Measurable (g j))
    (hB : Measurable B)
    (hind_pair : iIndepFun (fun j ω ↦ (X j ω, R j ω)) P)
    (hind_B : B ⟂ᵢ[P] (fun ω ↦ fun j : I ↦ (X j ω, R j ω)))
    (hzero : ∀ j, mutualInfoRV (X j) (fun ω ↦ g j (X j ω) + R j ω) P = 0)
    (i : I) :
    mutualInfoRV (X i) (fun ω ↦ (B ω, fun j ↦ g j (X j ω) + R j ω, ∑ j, R j ω)) P =
      mutualInfoRV (X i) (fun ω ↦ (B ω, ∑ j, g j (X j ω))) P :=
  lm_linear_with_aux_of_indep (hX i) hB (fun j ↦ (hg j).comp (hX j)) hR
    (indepFun_noisy_of_pair_aux hX hR hg hB hind_pair hind_B hzero i)

/-- Multi-component linear noise lemma under component-wise conditional independence. -/
theorem lm_linear_components_of_indep {Ω I κ τ β E : Type*}
    [Fintype I] [Finite κ] [DecidableEq κ]
    [MeasurableSpace Ω] [MeasurableSpace τ] [MeasurableSpace β]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableNeg E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (compOf : I → κ) {T : Ω → τ} {B : Ω → β} {G R : I → Ω → E}
    (hT : Measurable T) (hB : Measurable B)
    (hG : ∀ j, Measurable (G j)) (hR : ∀ j, Measurable (R j))
    (hind : ∀ k : I, (fun ω ↦ G k ω + R k ω) ⟂ᵢ[P]
      (fun ω ↦ (T ω, B ω, (fun j ↦ G j ω), (fun j : {j : I // j ≠ k} ↦ R j.1 ω)))) :
    mutualInfoRV T (fun ω ↦ (B ω, fun j ↦ G j ω + R j ω,
        fun C : κ ↦ ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), R j ω)) P =
      mutualInfoRV T (fun ω ↦ (B ω,
        fun C : κ ↦ ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), G j ω)) P := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let obsAt : Finset κ → Ω → β × (I → E) × (κ → E) := fun s ω ↦
    (B ω, fun j ↦ if compOf j ∈ s then 0 else G j ω + R j ω,
      fun C ↦ if C ∈ s then
        ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), G j ω
      else ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), R j ω)
  have hmeas_obsAt : ∀ s : Finset κ, Measurable (obsAt s) := fun s ↦
    hB.prodMk ((measurable_pi_iff.mpr fun j ↦ by
        by_cases h : compOf j ∈ s <;> simp only [h, ↓reduceIte] <;> fun_prop).prodMk
      (measurable_pi_iff.mpr fun C ↦ by
        by_cases h : C ∈ s <;> simp only [h, ↓reduceIte] <;>
          exact Finset.measurable_sum _ fun j _ ↦ by fun_prop))
  have hstep : ∀ s : Finset κ, mutualInfoRV T (obsAt s) P = mutualInfoRV T (obsAt ∅) P := by
    intro s; induction s using Finset.induction_on with
    | empty => rfl
    | @insert Ck s hCk ih =>
      let Ik := {j : I // compOf j = Ck}; let s' := insert Ck s
      let Bk : Ω → β × (I → E) × (κ → E) := fun ω ↦
        (B ω, fun j ↦ if compOf j ∈ s' then 0 else G j ω + R j ω,
          fun C ↦ if C = Ck then 0 else if C ∈ s then
            ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), G j ω
          else ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), R j ω)
      have hBk : Measurable Bk :=
        hB.prodMk ((measurable_pi_iff.mpr fun j ↦ by
            by_cases h : compOf j ∈ s' <;> simp only [h, ↓reduceIte] <;> fun_prop).prodMk
          (measurable_pi_iff.mpr fun C ↦ by
            by_cases hc : C = Ck <;> [skip; by_cases hs : C ∈ s] <;>
              simp only [*, ↓reduceIte]
            · exact measurable_const
            · exact Finset.measurable_sum _ fun j _ ↦ by fun_prop
            · exact Finset.measurable_sum _ fun j _ ↦ by fun_prop))
      let Gk : Ik → Ω → E := fun j ω ↦ G j.1 ω
      let Rk : Ik → Ω → E := fun j ω ↦ R j.1 ω
      have hcomp_sum : ∀ (F : I → Ω → E) (ω : Ω),
          ∑ j : Ik, F j.1 ω = ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = Ck), F j ω :=
        fun F ω ↦ (Finset.sum_subtype _ (fun _ ↦ by simp) (fun j ↦ F j ω)).symm
      have hind_k : ∀ j₀ : Ik, (fun ω ↦ Gk j₀ ω + Rk j₀ ω) ⟂ᵢ[P]
          (fun ω ↦ (T ω, Bk ω, (fun j ↦ Gk j ω),
            (fun j : {j : Ik // j ≠ j₀} ↦ Rk j.1 ω))) := by
        intro j₀
        let rOf : τ × β × (I → E) × ({j : I // j ≠ j₀.1} → E) → I → E :=
          fun p j ↦ if h : j = j₀.1 then 0 else p.2.2.2 ⟨j, h⟩
        have hrOf : ∀ j : I, Measurable fun p ↦ rOf p j := fun j ↦ by
          by_cases h : j = j₀.1 <;> simp only [rOf, h, ↓reduceDIte] <;> fun_prop
        let ψ : τ × β × (I → E) × ({j : I // j ≠ j₀.1} → E) →
            τ × (β × (I → E) × (κ → E)) × (Ik → E) × ({j : Ik // j ≠ j₀} → E) := fun p ↦
          (p.1, (p.2.1, fun j ↦ if compOf j ∈ s' then 0 else p.2.2.1 j + rOf p j,
            fun C ↦ if C = Ck then 0 else if C ∈ s then
              ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), p.2.2.1 j
            else ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), rOf p j),
            fun j ↦ p.2.2.1 j.1, fun j ↦ p.2.2.2 ⟨j.1.1, fun h ↦ j.2 (Subtype.ext h)⟩)
        have hψ : Measurable ψ := measurable_fst.prodMk
          (((measurable_fst.comp measurable_snd).prodMk
            ((measurable_pi_iff.mpr fun j ↦ by
                by_cases h : compOf j ∈ s' <;> simp only [h, ↓reduceIte]
                · exact measurable_const
                · exact ((measurable_pi_apply j).comp
                    (measurable_fst.comp (measurable_snd.comp measurable_snd))).add (hrOf j)).prodMk
              (measurable_pi_iff.mpr fun C ↦ by
                by_cases hc : C = Ck <;> [skip; by_cases hs : C ∈ s] <;>
                  simp only [*, ↓reduceIte]
                · exact measurable_const
                · exact Finset.measurable_sum _ fun j _ ↦ by fun_prop
                · exact Finset.measurable_sum _ fun j _ ↦ hrOf j))).prodMk (by fun_prop))
        have hcomp : ψ ∘ (fun ω ↦ (T ω, B ω, (fun j ↦ G j ω),
            (fun j : {j : I // j ≠ j₀.1} ↦ R j.1 ω))) =
            fun ω ↦ (T ω, Bk ω, (fun j ↦ Gk j ω),
              (fun j : {j : Ik // j ≠ j₀} ↦ Rk j.1 ω)) := by
          refine funext fun ω ↦ Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_))
            (Prod.ext rfl rfl))
          · ext j; dsimp only [Function.comp_apply, ψ, Bk, rOf]
            by_cases h : compOf j ∈ s'
            · simp [h]
            · have hne : j ≠ j₀.1 := fun heq ↦ h (by
                rw [heq, j₀.2]; exact Finset.mem_insert_self _ _)
              simp [h, hne]
          · ext C; dsimp only [Function.comp_apply, ψ, Bk]
            by_cases hc : C = Ck
            · simp [hc]
            · by_cases hs : C ∈ s
              · simp [hc, hs]
              · simp only [hc, hs, ↓reduceIte]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hne : j ≠ j₀.1 := fun heq ↦ hc (by
                  rw [← (Finset.mem_filter.mp hj).2, heq, j₀.2])
                simp [rOf, hne]
        rw [← hcomp]; exact (hind j₀.1).comp measurable_id hψ
      have hlin := lm_linear_with_aux_of_indep (G := Gk) (R := Rk) hT hBk
        (fun j ↦ hG j.1) (fun j ↦ hR j.1) hind_k
      have hmeas_l : Measurable fun ω ↦ (Bk ω, fun j : Ik ↦ Gk j ω + Rk j ω, ∑ j : Ik, Rk j ω) :=
        hBk.prodMk ((measurable_pi_iff.mpr fun (j : Ik) ↦ (hG j.1).add (hR j.1)).prodMk
          (Finset.measurable_sum Finset.univ fun (j : Ik) _ ↦ hR j.1))
      have hmeas_r : Measurable fun ω ↦ (Bk ω, ∑ j : Ik, Gk j ω) :=
        hBk.prodMk (Finset.measurable_sum Finset.univ fun (j : Ik) _ ↦ hG j.1)
      let fL : β × (I → E) × (κ → E) → (β × (I → E) × (κ → E)) × ((Ik → E) × E) := fun p ↦
        ((p.1, fun j ↦ if compOf j ∈ s' then 0 else p.2.1 j,
          fun C ↦ if C = Ck then 0 else p.2.2 C), (fun j ↦ p.2.1 j.1, p.2.2 Ck))
      let gL : (β × (I → E) × (κ → E)) × ((Ik → E) × E) → β × (I → E) × (κ → E) := fun q ↦
        (q.1.1, fun j ↦ if h : compOf j = Ck then q.2.1 ⟨j, h⟩ else q.1.2.1 j,
          fun C ↦ if C = Ck then q.2.2 else q.1.2.2 C)
      have hfL : Measurable fL :=
        (measurable_fst.prodMk ((measurable_pi_iff.mpr fun j ↦ by
            by_cases h : compOf j ∈ s' <;> simp only [h, ↓reduceIte] <;> fun_prop).prodMk
          (measurable_pi_iff.mpr fun C ↦ by
            by_cases h : C = Ck <;> simp only [h, ↓reduceIte] <;> fun_prop))).prodMk (by fun_prop)
      have hgL : Measurable gL :=
        (measurable_fst.comp measurable_fst).prodMk ((measurable_pi_iff.mpr fun j ↦ by
            by_cases h : compOf j = Ck <;> simp only [h, ↓reduceDIte] <;> fun_prop).prodMk
          (measurable_pi_iff.mpr fun C ↦ by
            by_cases h : C = Ck <;> simp only [h, ↓reduceIte] <;> fun_prop))
      have heq_left : mutualInfoRV T (obsAt s) P =
          mutualInfoRV T (fun ω ↦ (Bk ω, fun j : Ik ↦ Gk j ω + Rk j ω, ∑ j : Ik, Rk j ω)) P := by
        refine mutualInfoRV_eq_of_ae_factors hT.aemeasurable hmeas_l.aemeasurable
          (hmeas_obsAt s).aemeasurable hgL hfL ?_ ?_
        · refine Filter.Eventually.of_forall fun ω ↦ Prod.ext rfl (Prod.ext ?_ ?_)
          · ext j; dsimp only [Function.comp_apply, gL, Bk, obsAt]
            by_cases h : compOf j = Ck
            · subst h; simp [Gk, Rk, hCk]
            · simp [h, s', Finset.mem_insert]
          · ext C; dsimp only [Function.comp_apply, gL, Bk, obsAt]
            by_cases h : C = Ck
            · subst h; simp only [↓reduceIte, hCk]; exact (hcomp_sum R ω).symm
            · simp [h]
        · refine Filter.Eventually.of_forall fun ω ↦ Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
          · ext j; dsimp only [Function.comp_apply, fL, obsAt, Bk, s']
            by_cases hj : compOf j = Ck
            · simp [hj]
            · by_cases hjs : compOf j ∈ s <;> simp [hj, hjs]
          · ext C; simp [fL, obsAt, Bk]
          · refine Prod.ext (by ext j; simp [fL, obsAt, Gk, Rk, j.2, hCk]) ?_
            dsimp only [Function.comp_apply, fL, obsAt]; simp only [hCk, ↓reduceIte]
            exact hcomp_sum R ω
      let fR : β × (I → E) × (κ → E) → (β × (I → E) × (κ → E)) × E := fun p ↦
        ((p.1, p.2.1, fun C ↦ if C = Ck then 0 else p.2.2 C), p.2.2 Ck)
      let gR : (β × (I → E) × (κ → E)) × E → β × (I → E) × (κ → E) := fun q ↦
        (q.1.1, q.1.2.1, fun C ↦ if C = Ck then q.2 else q.1.2.2 C)
      have hfR : Measurable fR :=
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (measurable_pi_iff.mpr fun C ↦ by
            by_cases h : C = Ck <;> simp only [h, ↓reduceIte] <;> fun_prop))).prodMk (by fun_prop)
      have hgR : Measurable gR :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_pi_iff.mpr fun C ↦ by
              by_cases h : C = Ck <;> simp only [h, ↓reduceIte] <;> fun_prop))
      have heq_right : mutualInfoRV T (obsAt (insert Ck s)) P =
          mutualInfoRV T (fun ω ↦ (Bk ω, ∑ j : Ik, Gk j ω)) P := by
        refine mutualInfoRV_eq_of_ae_factors hT.aemeasurable hmeas_r.aemeasurable
          (hmeas_obsAt (insert Ck s)).aemeasurable hgR hfR ?_ ?_
        · refine Filter.Eventually.of_forall fun ω ↦ Prod.ext rfl (Prod.ext rfl ?_)
          · ext C; dsimp only [Function.comp_apply, gR, Bk, obsAt, s']
            by_cases h : C = Ck
            · subst h; simp only [Finset.mem_insert_self, ↓reduceIte]; exact (hcomp_sum G ω).symm
            · simp [h, Finset.mem_insert]
        · refine Filter.Eventually.of_forall fun ω ↦ Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
          · ext C; dsimp only [Function.comp_apply, fR, obsAt, Bk, s']
            by_cases hc : C = Ck <;> simp [hc, Finset.mem_insert]
          · dsimp only [Function.comp_apply, fR, obsAt, s']
            simp only [Finset.mem_insert_self, ↓reduceIte]; exact hcomp_sum G ω
      rw [heq_right, ← hlin, ← heq_left, ih]
  have hmeas_fin : Measurable fun ω ↦ (B ω,
      fun C : κ ↦ ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), G j ω) :=
    hB.prodMk (measurable_pi_iff.mpr fun C ↦ Finset.measurable_sum _ fun j _ ↦ hG j)
  have hm : mutualInfoRV T (obsAt Finset.univ) P =
      mutualInfoRV T (fun ω ↦ (B ω,
        fun C : κ ↦ ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), G j ω)) P :=
    mutualInfoRV_eq_of_ae_factors hT.aemeasurable hmeas_fin.aemeasurable
      (hmeas_obsAt Finset.univ).aemeasurable
      (g₁ := fun p ↦ (p.1, fun _ ↦ 0, p.2)) (g₂ := fun q ↦ (q.1, q.2.2))
      (measurable_fst.prodMk ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk
        measurable_snd)) (by fun_prop)
      (Filter.Eventually.of_forall fun ω ↦ by simp [obsAt])
      (Filter.Eventually.of_forall fun ω ↦ Prod.ext rfl (funext fun C ↦ by simp [obsAt]))
  exact ((hstep Finset.univ).symm.trans hm)

/-- **Multi-component linear noise lemma** (`pf.thm_pas2`): generalizes `lm_linear` across a
component partition `compOf : I → κ` with independent auxiliary observation `B`. -/
theorem lm_linear_components {Ω I κ β E : Type*} [Fintype I] [Finite κ] [DecidableEq κ]
    [MeasurableSpace Ω] {α : I → Type*} [∀ j, MeasurableSpace (α j)] [MeasurableSpace β]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableNeg E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (compOf : I → κ) {X : ∀ j : I, Ω → α j} {R : I → Ω → E} {g : ∀ j : I, α j → E} {B : Ω → β}
    (hX : ∀ j, Measurable (X j)) (hR : ∀ j, Measurable (R j)) (hg : ∀ j, Measurable (g j))
    (hB : Measurable B)
    (hind_pair : iIndepFun (fun j ω ↦ (X j ω, R j ω)) P)
    (hind_B : B ⟂ᵢ[P] (fun ω ↦ fun j : I ↦ (X j ω, R j ω)))
    (hzero : ∀ j, mutualInfoRV (X j) (fun ω ↦ g j (X j ω) + R j ω) P = 0)
    (i : I) :
    mutualInfoRV (X i) (fun ω ↦ (B ω, fun j ↦ g j (X j ω) + R j ω,
        fun C : κ ↦ ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), R j ω)) P =
      mutualInfoRV (X i) (fun ω ↦ (B ω,
        fun C : κ ↦ ∑ j ∈ Finset.univ.filter (fun j : I ↦ compOf j = C), g j (X j ω))) P :=
  lm_linear_components_of_indep compOf (hX i) hB (fun j ↦ (hg j).comp (hX j)) hR
    (indepFun_noisy_of_pair_aux hX hR hg hB hind_pair hind_B hzero i)

private abbrev MidB (V D E : Type*) (honest : Finset V) (tMax : ℕ) : Type _ :=
  ({j : V // j ∉ honest} → D) × (Fin (tMax + 1) → V → E) ×
    (Fin (tMax + 1) → {j : V // j ∉ honest} → E) × (Fin tMax → {j : V // j ∈ honest} → E)

private def midBOf {V D E : Type*} (honest : Finset V) (tMax : ℕ) [Sub E]
    (X : V → D) (W gradVal : ℕ → V → E) : MidB V D E honest tMax :=
  (fun j ↦ X j.1, fun t j ↦ W t.1 j, fun t j ↦ gradVal t.1 j.1,
   fun t j ↦ gradVal (t.1 + 1) j.1 - gradVal t.1 j.1)

private lemma measurable_midBOf {Ω V D E : Type*} (honest : Finset V) (tMax : ℕ)
    [Sub E] [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E] [MeasurableSub₂ E]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) :
    Measurable fun ω ↦ midBOf honest tMax (X ω) (W ω) (gradVal ω) := by
  dsimp only [midBOf]; fun_prop

private lemma sum_diff_add_zero {E : Type*} [AddCommGroup E] {tMax : ℕ}
    (f : ℕ → E) (t : Fin (tMax + 1)) :
    f 0 + ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < t.1),
      (f (τ.1 + 1) - f τ.1) = f t.1 := by
  have hrec : ∀ n ≤ tMax, f 0 + ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < n),
      (f (τ.1 + 1) - f τ.1) = f n := by
    intro n hn; induction n with
    | zero => simp
    | succ n ih =>
      let τ₀ : Fin tMax := ⟨n, hn⟩
      have hfilt : Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < n + 1) =
          insert τ₀ (Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < n)) := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, τ₀]; omega
      rw [hfilt, Finset.sum_insert (by simp [τ₀]), add_comm (f (n + 1) - f n), ← add_assoc,
        ih (Nat.le_of_lt hn), add_sub_cancel]
  exact hrec t.1 (Nat.le_of_lt_succ t.isLt)

private lemma mutualInfoRV_dflInterObs_eq_mid {Ω V D E τ : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSpace τ] [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {Z : Ω → ℕ → V → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z)
    {T : Ω → τ} (hT : Measurable T) :
    mutualInfoRV T (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω) (Z ω)) P =
      mutualInfoRV T (fun ω ↦
        ((midBOf honest tMax (X ω) (W ω) (gradVal ω),
          fun e : {e : G.Dart // e ∈ honestEdges G honest} ↦
            Z ω 0 e.1.fst e.1.snd - Z ω 0 e.1.snd e.1.fst,
          fun j : {j : V // j ∈ honest} ↦ gradVal ω 0 j.1 +
            ∑ k ∈ honestNeighbors G honest j.1, edgeSign j.1 k • Z ω 0 j.1 k),
         fun e : {e : G.Dart // e ∈ corruptEdges G honest} ↦ Z ω 0 e.1.fst e.1.snd)) P := by
  let mid : Ω → (MidB V D E honest tMax × ({e : G.Dart // e ∈ honestEdges G honest} → E) ×
      ({j : V // j ∈ honest} → E)) × ({e : G.Dart // e ∈ corruptEdges G honest} → E) :=
    fun ω ↦ ((midBOf honest tMax (X ω) (W ω) (gradVal ω),
      fun e ↦ Z ω 0 e.1.fst e.1.snd - Z ω 0 e.1.snd e.1.fst,
      fun j ↦ gradVal ω 0 j.1 +
        ∑ k ∈ honestNeighbors G honest j.1, edgeSign j.1 k • Z ω 0 j.1 k),
      fun e ↦ Z ω 0 e.1.fst e.1.snd)
  have hmid : Measurable mid := ((measurable_midBOf honest tMax hX hW hg).prodMk
    ((measurable_pi_iff.mpr fun e ↦ by fun_prop).prodMk
      (measurable_pi_iff.mpr fun j ↦ by fun_prop))).prodMk
    (measurable_pi_iff.mpr fun e ↦ by fun_prop)
  let fInter : DflInterObsSpace G D E honest tMax →
      (MidB V D E honest tMax × ({e : G.Dart // e ∈ honestEdges G honest} → E) ×
        ({j : V // j ∈ honest} → E)) × ({e : G.Dart // e ∈ corruptEdges G honest} → E) :=
    fun d ↦ (((d.1, d.2.2.1, d.2.2.2.1,
      fun t j ↦ d.2.2.2.2.2 t.succ j - d.2.2.2.2.2 t.castSucc j),
      d.2.2.2.2.1, fun j ↦ d.2.2.2.2.2 0 j), d.2.1)
  let gInter : (MidB V D E honest tMax × ({e : G.Dart // e ∈ honestEdges G honest} → E) ×
      ({j : V // j ∈ honest} → E)) × ({e : G.Dart // e ∈ corruptEdges G honest} → E) →
      DflInterObsSpace G D E honest tMax := fun q ↦
    (q.1.1.1, q.2, q.1.1.2.1, q.1.1.2.2.1, q.1.2.1, fun t j ↦ q.1.2.2 j +
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < t.1), q.1.1.2.2.2 τ j)
  have hgInter : Measurable gInter :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
            (measurable_fst.comp measurable_fst)))).prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
              (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
                ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp
                  measurable_fst))).add (Finset.measurable_sum _ fun τ _ ↦
                    (measurable_pi_apply j).comp ((measurable_pi_apply τ).comp
                      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
                        (measurable_fst.comp measurable_fst)))))))))))
  have hgnoisy : Measurable fun d : DflInterObsSpace G D E honest tMax ↦ d.2.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))
  have hfInter : Measurable fInter :=
    ((measurable_fst.prodMk ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_pi_iff.mpr fun (t : Fin tMax) ↦ measurable_pi_iff.mpr fun j ↦
          ((measurable_pi_apply j).comp ((measurable_pi_apply t.succ).comp hgnoisy)).sub
            ((measurable_pi_apply j).comp
              ((measurable_pi_apply t.castSucc).comp hgnoisy)))))).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd)))).prodMk
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).comp
          ((measurable_pi_apply (0 : Fin (tMax + 1))).comp hgnoisy)))).prodMk
      (measurable_fst.comp measurable_snd)
  refine mutualInfoRV_eq_of_ae_factors hT.aemeasurable hmid.aemeasurable
    (Measurable.dflInterObs hX hW hg hZ).aemeasurable hgInter hfInter ?_ ?_
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [Function.comp_apply, gInter, mid, midBOf]; rw [dflInterObs_def]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
    ext t j; dsimp only; rw [add_right_comm, sum_diff_add_zero (fun s ↦ gradVal ω s j.1) t]
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [Function.comp_apply, fInter, mid, midBOf]; rw [dflInterObs_def]
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
      (Prod.ext rfl (by ext j; rfl))) rfl
    ext t j; dsimp only; abel

private lemma sum_honest_subtype_eq {V E : Type*} [DecidableEq V] [AddCommMonoid E]
    (G : SimpleGraph V) (honest : Finset V) [DecidableEq (HonestComponent G honest)]
    (F : {j : V // j ∈ honest} → E) (C : HonestComponent G honest) :
    ∑ j ∈ Finset.univ.filter (fun j : {j : V // j ∈ honest} ↦
        (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩ = C), F j =
      ∑ j ∈ honestComponentNodes G honest C, if hj : j ∈ honest then F ⟨j, hj⟩ else 0 :=
  Finset.sum_nbij Subtype.val
    (fun j hj ↦ (mem_honestComponentNodes G honest C).mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ let ⟨h1, h2⟩ := (mem_honestComponentNodes G honest C).mp hj
      ⟨⟨j, h1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩), rfl⟩)
    (fun j _ ↦ by simp [j.2])

private lemma mutualInfoRV_compSum_eq_dflLowerObs {Ω V D E τ : Type*} [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) [DecidableEq (HonestComponent G honest)] (tMax : ℕ)
    [AddCommGroup E] [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSpace τ] [MeasurableAdd₂ E] [MeasurableSub₂ E] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal)
    {T : Ω → τ} (hT : Measurable T) :
    let compOf : {j : V // j ∈ honest} → HonestComponent G honest := fun j ↦
      (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩
    mutualInfoRV T (fun ω ↦ (midBOf honest tMax (X ω) (W ω) (gradVal ω),
        fun C : HonestComponent G honest ↦
          ∑ j ∈ Finset.univ.filter (fun j : {j : V // j ∈ honest} ↦ compOf j = C),
            gradVal ω 0 j.1)) P =
      mutualInfoRV T (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P := by
  intro compOf
  let fLow : (MidB V D E honest tMax × (HonestComponent G honest → E)) →
      DflLowerObsSpace G D E honest tMax := fun q ↦
    (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, fun t C ↦ q.2 C +
      ∑ j ∈ honestComponentNodes G honest C,
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < t.1),
          if hj : j ∈ honest then q.1.2.2.2 τ ⟨j, hj⟩ else 0)
  let gLow : DflLowerObsSpace G D E honest tMax →
      (MidB V D E honest tMax × (HonestComponent G honest → E)) :=
    fun d ↦ ((d.1, d.2.1, d.2.2.1, d.2.2.2.1), fun C ↦ d.2.2.2.2 0 C)
  have hfLow : Measurable fLow :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp (measurable_snd.comp
      measurable_fst)).prodMk ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      measurable_fst))).prodMk ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_fst))).prodMk (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun C ↦
        ((measurable_pi_apply C).comp measurable_snd).add (Finset.measurable_sum _ fun j _ ↦
          Finset.measurable_sum _ fun τ _ ↦ by
            by_cases hj : j ∈ honest <;> simp only [hj, ↓reduceDIte] <;> fun_prop)))))
  have hgLow : Measurable gLow :=
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).prodMk
      (measurable_pi_iff.mpr fun C ↦ (measurable_pi_apply C).comp
        ((measurable_pi_apply (0 : Fin (tMax + 1))).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hmeas_sumG0 : Measurable fun ω ↦ (midBOf honest tMax (X ω) (W ω) (gradVal ω),
      fun C : HonestComponent G honest ↦
        ∑ j ∈ Finset.univ.filter (fun j : {j : V // j ∈ honest} ↦ compOf j = C),
          gradVal ω 0 j.1) :=
    (measurable_midBOf honest tMax hX hW hg).prodMk
      (measurable_pi_iff.mpr fun (C : HonestComponent G honest) ↦
        Finset.measurable_sum _ fun j _ ↦ by fun_prop)
  refine (mutualInfoRV_eq_of_ae_factors hT.aemeasurable hmeas_sumG0.aemeasurable
    (Measurable.dflLowerObs hX hW hg).aemeasurable hfLow hgLow ?_ ?_).symm
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [Function.comp_apply, fLow, midBOf]; rw [dflLowerObs_def]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    ext t C; dsimp only
    rw [sum_honest_subtype_eq G honest (fun j ↦ gradVal ω 0 j.1) C, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjh := ((mem_honestComponentNodes G honest C).mp hj).1
    simp only [hjh, ↓reduceDIte]; exact (sum_diff_add_zero (fun s ↦ gradVal ω s j) t).symm
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [Function.comp_apply, gLow, midBOf]; rw [dflLowerObs_def]
    refine Prod.ext rfl (funext fun C ↦ ?_); dsimp only [compOf]
    rw [sum_honest_subtype_eq G honest (fun j ↦ gradVal ω 0 j.1) C]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [((mem_honestComponentNodes G honest C).mp hj).1]

/-- **Theorem 1(b) equality (`pf.thm_pas2`)**: when corrupt-edge auxiliary variables are
independent of the rest, excess honest-edge differences carry zero conditional information given
noisy gradients and component noise sums, and each honest node's noisy gradient masks its signal
across components, `I(X_i; O_DFL^inter) = I(X_i; O_lower)`. -/
theorem thm_pas2_lower_eq_of_zero_leakage {Ω V D E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace Ω]
    [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableNeg E] [MeasurableConstSMul ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {Z : Ω → ℕ → V → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z)
    (i : V) :
    let Z0Ec : Ω → {e : G.Dart // e ∈ corruptEdges G honest} → E :=
      fun ω e ↦ Z ω 0 e.1.fst e.1.snd
    let diffZ0Eh : Ω → {e : G.Dart // e ∈ honestEdges G honest} → E :=
      fun ω e ↦ Z ω 0 e.1.fst e.1.snd - Z ω 0 e.1.snd e.1.fst
    let R : Ω → {j : V // j ∈ honest} → E := fun ω j ↦
      ∑ k ∈ honestNeighbors G honest j.1, edgeSign j.1 k • Z ω 0 j.1 k
    let Rsum : Ω → HonestComponent G honest → E := fun ω C ↦
      ∑ j ∈ honestComponentNodes G honest C,
        ∑ k ∈ honestNeighbors G honest j, edgeSign j k • Z ω 0 j k
    let B : Ω → ({j : V // j ∉ honest} → D) × (Fin (tMax + 1) → V → E) ×
        (Fin (tMax + 1) → {j : V // j ∉ honest} → E) ×
        (Fin tMax → {j : V // j ∈ honest} → E) := fun ω ↦
      (fun j ↦ X ω j.1, fun t j ↦ W ω t.1 j, fun t j ↦ gradVal ω t.1 j.1,
       fun t j ↦ gradVal ω (t.1 + 1) j.1 - gradVal ω t.1 j.1)
    let G0 : Ω → {j : V // j ∈ honest} → E := fun ω j ↦ gradVal ω 0 j.1
    Z0Ec ⟂ᵢ[P] (fun ω ↦ (X ω i, B ω, G0 ω, diffZ0Eh ω, R ω)) →
    condMutualInfoRV (fun ω ↦ X ω i) diffZ0Eh
      (fun ω ↦ (B ω, fun j ↦ G0 ω j + R ω j, Rsum ω)) P = 0 →
    (∀ k : {j : V // j ∈ honest}, (fun ω ↦ G0 ω k + R ω k) ⟂ᵢ[P]
      (fun ω ↦ (X ω i, B ω, G0 ω, fun j : {j : {j : V // j ∈ honest} // j ≠ k} ↦ R ω j.1))) →
    mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω) (Z ω)) P =
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P := by
  classical
  intro Z0Ec diffZ0Eh R Rsum B G0 hZ0Ec_ind hdiff_ind hnoise_ind
  have hXi : Measurable fun ω ↦ X ω i := (measurable_pi_apply i).comp hX
  have hB : Measurable B := measurable_midBOf honest tMax hX hW hg
  have hG0 : ∀ j : {j : V // j ∈ honest}, Measurable (fun ω ↦ G0 ω j) := fun j ↦ by
    dsimp only [G0]; fun_prop
  have hR : ∀ j : {j : V // j ∈ honest}, Measurable (fun ω ↦ R ω j) := fun j ↦
    Finset.measurable_sum _ fun k _ ↦ by fun_prop
  have hZ0Ec : Measurable Z0Ec := measurable_pi_iff.mpr fun e ↦ by dsimp only [Z0Ec]; fun_prop
  have hDiffZ0Eh : Measurable diffZ0Eh := measurable_pi_iff.mpr fun e ↦ by
    dsimp only [diffZ0Eh]; fun_prop
  have hRsum : Measurable Rsum := measurable_pi_iff.mpr fun C ↦
    Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ by fun_prop
  let mid1 : Ω → MidB V D E honest tMax ×
      ({e : G.Dart // e ∈ honestEdges G honest} → E) × ({j : V // j ∈ honest} → E) :=
    fun ω ↦ (B ω, diffZ0Eh ω, fun j ↦ G0 ω j + R ω j)
  have hmid1 : Measurable mid1 := hB.prodMk (hDiffZ0Eh.prodMk
    (measurable_pi_iff.mpr fun j ↦ (hG0 j).add (hR j)))
  have heq1 := mutualInfoRV_dflInterObs_eq_mid (P := P) G honest tMax hX hW hg hZ hXi
  have hind_mid1 : Z0Ec ⟂ᵢ[P] fun ω ↦ (X ω i, mid1 ω) := by
    let ψ : D × MidB V D E honest tMax × ({j : V // j ∈ honest} → E) ×
          ({e : G.Dart // e ∈ honestEdges G honest} → E) × ({j : V // j ∈ honest} → E) →
        D × MidB V D E honest tMax × ({e : G.Dart // e ∈ honestEdges G honest} → E) ×
          ({j : V // j ∈ honest} → E) :=
      fun p ↦ (p.1, p.2.1, p.2.2.2.1, fun j ↦ p.2.2.1 j + p.2.2.2.2 j)
    have hψ : Measurable ψ := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_pi_iff.mpr fun j ↦
          ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp
            measurable_snd))).add ((measurable_pi_apply j).comp (measurable_snd.comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
    exact hZ0Ec_ind.comp measurable_id hψ
  have heq2 : mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ (mid1 ω, Z0Ec ω)) P =
      mutualInfoRV (fun ω ↦ X ω i) mid1 P :=
    mutualInfoRV_prod_eq_left_of_indepFun hXi.aemeasurable hmid1.aemeasurable hZ0Ec.aemeasurable
      hind_mid1
  let mid2 : Ω → MidB V D E honest tMax × ({j : V // j ∈ honest} → E) ×
      (HonestComponent G honest → E) := fun ω ↦ (B ω, fun j ↦ G0 ω j + R ω j, Rsum ω)
  have hmid2 : Measurable mid2 :=
    hB.prodMk ((measurable_pi_iff.mpr fun j ↦ (hG0 j).add (hR j)).prodMk hRsum)
  let rsumOfDiff : ({e : G.Dart // e ∈ honestEdges G honest} → E) →
      HonestComponent G honest → E := fun d C ↦
    (1 / 2 : ℝ) • ∑ j ∈ honestComponentNodes G honest C, ∑ k ∈ honestNeighbors G honest j,
      if hk : j ∈ honest ∧ G.Adj j k ∧ k ∈ honest then
        edgeSign j k • d ⟨⟨(j, k), hk.2.1⟩, (mem_honestEdges G honest).mpr ⟨hk.1, hk.2.2⟩⟩
      else 0
  have hrsumOfDiff : Measurable rsumOfDiff :=
    measurable_pi_iff.mpr fun C ↦ (Finset.measurable_sum _ fun j _ ↦
      Finset.measurable_sum _ fun k _ ↦ by
        by_cases hk : j ∈ honest ∧ G.Adj j k ∧ k ∈ honest <;>
          simp only [hk, ↓reduceDIte] <;> fun_prop).const_smul _
  have hrsum_eq : ∀ ω, rsumOfDiff (diffZ0Eh ω) = Rsum ω := fun ω ↦ by
    ext C; dsimp only [rsumOfDiff, diffZ0Eh, Rsum]
    have hsum_if : ∑ j ∈ honestComponentNodes G honest C, ∑ k ∈ honestNeighbors G honest j,
        (if hk : j ∈ honest ∧ G.Adj j k ∧ k ∈ honest then
          edgeSign j k • (Z ω 0 j k - Z ω 0 k j) else 0) =
        ∑ j ∈ honestComponentNodes G honest C, ∑ k ∈ honestNeighbors G honest j,
          edgeSign j k • (Z ω 0 j k - Z ω 0 k j) :=
      Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ by
        simp [((mem_honestComponentNodes G honest C).mp hj).1,
          ((mem_honestNeighbors G honest).mp hk).1, ((mem_honestNeighbors G honest).mp hk).2]
    rw [hsum_if]
    have hsum := sum_noisyLocalGrad_eq G honest C (fun _ ↦ (0 : E)) (Z ω 0)
    simp only [zero_add, Finset.sum_const_zero] at hsum; exact hsum.symm
  let f12 : ({e : G.Dart // e ∈ honestEdges G honest} → E) ×
      (MidB V D E honest tMax × ({j : V // j ∈ honest} → E) ×
        (HonestComponent G honest → E)) →
      MidB V D E honest tMax × ({e : G.Dart // e ∈ honestEdges G honest} → E) ×
        ({j : V // j ∈ honest} → E) := fun q ↦ (q.2.1, q.1, q.2.2.1)
  let f21 : MidB V D E honest tMax × ({e : G.Dart // e ∈ honestEdges G honest} → E) ×
      ({j : V // j ∈ honest} → E) →
      ({e : G.Dart // e ∈ honestEdges G honest} → E) ×
      (MidB V D E honest tMax × ({j : V // j ∈ honest} → E) ×
        (HonestComponent G honest → E)) := fun p ↦ (p.2.1, (p.1, p.2.2, rsumOfDiff p.2.1))
  have hf12 : Measurable f12 :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hf21 : Measurable f21 :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
        (hrsumOfDiff.comp (measurable_fst.comp measurable_snd))))
  have heq3 : mutualInfoRV (fun ω ↦ X ω i) mid1 P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ (diffZ0Eh ω, mid2 ω)) P :=
    mutualInfoRV_eq_of_ae_factors hXi.aemeasurable (hDiffZ0Eh.prodMk hmid2).aemeasurable
      hmid1.aemeasurable hf12 hf21 (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun ω ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (hrsum_eq ω).symm)))
  have heq4 : mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ (diffZ0Eh ω, mid2 ω)) P =
      mutualInfoRV (fun ω ↦ X ω i) mid2 P := by
    rw [mutualInfoRV_prod_right_eq_add hXi.aemeasurable hDiffZ0Eh.aemeasurable hmid2.aemeasurable,
      hdiff_ind, add_zero]
  let compOf : {j : V // j ∈ honest} → HonestComponent G honest := fun j ↦
    (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩
  have heq5 : mutualInfoRV (fun ω ↦ X ω i) mid2 P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ (B ω, fun j ↦ G0 ω j + R ω j,
        fun C : HonestComponent G honest ↦
          ∑ j ∈ Finset.univ.filter (fun j : {j : V // j ∈ honest} ↦ compOf j = C),
            R ω j)) P := by
    refine congrArg (mutualInfoRV (fun ω ↦ X ω i) · P) (funext fun ω ↦ Prod.ext rfl (Prod.ext rfl
      (funext fun C ↦ ?_)))
    dsimp only [mid2, Rsum, compOf]; rw [sum_honest_subtype_eq G honest (R ω) C]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [((mem_honestComponentNodes G honest C).mp hj).1, R]
  have heq6 := lm_linear_components_of_indep compOf hXi hB hG0 hR hnoise_ind
  have heq7 := mutualInfoRV_compSum_eq_dflLowerObs (P := P) G honest tMax hX hW hg hXi
  dsimp only [midBOf] at heq1 heq7
  exact heq1.trans (heq2.trans (heq3.trans (heq4.trans (heq5.trans (heq6.trans heq7)))))

end ZeroLeakageAndComponents

end Papers.arxiv_2407_09324
