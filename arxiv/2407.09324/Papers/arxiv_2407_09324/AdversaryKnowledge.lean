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

public import Papers.arxiv_2407_09324.LinearNoiseLemma
public import Papers.arxiv_2407_09324.Protocol

/-!
# Adversary Knowledge, Proposition 1, and Observation Equivalences

Formalizes Remark 1 (`rm.secChannel`), Proposition 1 (`prop.inter` and Appendix A `pf.prop`),
mutual measurability between `dflObs` and `dflInterObs`, sufficiency of `dflInterObs` for
`dflLowerObs`, and the node-sum conditional-independence factorization lemmas for Theorem 1(a)
from `arXiv:2407.09324v1` (`main.tex`) under standard Lean axioms.

## Source correspondence

* `\label{rm.secChannel}` (`main.tex:346-351`): `reconstructCflWeights`,
  `reconstructCflWeights_eq`, `cflSecChannelObs`, `cflSecChannelToObs`, `cflGradFinalToObs`,
  `mutualInfoRV_cflSecChannelObs_eq`.
* `\label{eq:zt}`, `\label{eq:zdif}` (`main.tex:702-715`): `deltaZ_sub_eq_of_isDflAuxUpdate`,
  `deltaZ_sub_eq_of_pdmm`, `reconstructDflWeights`, `reconstructDflWeights_eq`,
  `reconstructInitAuxDiff`, `reconstructInitAuxDiff_eq`, `deltaZ_eq_sum_sub_add_initDiff_add`.
* `\label{prop.inter}`, `\label{eq.graVh1}` (`main.tex:373-391, 683-717`):
  `noisyLocalGrad_eq`, `recoverNoisyLocalGrad`, `recoverGradDiff`, `sum_noisyLocalGrad_eq`,
  `sum_noisyLocalGrad_eq_lt`, `recoverCompGradSum`, `prop_inter`.
* `\label{eq.miDFLp}`, `\label{pf.thm_pas2}`
  (`main.tex:365-412, 721-736`): `dflObsToInter`, `dflInterToObs`, `dflInterToLower`,
  `auxInitNodeSums`, `auxNodeSumsStep`, `auxInitNodeSums_eq_of_stationary_auxUpdate`,
  `mutualInfoRV_comp_le_of_indepFun_factor`.

## Formalization Notes

* Equation `\label{eq:zdif}` (`main.tex:710-713`) omits `2\rho B_{i|j} w_i^{(t)}` and shifts
  indices; `deltaZ_eq_sum_sub_add_initDiff_add` formalizes the repaired identity, and
  `reconstructInitAuxDiff` recovers `z_{i|j}^{(0)} - z_{j|i}^{(0)}` directly from `t = 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2407_09324

section ObservationSpaces

/-- Codomain type of `cflObs honest tMax`. -/
abbrev CflObsSpace (V D E : Type*) (honest : Finset V) (tMax : ℕ) : Type _ :=
  ({j : V // j ∉ honest} → D) × (Fin (tMax + 1) → V → E) × (Fin (tMax + 1) → V → E)

/-- Codomain type of `cflSecChannelObs honest tMax` (initial weights `w 0` withheld). -/
abbrev CflSecObsSpace (V D E : Type*) (honest : Finset V) (tMax : ℕ) : Type _ :=
  ({j : V // j ∉ honest} → D) × ({j : V // j ∉ honest} → E) ×
    (Fin tMax → V → E) × (Fin (tMax + 1) → V → E)

/-- Codomain type of `dflObs G honest tMax`. -/
abbrev DflObsSpace {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D E : Type*) (honest : Finset V) (tMax : ℕ) : Type _ :=
  ({j : V // j ∉ honest} → D) × ({e : G.Dart // e ∈ corruptEdges G honest} → E) ×
    (Fin (tMax + 1) → G.Dart → E) × ({j : V // j ∉ honest} → E)

/-- Codomain type of `dflInterObs G honest tMax`. -/
abbrev DflInterObsSpace {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D E : Type*) (honest : Finset V) (tMax : ℕ) : Type _ :=
  ({j : V // j ∉ honest} → D) × ({e : G.Dart // e ∈ corruptEdges G honest} → E) ×
    (Fin (tMax + 1) → V → E) × (Fin (tMax + 1) → {j : V // j ∉ honest} → E) ×
    ({e : G.Dart // e ∈ honestEdges G honest} → E) ×
    (Fin (tMax + 1) → {j : V // j ∈ honest} → E)

/-- Codomain type of `dflLowerObs G honest tMax`. -/
abbrev DflLowerObsSpace {V : Type*} (G : SimpleGraph V) (D E : Type*) (honest : Finset V)
    (tMax : ℕ) : Type _ :=
  ({j : V // j ∉ honest} → D) × (Fin (tMax + 1) → V → E) ×
    (Fin (tMax + 1) → {j : V // j ∉ honest} → E) ×
    (Fin tMax → {j : V // j ∈ honest} → E) × (Fin (tMax + 1) → HonestComponent G honest → E)

end ObservationSpaces

section PrivateHelpers

private lemma dite_pos_eq {P : Prop} {d : Decidable P} {α : Sort*} (h : P)
    (f : P → α) (g : ¬P → α) : @dite α P d f g = f h := by
  cases d with | isTrue _ => rfl | isFalse hn => exact absurd h hn

private lemma dite_neg_eq {P : Prop} {d : Decidable P} {α : Sort*} (h : ¬P)
    (f : P → α) (g : ¬P → α) : @dite α P d f g = g h := by
  cases d with | isTrue hp => exact absurd hp h | isFalse _ => rfl

private lemma sub_sum_fin_ge_eq {E : Type*} [AddCommGroup E] (tMax : ℕ) (f : ℕ → E)
    (t : Fin (tMax + 1)) : f tMax -
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ t.1 ≤ τ.1), (f (τ.1 + 1) - f τ.1) = f t.1 := by
  have hstep : ∀ d k, k ≤ tMax → tMax - k = d → f tMax -
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ k ≤ τ.1), (f (τ.1 + 1) - f τ.1) = f k := by
    intro d; induction d with
    | zero =>
      intro k hk hd; rw [show k = tMax by omega]
      rw [Finset.filter_eq_empty_iff.mpr fun τ _ ↦ not_le.mpr τ.isLt, Finset.sum_empty, sub_zero]
    | succ d ih =>
      intro k hk hd; let τ₀ : Fin tMax := ⟨k, by omega⟩
      have hfilt : Finset.univ.filter (fun τ : Fin tMax ↦ k ≤ τ.1) =
          insert τ₀ (Finset.univ.filter (fun τ : Fin tMax ↦ k + 1 ≤ τ.1)) := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, τ₀]; omega
      rw [hfilt, Finset.sum_insert (by simp [τ₀]), add_comm (f (k + 1) - f k), ← sub_sub,
        ih (k + 1) (by omega) (by omega)]; abel
  exact hstep (tMax - t.1) t.1 (Nat.le_of_lt_succ t.isLt) rfl

private lemma sum_fin_lt_eq_sum_range {E : Type*} [AddCommMonoid E] {tMax : ℕ}
    (t : Fin (tMax + 1)) (f : ℕ → E) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin (tMax + 1) ↦ τ.1 < t.1), f τ.1 =
      ∑ τ ∈ Finset.range t.1, f τ :=
  Finset.sum_nbij Fin.val (fun _ hτ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hτ).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩, Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩), rfl⟩)
    (fun _ _ ↦ rfl)

private lemma exists_adj_of_connected_honest_corrupt {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {honest : Finset V} (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest)
    (i : V) : ∃ j : V, G.Adj i j := by
  obtain ⟨h, hh⟩ := hhon
  have hhc : h ≠ c := fun heq ↦ hc (heq ▸ hh)
  obtain ⟨v, hiv⟩ : ∃ v : V, i ≠ v := by
    by_cases hi : i = c
    · exact ⟨h, hi ▸ hhc.symm⟩
    · exact ⟨c, hi⟩
  obtain ⟨p⟩ := hG.preconnected i v
  cases p with | nil => exact absurd rfl hiv | cons hadj _ => exact ⟨_, hadj⟩

private lemma sum_honestNeighbors_comp_eq_product {V E : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (C : HonestComponent G honest)
    [AddCommMonoid E] (F : V → V → E) :
    ∑ j ∈ honestComponentNodes G honest C, ∑ k ∈ honestNeighbors G honest j, F j k =
      ∑ p ∈ (honestComponentNodes G honest C ×ˢ honestComponentNodes G honest C).filter
        (fun p : V × V ↦ G.Adj p.1 p.2), F p.1 p.2 := by
  have hrow : ∀ j ∈ honestComponentNodes G honest C, honestNeighbors G honest j =
      (honestComponentNodes G honest C).filter (fun k ↦ G.Adj j k) := fun j hj ↦ by
    ext k; simp only [mem_honestNeighbors, Finset.mem_filter, mem_honestComponentNodes]
    exact ⟨fun ⟨hadj, hk⟩ ↦ ⟨⟨hk, ((mem_honestComponentNodes G honest C).mp
      (mem_honestComponentNodes_of_adj G honest C hj hadj hk)).2⟩, hadj⟩,
      fun ⟨⟨hk, _⟩, hadj⟩ ↦ ⟨hadj, hk⟩⟩
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hrow j hj, Finset.sum_filter],
    ← Finset.sum_product', Finset.sum_filter]

private lemma measurable_cflObs_w {V D E : Type*} [MeasurableSpace D] [MeasurableSpace E]
    (honest : Finset V) (tMax : ℕ) (t : Fin (tMax + 1)) (j : V) :
    Measurable fun obs : CflObsSpace V D E honest tMax ↦ obs.2.1 t j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd))

private lemma measurable_cflObs_g {V D E : Type*} [MeasurableSpace D] [MeasurableSpace E]
    (honest : Finset V) (tMax : ℕ) (t : Fin (tMax + 1)) (j : V) :
    Measurable fun obs : CflObsSpace V D E honest tMax ↦ obs.2.2 t j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))

private lemma measurable_dflObs_z0 {V D E : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [MeasurableSpace D]
    [MeasurableSpace E] (e : {e : G.Dart // e ∈ corruptEdges G honest}) :
    Measurable fun obs : DflObsSpace G D E honest tMax ↦ obs.2.1 e :=
  (measurable_pi_apply e).comp (measurable_fst.comp measurable_snd)

private lemma measurable_dflObs_dz {V D E : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [MeasurableSpace D]
    [MeasurableSpace E] (τ : Fin (tMax + 1)) (e : G.Dart) :
    Measurable fun obs : DflObsSpace G D E honest tMax ↦ obs.2.2.1 τ e :=
  (measurable_pi_apply e).comp
    ((measurable_pi_apply τ).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))

private lemma measurable_dflInter_w {V D E : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [MeasurableSpace D]
    [MeasurableSpace E] (t : Fin (tMax + 1)) (v : V) :
    Measurable fun obs : DflInterObsSpace G D E honest tMax ↦ obs.2.2.1 t v :=
  (measurable_pi_apply v).comp
    ((measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))

private lemma measurable_dflInter_z0h {V D E : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [MeasurableSpace D]
    [MeasurableSpace E] (e : {e : G.Dart // e ∈ honestEdges G honest}) :
    Measurable fun obs : DflInterObsSpace G D E honest tMax ↦ obs.2.2.2.2.1 e :=
  (measurable_pi_apply e).comp (measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

private lemma measurable_dflInter_noisy {V D E : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [MeasurableSpace D]
    [MeasurableSpace E] (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) :
    Measurable fun obs : DflInterObsSpace G D E honest tMax ↦ obs.2.2.2.2.2 t j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply t).comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

end PrivateHelpers

section Remark1CflSecChannel

/-- Backward reconstruction of all CFL model weights `w t j` (`t ≤ tMax`) from a corrupt final
weight `w_c^(tMax)` and consecutive differences `Δw t j = w (t+1) j - w t j`. -/
def reconstructCflWeights {V E : Type*} [AddCommGroup E] (tMax : ℕ) (wFinalC : E)
    (Δw : Fin tMax → V → E) : Fin (tMax + 1) → V → E :=
  fun t j ↦ wFinalC - ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ t.1 ≤ τ.1), Δw τ j

/-- Definition of `reconstructCflWeights`. -/
theorem reconstructCflWeights_def {V E : Type*} [AddCommGroup E] (tMax : ℕ) :
    reconstructCflWeights (V := V) (E := E) tMax = fun wFinalC Δw t j ↦
      wFinalC - ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ t.1 ≤ τ.1), Δw τ j := by rfl

@[simp] theorem reconstructCflWeights_apply {V E : Type*} [AddCommGroup E] (tMax : ℕ)
    (wFinalC : E) (Δw : Fin tMax → V → E) (t : Fin (tMax + 1)) (j : V) :
    reconstructCflWeights tMax wFinalC Δw t j =
      wFinalC - ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ t.1 ≤ τ.1), Δw τ j := by rfl

/-- Measurability of `reconstructCflWeights` in `(wFinalC, Δw)`. -/
@[fun_prop] theorem measurable_reconstructCflWeights {V E : Type*} [AddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E] (tMax : ℕ) :
    Measurable fun p : E × (Fin tMax → V → E) ↦ reconstructCflWeights tMax p.1 p.2 := by
  simp_rw [reconstructCflWeights_def]
  exact measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ measurable_fst.sub
    (Finset.measurable_sum _ fun τ _ ↦
      (measurable_pi_apply j).comp ((measurable_pi_apply τ).comp measurable_snd))

/-- Backward weight reconstruction from consensus at `tMax` and exact weight differences. -/
theorem reconstructCflWeights_eq_of_diff {V E : Type*} [LinearOrder V] [AddCommGroup E]
    [Module ℝ E] {G : SimpleGraph V} (hG : G.Connected) {tMax : ℕ} {w : ℕ → V → E}
    (hcons : IsConsensusConstraints G (w tMax)) (c : V) :
    reconstructCflWeights tMax (w tMax c) (fun t j ↦ w (t.1 + 1) j - w t.1 j) =
      fun t j ↦ w t.1 j := by
  ext t j
  rw [reconstructCflWeights_apply, (isConsensusConstraints_iff_const hG (w tMax)).mp hcons c j]
  exact sub_sum_fin_ge_eq tMax (fun s ↦ w s j) t

/-- Modified CFL observation where initial weights `w 0 j` are withheld. -/
def cflSecChannelObs {V D E : Type*} (honest : Finset V) (tMax : ℕ) [Sub E]
    (X : V → D) (W gradVal : ℕ → V → E) : CflSecObsSpace V D E honest tMax :=
  (fun j ↦ X j.1, fun j ↦ W tMax j.1, fun t j ↦ W (t.1 + 1) j - W t.1 j, fun t j ↦ gradVal t j)

/-- Definition of `cflSecChannelObs`. -/
theorem cflSecChannelObs_def {V D E : Type*} (honest : Finset V) (tMax : ℕ) [Sub E]
    (X : V → D) (W gradVal : ℕ → V → E) :
    cflSecChannelObs honest tMax X W gradVal =
      (fun j : {j : V // j ∉ honest} ↦ X j.1, fun j : {j : V // j ∉ honest} ↦ W tMax j.1,
        fun (t : Fin tMax) j ↦ W (t.1 + 1) j - W t.1 j,
        fun (t : Fin (tMax + 1)) j ↦ gradVal t j) := by rfl

/-- Measurability of `cflSecChannelObs` on trajectory product spaces. -/
@[fun_prop] theorem measurable_cflSecChannelObs {V D E : Type*} [MeasurableSpace D]
    [MeasurableSpace E] [Sub E] [MeasurableSub₂ E] (honest : Finset V) (tMax : ℕ) :
    Measurable fun p : (V → D) × (ℕ → V → E) × (ℕ → V → E) ↦
      cflSecChannelObs honest tMax p.1 p.2.1 p.2.2 := by
  simp_rw [cflSecChannelObs_def]
  have hW : ∀ s j, Measurable fun p : (V → D) × (ℕ → V → E) × (ℕ → V → E) ↦ p.2.1 s j :=
    fun s j ↦ (measurable_pi_apply j).comp
      ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))
  refine Measurable.prodMk (Measurable.of_eval fun j ↦
    (measurable_pi_apply j.1).comp measurable_fst) (Measurable.prodMk
    (Measurable.of_eval fun j ↦ hW tMax j.1) (Measurable.prodMk
      (Measurable.of_eval fun t ↦ Measurable.of_eval fun j ↦ (hW (t.1 + 1) j).sub (hW t.1 j))
      (Measurable.of_eval fun t ↦ Measurable.of_eval fun j ↦ (measurable_pi_apply j).comp
        ((measurable_pi_apply t.1).comp (measurable_snd.comp measurable_snd)))))

/-- Remark 1 (`rm.secChannel`): under FedAvg, final consensus on connected `G`, and corrupt
`c ∉ honest`, `reconstructCflWeights` recovers all `w t j` (in particular `w 0 j`). -/
theorem reconstructCflWeights_eq {V D E : Type*} [Fintype V] [LinearOrder V] [AddCommGroup E]
    [Module ℝ E] {G : SimpleGraph V} (honest : Finset V) {tMax : ℕ} {μ : ℝ} {grad : V → E → E}
    (X : V → D) (w : ℕ → V → E) (hfed : IsCflFedAvg μ grad w)
    (hcons : IsConsensusConstraints G (w tMax)) (hG : G.Connected) {c : V} (hc : c ∉ honest) :
    reconstructCflWeights tMax
        ((cflSecChannelObs honest tMax X w (fun t j ↦ grad j (w t j))).2.1 ⟨c, hc⟩)
        (fun t _ ↦ -(μ / (Fintype.card V : ℝ)) • ∑ k : V, grad k (w t.1 k)) =
      fun t j ↦ w t.1 j := by
  rw [isCflFedAvg_def] at hfed
  have hdiff : (fun (t : Fin tMax) (_ : V) ↦
      -(μ / (Fintype.card V : ℝ)) • ∑ k : V, grad k (w t.1 k)) =
      fun (t : Fin tMax) j ↦ w (t.1 + 1) j - w t.1 j := by
    ext t j; rw [hfed t.1 j, sub_sub_cancel_left, neg_smul]
  rw [cflSecChannelObs_def, hdiff]; exact reconstructCflWeights_eq_of_diff hG hcons c

/-- Initial weight recovery corollary of Remark 1 (`t = 0`). -/
theorem reconstructCflWeights_zero {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    {G : SimpleGraph V} (hG : G.Connected) {tMax : ℕ} {w : ℕ → V → E}
    (hcons : IsConsensusConstraints G (w tMax)) (c j : V) :
    reconstructCflWeights tMax (w tMax c) (fun t k ↦ w (t.1 + 1) k - w t.1 k) 0 j = w 0 j :=
  congrFun (congrFun (reconstructCflWeights_eq_of_diff hG hcons c) 0) j

/-- Deterministic map extracting `cflSecChannelObs` from `cflObs`. -/
def cflObsToSecChannel {V D E : Type*} (honest : Finset V) (tMax : ℕ) [Sub E]
    (obs : CflObsSpace V D E honest tMax) : CflSecObsSpace V D E honest tMax :=
  (obs.1, fun j ↦ obs.2.1 ⟨tMax, Nat.lt_succ_self tMax⟩ j.1,
    fun t j ↦ obs.2.1 t.succ j - obs.2.1 t.castSucc j, obs.2.2)

/-- Measurability of `cflObsToSecChannel`. -/
@[fun_prop] theorem measurable_cflObsToSecChannel {V D E : Type*} [MeasurableSpace D]
    [MeasurableSpace E] [Sub E] [MeasurableSub₂ E] (honest : Finset V) (tMax : ℕ) :
    Measurable (cflObsToSecChannel (D := D) (E := E) honest tMax) :=
  measurable_fst.prodMk (Measurable.prodMk
    (measurable_pi_iff.mpr fun j ↦
      measurable_cflObs_w honest tMax ⟨tMax, Nat.lt_succ_self tMax⟩ j.1)
    (Measurable.prodMk (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_cflObs_w honest tMax t.succ j).sub
        (measurable_cflObs_w honest tMax t.castSucc j))
      (measurable_snd.comp measurable_snd)))

/-- `cflObsToSecChannel (cflObs ...) = cflSecChannelObs ...`. -/
theorem cflObsToSecChannel_eq {V D E : Type*} (honest : Finset V) (tMax : ℕ) [Sub E]
    (X : V → D) (W gradVal : ℕ → V → E) :
    cflObsToSecChannel honest tMax (cflObs honest tMax X W gradVal) =
      cflSecChannelObs honest tMax X W gradVal := by
  rw [cflObs_def, cflSecChannelObs_def]; rfl

/-- Reconstruction of full `cflObs` from `cflSecChannelObs` when `w 0 j` is withheld. -/
def cflSecChannelToObs {V D E : Type*} [AddCommGroup E] (honest : Finset V) (tMax : ℕ) (c : V)
    (hc : c ∉ honest) (obs : CflSecObsSpace V D E honest tMax) :
    CflObsSpace V D E honest tMax :=
  (obs.1, reconstructCflWeights tMax (obs.2.1 ⟨c, hc⟩) obs.2.2.1, obs.2.2.2)

/-- Measurability of `cflSecChannelToObs`. -/
@[fun_prop] theorem measurable_cflSecChannelToObs {V D E : Type*} [AddCommGroup E]
    [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    (honest : Finset V) (tMax : ℕ) (c : V) (hc : c ∉ honest) :
    Measurable (cflSecChannelToObs (D := D) (E := E) honest tMax c hc) :=
  measurable_fst.prodMk (((measurable_reconstructCflWeights tMax).comp
    (((measurable_pi_apply (⟨c, hc⟩ : {j : V // j ∉ honest})).comp
      (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- `cflSecChannelObs` uniquely determines `cflObs` (`w t j` and `gradVal t j`) under consensus
on connected `G` with corrupt `c`. -/
theorem cflSecChannelToObs_eq {V D E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    {G : SimpleGraph V} (honest : Finset V) (tMax : ℕ) (X : V → D) (W gradVal : ℕ → V → E)
    (hG : G.Connected) (hcons : IsConsensusConstraints G (W tMax)) {c : V} (hc : c ∉ honest) :
    cflSecChannelToObs honest tMax c hc (cflSecChannelObs honest tMax X W gradVal) =
      cflObs honest tMax X W gradVal := by
  rw [cflSecChannelObs_def, cflObs_def]
  exact Prod.ext rfl (Prod.ext (reconstructCflWeights_eq_of_diff hG hcons c) rfl)

/-- Reconstruction of `cflObs` from `(X|_c, w tMax|_c, gradVal)` directly under FedAvg. -/
def cflGradFinalToObs {V D E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (honest : Finset V) (tMax : ℕ) (μ : ℝ) (c : V) (hc : c ∉ honest)
    (obs : ({j : V // j ∉ honest} → D) × ({j : V // j ∉ honest} → E) ×
      (Fin (tMax + 1) → V → E)) : CflObsSpace V D E honest tMax :=
  let Δw : Fin tMax → V → E :=
    fun t _ ↦ -(μ / (Fintype.card V : ℝ)) • ∑ k : V, obs.2.2 t.castSucc k
  (obs.1, reconstructCflWeights tMax (obs.2.1 ⟨c, hc⟩) Δw, obs.2.2)

/-- Measurability of `cflGradFinalToObs`. -/
@[fun_prop] theorem measurable_cflGradFinalToObs {V D E : Type*} [Fintype V] [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableConstSMul ℝ E] (honest : Finset V) (tMax : ℕ) (μ : ℝ) (c : V)
    (hc : c ∉ honest) :
    Measurable (cflGradFinalToObs (D := D) (E := E) honest tMax μ c hc) :=
  measurable_fst.prodMk (((measurable_reconstructCflWeights tMax).comp
    (((measurable_pi_apply (⟨c, hc⟩ : {j : V // j ∉ honest})).comp
      (measurable_fst.comp measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun _ ↦
        (Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).comp
          ((measurable_pi_apply t.castSucc).comp
            (measurable_snd.comp measurable_snd))).const_smul _))).prodMk
    (measurable_snd.comp measurable_snd))

/-- Under FedAvg and consensus on connected `G` with corrupt `c`, `(X|_c, w tMax|_c, grad)`
reconstructs `cflObs`. -/
theorem cflGradFinalToObs_eq {V D E : Type*} [Fintype V] [LinearOrder V] [AddCommGroup E]
    [Module ℝ E] {G : SimpleGraph V} (honest : Finset V) (tMax : ℕ) (μ : ℝ)
    (grad : V → E → E) (X : V → D) (W : ℕ → V → E) (hfed : IsCflFedAvg μ grad W)
    (hcons : IsConsensusConstraints G (W tMax)) (hG : G.Connected) {c : V} (hc : c ∉ honest) :
    cflGradFinalToObs honest tMax μ c hc
        (fun j ↦ X j.1, fun j ↦ W tMax j.1, fun t j ↦ grad j (W t.1 j)) =
      cflObs honest tMax X W (fun t j ↦ grad j (W t j)) := by
  dsimp only [cflGradFinalToObs]; rw [cflObs_def]; refine Prod.ext rfl (Prod.ext ?_ rfl)
  simpa [cflSecChannelObs_def] using reconstructCflWeights_eq honest X W hfed hcons hG hc

/-- Mutual-information invariance of Remark 1 (`rm.secChannel`). -/
theorem mutualInfoRV_cflSecChannelObs_eq {Ω V D E α : Type*} [LinearOrder V] [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} (honest : Finset V) (tMax : ℕ) {Xi : Ω → α} {X : Ω → V → D}
    {W gradVal : Ω → ℕ → V → E} (hXi : AEMeasurable Xi P) (hX : Measurable X) (hW : Measurable W)
    (hg : Measurable gradVal) (hG : G.Connected) {c : V} (hc : c ∉ honest)
    (hcons : ∀ᵐ ω ∂P, IsConsensusConstraints G (W ω tMax)) :
    mutualInfoRV Xi (fun ω ↦ cflSecChannelObs honest tMax (X ω) (W ω) (gradVal ω)) P =
      mutualInfoRV Xi (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P :=
  mutualInfoRV_eq_of_ae_factors hXi (Measurable.cflObs hX hW hg).aemeasurable
    ((measurable_cflSecChannelObs honest tMax).comp (hX.prodMk (hW.prodMk hg))).aemeasurable
    (measurable_cflObsToSecChannel honest tMax)
    (measurable_cflSecChannelToObs honest tMax c hc)
    (Filter.Eventually.of_forall fun _ ↦ (cflObsToSecChannel_eq honest tMax _ _ _).symm)
    (by filter_upwards [hcons] with ω hω
        exact (cflSecChannelToObs_eq honest tMax _ _ _ hG hω hc).symm)

end Remark1CflSecChannel

section DflWeightsAndInitDiff

/-- General-`θ` successive difference identity (`pf.prop`, extending `eq:zt`). -/
theorem deltaZ_sub_eq_of_isDflAuxUpdate {V E : Type*} [LinearOrder V] [AddCommGroup E]
    [Module ℝ E] {G : SimpleGraph V} {θ ρ : ℝ} {w : ℕ → V → E} {z : ℕ → V → V → E}
    (haux : IsDflAuxUpdate G θ ρ w z) {i j : V} (hadj : G.Adj i j) (s : ℕ) :
    deltaZ z (s + 1) j i - (1 - θ) • deltaZ z s j i - θ • deltaZ z s i j =
      (2 * ρ * θ * edgeSign i j) • (w (s + 1) i - w s i) := by
  rw [isDflAuxUpdate_def] at haux; simp only [deltaZ_apply]
  rw [haux (s + 1) i j hadj, haux s i j hadj]; module

/-- PDMM (`θ = 1`) specialization (`eq:zt`). -/
theorem deltaZ_sub_eq_of_pdmm {V E : Type*} [LinearOrder V] [AddCommGroup E] [Module ℝ E]
    {G : SimpleGraph V} {ρ : ℝ} {w : ℕ → V → E} {z : ℕ → V → V → E}
    (haux : IsDflAuxUpdate G 1 ρ w z) {i j : V} (hadj : G.Adj i j) (s : ℕ) :
    deltaZ z (s + 1) j i - deltaZ z s i j =
      (2 * ρ * edgeSign i j) • (w (s + 1) i - w s i) := by
  simpa using deltaZ_sub_eq_of_isDflAuxUpdate haux hadj s

/-- Cumulative intercepted edge increment `∑_{τ < t} Δz_e^(τ)` extracted from `dflObs`. -/
def dflPrefixDZ {V D E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommMonoid E]
    (obs : DflObsSpace G D E honest tMax) (t : Fin (tMax + 1)) (e : G.Dart) : E :=
  ∑ τ ∈ Finset.univ.filter (fun τ : Fin (tMax + 1) ↦ τ.1 < t.1), obs.2.2.1 τ e

@[simp] theorem dflPrefixDZ_apply {V D E : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommMonoid E]
    (obs : DflObsSpace G D E honest tMax) (t : Fin (tMax + 1)) (e : G.Dart) :
    dflPrefixDZ G honest tMax obs t e =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (tMax + 1) ↦ τ.1 < t.1), obs.2.2.1 τ e := by rfl

private lemma measurable_dflPrefixDZ {V D E : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommMonoid E]
    [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E] (t : Fin (tMax + 1))
    (e : G.Dart) :
    Measurable fun obs : DflObsSpace G D E honest tMax ↦ dflPrefixDZ G honest tMax obs t e :=
  Finset.measurable_sum _ fun τ _ ↦ measurable_dflObs_dz (D := D) (E := E) G honest tMax τ e

private lemma dflPrefixDZ_eq {V D E : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (honest : Finset V) {tMax : ℕ} [AddCommMonoid E] (X : V → D)
    (w : ℕ → V → E) (z : ℕ → V → V → E) [Sub E] (t : Fin (tMax + 1)) (e : G.Dart) :
    dflPrefixDZ G honest tMax (dflObs G honest tMax X w z) t e =
      ∑ τ ∈ Finset.range t.1, deltaZ z τ e.fst e.snd := by
  rw [dflPrefixDZ_apply]; simp only [dflObs_snd_snd_fst_apply]
  exact sum_fin_lt_eq_sum_range t (fun τ ↦ deltaZ z τ e.fst e.snd)

private def dflWeightStep {V D E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E]
    (θ ρ : ℝ) (obs : DflObsSpace G D E honest tMax) (s : Fin tMax) (i : V) : E :=
  if h : ∃ j : V, G.Adj i j then
    let j := Classical.choose h
    (2 * ρ * θ * edgeSign i j)⁻¹ •
      (obs.2.2.1 ⟨s.1 + 1, by omega⟩ ⟨(j, i), G.adj_symm (Classical.choose_spec h)⟩ -
        (1 - θ) • obs.2.2.1 s.castSucc ⟨(j, i), G.adj_symm (Classical.choose_spec h)⟩ -
        θ • obs.2.2.1 s.castSucc ⟨(i, j), Classical.choose_spec h⟩)
  else 0

private lemma measurable_dflWeightStep {V D E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace D] [MeasurableSpace E] [MeasurableSub₂ E]
    [MeasurableConstSMul ℝ E] (θ ρ : ℝ) :
    Measurable (dflWeightStep (D := D) (E := E) G honest tMax θ ρ) := by
  refine measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [dflWeightStep]
  by_cases h : ∃ j : V, G.Adj i j
  · simp_rw [dite_pos_eq h]
    exact (((measurable_dflObs_dz (D := D) (E := E) G honest tMax ⟨s.1 + 1, by omega⟩
      ⟨(Classical.choose h, i), G.adj_symm (Classical.choose_spec h)⟩).sub
      ((measurable_dflObs_dz (D := D) (E := E) G honest tMax s.castSucc
        ⟨(Classical.choose h, i), G.adj_symm (Classical.choose_spec h)⟩).const_smul
        (1 - θ))).sub ((measurable_dflObs_dz (D := D) (E := E) G honest tMax s.castSucc
        ⟨(i, Classical.choose h), Classical.choose_spec h⟩).const_smul θ)).const_smul _
  · simp_rw [dite_neg_eq h]; exact measurable_const

/-- Deterministic measurable reconstruction of all primal weights `w t i` (`t ≤ tMax`) from
`dflObs` using an arbitrary neighbor of each node (`Classical.choose`). -/
def reconstructDflWeights {V D E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E]
    (θ ρ : ℝ) (c : V) (hc : c ∉ honest) (obs : DflObsSpace G D E honest tMax) :
    Fin (tMax + 1) → V → E :=
  reconstructCflWeights tMax (obs.2.2.2 ⟨c, hc⟩) (dflWeightStep G honest tMax θ ρ obs)

/-- Measurability of `reconstructDflWeights`. -/
@[fun_prop] theorem measurable_reconstructDflWeights {V D E : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ) (c : V) (hc : c ∉ honest) :
    Measurable (reconstructDflWeights (D := D) (E := E) G honest tMax θ ρ c hc) :=
  (measurable_reconstructCflWeights tMax).comp
    (((measurable_pi_apply (⟨c, hc⟩ : {j : V // j ∉ honest})).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_dflWeightStep G honest tMax θ ρ))

/-- Correctness of `reconstructDflWeights`: recovers `w t j` for all `t ≤ tMax` and `j : V`. -/
theorem reconstructDflWeights_eq {V D E : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (honest : Finset V) {tMax : ℕ} [AddCommGroup E] [Module ℝ E]
    {θ ρ : ℝ} (X : V → D) (w : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) (hθ : θ ≠ 0) (hρ : ρ ≠ 0) (hG : G.Connected)
    (hcons : IsConsensusConstraints G (w tMax)) (hhon : honest.Nonempty)
    {c : V} (hc : c ∉ honest) :
    reconstructDflWeights G honest tMax θ ρ c hc (dflObs G honest tMax X w z) =
      fun t j ↦ w t.1 j := by
  dsimp only [reconstructDflWeights]
  have hΔ : dflWeightStep G honest tMax θ ρ (dflObs G honest tMax X w z) =
      fun (s : Fin tMax) i ↦ w (s.1 + 1) i - w s.1 i := by
    ext s i; dsimp only [dflWeightStep]
    have hex := exists_adj_of_connected_honest_corrupt hG hhon hc i
    have hadj : G.Adj i (Classical.choose hex) := Classical.choose_spec hex
    rw [dite_pos_eq hex]; simp only [dflObs_snd_snd_fst_apply, Fin.val_castSucc]
    rw [deltaZ_sub_eq_of_isDflAuxUpdate haux hadj s.1, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hρ) hθ)
        (edgeSign_ne_zero_of_ne hadj.ne)), one_smul]
  rw [hΔ, dflObs_snd_snd_snd_apply]; exact reconstructCflWeights_eq_of_diff hG hcons c

/-- Reconstruction of `z 0 i j - z 0 j i` from `deltaZ z 0 j i` and `w 0 i` (`θ ≠ 0`). -/
def reconstructInitAuxDiff {V E : Type*} [LinearOrder V] (G : SimpleGraph V) [AddCommGroup E]
    [Module ℝ E] (θ ρ : ℝ) (deltaZ0 : G.Dart → E) (w0 : V → E) (e : G.Dart) : E :=
  θ⁻¹ • deltaZ0 e.symm - (2 * ρ * edgeSign e.fst e.snd) • w0 e.fst

/-- Definition of `reconstructInitAuxDiff`. -/
theorem reconstructInitAuxDiff_def {V E : Type*} [LinearOrder V] (G : SimpleGraph V)
    [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ) :
    reconstructInitAuxDiff G θ ρ (E := E) = fun deltaZ0 w0 e ↦
      θ⁻¹ • deltaZ0 e.symm - (2 * ρ * edgeSign e.fst e.snd) • w0 e.fst := by rfl

@[simp] theorem reconstructInitAuxDiff_apply {V E : Type*} [LinearOrder V] (G : SimpleGraph V)
    [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ) (deltaZ0 : G.Dart → E) (w0 : V → E)
    (e : G.Dart) :
    reconstructInitAuxDiff G θ ρ deltaZ0 w0 e =
      θ⁻¹ • deltaZ0 e.symm - (2 * ρ * edgeSign e.fst e.snd) • w0 e.fst := by rfl

/-- Measurability of `reconstructInitAuxDiff` in `(deltaZ0, w0)`. -/
@[fun_prop] theorem measurable_reconstructInitAuxDiff {V E : Type*} [LinearOrder V]
    (G : SimpleGraph V) [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableSub₂ E]
    [MeasurableConstSMul ℝ E] (θ ρ : ℝ) :
    Measurable fun p : (G.Dart → E) × (V → E) ↦ reconstructInitAuxDiff G θ ρ p.1 p.2 := by
  simp_rw [reconstructInitAuxDiff_def]
  exact measurable_pi_iff.mpr fun e ↦
    ((measurable_pi_apply e.symm).comp measurable_fst).const_smul _ |>.sub
      (((measurable_pi_apply e.fst).comp measurable_snd).const_smul _)

/-- Correctness of `reconstructInitAuxDiff` at `(deltaZ z 0, w 0)` (`θ ≠ 0`). -/
theorem reconstructInitAuxDiff_eq {V E : Type*} [LinearOrder V] {G : SimpleGraph V}
    [AddCommGroup E] [Module ℝ E] {θ ρ : ℝ} {w : ℕ → V → E} {z : ℕ → V → V → E}
    (haux : IsDflAuxUpdate G θ ρ w z) (hθ : θ ≠ 0) (e : G.Dart) :
    reconstructInitAuxDiff G θ ρ (fun p ↦ deltaZ z 0 p.fst p.snd) (w 0) e =
      z 0 e.fst e.snd - z 0 e.snd e.fst := by
  rw [isDflAuxUpdate_def] at haux
  rw [reconstructInitAuxDiff_apply, deltaZ_apply]
  change θ⁻¹ • (z (0 + 1) e.snd e.fst - z 0 e.snd e.fst) -
      (2 * ρ * edgeSign e.fst e.snd) • w 0 e.fst = z 0 e.fst e.snd - z 0 e.snd e.fst
  rw [haux 0 e.fst e.snd e.adj]
  have h1 : (1 - θ) • z 0 e.snd e.fst +
      θ • (z 0 e.fst e.snd + (2 * ρ * edgeSign e.fst e.snd) • w 0 e.fst) - z 0 e.snd e.fst =
      θ • ((z 0 e.fst e.snd - z 0 e.snd e.fst) +
        (2 * ρ * edgeSign e.fst e.snd) • w 0 e.fst) := by module
  rw [h1, smul_smul, inv_mul_cancel₀ hθ, one_smul, add_sub_cancel_right]

/-- `reconstructInitAuxDiff` applied to `dflObs` recovers `z 0 e.fst e.snd - z 0 e.snd e.fst`. -/
theorem reconstructInitAuxDiff_dflObs_eq {V D E : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V) {tMax : ℕ} [AddCommGroup E]
    [Module ℝ E] {θ ρ : ℝ} (X : V → D) (w : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) (hθ : θ ≠ 0) (hρ : ρ ≠ 0) (hG : G.Connected)
    (hcons : IsConsensusConstraints G (w tMax)) (hhon : honest.Nonempty)
    {c : V} (hc : c ∉ honest) (e : G.Dart) :
    reconstructInitAuxDiff G θ ρ ((dflObs G honest tMax X w z).2.2.1 0)
        (reconstructDflWeights G honest tMax θ ρ c hc (dflObs G honest tMax X w z) 0) e =
      z 0 e.fst e.snd - z 0 e.snd e.fst := by
  rw [reconstructDflWeights_eq honest X w z haux hθ hρ hG hcons hhon hc]
  have hdz : (dflObs G honest tMax X w z).2.2.1 0 = fun p : G.Dart ↦ deltaZ z 0 p.fst p.snd :=
    funext fun p ↦ by simp [dflObs_snd_snd_fst_apply]
  rw [hdz]; exact reconstructInitAuxDiff_eq haux hθ e

/-- Repaired `\label{eq:zdif}` (`main.tex:710-713`) for PDMM (`θ = 1`). -/
theorem deltaZ_eq_sum_sub_add_initDiff_add {V E : Type*} [LinearOrder V] [AddCommGroup E]
    [Module ℝ E] {G : SimpleGraph V} {ρ : ℝ} {w : ℕ → V → E} {z : ℕ → V → V → E}
    (haux : IsDflAuxUpdate G 1 ρ w z) {i j : V} (hadj : G.Adj i j) (t : ℕ) :
    deltaZ z t j i =
      ∑ τ ∈ Finset.range t, (deltaZ z τ i j - deltaZ z τ j i) + (z 0 i j - z 0 j i) +
        (2 * ρ * edgeSign i j) • w t i := by
  rw [isDflAuxUpdate_def] at haux
  rw [deltaZ_apply, haux t i j hadj, sub_self, zero_smul, zero_add, one_smul,
    z_eq_z_zero_add_sum_delta z t i j, z_eq_z_zero_add_sum_delta z t j i, Finset.sum_sub_distrib]
  abel

end DflWeightsAndInitDiff

section DflPropAndEquiv

variable {V D E : Type*} [Fintype V] [LinearOrder V] [AddCommGroup E] [Module ℝ E]

/-- Equation `\label{eq.parZeroPas}` / Proposition 1(i): noisy local gradient identity. -/
theorem noisyLocalGrad_eq {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V) {ρ : ℝ}
    {grad : V → E → E} {w : ℕ → V → E} {z : ℕ → V → V → E}
    (hstat : IsDflStationary G ρ grad w z) (t : ℕ) (i : V) :
    grad i (w t i) + ∑ k ∈ honestNeighbors G honest i, edgeSign i k • z 0 i k =
      -(∑ k ∈ corruptNeighbors G honest i,
          edgeSign i k • (z 0 i k + ∑ τ ∈ Finset.range t, deltaZ z τ i k) +
        ∑ k ∈ honestNeighbors G honest i, edgeSign i k • ∑ τ ∈ Finset.range t, deltaZ z τ i k +
        (ρ * (G.degree i : ℝ)) • w t i) := by
  rw [isDflStationary_def] at hstat
  have h := hstat t i; rw [sum_neighborFinset_eq_honest_add_corrupt G honest i] at h
  have hhon : ∑ k ∈ honestNeighbors G honest i, edgeSign i k • z t i k =
      (∑ k ∈ honestNeighbors G honest i, edgeSign i k • z 0 i k) +
        ∑ k ∈ honestNeighbors G honest i,
          edgeSign i k • ∑ τ ∈ Finset.range t, deltaZ z τ i k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [z_eq_z_zero_add_sum_delta z t i k, smul_add]
  have hcor : ∑ k ∈ corruptNeighbors G honest i, edgeSign i k • z t i k =
      ∑ k ∈ corruptNeighbors G honest i,
        edgeSign i k • (z 0 i k + ∑ τ ∈ Finset.range t, deltaZ z τ i k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [z_eq_z_zero_add_sum_delta z t i k]
  rw [hhon, hcor] at h; exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)

/-- Deterministic measurable map from `dflObs` recovering the noisy local gradient. -/
def recoverNoisyLocalGrad (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    (θ ρ : ℝ) (c : V) (hc : c ∉ honest) (obs : DflObsSpace G D E honest tMax)
    (t : Fin (tMax + 1)) (i : V) : E :=
  -(∑ k ∈ corruptNeighbors G honest i,
      (if hk : G.Adj i k ∧ k ∉ honest then
        let e : G.Dart := ⟨(i, k), hk.1⟩
        edgeSign i k • (obs.2.1 ⟨e, (mem_corruptEdges G honest).mpr (Or.inr hk.2)⟩ +
          dflPrefixDZ G honest tMax obs t e)
      else 0) +
    ∑ k ∈ honestNeighbors G honest i,
      (if hk : G.Adj i k then edgeSign i k • dflPrefixDZ G honest tMax obs t ⟨(i, k), hk⟩
      else 0) +
    (ρ * (G.degree i : ℝ)) • reconstructDflWeights G honest tMax θ ρ c hc obs t i)

/-- Measurability of `recoverNoisyLocalGrad` in `obs`. -/
@[fun_prop] theorem measurable_recoverNoisyLocalGrad (G : SimpleGraph V) [DecidableRel G.Adj]
    (honest : Finset V) (tMax : ℕ) [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableNeg E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ) (c : V)
    (hc : c ∉ honest) :
    Measurable fun obs ↦ recoverNoisyLocalGrad (D := D) (E := E) G honest tMax θ ρ c hc obs := by
  refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [recoverNoisyLocalGrad]
  refine (((Finset.measurable_sum _ fun k _ ↦ ?_).add
    (Finset.measurable_sum _ fun k _ ↦ ?_)).add (((measurable_pi_apply i).comp
      ((measurable_pi_apply t).comp
        (measurable_reconstructDflWeights G honest tMax θ ρ c hc))).const_smul _)).neg
  · by_cases hk : G.Adj i k ∧ k ∉ honest
    · simp_rw [dite_pos_eq hk]
      exact ((measurable_dflObs_z0 G honest tMax _).add
        (measurable_dflPrefixDZ G honest tMax t _)).const_smul _
    · simp_rw [dite_neg_eq hk]; exact measurable_const
  · by_cases hk : G.Adj i k
    · simp_rw [dite_pos_eq hk]
      exact (measurable_dflPrefixDZ (D := D) (E := E) G honest tMax t _).const_smul _
    · simp_rw [dite_neg_eq hk]; exact measurable_const

/-- Correctness of `recoverNoisyLocalGrad` (`eq.graNoisyz`, Proposition 1(i)). -/
theorem recoverNoisyLocalGrad_eq {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V)
    {tMax : ℕ} {θ ρ : ℝ} {grad : V → E → E} (X : V → D) (w : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) (hstat : IsDflStationary G ρ grad w z)
    (hθ : θ ≠ 0) (hρ : ρ ≠ 0) (hG : G.Connected) (hcons : IsConsensusConstraints G (w tMax))
    (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest) (t : Fin (tMax + 1)) (i : V) :
    recoverNoisyLocalGrad G honest tMax θ ρ c hc (dflObs G honest tMax X w z) t i =
      grad i (w t.1 i) + ∑ k ∈ honestNeighbors G honest i, edgeSign i k • z 0 i k := by
  dsimp only [recoverNoisyLocalGrad]
  rw [reconstructDflWeights_eq honest X w z haux hθ hρ hG hcons hhon hc,
    noisyLocalGrad_eq honest hstat t.1 i]
  congr 1; congr 1
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    (Finset.sum_congr rfl fun k hk ↦ ?_)
  · obtain ⟨hadj, hk'⟩ := (mem_corruptNeighbors G honest).mp hk
    rw [dite_pos_eq ⟨hadj, hk'⟩, dflObs_snd_fst_apply, dflPrefixDZ_eq]
  · obtain ⟨hadj, _⟩ := (mem_honestNeighbors G honest).mp hk
    rw [dite_pos_eq hadj, dflPrefixDZ_eq]

/-- Deterministic measurable map from `dflObs` recovering gradient differences. -/
def recoverGradDiff (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    (θ ρ : ℝ) (c : V) (hc : c ∉ honest) (obs : DflObsSpace G D E honest tMax)
    (t₁ t₂ : Fin (tMax + 1)) (i : V) : E :=
  recoverNoisyLocalGrad G honest tMax θ ρ c hc obs t₂ i -
    recoverNoisyLocalGrad G honest tMax θ ρ c hc obs t₁ i

/-- Measurability of `recoverGradDiff` in `obs`. -/
@[fun_prop] theorem measurable_recoverGradDiff (G : SimpleGraph V) [DecidableRel G.Adj]
    (honest : Finset V) (tMax : ℕ) [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableNeg E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ) (c : V)
    (hc : c ∉ honest) :
    Measurable fun obs ↦ recoverGradDiff (D := D) (E := E) G honest tMax θ ρ c hc obs := by
  have hrec := measurable_recoverNoisyLocalGrad (D := D) (E := E) G honest tMax θ ρ c hc
  exact measurable_pi_iff.mpr fun t₁ ↦ measurable_pi_iff.mpr fun t₂ ↦
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp ((measurable_pi_apply t₂).comp hrec)).sub
        ((measurable_pi_apply i).comp ((measurable_pi_apply t₁).comp hrec))

/-- Correctness of `recoverGradDiff` (`eq.graDif_i`, Proposition 1(ii)). -/
theorem recoverGradDiff_eq {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V)
    {tMax : ℕ} {θ ρ : ℝ} {grad : V → E → E} (X : V → D) (w : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) (hstat : IsDflStationary G ρ grad w z) (hθ : θ ≠ 0)
    (hρ : ρ ≠ 0) (hG : G.Connected) (hcons : IsConsensusConstraints G (w tMax))
    (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest) (t₁ t₂ : Fin (tMax + 1)) (i : V) :
    recoverGradDiff G honest tMax θ ρ c hc (dflObs G honest tMax X w z) t₁ t₂ i =
      grad i (w t₂.1 i) - grad i (w t₁.1 i) := by
  dsimp only [recoverGradDiff]
  rw [recoverNoisyLocalGrad_eq honest X w z haux hstat hθ hρ hG hcons hhon hc t₂ i,
    recoverNoisyLocalGrad_eq honest X w z haux hstat hθ hρ hG hcons hhon hc t₁ i,
    add_sub_add_right_eq_sub]

/-- Consecutive-step specialization of `recoverGradDiff_eq` for `t : Fin tMax`. -/
theorem recoverGradDiff_succ_eq {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V)
    {tMax : ℕ} {θ ρ : ℝ} {grad : V → E → E} (X : V → D) (w : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) (hstat : IsDflStationary G ρ grad w z) (hθ : θ ≠ 0)
    (hρ : ρ ≠ 0) (hG : G.Connected) (hcons : IsConsensusConstraints G (w tMax))
    (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest) (t : Fin tMax) (i : V) :
    recoverGradDiff G honest tMax θ ρ c hc (dflObs G honest tMax X w z) t.castSucc t.succ i =
      grad i (w (t.1 + 1) i) - grad i (w t.1 i) :=
  recoverGradDiff_eq honest X w z haux hstat hθ hρ hG hcons hhon hc t.castSucc t.succ i

/-- Equation `\label{eq.z0Partial}`: directed edge-difference form. -/
theorem sum_noisyLocalGrad_eq (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V)
    (C : HonestComponent G honest) (g : V → E) (z0 : V → V → E) :
    ∑ j ∈ honestComponentNodes G honest C,
        (g j + ∑ k ∈ honestNeighbors G honest j, edgeSign j k • z0 j k) =
      (∑ j ∈ honestComponentNodes G honest C, g j) +
        (1 / 2 : ℝ) • ∑ j ∈ honestComponentNodes G honest C,
          ∑ k ∈ honestNeighbors G honest j, edgeSign j k • (z0 j k - z0 k j) := by
  let S := honestComponentNodes G honest C
  let EC := (S ×ˢ S).filter (fun p : V × V ↦ G.Adj p.1 p.2)
  have hswap : ∑ p ∈ EC, edgeSign p.1 p.2 • z0 p.2 p.1 =
      -(∑ p ∈ EC, edgeSign p.1 p.2 • z0 p.1 p.2) := by
    have hbij : ∑ p ∈ EC, edgeSign p.1 p.2 • z0 p.2 p.1 =
        ∑ p ∈ EC, edgeSign p.2 p.1 • z0 p.1 p.2 := by
      refine Finset.sum_equiv (Equiv.prodComm V V) (fun p ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Finset.mem_filter, Finset.mem_product, Equiv.prodComm_apply, Prod.fst_swap,
        Prod.snd_swap, EC, G.adj_comm, and_comm]
    rw [hbij, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [edgeSign_skew p.1 p.2, neg_smul]
  rw [Finset.sum_add_distrib,
    sum_honestNeighbors_comp_eq_product G honest C (fun j k ↦ edgeSign j k • z0 j k),
    sum_honestNeighbors_comp_eq_product G honest C (fun j k ↦ edgeSign j k • (z0 j k - z0 k j))]
  change (∑ j ∈ S, g j) + ∑ p ∈ EC, edgeSign p.1 p.2 • z0 p.1 p.2 =
    (∑ j ∈ S, g j) + (1 / 2 : ℝ) • ∑ p ∈ EC, edgeSign p.1 p.2 • (z0 p.1 p.2 - z0 p.2 p.1)
  have hsplit : ∑ p ∈ EC, edgeSign p.1 p.2 • (z0 p.1 p.2 - z0 p.2 p.1) =
      (∑ p ∈ EC, edgeSign p.1 p.2 • z0 p.1 p.2) - ∑ p ∈ EC, edgeSign p.1 p.2 • z0 p.2 p.1 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ ↦ smul_sub _ _ _
  congr 1; rw [hsplit, hswap, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

/-- Undirected (`j < k`) form of `\label{eq.z0Partial}` matching `main.tex:700`. -/
theorem sum_noisyLocalGrad_eq_lt (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V)
    (C : HonestComponent G honest) (g : V → E) (z0 : V → V → E) :
    ∑ j ∈ honestComponentNodes G honest C,
        (g j + ∑ k ∈ honestNeighbors G honest j, edgeSign j k • z0 j k) =
      (∑ j ∈ honestComponentNodes G honest C, g j) +
        ∑ p ∈ (honestComponentNodes G honest C ×ˢ honestComponentNodes G honest C).filter
          (fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 < p.2),
          edgeSign p.1 p.2 • (z0 p.1 p.2 - z0 p.2 p.1) := by
  let S := honestComponentNodes G honest C
  let EC := (S ×ˢ S).filter (fun p : V × V ↦ G.Adj p.1 p.2)
  let EClt := (S ×ˢ S).filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 < p.2)
  let ECgt := (S ×ˢ S).filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.2 < p.1)
  have hdisj : Disjoint EClt ECgt := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [Finset.mem_filter, EClt, ECgt] at h1 h2; exact lt_asymm h1.2.2 h2.2.2
  have hunion : EC = EClt ∪ ECgt := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, EC, EClt, ECgt]
    refine ⟨fun ⟨hp, hadj⟩ ↦ ?_, ?_⟩
    · rcases lt_or_gt_of_ne hadj.ne with h | h
      · exact Or.inl ⟨hp, hadj, h⟩
      · exact Or.inr ⟨hp, hadj, h⟩
    · rintro (⟨hp, hadj, _⟩ | ⟨hp, hadj, _⟩) <;> exact ⟨hp, hadj⟩
  have hgt : ∑ p ∈ ECgt, edgeSign p.1 p.2 • z0 p.1 p.2 =
      -(∑ p ∈ EClt, edgeSign p.1 p.2 • z0 p.2 p.1) := by
    have hbij : ∑ p ∈ ECgt, edgeSign p.1 p.2 • z0 p.1 p.2 =
        ∑ p ∈ EClt, edgeSign p.2 p.1 • z0 p.2 p.1 := by
      refine Finset.sum_equiv (Equiv.prodComm V V) (fun p ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Finset.mem_filter, Finset.mem_product, Equiv.prodComm_apply, Prod.fst_swap,
        Prod.snd_swap, ECgt, EClt, G.adj_comm]; tauto
    rw [hbij, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [edgeSign_skew p.1 p.2, neg_smul]
  rw [Finset.sum_add_distrib,
    sum_honestNeighbors_comp_eq_product G honest C (fun j k ↦ edgeSign j k • z0 j k)]
  change (∑ j ∈ S, g j) + ∑ p ∈ EC, edgeSign p.1 p.2 • z0 p.1 p.2 =
    (∑ j ∈ S, g j) + ∑ p ∈ EClt, edgeSign p.1 p.2 • (z0 p.1 p.2 - z0 p.2 p.1)
  congr 1; rw [hunion, Finset.sum_union hdisj, hgt, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ (smul_sub _ _ _).symm

/-- Deterministic measurable map from `dflObs` recovering the honest component gradient sum. -/
def recoverCompGradSum (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    (θ ρ : ℝ) (c : V) (hc : c ∉ honest) (obs : DflObsSpace G D E honest tMax)
    (t : Fin (tMax + 1)) (C : HonestComponent G honest) : E :=
  (∑ j ∈ honestComponentNodes G honest C, recoverNoisyLocalGrad G honest tMax θ ρ c hc obs t j) -
    (1 / 2 : ℝ) • ∑ j ∈ honestComponentNodes G honest C,
      ∑ k ∈ honestNeighbors G honest j,
        if hk : G.Adj j k then
          edgeSign j k • reconstructInitAuxDiff G θ ρ (obs.2.2.1 0)
            (reconstructDflWeights G honest tMax θ ρ c hc obs 0) ⟨(j, k), hk⟩
        else 0

/-- Measurability of `recoverCompGradSum` in `obs`. -/
@[fun_prop] theorem measurable_recoverCompGradSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (honest : Finset V) (tMax : ℕ) [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableNeg E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ) (c : V)
    (hc : c ∉ honest) :
    Measurable fun obs ↦ recoverCompGradSum (D := D) (E := E) G honest tMax θ ρ c hc obs := by
  refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun C ↦ ?_
  dsimp only [recoverCompGradSum]
  have hinit := (measurable_reconstructInitAuxDiff G (E := E) θ ρ).comp
    (((measurable_pi_apply (0 : Fin (tMax + 1))).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_pi_apply 0).comp
        (measurable_reconstructDflWeights (D := D) (E := E) G honest tMax θ ρ c hc)))
  refine (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp
    ((measurable_pi_apply t).comp
      (measurable_recoverNoisyLocalGrad (D := D) (E := E) G honest tMax θ ρ c hc))).sub
    ((Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_).const_smul _)
  by_cases hk : G.Adj j k
  · simp_rw [dite_pos_eq hk]; exact ((measurable_pi_apply _).comp hinit).const_smul _
  · simp_rw [dite_neg_eq hk]; exact measurable_const

/-- Correctness of `recoverCompGradSum` (`eq.graVh1`, Proposition 1(iii)). -/
theorem recoverCompGradSum_eq {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V)
    {tMax : ℕ} {θ ρ : ℝ} {grad : V → E → E} (X : V → D) (w : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) (hstat : IsDflStationary G ρ grad w z) (hθ : θ ≠ 0)
    (hρ : ρ ≠ 0) (hG : G.Connected) (hcons : IsConsensusConstraints G (w tMax))
    (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest) (t : Fin (tMax + 1))
    (C : HonestComponent G honest) :
    recoverCompGradSum G honest tMax θ ρ c hc (dflObs G honest tMax X w z) t C =
      ∑ j ∈ honestComponentNodes G honest C, grad j (w t.1 j) := by
  dsimp only [recoverCompGradSum]
  have h1 : ∑ j ∈ honestComponentNodes G honest C,
      recoverNoisyLocalGrad G honest tMax θ ρ c hc (dflObs G honest tMax X w z) t j =
      ∑ j ∈ honestComponentNodes G honest C,
        (grad j (w t.1 j) + ∑ k ∈ honestNeighbors G honest j, edgeSign j k • z 0 j k) :=
    Finset.sum_congr rfl fun j _ ↦
      recoverNoisyLocalGrad_eq honest X w z haux hstat hθ hρ hG hcons hhon hc t j
  have h2 : ∑ j ∈ honestComponentNodes G honest C, ∑ k ∈ honestNeighbors G honest j,
      (if hk : G.Adj j k then
        edgeSign j k • reconstructInitAuxDiff G θ ρ ((dflObs G honest tMax X w z).2.2.1 0)
          (reconstructDflWeights G honest tMax θ ρ c hc (dflObs G honest tMax X w z) 0)
          ⟨(j, k), hk⟩
      else 0) =
      ∑ j ∈ honestComponentNodes G honest C, ∑ k ∈ honestNeighbors G honest j,
        edgeSign j k • (z 0 j k - z 0 k j) := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hadj, _⟩ := (mem_honestNeighbors G honest).mp hk
    rw [dite_pos_eq hadj,
      reconstructInitAuxDiff_dflObs_eq honest X w z haux hθ hρ hG hcons hhon hc ⟨(j, k), hadj⟩]
  rw [h1, h2, sum_noisyLocalGrad_eq G honest C (fun j ↦ grad j (w t.1 j)) (z 0),
    add_sub_cancel_right]

/-- **Proposition 1 (`prop.inter`)**: from `dflObs`, the adversary measurably recovers
(i) noisy local gradients, (ii) local gradient differences, and (iii) honest-component sums. -/
theorem prop_inter {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V) {tMax : ℕ}
    {θ ρ : ℝ} {grad : V → E → E} (X : V → D) (w : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) (hstat : IsDflStationary G ρ grad w z) (hθ : θ ≠ 0)
    (hρ : ρ ≠ 0) (hG : G.Connected) (hcons : IsConsensusConstraints G (w tMax))
    (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest) :
    (∀ (t : Fin (tMax + 1)) (i : V), i ∈ honest →
      recoverNoisyLocalGrad G honest tMax θ ρ c hc (dflObs G honest tMax X w z) t i =
        grad i (w t.1 i) + ∑ k ∈ honestNeighbors G honest i, edgeSign i k • z 0 i k) ∧
    (∀ (t₁ t₂ : Fin (tMax + 1)) (i : V), i ∈ honest →
      recoverGradDiff G honest tMax θ ρ c hc (dflObs G honest tMax X w z) t₁ t₂ i =
        grad i (w t₂.1 i) - grad i (w t₁.1 i)) ∧
    (∀ (t : Fin (tMax + 1)) (C : HonestComponent G honest),
      recoverCompGradSum G honest tMax θ ρ c hc (dflObs G honest tMax X w z) t C =
        ∑ j ∈ honestComponentNodes G honest C, grad j (w t.1 j)) :=
  ⟨fun t i _ ↦ recoverNoisyLocalGrad_eq honest X w z haux hstat hθ hρ hG hcons hhon hc t i,
   fun t₁ t₂ i _ ↦ recoverGradDiff_eq honest X w z haux hstat hθ hρ hG hcons hhon hc t₁ t₂ i,
   fun t C ↦ recoverCompGradSum_eq honest X w z haux hstat hθ hρ hG hcons hhon hc t C⟩

/-- Deterministic measurable recovery of corrupt node gradients `∇f_j(w_j^{(t)})` from
`dflObs`. -/
def recoverCorruptGrad (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    (θ ρ : ℝ) (c : V) (hc : c ∉ honest) (obs : DflObsSpace G D E honest tMax)
    (t : Fin (tMax + 1)) (j : {j : V // j ∉ honest}) : E :=
  -(∑ k ∈ G.neighborFinset j.1,
      (if hk : G.Adj j.1 k then
        let e : G.Dart := ⟨(j.1, k), hk⟩
        edgeSign j.1 k • (obs.2.1 ⟨e, (mem_corruptEdges G honest).mpr (Or.inl j.2)⟩ +
          dflPrefixDZ G honest tMax obs t e)
      else 0) +
    (ρ * (G.degree j.1 : ℝ)) • reconstructDflWeights G honest tMax θ ρ c hc obs t j.1)

/-- Measurability of `recoverCorruptGrad` in `obs`. -/
@[fun_prop] theorem measurable_recoverCorruptGrad (G : SimpleGraph V) [DecidableRel G.Adj]
    (honest : Finset V) (tMax : ℕ) [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableNeg E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ) (c : V)
    (hc : c ∉ honest) :
    Measurable fun obs ↦ recoverCorruptGrad (D := D) (E := E) G honest tMax θ ρ c hc obs := by
  refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ ?_
  dsimp only [recoverCorruptGrad]
  refine ((Finset.measurable_sum _ fun k _ ↦ ?_).add (((measurable_pi_apply j.1).comp
    ((measurable_pi_apply t).comp
      (measurable_reconstructDflWeights G honest tMax θ ρ c hc))).const_smul _)).neg
  by_cases hk : G.Adj j.1 k
  · simp_rw [dite_pos_eq hk]
    exact ((measurable_dflObs_z0 G honest tMax _).add
      (measurable_dflPrefixDZ G honest tMax t _)).const_smul _
  · simp_rw [dite_neg_eq hk]; exact measurable_const

/-- Correctness of `recoverCorruptGrad`. -/
theorem recoverCorruptGrad_eq {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V)
    {tMax : ℕ} {θ ρ : ℝ} {grad : V → E → E} (X : V → D) (w : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) (hstat : IsDflStationary G ρ grad w z) (hθ : θ ≠ 0)
    (hρ : ρ ≠ 0) (hG : G.Connected) (hcons : IsConsensusConstraints G (w tMax))
    (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest) (t : Fin (tMax + 1))
    (j : {j : V // j ∉ honest}) :
    recoverCorruptGrad G honest tMax θ ρ c hc (dflObs G honest tMax X w z) t j =
      grad j.1 (w t.1 j.1) := by
  dsimp only [recoverCorruptGrad]
  rw [reconstructDflWeights_eq honest X w z haux hθ hρ hG hcons hhon hc]
  rw [isDflStationary_def] at hstat
  have hs := hstat t.1 j.1; rw [add_assoc] at hs; rw [eq_neg_of_add_eq_zero_left hs]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hadj : G.Adj j.1 k := (G.mem_neighborFinset j.1 k).mp hk
  rw [dite_pos_eq hadj, dflObs_snd_fst_apply, dflPrefixDZ_eq, ← z_eq_z_zero_add_sum_delta]

/-- Deterministic measurable map transforming `dflObs` into `dflInterObs`. -/
def dflObsToInter (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    (θ ρ : ℝ) (c : V) (hc : c ∉ honest) (obs : DflObsSpace G D E honest tMax) :
    DflInterObsSpace G D E honest tMax :=
  let wRec := reconstructDflWeights G honest tMax θ ρ c hc obs
  (obs.1, obs.2.1, wRec, recoverCorruptGrad G honest tMax θ ρ c hc obs,
    fun e ↦ reconstructInitAuxDiff G θ ρ (obs.2.2.1 0) (wRec 0) e.1,
    fun t j ↦ recoverNoisyLocalGrad G honest tMax θ ρ c hc obs t j.1)

/-- Measurability of `dflObsToInter`. -/
@[fun_prop] theorem measurable_dflObsToInter (G : SimpleGraph V) [DecidableRel G.Adj]
    (honest : Finset V) (tMax : ℕ) [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableNeg E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ) (c : V)
    (hc : c ∉ honest) :
    Measurable (dflObsToInter (D := D) (E := E) G honest tMax θ ρ c hc) := by
  have hw := measurable_reconstructDflWeights (D := D) (E := E) G honest tMax θ ρ c hc
  have hinit := (measurable_reconstructInitAuxDiff G (E := E) θ ρ).comp
    (((measurable_pi_apply (0 : Fin (tMax + 1))).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_pi_apply 0).comp hw))
  exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (hw.prodMk
    ((measurable_recoverCorruptGrad G honest tMax θ ρ c hc).prodMk (Measurable.prodMk
      (measurable_pi_iff.mpr fun e ↦ (measurable_pi_apply e.1).comp hinit)
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply j.1).comp ((measurable_pi_apply t).comp
          (measurable_recoverNoisyLocalGrad G honest tMax θ ρ c hc)))))))

/-- `dflObsToInter (dflObs ...) = dflInterObs ...` under the protocol hypotheses. -/
theorem dflObsToInter_eq {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V) {tMax : ℕ}
    {θ ρ : ℝ} {grad : V → E → E} (X : V → D) (w : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) (hstat : IsDflStationary G ρ grad w z) (hθ : θ ≠ 0)
    (hρ : ρ ≠ 0) (hG : G.Connected) (hcons : IsConsensusConstraints G (w tMax))
    (hhon : honest.Nonempty) {c : V} (hc : c ∉ honest) :
    dflObsToInter G honest tMax θ ρ c hc (dflObs G honest tMax X w z) =
      dflInterObs G honest tMax X w (fun t j ↦ grad j (w t j)) z := by
  dsimp only [dflObsToInter]
  refine Prod.ext (by rw [dflObs_def, dflInterObs_def])
    (Prod.ext (by rw [dflObs_def, dflInterObs_def]) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · rw [dflInterObs_def]; exact reconstructDflWeights_eq honest X w z haux hθ hρ hG hcons hhon hc
  · rw [dflInterObs_def]; ext t j
    exact recoverCorruptGrad_eq honest X w z haux hstat hθ hρ hG hcons hhon hc t j
  · rw [dflInterObs_def]; ext e
    exact reconstructInitAuxDiff_dflObs_eq honest X w z haux hθ hρ hG hcons hhon hc e.1
  · rw [dflInterObs_def]; ext t j
    exact recoverNoisyLocalGrad_eq honest X w z haux hstat hθ hρ hG hcons hhon hc t j.1

/-- Recursive edge-difference reconstruction `z t i j - z t j i` from `dflInterObs`. -/
def recAuxDiff (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    (θ ρ : ℝ) (obs : DflInterObsSpace G D E honest tMax) : ℕ → G.Dart → E
  | 0, e =>
    if h : e ∈ honestEdges G honest then obs.2.2.2.2.1 ⟨e, h⟩
    else
      have hc : e ∈ corruptEdges G honest := by
        rw [mem_honestEdges] at h; rw [mem_corruptEdges]; tauto
      have hc' : e.symm ∈ corruptEdges G honest := by
        rw [mem_corruptEdges] at hc ⊢; exact hc.symm
      obs.2.1 ⟨e, hc⟩ - obs.2.1 ⟨e.symm, hc'⟩
  | t + 1, e =>
    let wT : V → E := obs.2.2.1 ⟨min t tMax, Nat.lt_succ_of_le (min_le_right _ _)⟩
    (1 - 2 * θ) • recAuxDiff G honest tMax θ ρ obs t e +
      (2 * ρ * θ * edgeSign e.snd e.fst) • (wT e.snd + wT e.fst)

/-- Measurability of `recAuxDiff` in `obs` for every step `t : ℕ`. -/
@[fun_prop] theorem measurable_recAuxDiff (G : SimpleGraph V) [DecidableRel G.Adj]
    (honest : Finset V) (tMax : ℕ) [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ) (t : ℕ) :
    Measurable fun obs ↦ recAuxDiff (D := D) (E := E) G honest tMax θ ρ obs t := by
  induction t with
  | zero =>
    refine measurable_pi_iff.mpr fun e ↦ ?_; dsimp only [recAuxDiff]
    by_cases h : e ∈ honestEdges G honest
    · simp_rw [dite_pos_eq h]; exact measurable_dflInter_z0h G honest tMax ⟨e, h⟩
    · simp_rw [dite_neg_eq h]
      have hz0c : Measurable fun obs : DflInterObsSpace G D E honest tMax ↦ obs.2.1 :=
        measurable_fst.comp measurable_snd
      exact ((measurable_pi_apply _).comp hz0c).sub ((measurable_pi_apply _).comp hz0c)
  | succ t ih =>
    refine measurable_pi_iff.mpr fun e ↦ ?_; dsimp only [recAuxDiff]
    let t' : Fin (tMax + 1) := ⟨min t tMax, Nat.lt_succ_of_le (min_le_right _ _)⟩
    exact (((measurable_pi_apply e).comp ih).const_smul _).add
      (((measurable_dflInter_w (D := D) (E := E) G honest tMax t' e.snd).add
        (measurable_dflInter_w (D := D) (E := E) G honest tMax t' e.fst)).const_smul _)

/-- Correctness of `recAuxDiff` for all `t ≤ tMax`. -/
theorem recAuxDiff_eq {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V) {tMax : ℕ}
    {θ ρ : ℝ} (X : V → D) (w gradVal : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) {t : ℕ} (ht : t ≤ tMax) (e : G.Dart) :
    recAuxDiff G honest tMax θ ρ (dflInterObs G honest tMax X w gradVal z) t e =
      z t e.fst e.snd - z t e.snd e.fst := by
  rw [isDflAuxUpdate_def] at haux
  induction t generalizing e with
  | zero =>
    dsimp only [recAuxDiff]
    by_cases h : e ∈ honestEdges G honest
    · rw [dite_pos_eq h]; simp [dflInterObs_def]
    · rw [dite_neg_eq h]; simp [dflInterObs_def]
  | succ t ih =>
    dsimp only [recAuxDiff]
    have hwt : (dflInterObs G honest tMax X w gradVal z).2.2.1
        ⟨min t tMax, Nat.lt_succ_of_le (min_le_right _ _)⟩ = w t := by
      simp [dflInterObs_def, min_eq_left (Nat.le_of_succ_le ht)]
    rw [hwt, ih (Nat.le_of_succ_le ht) e, haux t e.snd e.fst (G.adj_symm e.adj),
      haux t e.fst e.snd e.adj, edgeSign_skew e.fst e.snd]; module

/-- Deterministic measurable map reconstructing `dflObs` from `dflInterObs`. -/
def dflInterToObs (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    (θ ρ : ℝ) (obs : DflInterObsSpace G D E honest tMax) : DflObsSpace G D E honest tMax :=
  (obs.1, obs.2.1,
    fun t e ↦ θ • recAuxDiff G honest tMax θ ρ obs t.1 e.symm +
      (2 * ρ * θ * edgeSign e.snd e.fst) • obs.2.2.1 t e.snd,
    fun j ↦ obs.2.2.1 ⟨tMax, Nat.lt_succ_self tMax⟩ j.1)

/-- Measurability of `dflInterToObs`. -/
@[fun_prop] theorem measurable_dflInterToObs (G : SimpleGraph V) [DecidableRel G.Adj]
    (honest : Finset V) (tMax : ℕ) [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ) :
    Measurable (dflInterToObs (D := D) (E := E) G honest tMax θ ρ) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (Measurable.prodMk
    (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun e ↦
      (((measurable_pi_apply e.symm).comp
        (measurable_recAuxDiff (D := D) (E := E) G honest tMax θ ρ t.1)).const_smul θ).add
        ((measurable_dflInter_w (D := D) (E := E) G honest tMax t e.snd).const_smul _))
    (measurable_pi_iff.mpr fun j ↦
      measurable_dflInter_w (D := D) (E := E) G honest tMax ⟨tMax, Nat.lt_succ_self tMax⟩ j.1)))

/-- `dflInterToObs (dflInterObs ...) = dflObs ...` under `IsDflAuxUpdate`. -/
theorem dflInterToObs_eq {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V) {tMax : ℕ}
    {θ ρ : ℝ} (X : V → D) (w gradVal : ℕ → V → E) (z : ℕ → V → V → E)
    (haux : IsDflAuxUpdate G θ ρ w z) :
    dflInterToObs G honest tMax θ ρ (dflInterObs G honest tMax X w gradVal z) =
      dflObs G honest tMax X w z := by
  dsimp only [dflInterToObs]
  refine Prod.ext (by rw [dflInterObs_def, dflObs_def])
    (Prod.ext (by rw [dflInterObs_def, dflObs_def]) (Prod.ext ?_ ?_))
  · ext t e; dsimp only
    rw [recAuxDiff_eq honest X w gradVal z haux (Nat.le_of_lt_succ t.isLt) e.symm,
      dflObs_snd_snd_fst_apply, deltaZ_apply]
    simp only [SimpleGraph.Dart.fst_symm, dflInterObs_def]
    change θ • (z t.1 e.snd e.fst - z t.1 e.fst e.snd) +
        (2 * ρ * θ * edgeSign e.snd e.fst) • w t.1 e.snd =
      z (t.1 + 1) e.fst e.snd - z t.1 e.fst e.snd
    rw [isDflAuxUpdate_def] at haux; rw [haux t.1 e.snd e.fst (G.adj_symm e.adj)]; module
  · ext j; rw [dflInterObs_def, dflObs_def]

/-- Deterministic measurable map transforming `dflInterObs` into `dflLowerObs`. -/
def dflInterToLower (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ)
    (obs : DflInterObsSpace G D E honest tMax) : DflLowerObsSpace G D E honest tMax :=
  (obs.1, obs.2.2.1, obs.2.2.2.1,
    fun t j ↦ obs.2.2.2.2.2 t.succ j - obs.2.2.2.2.2 t.castSucc j,
    fun t C ↦
      (∑ j ∈ Finset.univ.filter (fun j : {j : V // j ∈ honest} ↦
          j.1 ∈ honestComponentNodes G honest C), obs.2.2.2.2.2 t j) -
        (1 / 2 : ℝ) • ∑ j ∈ honestComponentNodes G honest C,
          ∑ k ∈ honestNeighbors G honest j,
            if hk : j ∈ honest ∧ G.Adj j k ∧ k ∈ honest then
              edgeSign j k • obs.2.2.2.2.1
                ⟨⟨(j, k), hk.2.1⟩, (mem_honestEdges G honest).mpr ⟨hk.1, hk.2.2⟩⟩
            else 0)

/-- Measurability of `dflInterToLower`. -/
@[fun_prop] theorem measurable_dflInterToLower (G : SimpleGraph V) [DecidableRel G.Adj]
    (honest : Finset V) (tMax : ℕ) [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableConstSMul ℝ E] :
    Measurable (dflInterToLower (D := D) (E := E) G honest tMax) := by
  refine measurable_fst.prodMk ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      (Measurable.prodMk (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
        (measurable_dflInter_noisy G honest tMax t.succ j).sub
          (measurable_dflInter_noisy G honest tMax t.castSucc j))
        (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun C ↦ ?_))))
  refine (Finset.measurable_sum _ fun j _ ↦ measurable_dflInter_noisy G honest tMax t j).sub
    ((Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_).const_smul _)
  by_cases hk : j ∈ honest ∧ G.Adj j k ∧ k ∈ honest
  · simp_rw [dite_pos_eq hk]
    exact (measurable_dflInter_z0h (D := D) (E := E) G honest tMax _).const_smul _
  · simp_rw [dite_neg_eq hk]; exact measurable_const

/-- Unconditional sufficiency (`dflInterToLower (dflInterObs ...) = dflLowerObs ...`). -/
theorem dflInterToLower_eq (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V)
    (tMax : ℕ) (X : V → D) (w gradVal : ℕ → V → E) (z : ℕ → V → V → E) :
    dflInterToLower G honest tMax (dflInterObs G honest tMax X w gradVal z) =
      dflLowerObs G honest tMax X w gradVal := by
  dsimp only [dflInterToLower]; rw [dflInterObs_def, dflLowerObs_def]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (by ext t j; simp) ?_)))
  ext t C; dsimp only
  have hsum1 :
      ∑ j ∈ Finset.univ.filter (fun j : {j : V // j ∈ honest} ↦
          j.1 ∈ honestComponentNodes G honest C),
          (gradVal t.1 j.1 + ∑ k ∈ honestNeighbors G honest j.1, edgeSign j.1 k • z 0 j.1 k) =
        ∑ j ∈ honestComponentNodes G honest C,
          (gradVal t.1 j + ∑ k ∈ honestNeighbors G honest j, edgeSign j k • z 0 j k) :=
    Finset.sum_nbij Subtype.val
      (fun _ hj ↦ (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, ((mem_honestComponentNodes G honest C).mp (Finset.mem_coe.mp hj)).1⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp hj⟩),
        rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum2 :
      ∑ j ∈ honestComponentNodes G honest C, ∑ k ∈ honestNeighbors G honest j,
        (if hk : j ∈ honest ∧ G.Adj j k ∧ k ∈ honest then
          edgeSign j k • (z 0 j k - z 0 k j) else 0) =
        ∑ j ∈ honestComponentNodes G honest C, ∑ k ∈ honestNeighbors G honest j,
          edgeSign j k • (z 0 j k - z 0 k j) :=
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ by
      rw [dite_pos_eq ⟨((mem_honestComponentNodes G honest C).mp hj).1,
        ((mem_honestNeighbors G honest).mp hk).1, ((mem_honestNeighbors G honest).mp hk).2⟩]
  rw [hsum1, hsum2, sum_noisyLocalGrad_eq G honest C (gradVal t.1) (z 0), add_sub_cancel_right]

end DflPropAndEquiv

section NodeSumFactorization

/-- Node-wise initial auxiliary edge sums `(S, T)` where
`S j = ∑_{k ∈ N_j} B_{j|k} z_{j|k}^{(0)}` and `T j = ∑_{k ∈ N_j} B_{j|k} z_{k|j}^{(0)}`. -/
def auxInitNodeSums {V E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (z0 : V → V → E) :
    (V → E) × (V → E) :=
  (fun j ↦ ∑ k ∈ G.neighborFinset j, edgeSign j k • z0 j k,
   fun j ↦ ∑ k ∈ G.neighborFinset j, edgeSign j k • z0 k j)

/-- Definition of `auxInitNodeSums`. -/
theorem auxInitNodeSums_def {V E : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] :
    auxInitNodeSums G (E := E) = fun z0 ↦
      (fun j ↦ ∑ k ∈ G.neighborFinset j, edgeSign j k • z0 j k,
       fun j ↦ ∑ k ∈ G.neighborFinset j, edgeSign j k • z0 k j) := by rfl

@[simp] theorem auxInitNodeSums_fst_apply {V E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (z0 : V → V → E)
    (j : V) :
    (auxInitNodeSums G z0).1 j = ∑ k ∈ G.neighborFinset j, edgeSign j k • z0 j k := by rfl

@[simp] theorem auxInitNodeSums_snd_apply {V E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] (z0 : V → V → E)
    (j : V) :
    (auxInitNodeSums G z0).2 j = ∑ k ∈ G.neighborFinset j, edgeSign j k • z0 k j := by rfl

/-- Measurability of `auxInitNodeSums` in `z0`. -/
@[fun_prop] theorem measurable_auxInitNodeSums {V E : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E] :
    Measurable (auxInitNodeSums G (E := E)) := by
  simp_rw [auxInitNodeSums_def]
  have hev : ∀ a b, Measurable fun z0 : V → V → E ↦ z0 a b :=
    fun a b ↦ (measurable_pi_apply b).comp (measurable_pi_apply a)
  exact (measurable_pi_iff.mpr fun j ↦ Finset.measurable_sum _ fun k _ ↦
    (hev j k).const_smul (edgeSign j k)).prodMk
    (measurable_pi_iff.mpr fun j ↦ Finset.measurable_sum _ fun k _ ↦
      (hev k j).const_smul (edgeSign j k))

/-- Deterministic measurable recovery of `S = (auxInitNodeSums G (z 0)).1` from `cflObs`
at `t = 0`. -/
def recoverInitNodeSumS {V D E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E] (ρ : ℝ)
    (obs : CflObsSpace V D E honest tMax) (j : V) : E :=
  -(obs.2.2 0 j + (ρ * (G.degree j : ℝ)) • obs.2.1 0 j)

@[simp] theorem recoverInitNodeSumS_apply {V D E : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E] (ρ : ℝ)
    (obs : CflObsSpace V D E honest tMax) (j : V) :
    recoverInitNodeSumS G honest tMax ρ obs j =
      -(obs.2.2 0 j + (ρ * (G.degree j : ℝ)) • obs.2.1 0 j) := by rfl

/-- Measurability of `recoverInitNodeSumS`. -/
@[fun_prop] theorem measurable_recoverInitNodeSumS {V D E : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    [MeasurableConstSMul ℝ E] (ρ : ℝ) :
    Measurable (recoverInitNodeSumS (D := D) (E := E) G honest tMax ρ) :=
  measurable_pi_iff.mpr fun j ↦ ((measurable_cflObs_g honest tMax 0 j).add
    ((measurable_cflObs_w honest tMax 0 j).const_smul (ρ * (G.degree j : ℝ)))).neg

/-- Deterministic measurable recovery of `T = (auxInitNodeSums G (z 0)).2` from `cflObs`
when `1 ≤ tMax` (`t = 0, 1`). -/
def recoverInitNodeSumT {V D E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ)
    (obs : CflObsSpace V D E honest tMax) (j : V) : E :=
  if h1 : 1 ≤ tMax then
    let t1 : Fin (tMax + 1) := ⟨1, Nat.lt_succ_of_le h1⟩
    let s0 : E := -(obs.2.2 0 j + (ρ * (G.degree j : ℝ)) • obs.2.1 0 j)
    let s1 : E := -(obs.2.2 t1 j + (ρ * (G.degree j : ℝ)) • obs.2.1 t1 j)
    θ⁻¹ • (s1 - (1 - θ) • s0 + (2 * ρ * θ) • ∑ k ∈ G.neighborFinset j, obs.2.1 0 k)
  else 0

/-- Measurability of `recoverInitNodeSumT`. -/
@[fun_prop] theorem measurable_recoverInitNodeSumT {V D E : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableNeg E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ) :
    Measurable (recoverInitNodeSumT (D := D) (E := E) G honest tMax θ ρ) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_; dsimp only [recoverInitNodeSumT]
  by_cases h1 : 1 ≤ tMax
  · simp_rw [dite_pos_eq h1]
    let t1 : Fin (tMax + 1) := ⟨1, Nat.lt_succ_of_le h1⟩
    have hs0 := ((measurable_cflObs_g (D := D) (E := E) honest tMax 0 j).add
      ((measurable_cflObs_w honest tMax 0 j).const_smul (ρ * (G.degree j : ℝ)))).neg
    have hs1 := ((measurable_cflObs_g (D := D) (E := E) honest tMax t1 j).add
      ((measurable_cflObs_w honest tMax t1 j).const_smul (ρ * (G.degree j : ℝ)))).neg
    exact ((hs1.sub (hs0.const_smul (1 - θ))).add ((Finset.measurable_sum _ fun k _ ↦
      measurable_cflObs_w honest tMax 0 k).const_smul (2 * ρ * θ))).const_smul θ⁻¹
  · simp_rw [dite_neg_eq h1]; exact measurable_const

/-- Closed node-wise recurrence propagating `(S_t, T_t)` using only `st0 = (S_0, T_0)` and
`w s` for `s < t`. -/
def auxNodeSumsStep {V E : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [AddCommGroup E] [Module ℝ E] (θ ρ : ℝ) (st0 : (V → E) × (V → E)) (w : ℕ → V → E) :
    ℕ → (V → E) × (V → E)
  | 0 => st0
  | t + 1 =>
    let prev := auxNodeSumsStep G θ ρ st0 w t
    (fun j ↦ (1 - θ) • prev.1 j + θ • prev.2 j -
        (2 * ρ * θ) • ∑ k ∈ G.neighborFinset j, w t k,
     fun j ↦ (1 - θ) • prev.2 j + θ • prev.1 j +
        (2 * ρ * θ * (G.degree j : ℝ)) • w t j)

/-- Measurability of `auxNodeSumsStep` in `(st0, w)` at every iteration `t`. -/
@[fun_prop] theorem measurable_auxNodeSumsStep {V E : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] [MeasurableConstSMul ℝ E] (θ ρ : ℝ) (t : ℕ) :
    Measurable fun p : ((V → E) × (V → E)) × (ℕ → V → E) ↦ auxNodeSumsStep G θ ρ p.1 p.2 t := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    dsimp only [auxNodeSumsStep]
    have hwt : Measurable fun p : ((V → E) × (V → E)) × (ℕ → V → E) ↦ p.2 t :=
      (measurable_pi_apply t).comp measurable_snd
    refine (measurable_pi_iff.mpr fun j ↦ ?_).prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
    · exact ((((measurable_pi_apply j).comp (measurable_fst.comp ih)).const_smul (1 - θ)).add
        (((measurable_pi_apply j).comp (measurable_snd.comp ih)).const_smul θ)).sub
        ((Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).comp hwt).const_smul
          (2 * ρ * θ))
    · exact ((((measurable_pi_apply j).comp (measurable_snd.comp ih)).const_smul (1 - θ)).add
        (((measurable_pi_apply j).comp (measurable_fst.comp ih)).const_smul θ)).add
        (((measurable_pi_apply j).comp hwt).const_smul (2 * ρ * θ * (G.degree j : ℝ)))

/-- `(∑_{k ∈ N_j} B_{j|k} z_{j|k}^{(t)}, ∑_{k ∈ N_j} B_{j|k} z_{k|j}^{(t)})` equals
`auxNodeSumsStep` applied to `auxInitNodeSums G (z 0)`. -/
theorem auxNodeSumsStep_eq_auxInitNodeSums {V E : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [AddCommGroup E] [Module ℝ E] {θ ρ : ℝ}
    {w : ℕ → V → E} {z : ℕ → V → V → E} (haux : IsDflAuxUpdate G θ ρ w z) (t : ℕ) :
    auxNodeSumsStep G θ ρ (auxInitNodeSums G (z 0)) w t = auxInitNodeSums G (z t) := by
  rw [isDflAuxUpdate_def] at haux
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [auxNodeSumsStep]; rw [ih]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · dsimp only
      rw [auxInitNodeSums_fst_apply, auxInitNodeSums_fst_apply, auxInitNodeSums_snd_apply]
      have hterm : ∀ k ∈ G.neighborFinset j, edgeSign j k • z (t + 1) j k =
          (1 - θ) • (edgeSign j k • z t j k) + θ • (edgeSign j k • z t k j) -
            (2 * ρ * θ) • w t k := fun k hk ↦ by
        have hadj : G.Adj j k := (G.mem_neighborFinset j k).mp hk
        rw [haux t k j (G.adj_symm hadj)]; simp only [smul_add, smul_smul]
        have hmul : edgeSign j k * (θ * (2 * ρ * edgeSign k j)) = -(2 * ρ * θ) := by
          calc edgeSign j k * (θ * (2 * ρ * edgeSign k j))
              = (2 * ρ * θ) * (edgeSign j k * edgeSign k j) := by ring
            _ = -(2 * ρ * θ) := by rw [edgeSign_mul_edgeSign_of_ne hadj.ne]; ring
        rw [mul_comm (edgeSign j k) (1 - θ), mul_comm (edgeSign j k) θ, hmul, neg_smul]; abel
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
    · dsimp only
      rw [auxInitNodeSums_snd_apply, auxInitNodeSums_snd_apply, auxInitNodeSums_fst_apply]
      have hterm : ∀ k ∈ G.neighborFinset j, edgeSign j k • z (t + 1) k j =
          (1 - θ) • (edgeSign j k • z t k j) + θ • (edgeSign j k • z t j k) +
            (2 * ρ * θ) • w t j := fun k hk ↦ by
        have hadj : G.Adj j k := (G.mem_neighborFinset j k).mp hk
        rw [haux t j k hadj]; simp only [smul_add, smul_smul]
        have hmul : edgeSign j k * (θ * (2 * ρ * edgeSign j k)) = 2 * ρ * θ := by
          calc edgeSign j k * (θ * (2 * ρ * edgeSign j k))
              = (2 * ρ * θ) * (edgeSign j k * edgeSign j k) := by ring
            _ = 2 * ρ * θ := by rw [edgeSign_sq_of_ne hadj.ne, mul_one]
        rw [mul_comm (edgeSign j k) (1 - θ), mul_comm (edgeSign j k) θ, hmul]; abel
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum, ← Finset.smul_sum, Finset.sum_const,
        SimpleGraph.card_neighborFinset_eq_degree, ← Nat.cast_smul_eq_nsmul ℝ (G.degree j),
        smul_smul, mul_comm (G.degree j : ℝ)]

/-- **Node-sum factorization lemma for Theorem 1(a)**: under `IsDflStationary` and
`IsDflAuxUpdate` (`θ ≠ 0`), (1) `S` is recovered from `cflObs` (`t = 0`), (2) when `1 ≤ tMax`,
`T` is recovered from `cflObs` (`t = 0, 1`), and (3) `∑_{k ∈ N_j} B_{j|k} z_{j|k}^{(t)}`
depends on `z 0` only through `S`, `T`, and `{w s}_{s < t}`. -/
theorem auxInitNodeSums_eq_of_stationary_auxUpdate {V D E : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [Module ℝ E] {θ ρ : ℝ} {grad : V → E → E} (X : V → D) (w : ℕ → V → E)
    (z : ℕ → V → V → E) (hstat : IsDflStationary G ρ grad w z)
    (haux : IsDflAuxUpdate G θ ρ w z) (hθ : θ ≠ 0) :
    (auxInitNodeSums G (z 0)).1 =
        recoverInitNodeSumS G honest tMax ρ
          (cflObs honest tMax X w (fun t j ↦ grad j (w t j))) ∧
      (1 ≤ tMax → (auxInitNodeSums G (z 0)).2 =
        recoverInitNodeSumT G honest tMax θ ρ
          (cflObs honest tMax X w (fun t j ↦ grad j (w t j)))) ∧
      (∀ t j, ∑ k ∈ G.neighborFinset j, edgeSign j k • z t j k =
        (auxNodeSumsStep G θ ρ (auxInitNodeSums G (z 0)) w t).1 j) := by
  rw [isDflStationary_def] at hstat
  have hS : (auxInitNodeSums G (z 0)).1 =
      recoverInitNodeSumS G honest tMax ρ
        (cflObs honest tMax X w (fun t j ↦ grad j (w t j))) := by
    ext j; rw [auxInitNodeSums_fst_apply, recoverInitNodeSumS_apply,
      cflObs_snd_fst_apply, cflObs_snd_snd_apply, Fin.val_zero]
    exact eq_neg_of_add_eq_zero_left (by rw [← hstat 0 j]; abel)
  refine ⟨hS, fun h1 ↦ ?_, fun t j ↦ ?_⟩
  · ext j; dsimp only [recoverInitNodeSumT]; rw [dite_pos_eq h1]
    simp only [cflObs_snd_fst_apply, cflObs_snd_snd_apply, Fin.val_zero]
    have hs1 : ∑ k ∈ G.neighborFinset j, edgeSign j k • z 1 j k =
        -(grad j (w 1 j) + (ρ * (G.degree j : ℝ)) • w 1 j) :=
      eq_neg_of_add_eq_zero_left (by rw [← hstat 1 j]; abel)
    have hstep1 := congrFun (congrArg Prod.fst (auxNodeSumsStep_eq_auxInitNodeSums haux 1)) j
    dsimp only [auxNodeSumsStep] at hstep1
    simp only [auxInitNodeSums_fst_apply, auxInitNodeSums_snd_apply] at hstep1
    have hS0 := congrFun hS j
    simp only [auxInitNodeSums_fst_apply, recoverInitNodeSumS_apply,
      cflObs_snd_fst_apply, cflObs_snd_snd_apply, Fin.val_zero] at hS0
    rw [hs1, hS0] at hstep1
    have hθT : θ • ∑ k ∈ G.neighborFinset j, edgeSign j k • z 0 k j =
        -(grad j (w 1 j) + (ρ * (G.degree j : ℝ)) • w 1 j) -
          (1 - θ) • -(grad j (w 0 j) + (ρ * (G.degree j : ℝ)) • w 0 j) +
          (2 * ρ * θ) • ∑ k ∈ G.neighborFinset j, w 0 k := by rw [← hstep1]; abel
    rw [auxInitNodeSums_snd_apply, ← hθT, smul_smul, inv_mul_cancel₀ hθ, one_smul]
  · rw [auxNodeSumsStep_eq_auxInitNodeSums haux t, auxInitNodeSums_fst_apply]

/-- General conditional-independence factorization helper for Theorem 1(a):
if `Z0 ⟂ᵢ[P] X`, `Xi = π ∘ X`, `ST = η ∘ Z0`, `C = φ(X, ST)`, `ST = ψ ∘ C`, and
`D = χ(C, Z0)`, then `I_P(Xi; D) ≤ I_P(Xi; C)`. -/
theorem mutualInfoRV_comp_le_of_indepFun_factor
    {Ω α β ζ σ γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace ζ] [StandardBorelSpace ζ] [Nonempty ζ]
    [MeasurableSpace σ] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xi : Ω → α} {X : Ω → β} {Z0 : Ω → ζ} {ST : Ω → σ} {C : Ω → γ} {D : Ω → δ}
    (hX : AEMeasurable X P) (hZ0 : AEMeasurable Z0 P)
    {π : β → α} {η : ζ → σ} {φ : β × σ → γ} {ψ : γ → σ} {χ : γ × ζ → δ}
    (hπ : Measurable π) (hη : Measurable η) (hφ : Measurable φ)
    (hψ : Measurable ψ) (hχ : Measurable χ) (hind : Z0 ⟂ᵢ[P] X)
    (hXi_eq : Xi =ᵐ[P] π ∘ X) (hST_eq : ST =ᵐ[P] η ∘ Z0)
    (hC_eq : C =ᵐ[P] fun ω ↦ φ (X ω, ST ω)) (hST_C : ST =ᵐ[P] ψ ∘ C)
    (hD_eq : D =ᵐ[P] fun ω ↦ χ (C ω, Z0 ω)) :
    mutualInfoRV Xi D P ≤ mutualInfoRV Xi C P := by
  let C' : Ω → γ := fun ω ↦ φ (X ω, η (Z0 ω))
  have hηZ0 : AEMeasurable (η ∘ Z0) P := hη.comp_aemeasurable hZ0
  have hπX : AEMeasurable (π ∘ X) P := hπ.comp_aemeasurable hX
  have hC' : AEMeasurable C' P := hφ.comp_aemeasurable (hX.prodMk hηZ0)
  have hCC' : C =ᵐ[P] C' := by
    filter_upwards [hC_eq, hST_eq] with ω h1 h2
    dsimp only [C', Function.comp_apply] at h2 ⊢; rw [h1, h2]
  have hC : AEMeasurable C P := hC'.congr hCC'.symm
  have hd_le : mutualInfoRV Xi D P ≤ mutualInfoRV (π ∘ X) (fun ω ↦ (C ω, Z0 ω)) P := by
    rw [mutualInfoRV_congr_ae hXi_eq hD_eq]
    exact mutualInfoRV_comp_le hπX (hC.prodMk hZ0) measurable_id hχ
  have hswap : mutualInfoRV (π ∘ X) (fun ω ↦ (C ω, Z0 ω)) P =
      mutualInfoRV (π ∘ X) (fun ω ↦ (Z0 ω, C ω)) P :=
    (mutualInfoRV_comp_equiv_right hπX (hC.prodMk hZ0) MeasurableEquiv.prodComm).symm
  have hcond_eq : condMutualInfoRV (π ∘ X) Z0 C P =
      condMutualInfoRV (π ∘ X) Z0 (fun ω ↦ (C' ω, (η ∘ Z0) ω)) P := by
    refine (condMutualInfoRV_congr_ae Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hCC').trans
      ((condMutualInfoRV_cond_prod_comp hπX hZ0 hC' hψ).symm.trans
        (condMutualInfoRV_congr_ae Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl ?_))
    filter_upwards [hCC', hST_C, hST_eq] with ω hc' hsc hs0
    dsimp only [Function.comp_apply] at hsc hs0 ⊢; rw [← hc', ← hsc, hs0]
  have hzero_joint : condMutualInfoRV Z0 (fun ω ↦ (C' ω, (π ∘ X) ω)) (η ∘ Z0) P = 0 :=
    condMutualInfoRV_eq_zero_of_indepFun_of_comp hZ0 hηZ0 hX
      ((hφ.comp (measurable_snd.prodMk measurable_fst)).prodMk (hπ.comp measurable_snd))
      (hind.symm.comp measurable_id (measurable_id.prodMk hη))
  have hcond_zero : condMutualInfoRV (π ∘ X) Z0 C P = 0 := by
    have hsplit := condMutualInfoRV_prod_right_eq_add hZ0 hC' hπX hηZ0
    rw [hzero_joint, eq_comm, add_eq_zero] at hsplit
    rw [hcond_eq, condMutualInfoRV_comm hπX hZ0 (hC'.prodMk hηZ0)]
    exact hsplit.2
  rw [hswap, mutualInfoRV_prod_right_eq_add hπX hZ0 hC, hcond_zero, add_zero,
    mutualInfoRV_congr_ae hXi_eq.symm Filter.EventuallyEq.rfl] at hd_le
  exact hd_le

end NodeSumFactorization

end Papers.arxiv_2407_09324
