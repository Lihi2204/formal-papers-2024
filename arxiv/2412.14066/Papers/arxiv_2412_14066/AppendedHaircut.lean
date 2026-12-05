module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Pehrson, "Computing Your Ideal
   Haircut Routine", arXiv:2412.14066, https://arxiv.org/abs/2412.14066. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14066.Defs
public import Papers.arxiv_2412_14066.HaircutModel
public import Papers.arxiv_2412_14066.TimingExponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Appended Haircut Process Equivalence and Started Growing Process Laws

This module formalizes the process-level identities in Section 3.4 of `arXiv:2412.14066`
(*Computing Your Ideal Haircut Routine* by Blake Pehrson) under standard Lean axioms, connecting
the two-process appended haircut formulation of `\label{def:haircuts and haircut processes}` with
the sample-path-preserving haircut operator `applyHaircut` discussed in
`\label{rem:sample path not preserved}`, together with the started-growing-process laws
`(G_t^{\min\{G_s, ℓ\}})_{t ≥ 0} ~ (G_t^{G_{ℓ/r}})_{t ≥ 0} ~ (G_{ℓ/r + t})_{t ≥ 0}`.

## Main declarations

* `Papers.«arxiv-2412.14066».startedGrowingProcess_eq_growingProcess_sInf`: hitting-time identity
  `G_t^α = G_{inf {u ≥ 0 | G_u = α} + t}` for `0 < r`.
* `Papers.«arxiv-2412.14066».appendedHaircut`: two-process appended haircut operator evaluating
  `G_t` for `t < s` and `(G')_{t - s}^{\min(G_s, ℓ)}` for `t ≥ s`.
* `Papers.«arxiv-2412.14066».identDistrib_startedGrowingProcess_of_identDistrib`,
  `Papers.«arxiv-2412.14066».identDistrib_startedGrowingProcess_min_cutoff`:
  `(G'_t^{\min\{G_s, ℓ\}})_{t ≥ 0} ~ (G'_t^{G_{ℓ/r}})_{t ≥ 0}` for `ℓ ≤ r * s`.
* `Papers.«arxiv-2412.14066».identDistrib_startedGrowingProcess_growingProcess`:
  `(G'_t^{G_u})_{t ≥ 0} ~ (G_{u + t})_{t ≥ 0}`.
* `Papers.«arxiv-2412.14066».identDistrib_appendedHaircut_applyHaircut`: full process-law
  equivalence on `ℝ≥0 → ℝ` between `appendedHaircut` and `applyHaircut`.

## Source correspondence

* `main.tex`:
  * `\label{def:haircuts and haircut processes}` (`main.tex:432-447`) and
    `\label{rem:sample path not preserved}` (`main.tex:448-450`):
    `startedGrowingProcess_eq_growingProcess_sInf`, `appendedHaircut`,
    `identDistrib_appendedHaircut_applyHaircut`.
  * Post-haircut process laws (`main.tex:500-507`):
    `identDistrib_startedGrowingProcess_of_identDistrib`,
    `identDistrib_startedGrowingProcess_min_cutoff`,
    `identDistrib_startedGrowingProcess_growingProcess`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_14066

open TauCeti.Probability

/-- For `0 < r`, the started growing process `G_t^α` equals `G_{τ + t}` evaluated after the first
hitting time `τ = inf {u ≥ 0 | G_u = α}` of `growingProcess r X`. -/
theorem startedGrowingProcess_eq_growingProcess_sInf {Ω : Type*} {r : ℝ≥0} (hr : 0 < r)
    (X : ℕ → Ω → ℝ≥0) (α t : ℝ≥0) (ω : Ω) :
    startedGrowingProcess r X α t ω =
      growingProcess r X (sInf {u : ℝ≥0 | growingProcess r X u ω = α} + t) ω := by
  rw [firstHittingTime_growingProcess_eq hr, growingProcess_apply, startedGrowingProcess_apply,
    startedTimingProcess_apply]

/-- Two-process appended haircut operator `(ℓ, s).G` defined by evaluating `G_t` for `t < s` and a
second growing process `(G')_{t - s}^{\min(G_s, ℓ)}` started at `min (G_s) ℓ` for `t ≥ s`. -/
def appendedHaircut {Ω : Type*} (r : ℝ≥0) (X X' : ℕ → Ω → ℝ≥0) (ℓ s t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if t < s then growingProcess r X t ω
  else startedGrowingProcess r X' (min (growingProcess r X s ω) ℓ) (t - s) ω

lemma appendedHaircut_def {Ω : Type*} (r : ℝ≥0) (X X' : ℕ → Ω → ℝ≥0) (ℓ s t : ℝ≥0) (ω : Ω) :
    appendedHaircut r X X' ℓ s t ω =
      if t < s then growingProcess r X t ω
      else startedGrowingProcess r X' (min (growingProcess r X s ω) ℓ) (t - s) ω :=
  (rfl)

private def startedFuturePath (r : ℝ≥0) (p : ℝ≥0 × (ℕ → ℝ≥0)) (δ : ℝ≥0) : ℝ :=
  if δ < p.2 0 then (p.1 : ℝ) + r * δ
  else (r : ℝ) * (timingProcess (fun k (_ : Unit) ↦ p.2 k) δ () : ℝ)

private lemma measurable_startedFuturePath (r : ℝ≥0) : Measurable (startedFuturePath r) := by
  refine measurable_pi_iff.2 fun δ ↦ ?_
  have hcond : MeasurableSet {p : ℝ≥0 × (ℕ → ℝ≥0) | δ < p.2 0} :=
    measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd)
  have h1 : Measurable (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ (p.1 : ℝ) + r * δ) :=
    measurable_coe_nnreal_real.comp measurable_fst |>.add_const _
  have h2 : Measurable (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
      (r : ℝ) * (timingProcess (fun k (_ : Unit) ↦ p.2 k) δ () : ℝ)) := by
    have htp : (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
        (r : ℝ) * (timingProcess (fun k (_ : Unit) ↦ p.2 k) δ () : ℝ)) =
        fun p ↦ (r : ℝ) *
          (timingProcess (fun k (q : ℝ≥0 × (ℕ → ℝ≥0)) ↦ q.2 k) δ p : ℝ) := by
      funext p; simp [timingProcess_def, arrival_def]
    rw [htp]
    exact ((measurable_timingProcess (fun k ↦ (measurable_pi_apply k).comp measurable_snd) δ
      ).coe_nnreal_real).const_mul _
  exact Measurable.ite hcond h1 h2

private lemma measurable_firstExceedIndex_prod :
    Measurable (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ firstExceedIndex (fun n w ↦ w n) p.1 p.2) := by
  classical
  refine measurable_to_countable' fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · have hpre : (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ firstExceedIndex (fun n w ↦ w n) p.1 p.2) ⁻¹' {0} =
        (⋂ n : ℕ, {p : ℝ≥0 × (ℕ → ℝ≥0) | p.2 n ≤ p.1}) ∪
          {p : ℝ≥0 × (ℕ → ℝ≥0) | p.1 < p.2 0} := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_ofPred_eq]
      constructor
      · intro h0
        by_cases hex : ∃ n : ℕ, p.1 < p.2 n
        · right
          simpa [h0] using firstExceedIndex_spec (X := fun (n : ℕ) (w : ℕ → ℝ≥0) ↦ w n) hex
        · left; exact fun n ↦ not_lt.mp fun h ↦ hex ⟨n, h⟩
      · rintro (hall | h0)
        · rw [firstExceedIndex_def, dite_eq_right (not_exists.mpr fun n ↦ not_lt.mpr (hall n))]
        · exact (firstExceedIndex_eq_iff (X := fun (n : ℕ) (w : ℕ → ℝ≥0) ↦ w n).mpr
            ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), h0⟩).2
    rw [hpre]
    exact (MeasurableSet.iInter fun n ↦
      measurableSet_le ((measurable_pi_apply n).comp measurable_snd) measurable_fst).union
      (measurableSet_lt measurable_fst ((measurable_pi_apply 0).comp measurable_snd))
  · have hpre : (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ firstExceedIndex (fun n w ↦ w n) p.1 p.2) ⁻¹' {m} =
        (⋂ k : ℕ, ⋂ (_ : k < m), {p : ℝ≥0 × (ℕ → ℝ≥0) | p.2 k ≤ p.1}) ∩
          {p : ℝ≥0 × (ℕ → ℝ≥0) | p.1 < p.2 m} := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · intro h
        have hex : ∃ n : ℕ, p.1 < p.2 n := by
          by_contra hno
          rw [firstExceedIndex_def, dite_eq_right hno] at h; exact hm h.symm
        exact firstExceedIndex_eq_iff (X := fun (n : ℕ) (w : ℕ → ℝ≥0) ↦ w n).mp ⟨hex, h⟩
      · intro ⟨hmin, hlt⟩
        exact (firstExceedIndex_eq_iff (X := fun (n : ℕ) (w : ℕ → ℝ≥0) ↦ w n).mpr ⟨hmin, hlt⟩).2
    rw [hpre]
    exact (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((measurable_pi_apply k).comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst ((measurable_pi_apply m).comp measurable_snd))

private def shiftedCoordSeq (p : ℝ≥0 × (ℕ → ℝ≥0)) (k : ℕ) : ℝ≥0 :=
  shiftedInterRenewals (fun n w ↦ w n) p.1 p.2 k

private lemma measurable_shiftedCoordSeq : Measurable shiftedCoordSeq := by
  refine Measurable.of_eval fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · have heq : (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ shiftedCoordSeq p 0) =
        fun p ↦ p.2 (firstExceedIndex (fun n w ↦ w n) p.1 p.2) - p.1 :=
      funext fun p ↦ by simp [shiftedCoordSeq]
    rw [heq]
    exact (measurable_snd.eval_index measurable_firstExceedIndex_prod).sub measurable_fst
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have heq : (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ shiftedCoordSeq p (j + 1)) =
        fun p ↦ p.2 (firstExceedIndex (fun n w ↦ w n) p.1 p.2 + (j + 1)) :=
      funext fun p ↦ by simp [shiftedCoordSeq]
    rw [heq]
    exact measurable_snd.eval_index (measurable_firstExceedIndex_prod.add_const (j + 1))

private lemma map_shiftedCoordSeq_expRenewalMeasure {lam : ℝ} (hlam : 0 < lam) (α : ℝ≥0) :
    (expRenewalMeasure lam).map (fun w ↦ shiftedCoordSeq (α, w)) = expRenewalMeasure lam := by
  have := isProbabilityMeasure_expRenewalMeasure hlam
  have := isProbabilityMeasure_nnrealExpMeasure hlam
  have hcoord : (fun (n : ℕ) (w : ℕ → ℝ≥0) ↦ w n) = expCoord :=
    funext fun n ↦ funext fun w ↦ (expCoord_apply n w).symm
  have hWind : iIndepFun (fun k w ↦ shiftedInterRenewals (fun n u ↦ u n) α w k)
      (expRenewalMeasure lam) := by
    rw [hcoord]
    exact iIndepFun_shiftedInterRenewals_of_expMeasure measurable_expCoord
      (iIndepFun_expCoord hlam) (hasLaw_expCoord hlam) α
  have hmap := hWind.map_fun_eq_infinitePi_map
    (fun k ↦ measurable_shiftedInterRenewals (fun n ↦ measurable_pi_apply n) α k)
  have hk_map : ∀ k : ℕ,
      (expRenewalMeasure lam).map (fun w ↦ shiftedInterRenewals (fun n u ↦ u n) α w k) =
        nnrealExpMeasure lam := fun k ↦ by
    have hk := hasLaw_shiftedInterRenewals_of_expMeasure measurable_expCoord
      (iIndepFun_expCoord hlam) (hasLaw_expCoord hlam) α k
    have hm_k := measurable_shiftedInterRenewals measurable_expCoord α k
    have hcomp : (fun w ↦ shiftedInterRenewals (fun n u ↦ u n) α w k) =
        Real.toNNReal ∘ fun w ↦ (shiftedInterRenewals expCoord α w k : ℝ) := by
      funext w; rw [hcoord]; exact Real.toNNReal_coe.symm
    rw [hcomp, ← Measure.map_map measurable_real_toNNReal hm_k.coe_nnreal_real,
      hk.map_eq, nnrealExpMeasure_def]
  change (expRenewalMeasure lam).map (fun w ↦ shiftedCoordSeq (α, w)) = _ at hmap
  have hpi :
      (Measure.infinitePi fun k ↦
          (expRenewalMeasure lam).map (fun w ↦ shiftedInterRenewals (fun n u ↦ u n) α w k)) =
        Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam := by
    congr 1; funext k; exact hk_map k
  exact hmap.trans (hpi.trans (expRenewalMeasure_def lam).symm)

private lemma map_prod_shiftedCoordSeq_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {lam : ℝ} (hlam : 0 < lam) {g : α → ℝ≥0} (hg : Measurable g) :
    (μ.prod (expRenewalMeasure lam)).map (fun q : α × (ℕ → ℝ≥0) ↦
      (q.1, shiftedCoordSeq (g q.1, q.2))) = μ.prod (expRenewalMeasure lam) := by
  have := isProbabilityMeasure_expRenewalMeasure hlam
  let Φ : α × (ℕ → ℝ≥0) → α × (ℕ → ℝ≥0) := fun q ↦ (q.1, shiftedCoordSeq (g q.1, q.2))
  have hΦ : Measurable Φ := measurable_fst.prodMk
    (measurable_shiftedCoordSeq.comp ((hg.comp measurable_fst).prodMk measurable_snd))
  ext E hE
  rw [Measure.map_apply hΦ hE, Measure.prod_apply (hΦ hE), Measure.prod_apply hE]
  refine lintegral_congr fun a ↦ ?_
  have hSa : MeasurableSet (Prod.mk a ⁻¹' E) := (measurable_const.prodMk measurable_id) hE
  have hpre : Prod.mk a ⁻¹' (Φ ⁻¹' E) =
      (fun w : ℕ → ℝ≥0 ↦ shiftedCoordSeq (g a, w)) ⁻¹' (Prod.mk a ⁻¹' E) := rfl
  have hm_a : Measurable (fun w : ℕ → ℝ≥0 ↦ shiftedCoordSeq (g a, w)) :=
    measurable_shiftedCoordSeq.comp (measurable_const.prodMk measurable_id)
  rw [hpre, ← Measure.map_apply hm_a hSa, map_shiftedCoordSeq_expRenewalMeasure hlam (g a)]

private lemma startedGrowingProcess_eq_startedFuturePath_of_hit {Ω : Type*}
    {X' : ℕ → Ω → ℝ≥0} {r β δ : ℝ≥0} (hr : 0 < r) {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival X' n ω) atTop atTop)
    (hhit : ∃ n : ℕ, β / r < X' n ω) :
    (startedGrowingProcess r X' β δ ω : ℝ) =
      startedFuturePath r (β, shiftedCoordSeq (β / r, fun n ↦ X' n ω)) δ := by
  have hseq : ∀ k, shiftedInterRenewals X' (β / r) ω k =
      shiftedCoordSeq (β / r, fun n ↦ X' n ω) k := fun k ↦ by
    dsimp only [shiftedCoordSeq]
    cases k <;> simp [shiftedInterRenewals_zero, shiftedInterRenewals_succ, firstExceedIndex_def]
  rw [startedGrowingProcess_apply, startedTimingProcess_eq_of_hit hω hhit]
  dsimp only [startedFuturePath]
  by_cases hlt : δ < shiftedCoordSeq (β / r, fun n ↦ X' n ω) 0
  · have hlt' : δ < shiftedInterRenewals X' (β / r) ω 0 := by rwa [hseq 0]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt' h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div, mul_add,
      mul_div_cancel₀ _ (NNReal.coe_pos.mpr hr).ne']
  · have hlt' : ¬ δ < shiftedInterRenewals X' (β / r) ω 0 := by rwa [hseq 0]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), NNReal.coe_mul]
    congr 1
    have htp : timingProcess (fun k ω' ↦ shiftedInterRenewals X' (β / r) ω' k) δ ω =
        timingProcess (fun k (_ : Unit) ↦ shiftedCoordSeq (β / r, fun n ↦ X' n ω) k) δ () := by
      simp only [timingProcess_def, arrival_def]
      congr 1; ext u; simp only [mem_ofPred_eq]
      constructor <;> rintro ⟨n, hn, hu⟩ <;>
        exact ⟨n, by simpa [hseq] using hn, by simpa [hseq] using hu⟩
    exact congrArg NNReal.toReal htp

private lemma map_seq_eq_expRenewalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X' : ℕ → Ω → ℝ≥0} {lam : ℝ}
    (hX' : ∀ n, Measurable (X' n)) (hindep' : iIndepFun X' P)
    (hlaw' : ∀ n, HasLaw (fun ω ↦ (X' n ω : ℝ)) (expMeasure lam) P) :
    P.map (fun ω n ↦ X' n ω) = expRenewalMeasure lam := by
  have hn_map : ∀ n : ℕ, P.map (X' n) = nnrealExpMeasure lam := fun n ↦ by
    have hcomp : X' n = Real.toNNReal ∘ fun ω ↦ (X' n ω : ℝ) := by
      funext ω; exact Real.toNNReal_coe.symm
    rw [hcomp, ← Measure.map_map measurable_real_toNNReal (hX' n).coe_nnreal_real,
      (hlaw' n).map_eq, nnrealExpMeasure_def]
  rw [hindep'.map_fun_eq_infinitePi_map hX', expRenewalMeasure_def]
  congr 1; funext n; exact hn_map n

private lemma ae_forall_exists_gt_of_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X' : ℕ → Ω → ℝ≥0} {lam : ℝ}
    (hX' : ∀ n, Measurable (X' n)) (hindep' : iIndepFun X' P)
    (hlaw' : ∀ n, HasLaw (fun ω ↦ (X' n ω : ℝ)) (expMeasure lam) P) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ n : ℕ, (N : ℝ≥0) < X' n ω := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw' 0)
  have := isProbabilityMeasure_expMeasure hlam
  rw [ae_all_iff]; intro N
  have hpos : 0 < P {ω | (N : ℝ≥0) < X' 0 ω} := by
    have heq : {ω | (N : ℝ≥0) < X' 0 ω} = {ω | ((N : ℝ≥0) : ℝ) < (X' 0 ω : ℝ)} := by
      ext ω; exact NNReal.coe_lt_coe.symm
    rw [heq, (hlaw' 0).measure_eq (p := fun y : ℝ ↦ ((N : ℝ≥0) : ℝ) < y) measurableSet_Ioi,
      Set.Ioi_def, measure_Ioi_expMeasure hlam (N : ℝ≥0),
      ite_eq_left_iff.mpr (fun h ↦ absurd (N : ℝ≥0).coe_nonneg h)]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact ae_exists_gt_of_iid hX' hindep' (fun n ↦ (hlaw' n).identDistrib_nnreal (hlaw' 0)) hpos

private lemma hasLaw_startedGrowingProcess_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X' : ℕ → Ω → ℝ≥0} {lam : ℝ}
    (hX' : ∀ n, Measurable (X' n)) (hindep' : iIndepFun X' P)
    (hlaw' : ∀ n, HasLaw (fun ω ↦ (X' n ω : ℝ)) (expMeasure lam) P)
    {r : ℝ≥0} (hr : 0 < r) {M : Ω → ℝ≥0} (hM : Measurable M)
    (hMind : IndepFun M (fun ω n ↦ X' n ω) P) :
    HasLaw (fun ω (δ : ℝ≥0) ↦ (startedGrowingProcess r X' (M ω) δ ω : ℝ))
      (((P.map M).prod (expRenewalMeasure lam)).map (startedFuturePath r)) P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw' 0)
  have := isProbabilityMeasure_expRenewalMeasure hlam
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN' : ∀ n, HasLaw (fun ω ↦ (X' n ω : ℝ)) (expMeasure lamNN) P := hlaw'
  let g : ℝ≥0 → ℝ≥0 := fun x ↦ x / r
  have hg : Measurable g := measurable_id.div_const r
  let Φ : ℝ≥0 × (ℕ → ℝ≥0) → ℝ≥0 × (ℕ → ℝ≥0) := fun q ↦ (q.1, shiftedCoordSeq (g q.1, q.2))
  have hΦ : Measurable Φ := measurable_fst.prodMk
    (measurable_shiftedCoordSeq.comp ((hg.comp measurable_fst).prodMk measurable_snd))
  have hX'm : Measurable (fun ω n ↦ X' n ω) := Measurable.of_eval hX'
  have hae : (fun ω (δ : ℝ≥0) ↦ (startedGrowingProcess r X' (M ω) δ ω : ℝ)) =ᵐ[P]
      ((startedFuturePath r ∘ Φ) ∘ fun ω ↦ (M ω, fun n ↦ X' n ω)) := by
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep' hlawNN',
      ae_forall_exists_gt_of_expMeasure hX' hindep' hlaw'] with ω hω hN
    funext δ
    obtain ⟨N, hMN⟩ := exists_nat_ge (M ω / r)
    obtain ⟨n, hn⟩ := hN N
    exact startedGrowingProcess_eq_startedFuturePath_of_hit hr hω ⟨n, hMN.trans_lt hn⟩
  have hcomp_m : Measurable ((startedFuturePath r ∘ Φ) ∘ fun ω ↦ (M ω, fun n ↦ X' n ω)) :=
    ((measurable_startedFuturePath r).comp hΦ).comp (hM.prodMk hX'm)
  refine ⟨hcomp_m.aemeasurable.congr hae.symm, ?_⟩
  rw [Measure.map_congr hae,
    ← Measure.map_map ((measurable_startedFuturePath r).comp hΦ) (hM.prodMk hX'm),
    hMind.map_prod_eq_prod_map_map hM.aemeasurable hX'm.aemeasurable,
    map_seq_eq_expRenewalMeasure hX' hindep' hlaw',
    ← Measure.map_map (measurable_startedFuturePath r) hΦ,
    map_prod_shiftedCoordSeq_eq (P.map M) hlam hg]

/-- Process-law invariance of started growing processes under identically distributed random
initial lengths independent of the driving `exp(λ)` inter-renewal sequences. -/
theorem identDistrib_startedGrowingProcess_of_identDistrib
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X₁ : ℕ → Ω₁ → ℝ≥0} {X₂ : ℕ → Ω₂ → ℝ≥0} {lam : ℝ}
    (hX₁ : ∀ n, Measurable (X₁ n)) (hindep₁ : iIndepFun X₁ P₁)
    (hlaw₁ : ∀ n, HasLaw (fun ω ↦ (X₁ n ω : ℝ)) (expMeasure lam) P₁)
    (hX₂ : ∀ n, Measurable (X₂ n)) (hindep₂ : iIndepFun X₂ P₂)
    (hlaw₂ : ∀ n, HasLaw (fun ω ↦ (X₂ n ω : ℝ)) (expMeasure lam) P₂)
    {r : ℝ≥0} (hr : 0 < r) {M₁ : Ω₁ → ℝ≥0} {M₂ : Ω₂ → ℝ≥0}
    (hM₁ : Measurable M₁) (hM₂ : Measurable M₂)
    (hMind₁ : IndepFun M₁ (fun ω n ↦ X₁ n ω) P₁)
    (hMind₂ : IndepFun M₂ (fun ω n ↦ X₂ n ω) P₂)
    (hMid : IdentDistrib M₁ M₂ P₁ P₂) :
    IdentDistrib
      (fun ω (t : ℝ≥0) ↦ (startedGrowingProcess r X₁ (M₁ ω) t ω : ℝ))
      (fun ω (t : ℝ≥0) ↦ (startedGrowingProcess r X₂ (M₂ ω) t ω : ℝ)) P₁ P₂ := by
  have h1 := hasLaw_startedGrowingProcess_of_indep hX₁ hindep₁ hlaw₁ hr hM₁ hMind₁
  have h2 := hasLaw_startedGrowingProcess_of_indep hX₂ hindep₂ hlaw₂ hr hM₂ hMind₂
  rw [hMid.map_eq] at h1
  exact h1.identDistrib h2

/-- For independent i.i.d. `exp(λ)` sequences `X` and `X'`, `0 < r`, and `ℓ ≤ r * s`, the
growing process `G'` started at `min (G_s) ℓ` has the same process law on `ℝ≥0 → ℝ` as `G'`
started at `G_{ℓ/r}`. -/
theorem identDistrib_startedGrowingProcess_min_cutoff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' : ℕ → Ω → ℝ≥0} {lam : ℝ}
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (hX' : ∀ n, Measurable (X' n)) (hindep' : iIndepFun X' P)
    (hlaw' : ∀ n, HasLaw (fun ω ↦ (X' n ω : ℝ)) (expMeasure lam) P)
    (hXX' : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ X' n ω) P)
    {r ℓ s : ℝ≥0} (hr : 0 < r) (hle : ℓ ≤ r * s) :
    IdentDistrib
      (fun ω (t : ℝ≥0) ↦
        (startedGrowingProcess r X' (min (growingProcess r X s ω) ℓ) t ω : ℝ))
      (fun ω (t : ℝ≥0) ↦
        (startedGrowingProcess r X' (growingProcess r X (ℓ / r) ω) t ω : ℝ)) P P := by
  have hm_gp : ∀ u : ℝ≥0, Measurable (fun w : ℕ → ℝ≥0 ↦ growingProcess r (fun n v ↦ v n) u w) :=
    fun u ↦ measurable_growingProcess r (fun n ↦ measurable_pi_apply n) u
  have hM₁_eq : (fun ω ↦ min (growingProcess r X s ω) ℓ) =
      (fun w ↦ min (growingProcess r (fun n v ↦ v n) s w) ℓ) ∘ (fun ω n ↦ X n ω) := by
    funext ω; dsimp only [Function.comp_apply]
    rw [growingProcess_apply, growingProcess_apply,
      timingProcess_comp (X := fun (n : ℕ) (v : ℕ → ℝ≥0) ↦ v n) (f := fun ω n ↦ X n ω)]
  have hM₂_eq : growingProcess r X (ℓ / r) =
      (fun w ↦ growingProcess r (fun n v ↦ v n) (ℓ / r) w) ∘ (fun ω n ↦ X n ω) := by
    funext ω; dsimp only [Function.comp_apply]
    rw [growingProcess_apply, growingProcess_apply,
      timingProcess_comp (X := fun (n : ℕ) (v : ℕ → ℝ≥0) ↦ v n) (f := fun ω n ↦ X n ω)]
  have hMind₁ : IndepFun (fun ω ↦ min (growingProcess r X s ω) ℓ) (fun ω n ↦ X' n ω) P := by
    rw [hM₁_eq]; exact hXX'.comp ((hm_gp s).min measurable_const) measurable_id
  have hMind₂ : IndepFun (growingProcess r X (ℓ / r)) (fun ω n ↦ X' n ω) P := by
    rw [hM₂_eq]; exact hXX'.comp (hm_gp (ℓ / r)) measurable_id
  have hid_real := identDistrib_applyHaircut_growingProcess_at_time hr hle hX hindep hlaw
  have hid_nnreal :
      IdentDistrib (fun ω ↦ min (growingProcess r X s ω) ℓ) (growingProcess r X (ℓ / r)) P P := by
    have hcomp := hid_real.comp measurable_real_toNNReal
    have hL : (Real.toNNReal ∘ fun ω ↦ (applyHaircut r X ℓ s (growingProcess r X) s ω : ℝ)) =
        fun ω ↦ min (growingProcess r X s ω) ℓ := by
      funext ω; rw [Function.comp_apply, applyHaircut_at_time, Real.toNNReal_coe]
    have hR : (Real.toNNReal ∘ fun ω ↦ (growingProcess r X (ℓ / r) ω : ℝ)) =
        growingProcess r X (ℓ / r) := by
      funext ω; rw [Function.comp_apply, Real.toNNReal_coe]
    rwa [hL, hR] at hcomp
  exact identDistrib_startedGrowingProcess_of_identDistrib hX' hindep' hlaw' hX' hindep' hlaw' hr
    ((measurable_growingProcess r hX s).min measurable_const)
    (measurable_growingProcess r hX (ℓ / r)) hMind₁ hMind₂ hid_nnreal

/-- Continuation law of a started growing process: for independent i.i.d. `exp(λ)` sequences `X`
and `X'`, `(G'_t^{G_u})_{t ≥ 0}` has the same process law on `ℝ≥0 → ℝ` as `(G_{u + t})_{t ≥ 0}`. -/
theorem identDistrib_startedGrowingProcess_growingProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' : ℕ → Ω → ℝ≥0} {lam : ℝ}
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (hX' : ∀ n, Measurable (X' n)) (hindep' : iIndepFun X' P)
    (hlaw' : ∀ n, HasLaw (fun ω ↦ (X' n ω : ℝ)) (expMeasure lam) P)
    (hXX' : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ X' n ω) P)
    {r : ℝ≥0} (hr : 0 < r) (u : ℝ≥0) :
    IdentDistrib
      (fun ω (t : ℝ≥0) ↦ (startedGrowingProcess r X' (growingProcess r X u ω) t ω : ℝ))
      (fun ω (t : ℝ≥0) ↦ (growingProcess r X (u + t) ω : ℝ)) P P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lamNN) P := hlaw
  have hM_eq : growingProcess r X u =
      (fun w ↦ growingProcess r (fun n v ↦ v n) u w) ∘ (fun ω n ↦ X n ω) := by
    funext ω; dsimp only [Function.comp_apply]
    rw [growingProcess_apply, growingProcess_apply,
      timingProcess_comp (X := fun (n : ℕ) (v : ℕ → ℝ≥0) ↦ v n) (f := fun ω n ↦ X n ω)]
  have hMind : IndepFun (growingProcess r X u) (fun ω n ↦ X' n ω) P := by
    rw [hM_eq]
    exact hXX'.comp (measurable_growingProcess r (fun n ↦ measurable_pi_apply n) u) measurable_id
  have hlaw_L := hasLaw_startedGrowingProcess_of_indep hX' hindep' hlaw' hr
    (measurable_growingProcess r hX u) hMind
  have hae_nonexp := ae_tendsto_arrival_atTop_of_expMeasure hindep hlawNN
  let uIic : Set.Iic u := ⟨u, le_rfl⟩
  have hu_ae : growingProcess r X u =ᵐ[P]
      fun ω ↦ r * historyTiming u uIic (fun w ↦ renewalCountNat X w.1 ω) := by
    filter_upwards [hae_nonexp] with ω hω
    rw [growingProcess_apply, historyTiming_eq_timingProcess hω uIic]
  have hu_ind : IndepFun (growingProcess r X u) (fun ω k ↦ renewalRestart X u k ω) P :=
    indepFun_renewalRestart_of_ae_history hX hindep hlaw u
      ((measurable_historyTiming u uIic).const_mul r) hu_ae
  have hrest_u := identDistrib_renewalRestart_of_expMeasure hX hindep hlawNN u
  have hR_ae :
      (fun ω (t : ℝ≥0) ↦ (growingProcess r X (u + t) ω : ℝ)) =ᵐ[P]
        (startedFuturePath r ∘
          fun ω ↦ (growingProcess r X u ω, fun k ↦ renewalRestart X u k ω)) := by
    filter_upwards [hae_nonexp] with ω hω
    funext t
    simp only [Function.comp_apply, startedFuturePath, growingProcess_apply, renewalRestart_zero]
    rw [timingProcess_add_eq_renewalRestart hω u t]
    split_ifs with hlt
    · simp [mul_add]
    · have htp : timingProcess (fun k (_ : Unit) ↦ renewalRestart X u k ω) t () =
          timingProcess (renewalRestart X u) t ω := by
        simp [timingProcess_def, arrival_def]
      rw [htp, NNReal.coe_mul]
  have hR_meas : Measurable (fun ω (t : ℝ≥0) ↦ (growingProcess r X (u + t) ω : ℝ)) :=
    measurable_pi_iff.2 fun t ↦ (measurable_growingProcess r hX (u + t)).coe_nnreal_real
  have hpair_m : Measurable (fun ω ↦ (growingProcess r X u ω, fun k ↦ renewalRestart X u k ω)) :=
    (measurable_growingProcess r hX u).prodMk
      (Measurable.of_eval fun k ↦ measurable_renewalRestart hX u k)
  have hlaw_R : HasLaw (fun ω (t : ℝ≥0) ↦ (growingProcess r X (u + t) ω : ℝ))
      (((P.map (growingProcess r X u)).prod (expRenewalMeasure lam)).map
        (startedFuturePath r)) P := by
    refine ⟨hR_meas.aemeasurable, ?_⟩
    rw [Measure.map_congr hR_ae, ← Measure.map_map (measurable_startedFuturePath r) hpair_m,
      hu_ind.map_prod_eq_prod_map_map (measurable_growingProcess r hX u).aemeasurable
        (Measurable.of_eval fun k ↦ measurable_renewalRestart hX u k).aemeasurable,
      hrest_u.map_eq, map_seq_eq_expRenewalMeasure hX hindep hlaw]
  exact hlaw_L.identDistrib hlaw_R

private def stitchPathMap (r ℓ s : ℝ≥0) (p : (Set.Iic s → ℝ≥0) × (ℕ → ℝ≥0)) (t : ℝ≥0) : ℝ :=
  if h : t < s then (p.1 ⟨t, h.le⟩ : ℝ)
  else startedFuturePath r (min (p.1 ⟨s, le_rfl⟩) ℓ, p.2) (t - s)

private lemma measurable_stitchPathMap (r ℓ s : ℝ≥0) : Measurable (stitchPathMap r ℓ s) := by
  let sIic : Set.Iic s := ⟨s, le_rfl⟩
  refine measurable_pi_iff.2 fun t ↦ ?_
  by_cases h : t < s
  · let tIic : Set.Iic s := ⟨t, h.le⟩
    have heq : (fun p : (Set.Iic s → ℝ≥0) × (ℕ → ℝ≥0) ↦ stitchPathMap r ℓ s p t) =
        fun p ↦ (p.1 tIic : ℝ) := funext fun p ↦ by simp [stitchPathMap, h, tIic]
    rw [heq]
    exact ((measurable_pi_apply tIic).comp measurable_fst).coe_nnreal_real
  · have heq : (fun p : (Set.Iic s → ℝ≥0) × (ℕ → ℝ≥0) ↦ stitchPathMap r ℓ s p t) =
        fun p ↦ startedFuturePath r (min (p.1 sIic) ℓ, p.2) (t - s) :=
      funext fun p ↦ by simp [stitchPathMap, h, sIic]
    rw [heq]
    exact (measurable_pi_apply (t - s)).comp ((measurable_startedFuturePath r).comp
      ((((measurable_pi_apply sIic).comp measurable_fst).min measurable_const).prodMk
        measurable_snd))

/-- Process-law equivalence between the two-process appended haircut operator `appendedHaircut`
and the sample-path-preserving operator `applyHaircut`: for independent i.i.d. `exp(λ)` sequences
`X` and `X'` and `0 < r`, `(appendedHaircut r X X' ℓ s t)_{t ≥ 0}` and
`(applyHaircut r X ℓ s (growingProcess r X) t)_{t ≥ 0}` have the exact same full process law on
`ℝ≥0 → ℝ`. -/
theorem identDistrib_appendedHaircut_applyHaircut
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' : ℕ → Ω → ℝ≥0} {lam : ℝ}
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (hX' : ∀ n, Measurable (X' n)) (hindep' : iIndepFun X' P)
    (hlaw' : ∀ n, HasLaw (fun ω ↦ (X' n ω : ℝ)) (expMeasure lam) P)
    (hXX' : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ X' n ω) P)
    {r : ℝ≥0} (hr : 0 < r) (ℓ s : ℝ≥0) :
    IdentDistrib
      (fun ω (t : ℝ≥0) ↦ (appendedHaircut r X X' ℓ s t ω : ℝ))
      (fun ω (t : ℝ≥0) ↦ (applyHaircut r X ℓ s (growingProcess r X) t ω : ℝ)) P P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  have := isProbabilityMeasure_expRenewalMeasure hlam
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lamNN) P := hlaw
  have hlawNN' : ∀ n, HasLaw (fun ω ↦ (X' n ω : ℝ)) (expMeasure lamNN) P := hlaw'
  let sIic : Set.Iic s := ⟨s, le_rfl⟩
  let past : Ω → Set.Iic s → ℝ≥0 := fun ω u ↦ growingProcess r X u.1 ω
  have hpast_m : Measurable past :=
    measurable_pi_iff.2 fun u ↦ measurable_growingProcess r hX u.1
  have hpast_eq : past =
      (fun (w : ℕ → ℝ≥0) (u : Set.Iic s) ↦ growingProcess r (fun n v ↦ v n) u.1 w) ∘
        (fun ω n ↦ X n ω) := by
    funext ω u; dsimp only [past, Function.comp_apply]
    rw [growingProcess_apply, growingProcess_apply,
      timingProcess_comp (X := fun (n : ℕ) (v : ℕ → ℝ≥0) ↦ v n) (f := fun ω n ↦ X n ω)]
  have hpast_X' : IndepFun past (fun ω n ↦ X' n ω) P := by
    rw [hpast_eq]
    exact hXX'.comp
      (measurable_pi_iff.2 fun (u : Set.Iic s) ↦
        measurable_growingProcess r (fun n ↦ measurable_pi_apply n) u.1)
      measurable_id
  let g : (Set.Iic s → ℝ≥0) → ℝ≥0 := fun f ↦ min (f sIic) ℓ / r
  have hm_eval : Measurable (fun f : Set.Iic s → ℝ≥0 ↦ f sIic) := measurable_pi_apply sIic
  have hg : Measurable g := (hm_eval.min measurable_const).div_const r
  let Φ : ((Set.Iic s → ℝ≥0) × (ℕ → ℝ≥0)) → ((Set.Iic s → ℝ≥0) × (ℕ → ℝ≥0)) :=
    fun q ↦ (q.1, shiftedCoordSeq (g q.1, q.2))
  have hΦ : Measurable Φ := measurable_fst.prodMk
    (measurable_shiftedCoordSeq.comp ((hg.comp measurable_fst).prodMk measurable_snd))
  have hX'm : Measurable (fun ω n ↦ X' n ω) := Measurable.of_eval hX'
  have hL_ae : (fun ω (t : ℝ≥0) ↦ (appendedHaircut r X X' ℓ s t ω : ℝ)) =ᵐ[P]
      ((stitchPathMap r ℓ s ∘ Φ) ∘ fun ω ↦ (past ω, fun n ↦ X' n ω)) := by
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep' hlawNN',
      ae_forall_exists_gt_of_expMeasure hX' hindep' hlaw'] with ω hω' hN'
    funext t
    simp only [Function.comp_apply, appendedHaircut_def, stitchPathMap, Φ, g, sIic]
    by_cases hts : t < s
    · simp [hts, past]
    · simp only [hts, ↓reduceIte, ↓reduceDIte]
      obtain ⟨N, hMN⟩ := exists_nat_ge (min (growingProcess r X s ω) ℓ / r)
      obtain ⟨n, hn⟩ := hN' N
      exact startedGrowingProcess_eq_startedFuturePath_of_hit hr hω' ⟨n, hMN.trans_lt hn⟩
  have hL_comp_m : Measurable ((stitchPathMap r ℓ s ∘ Φ) ∘ fun ω ↦ (past ω, fun n ↦ X' n ω)) :=
    ((measurable_stitchPathMap r ℓ s).comp hΦ).comp (hpast_m.prodMk hX'm)
  have hlaw_L : HasLaw (fun ω (t : ℝ≥0) ↦ (appendedHaircut r X X' ℓ s t ω : ℝ))
      (((P.map past).prod (expRenewalMeasure lam)).map (stitchPathMap r ℓ s)) P := by
    refine ⟨hL_comp_m.aemeasurable.congr hL_ae.symm, ?_⟩
    rw [Measure.map_congr hL_ae,
      ← Measure.map_map ((measurable_stitchPathMap r ℓ s).comp hΦ) (hpast_m.prodMk hX'm),
      hpast_X'.map_prod_eq_prod_map_map hpast_m.aemeasurable hX'm.aemeasurable,
      map_seq_eq_expRenewalMeasure hX' hindep' hlaw',
      ← Measure.map_map (measurable_stitchPathMap r ℓ s) hΦ,
      map_prod_shiftedCoordSeq_eq (P.map past) hlam hg]
  have hae_nonexp := ae_tendsto_arrival_atTop_of_expMeasure hindep hlawNN
  have hpast_hist : past =ᵐ[P]
      fun ω ↦ (fun (N : Set.Iic s → ℕ) (u : Set.Iic s) ↦ r * historyTiming s u N)
        (fun w : Set.Iic s ↦ renewalCountNat X w.1 ω) := by
    filter_upwards [hae_nonexp] with ω hω
    funext u
    simp only [past, growingProcess_apply]
    rw [historyTiming_eq_timingProcess hω u]
  have hpast_ind : IndepFun past (fun ω k ↦ renewalRestart X s k ω) P :=
    indepFun_renewalRestart_of_ae_history hX hindep hlaw s
      (measurable_pi_iff.2 fun u ↦ (measurable_historyTiming s u).const_mul r) hpast_hist
  have hrest_s := identDistrib_renewalRestart_of_expMeasure hX hindep hlawNN s
  have hR_ae : (fun ω (t : ℝ≥0) ↦ (applyHaircut r X ℓ s (growingProcess r X) t ω : ℝ)) =ᵐ[P]
      (stitchPathMap r ℓ s ∘ fun ω ↦ (past ω, fun k ↦ renewalRestart X s k ω)) := by
    filter_upwards [hae_nonexp] with ω hω
    funext t
    simp only [Function.comp_apply, stitchPathMap, past]
    by_cases hts : t < s
    · simp [hts, applyHaircut_of_lt hts]
    · simp only [hts, ↓reduceDIte]
      have hst : s ≤ t := not_lt.mp hts
      have hex_pos : 0 < renewalExcess X s ω := renewalExcess_pos hω s
      by_cases hteq : t = s
      · subst hteq
        simp [startedFuturePath, renewalRestart_zero, hex_pos]
      · rw [applyHaircut_eq_on_Ici hst hex_pos]
        simp only [startedFuturePath, renewalRestart_zero]
        split_ifs with hlt
        · simp
        · have htp : timingProcess (fun k (_ : Unit) ↦ renewalRestart X s k ω) (t - s) () =
              timingProcess (renewalRestart X s) (t - s) ω := by
            simp [timingProcess_def, arrival_def]
          rw [htp, NNReal.coe_mul]
  have hR_meas : Measurable
      (fun ω (t : ℝ≥0) ↦ (applyHaircut r X ℓ s (growingProcess r X) t ω : ℝ)) :=
    measurable_pi_iff.2 fun t ↦
      (measurable_applyHaircut r ℓ s hX (measurable_growingProcess r hX) t).coe_nnreal_real
  have hpair_m : Measurable (fun ω ↦ (past ω, fun k ↦ renewalRestart X s k ω)) :=
    hpast_m.prodMk (Measurable.of_eval fun k ↦ measurable_renewalRestart hX s k)
  have hlaw_R : HasLaw
      (fun ω (t : ℝ≥0) ↦ (applyHaircut r X ℓ s (growingProcess r X) t ω : ℝ))
      (((P.map past).prod (expRenewalMeasure lam)).map (stitchPathMap r ℓ s)) P := by
    refine ⟨hR_meas.aemeasurable, ?_⟩
    rw [Measure.map_congr hR_ae, ← Measure.map_map (measurable_stitchPathMap r ℓ s) hpair_m,
      hpast_ind.map_prod_eq_prod_map_map hpast_m.aemeasurable
        (Measurable.of_eval fun k ↦ measurable_renewalRestart hX s k).aemeasurable,
      hrest_s.map_eq, map_seq_eq_expRenewalMeasure hX hindep hlaw]
  exact hlaw_L.identDistrib hlaw_R

end Papers.arxiv_2412_14066
