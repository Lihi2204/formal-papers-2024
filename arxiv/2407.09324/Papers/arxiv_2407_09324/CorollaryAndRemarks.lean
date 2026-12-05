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

public import Papers.arxiv_2407_09324.PrivacyGap

/-!
# Privacy Gap Corollary and Extremal / Monotonicity Remarks

Formalizes Corollary 1, Remark 3, Remark 5, and the logistic-regression zero-gap
combination from `main.tex` under standard Lean axioms.

## Source correspondence

* `\label{cor.mi}`, `\label{pf.cor}` (`main.tex:432-444, 802-816`):
  `DflLowerNoCorruptGradSpace`, `dflLowerNoCorruptGradObs`, `cflToDflLower`, `cflToDflLower_eq`,
  `cflObs_mi_eq_prod_dflLower`, `cflObs_mi_eq_dflLower_add_gap`,
  `condMutualInfoRV_dflLowerObs_eq_noCorruptGrad`, `cor_mi_ennreal`, `cor_mi_toReal`,
  `cor_mi_ennreal_noCorruptGrad`, `cor_mi_toReal_noCorruptGrad`, `logistic_cor_mi_gap_eq_zero`.
* `\label{rm.dpcase}` (`main.tex:446-448`): `rm_dpcase_privacyGap_eq_zero`,
  `rm_dpcase_privacyGap_eq_zero_noCorruptGrad`, `rm_dpcase_cfl_eq_dflLower`, `rm_dpcase_cfl_eq_dfl`.
* `\label{rm.graVh1}` (`main.tex:537-539`): `honestComponent_sum_mi_le`, `dflLowerCoarsen`,
  `dflLowerObs_mono_of_le`, `dflLowerNoCorruptGradObs_mono_of_le`, `privacyGap_mono_of_le`,
  `privacyGap_noCorruptGrad_mono_of_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_09324

section CorollaryObservations

/-- Lower-bound observation space matching `\label{eq.miGap}` and step `(d)` of `\label{pf.cor}`
after dropping corrupt node gradients `{\nabla f_j(W_j^{(t)})}_{j \in \mathcal{V}_c}` (which are
determined by `X_j` and `W_j^{(t)}`). -/
abbrev DflLowerNoCorruptGradSpace {V : Type*} (G : SimpleGraph V) (D E : Type*)
    (honest : Finset V) (tMax : ℕ) : Type _ :=
  ({j : V // j ∉ honest} → D) × (Fin (tMax + 1) → V → E) ×
    (Fin tMax → {j : V // j ∈ honest} → E) × (Fin (tMax + 1) → HonestComponent G honest → E)

/-- Reduced lower-bound observation map matching the conditioning arguments in `\label{eq.miGap}`
(`main.tex:437-439`). -/
def dflLowerNoCorruptGradObs {V D E : Type*} [DecidableEq V] (G : SimpleGraph V)
    (honest : Finset V) (tMax : ℕ) [AddCommGroup E] (X : V → D) (W gradVal : ℕ → V → E) :
    DflLowerNoCorruptGradSpace G D E honest tMax :=
  (fun j ↦ X j.1, fun t j ↦ W t j, fun t j ↦ gradVal (t.1 + 1) j.1 - gradVal t.1 j.1,
    fun t C ↦ ∑ j ∈ honestComponentNodes G honest C, gradVal t j)

/-- Definitional unfolding of `dflLowerNoCorruptGradObs`. -/
theorem dflLowerNoCorruptGradObs_def {V D E : Type*} [DecidableEq V] (G : SimpleGraph V)
    (honest : Finset V) (tMax : ℕ) [AddCommGroup E] (X : V → D) (W gradVal : ℕ → V → E) :
    dflLowerNoCorruptGradObs G honest tMax X W gradVal =
      (fun j : {j : V // j ∉ honest} ↦ X j.1, fun (t : Fin (tMax + 1)) j ↦ W t j,
        fun (t : Fin tMax) (j : {j : V // j ∈ honest}) ↦
          gradVal (t.1 + 1) j.1 - gradVal t.1 j.1,
        fun (t : Fin (tMax + 1)) (C : HonestComponent G honest) ↦
          ∑ j ∈ honestComponentNodes G honest C, gradVal t j) := by rfl

/-- Measurability of `dflLowerNoCorruptGradObs` on the trajectory product space. -/
@[fun_prop] theorem measurable_dflLowerNoCorruptGradObs {V D E : Type*} [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E] :
    Measurable fun p : (V → D) × (ℕ → V → E) × (ℕ → V → E) ↦
      dflLowerNoCorruptGradObs G honest tMax p.1 p.2.1 p.2.2 := by
  simp_rw [dflLowerNoCorruptGradObs_def]
  have hG : ∀ t (j : V), Measurable
      (fun p : (V → D) × (ℕ → V → E) × (ℕ → V → E) ↦ p.2.2 t j) :=
    fun t j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply t).comp
      (measurable_snd.comp measurable_snd))
  refine Measurable.prodMk (Measurable.of_eval fun j ↦
    (measurable_pi_apply j.1).comp measurable_fst) ?_
  refine Measurable.prodMk (Measurable.of_eval fun t ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply (t : ℕ)).comp
      (measurable_fst.comp measurable_snd))) ?_
  refine Measurable.prodMk (Measurable.of_eval fun t ↦ Measurable.of_eval fun j ↦
    (hG (t.1 + 1) j.1).sub (hG t.1 j.1)) ?_
  exact Measurable.of_eval fun t ↦ Measurable.of_eval fun C ↦
    Finset.measurable_sum _ fun j _ ↦ hG t j

/-- Composition measurability for `dflLowerNoCorruptGradObs` on random trajectories. -/
@[fun_prop] theorem Measurable.dflLowerNoCorruptGradObs {Ω V D E : Type*} [DecidableEq V]
    {G : SimpleGraph V} {honest : Finset V} {tMax : ℕ} [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) :
    Measurable fun ω ↦ dflLowerNoCorruptGradObs G honest tMax (X ω) (W ω) (gradVal ω) :=
  (measurable_dflLowerNoCorruptGradObs G honest tMax).comp (hX.prodMk (hW.prodMk hg))

/-- Projection from `cflObs` to `dflLowerObs` (`\label{pf.cor}` step `(a)`). -/
def cflToDflLower {V D E : Type*} [DecidableEq V] (G : SimpleGraph V) (honest : Finset V)
    (tMax : ℕ) [AddCommGroup E] (obs : CflObsSpace V D E honest tMax) :
    DflLowerObsSpace G D E honest tMax :=
  (obs.1, obs.2.1, fun t j ↦ obs.2.2 t j.1,
    fun t j ↦ obs.2.2 t.succ j.1 - obs.2.2 t.castSucc j.1,
    fun t C ↦ ∑ j ∈ honestComponentNodes G honest C, obs.2.2 t j)

/-- Definitional unfolding of `cflToDflLower`. -/
theorem cflToDflLower_def {V D E : Type*} [DecidableEq V] (G : SimpleGraph V)
    (honest : Finset V) (tMax : ℕ) [AddCommGroup E] :
    cflToDflLower (D := D) (E := E) G honest tMax = fun obs ↦
      (obs.1, obs.2.1, fun t j ↦ obs.2.2 t j.1,
        fun t j ↦ obs.2.2 t.succ j.1 - obs.2.2 t.castSucc j.1,
        fun t C ↦ ∑ j ∈ honestComponentNodes G honest C, obs.2.2 t j) := by rfl

/-- Measurability of `cflToDflLower`. -/
@[fun_prop] theorem measurable_cflToDflLower {V D E : Type*} [DecidableEq V] (G : SimpleGraph V)
    (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] :
    Measurable (cflToDflLower (D := D) (E := E) G honest tMax) := by
  have hg : ∀ t (j : V), Measurable fun obs : CflObsSpace V D E honest tMax ↦ obs.2.2 t j :=
    fun t j ↦ (measurable_pi_apply j).comp
      ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
  rw [cflToDflLower_def]
  exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_pi_iff.mpr fun (t : Fin (tMax + 1)) ↦
      measurable_pi_iff.mpr fun (j : {j : V // j ∉ honest}) ↦ hg t j.1).prodMk
      ((measurable_pi_iff.mpr fun (t : Fin tMax) ↦
        measurable_pi_iff.mpr fun (j : {j : V // j ∈ honest}) ↦
          (hg t.succ j.1).sub (hg t.castSucc j.1)).prodMk
        (measurable_pi_iff.mpr fun (t : Fin (tMax + 1)) ↦
          measurable_pi_iff.mpr fun (C : HonestComponent G honest) ↦
            Finset.measurable_sum _ fun j _ ↦ hg t j))))

/-- Exact recovery of `dflLowerObs` from `cflObs` via `cflToDflLower`. -/
@[simp] theorem cflToDflLower_eq {V D E : Type*} [DecidableEq V] (G : SimpleGraph V)
    (honest : Finset V) (tMax : ℕ) [AddCommGroup E] (X : V → D) (W gradVal : ℕ → V → E) :
    cflToDflLower G honest tMax (cflObs honest tMax X W gradVal) =
      dflLowerObs G honest tMax X W gradVal := by
  rw [cflToDflLower_def, cflObs_def, dflLowerObs_def]; rfl

/-- Projection extracting honest node gradients from `cflObs`. -/
def cflToHonestGrads {V D E : Type*} (honest : Finset V) (tMax : ℕ)
    (obs : CflObsSpace V D E honest tMax) : Fin (tMax + 1) → {j : V // j ∈ honest} → E :=
  fun t j ↦ obs.2.2 t j.1

/-- Measurability of `cflToHonestGrads`. -/
@[fun_prop] theorem measurable_cflToHonestGrads {V D E : Type*} (honest : Finset V) (tMax : ℕ)
    [MeasurableSpace D] [MeasurableSpace E] :
    Measurable (cflToHonestGrads (V := V) (D := D) (E := E) honest tMax) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply j.1).comp
      ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))

/-- Reconstructing `cflObs` from honest gradients and `dflLowerObs`. -/
def honestGradsDflLowerToCfl {V D E : Type*} [DecidableEq V] (G : SimpleGraph V)
    (honest : Finset V) (tMax : ℕ)
    (p : (Fin (tMax + 1) → {j : V // j ∈ honest} → E) × DflLowerObsSpace G D E honest tMax) :
    CflObsSpace V D E honest tMax :=
  (p.2.1, p.2.2.1, fun t j ↦
    if hj : j ∈ honest then p.1 t ⟨j, hj⟩ else p.2.2.2.1 t ⟨j, hj⟩)

/-- Measurability of `honestGradsDflLowerToCfl`. -/
@[fun_prop] theorem measurable_honestGradsDflLowerToCfl {V D E : Type*} [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax : ℕ)
    [MeasurableSpace D] [MeasurableSpace E] :
    Measurable (honestGradsDflLowerToCfl (D := D) (E := E) G honest tMax) := by
  refine (measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ ?_))
  by_cases hj : j ∈ honest <;> simp only [hj, ↓reduceDIte] <;> fun_prop

end CorollaryObservations

section Corollary1

/-- Step `(a)` of `\label{pf.cor}`: `I_P(X_i; O_CFL) = I_P(X_i; (O_CFL, O_lower))`. -/
theorem cflObs_mi_eq_prod_dflLower {Ω V D E : Type*} [DecidableEq V] (G : SimpleGraph V)
    (honest : Finset V) (tMax : ℕ) [AddCommGroup E] [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ (cflObs honest tMax (X ω) (W ω) (gradVal ω),
        dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω))) P := by
  have hcfl : Measurable fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω) :=
    Measurable.cflObs hX hW hg
  refine (mutualInfoRV_comp_right_eq ((measurable_pi_apply i).comp hX).aemeasurable
    hcfl.aemeasurable (measurable_id.prodMk (measurable_cflToDflLower G honest tMax))
    measurable_fst (fun _ ↦ rfl)).symm.trans ?_
  exact congrArg (mutualInfoRV (fun ω ↦ X ω i) · P) (funext fun ω ↦
    Prod.ext rfl (cflToDflLower_eq G honest tMax (X ω) (W ω) (gradVal ω)))

/-- Exact additive decomposition of `I_P(X_i; O_CFL)` into `I_P(X_i; O_lower)` plus the
conditional mutual information privacy gap (`\label{pf.cor}` steps `(a)`-`(c)`). -/
theorem cflObs_mi_eq_dflLower_add_gap {Ω V D E : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P +
        condMutualInfoRV (fun ω ↦ X ω i)
          (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
          (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P := by
  have hXi : Measurable fun ω ↦ X ω i := (measurable_pi_apply i).comp hX
  have hcfl : Measurable fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω) :=
    Measurable.cflObs hX hW hg
  have hhon : Measurable fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦
      gradVal ω t.1 j.1 :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j.1).comp ((measurable_pi_apply t.1).comp hg)
  have hlow : Measurable fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω) :=
    Measurable.dflLowerObs hX hW hg
  have heq : mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ ((fun (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1),
          dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω))) P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P := by
    refine mutualInfoRV_eq_of_ae_factors hXi.aemeasurable hcfl.aemeasurable
      (hhon.prodMk hlow).aemeasurable
      ((measurable_cflToHonestGrads honest tMax).prodMk (measurable_cflToDflLower G honest tMax))
      (measurable_honestGradsDflLowerToCfl G honest tMax) ?_ ?_
    · refine Filter.Eventually.of_forall fun ω ↦ Prod.ext ?_ ?_
      · dsimp only [Function.comp_apply, cflToHonestGrads]; rw [cflObs_def]; rfl
      · exact (cflToDflLower_eq G honest tMax (X ω) (W ω) (gradVal ω)).symm
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only [Function.comp_apply, honestGradsDflLowerToCfl]
      rw [cflObs_def, dflLowerObs_def]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ext t j; dsimp only
      by_cases hj : j ∈ honest <;> simp [hj]
  rw [← heq, mutualInfoRV_prod_right_eq_add hXi.aemeasurable hhon.aemeasurable hlow.aemeasurable]

/-- Step `(d)` of `\label{pf.cor}` (`main.tex:811-816`): since corrupt-node gradients
`gradVal ω t j = gradFn j (X ω j) (W ω t j)` (`j ∉ honest`) are measurably determined by
`{X_j, W_j^{(t)}}_{j ∉ honest}`, dropping them from the conditioning variable leaves the
conditional mutual information invariant. -/
theorem condMutualInfoRV_dflLowerObs_eq_noCorruptGrad {Ω V D E : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (gradFn : V → D → E → E)
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal)
    (hgradFn_meas : ∀ j ∉ honest, Measurable (Function.uncurry (gradFn j)))
    (hgrad : ∀ᵐ ω ∂P, ∀ t ≤ tMax, ∀ j ∉ honest, gradVal ω t j = gradFn j (X ω j) (W ω t j))
    (i : V) :
    condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P =
      condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerNoCorruptGradObs G honest tMax (X ω) (W ω) (gradVal ω)) P := by
  have hXi : Measurable fun ω ↦ X ω i := (measurable_pi_apply i).comp hX
  have hhon : Measurable fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦
      gradVal ω t.1 j.1 :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j.1).comp ((measurable_pi_apply t.1).comp hg)
  have hlow : Measurable fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω) :=
    Measurable.dflLowerObs hX hW hg
  let φ : DflLowerObsSpace G D E honest tMax →
      DflLowerNoCorruptGradSpace G D E honest tMax :=
    fun obs ↦ (obs.1, obs.2.1, obs.2.2.2.1, obs.2.2.2.2)
  let ψ : DflLowerNoCorruptGradSpace G D E honest tMax →
      DflLowerObsSpace G D E honest tMax :=
    fun obs ↦ (obs.1, obs.2.1, fun t j ↦ gradFn j.1 (obs.1 j) (obs.2.1 t j.1),
      obs.2.2.1, obs.2.2.2)
  have hφ : Measurable φ := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hψ : Measurable ψ :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_iff.mpr fun (t : Fin (tMax + 1)) ↦
        measurable_pi_iff.mpr fun (j : {j : V // j ∉ honest}) ↦
          (hgradFn_meas j.1 j.2).comp
            (((measurable_pi_apply j).comp measurable_fst).prodMk
              ((measurable_pi_apply j.1).comp ((measurable_pi_apply t).comp
                (measurable_fst.comp measurable_snd))))).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  refine (condMutualInfoRV_eq_of_cond_factors hXi.aemeasurable hhon.aemeasurable hlow.aemeasurable
    hφ hψ ?_ ?_).symm
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [Function.comp_apply, φ]
    rw [dflLowerObs_def, dflLowerNoCorruptGradObs_def]
  · filter_upwards [hgrad] with ω hω
    dsimp only [Function.comp_apply, ψ]
    rw [dflLowerObs_def, dflLowerNoCorruptGradObs_def]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    ext t j; exact hω t.1 (Nat.le_of_lt_succ t.isLt) j.1 j.2

/-- **Corollary 1 (`\label{cor.mi}`, `ℝ≥0∞` form, full `dflLowerObs`)**: when `ODfl` achieves
the lower bound `I_P(X_i; ODfl) = I_P(X_i; O_lower) < ∞`, the privacy gap
`I_P(X_i; O_CFL) - I_P(X_i; ODfl)` equals `I_P(X_i; honestGrads | O_lower)`. -/
theorem cor_mi_ennreal {Ω V D E δ : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {ODfl : Ω → δ}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V)
    (hach : mutualInfoRV (fun ω ↦ X ω i) ODfl P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P)
    (hfin : mutualInfoRV (fun ω ↦ X ω i) ODfl P ≠ ∞) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P -
        mutualInfoRV (fun ω ↦ X ω i) ODfl P =
      condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P := by
  have hfin_low : mutualInfoRV (fun ω ↦ X ω i)
      (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P ≠ ∞ := hach ▸ hfin
  rw [hach, cflObs_mi_eq_dflLower_add_gap G honest tMax hX hW hg i,
    ENNReal.add_sub_cancel_left hfin_low]

/-- **Corollary 1 (`\label{cor.mi}`, real-valued form, full `dflLowerObs`)**: when
`I_P(X_i; O_CFL) < ∞` and `I_P(X_i; ODfl) = I_P(X_i; O_lower)`, the real privacy gap equals
`toReal (I_P(X_i; honestGrads | O_lower))`. -/
theorem cor_mi_toReal {Ω V D E δ : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {ODfl : Ω → δ}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V)
    (hach : mutualInfoRV (fun ω ↦ X ω i) ODfl P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P)
    (hfin : mutualInfoRV (fun ω ↦ X ω i)
      (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P ≠ ∞) :
    (mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P).toReal -
        (mutualInfoRV (fun ω ↦ X ω i) ODfl P).toReal =
      (condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P).toReal := by
  have hadd := cflObs_mi_eq_dflLower_add_gap (P := P) G honest tMax hX hW hg i
  have hne : mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P +
      condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P ≠ ∞ := hadd ▸ hfin
  rw [hach, hadd, ENNReal.toReal_add (ENNReal.add_ne_top.1 hne).1 (ENNReal.add_ne_top.1 hne).2,
    add_sub_cancel_left]

/-- **Corollary 1 (`\label{cor.mi}`, `ℝ≥0∞` form)**: full statement matching
`\label{eq.miGap}` with corrupt node gradients dropped via `\label{pf.cor}` step `(d)`. -/
theorem cor_mi_ennreal_noCorruptGrad {Ω V D E δ : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {ODfl : Ω → δ}
    (gradFn : V → D → E → E)
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V)
    (hgradFn_meas : ∀ j ∉ honest, Measurable (Function.uncurry (gradFn j)))
    (hgrad : ∀ᵐ ω ∂P, ∀ t ≤ tMax, ∀ j ∉ honest, gradVal ω t j = gradFn j (X ω j) (W ω t j))
    (hach : mutualInfoRV (fun ω ↦ X ω i) ODfl P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P)
    (hfin : mutualInfoRV (fun ω ↦ X ω i) ODfl P ≠ ∞) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P -
        mutualInfoRV (fun ω ↦ X ω i) ODfl P =
      condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerNoCorruptGradObs G honest tMax (X ω) (W ω) (gradVal ω)) P := by
  rw [cor_mi_ennreal G honest tMax hX hW hg i hach hfin]
  exact condMutualInfoRV_dflLowerObs_eq_noCorruptGrad G honest tMax gradFn hX hW hg
    hgradFn_meas hgrad i

/-- **Corollary 1 (`\label{cor.mi}`, real-valued form)**: full real-valued
statement matching `\label{eq.miGap}` with corrupt node gradients dropped via `\label{pf.cor}` step
`(d)`. -/
theorem cor_mi_toReal_noCorruptGrad {Ω V D E δ : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {ODfl : Ω → δ}
    (gradFn : V → D → E → E)
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V)
    (hgradFn_meas : ∀ j ∉ honest, Measurable (Function.uncurry (gradFn j)))
    (hgrad : ∀ᵐ ω ∂P, ∀ t ≤ tMax, ∀ j ∉ honest, gradVal ω t j = gradFn j (X ω j) (W ω t j))
    (hach : mutualInfoRV (fun ω ↦ X ω i) ODfl P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P)
    (hfin : mutualInfoRV (fun ω ↦ X ω i)
      (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P ≠ ∞) :
    (mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P).toReal -
        (mutualInfoRV (fun ω ↦ X ω i) ODfl P).toReal =
      (condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerNoCorruptGradObs G honest tMax (X ω) (W ω) (gradVal ω)) P).toReal := by
  rw [cor_mi_toReal G honest tMax hX hW hg i hach hfin]
  rw [condMutualInfoRV_dflLowerObs_eq_noCorruptGrad G honest tMax gradFn hX hW hg
    hgradFn_meas hgrad i]

/-- Zero-gap corollary for single-sample (`n_i = 1`) logistic regression (`main.tex:488`):
whenever node `i ∈ honest` experiences a logit change at step `t < tMax`,
`I_P(X_i; O_CFL) = I_P(X_i; O_lower)` (and hence `I_P(X_i; O_CFL) = I_P(X_i; ODfl)` when the
lower bound is achieved). -/
theorem logistic_cor_mi_gap_eq_zero {Ω V E δ : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax t : ℕ) (ht : t < tMax)
    (i : V) (hi : i ∈ honest)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → E} {W gradVal : Ω → ℕ → V → E × ℝ} {ODfl : Ω → δ} (lbl : Ω → ℝ)
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal)
    (hgrad_eq : ∀ ω s, gradVal ω s i =
      (logisticWeightGrad (fun _ : Fin 1 ↦ X ω i) (fun _ ↦ lbl ω) (W ω s i).1 (W ω s i).2,
        logisticBiasGrad (fun _ : Fin 1 ↦ X ω i) (fun _ ↦ lbl ω) (W ω s i).1 (W ω s i).2))
    (hne : ∀ ω, inner ℝ (W ω (t + 1) i).1 (X ω i) + (W ω (t + 1) i).2 ≠
      inner ℝ (W ω t i).1 (X ω i) + (W ω t i).2)
    (hach : mutualInfoRV (fun ω ↦ X ω i) ODfl P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P =
      mutualInfoRV (fun ω ↦ X ω i) ODfl P := by
  have hXi : Measurable fun ω ↦ X ω i := (measurable_pi_apply i).comp hX
  have hhon : Measurable fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦
      gradVal ω t.1 j.1 :=
    measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j.1).comp ((measurable_pi_apply s.1).comp hg)
  have hgap : condMutualInfoRV (fun ω ↦ X ω i)
      (fun ω (s : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω s.1 j.1)
      (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P = 0 :=
    logistic_privacyGap_eq_zero_of_ne G honest tMax t ht i hi X W gradVal (fun ω ↦ X ω i) lbl
      (fun ω (s : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω s.1 j.1)
      hX hW hg hXi hhon hgrad_eq hne
  rw [cflObs_mi_eq_dflLower_add_gap G honest tMax hX hW hg i, hgap, add_zero, hach]

end Corollary1

section Remark3AndRemark5

private lemma honestComponentNodes_singleton_eq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (i : V) :
    honestComponentNodes G ({i} : Finset V)
        ((honestSubgraph G {i}).connectedComponentMk ⟨i, Finset.mem_singleton_self i⟩) =
      {i} := by
  ext j
  rw [mem_honestComponentNodes]
  refine ⟨fun ⟨hj, _⟩ ↦ hj, fun hj ↦ ?_⟩
  rcases Finset.mem_singleton.mp hj with rfl
  exact ⟨Finset.mem_singleton_self _, rfl⟩

/-- **Remark 3 (`\label{rm.dpcase}`, `dflLowerObs` form)**: when only node `i` is honest
(`honest = {i}`), its honest component is `{i}`, so the honest gradient sum equals
`\nabla f_i(W_i^{(t)})` and the privacy gap vanishes identically. -/
theorem rm_dpcase_privacyGap_eq_zero {Ω V D E : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V) :
    condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ ({i} : Finset V)}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G {i} tMax (X ω) (W ω) (gradVal ω)) P = 0 := by
  have hXi : Measurable fun ω ↦ X ω i := (measurable_pi_apply i).comp hX
  have hlow : Measurable fun ω ↦ dflLowerObs G {i} tMax (X ω) (W ω) (gradVal ω) :=
    Measurable.dflLowerObs hX hW hg
  let Ci : HonestComponent G {i} :=
    (honestSubgraph G {i}).connectedComponentMk ⟨i, Finset.mem_singleton_self i⟩
  let dec : DflLowerObsSpace G D E {i} tMax × Unit →
      Fin (tMax + 1) → {j : V // j ∈ ({i} : Finset V)} → E :=
    fun p t _ ↦ p.1.2.2.2.2 t Ci
  have hdec : Measurable dec :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply Ci).comp ((measurable_pi_apply t).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp measurable_fst)))))
  have hcomp : (fun ω ↦ dec (dflLowerObs G {i} tMax (X ω) (W ω) (gradVal ω), ())) =
      fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ ({i} : Finset V)}) ↦ gradVal ω t.1 j.1 := by
    ext ω t j
    dsimp only [dec]
    rw [dflLowerObs_def]
    dsimp only
    rw [honestComponentNodes_singleton_eq G i, Finset.sum_singleton,
      Finset.mem_singleton.mp j.2]
  have hind : (fun _ : Ω ↦ ()) ⟂ᵢ[P]
      fun ω ↦ (X ω i, dflLowerObs G {i} tMax (X ω) (W ω) (gradVal ω)) :=
    indepFun_const_left () _
  have h0 := condMutualInfoRV_eq_zero_of_indepFun_of_comp hXi.aemeasurable hlow.aemeasurable
    aemeasurable_const hdec hind
  simpa only [hcomp] using h0

/-- **Remark 3 (`\label{rm.dpcase}`, `dflLowerNoCorruptGradObs` form)**: when `honest = {i}`, the
exact conditional mutual information in `\label{eq.miGap}` vanishes identically. -/
theorem rm_dpcase_privacyGap_eq_zero_noCorruptGrad {Ω V D E : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V) :
    condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ ({i} : Finset V)}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerNoCorruptGradObs G {i} tMax (X ω) (W ω) (gradVal ω)) P = 0 := by
  have hXi : Measurable fun ω ↦ X ω i := (measurable_pi_apply i).comp hX
  have hlow : Measurable fun ω ↦ dflLowerNoCorruptGradObs G {i} tMax (X ω) (W ω) (gradVal ω) :=
    Measurable.dflLowerNoCorruptGradObs hX hW hg
  let Ci : HonestComponent G {i} :=
    (honestSubgraph G {i}).connectedComponentMk ⟨i, Finset.mem_singleton_self i⟩
  let dec : DflLowerNoCorruptGradSpace G D E {i} tMax × Unit →
      Fin (tMax + 1) → {j : V // j ∈ ({i} : Finset V)} → E :=
    fun p t _ ↦ p.1.2.2.2 t Ci
  have hdec : Measurable dec :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply Ci).comp ((measurable_pi_apply t).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hcomp : (fun ω ↦ dec (dflLowerNoCorruptGradObs G {i} tMax (X ω) (W ω) (gradVal ω), ())) =
      fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ ({i} : Finset V)}) ↦ gradVal ω t.1 j.1 := by
    ext ω t j
    dsimp only [dec]
    rw [dflLowerNoCorruptGradObs_def]
    dsimp only
    rw [honestComponentNodes_singleton_eq G i, Finset.sum_singleton,
      Finset.mem_singleton.mp j.2]
  have hind : (fun _ : Ω ↦ ()) ⟂ᵢ[P]
      fun ω ↦ (X ω i, dflLowerNoCorruptGradObs G {i} tMax (X ω) (W ω) (gradVal ω)) :=
    indepFun_const_left () _
  have h0 := condMutualInfoRV_eq_zero_of_indepFun_of_comp hXi.aemeasurable hlow.aemeasurable
    aemeasurable_const hdec hind
  simpa only [hcomp] using h0

/-- **Remark 3 (`\label{rm.dpcase}`, lower-bound equality)**: when `honest = {i}`, `cflObs` and
`dflLowerObs` carry identical mutual information with `X_i`. -/
theorem rm_dpcase_cfl_eq_dflLower {Ω V D E : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs {i} tMax (X ω) (W ω) (gradVal ω)) P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G {i} tMax (X ω) (W ω) (gradVal ω)) P := by
  rw [cflObs_mi_eq_dflLower_add_gap G {i} tMax hX hW hg i,
    rm_dpcase_privacyGap_eq_zero G tMax hX hW hg i, add_zero]

/-- **Remark 3 (`\label{rm.dpcase}`, CFL vs DFL equality)**: when `honest = {i}` and `ODfl`
achieves the lower bound `I_P(X_i; ODfl) = I_P(X_i; O_lower)`,
`I_P(X_i; O_CFL) = I_P(X_i; ODfl)`. -/
theorem rm_dpcase_cfl_eq_dfl {Ω V D E δ : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E} {ODfl : Ω → δ}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V)
    (hach : mutualInfoRV (fun ω ↦ X ω i) ODfl P =
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G {i} tMax (X ω) (W ω) (gradVal ω)) P) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ cflObs {i} tMax (X ω) (W ω) (gradVal ω)) P =
      mutualInfoRV (fun ω ↦ X ω i) ODfl P :=
  (rm_dpcase_cfl_eq_dflLower G tMax hX hW hg i).trans hach.symm

/-- **Remark 5 (`\label{rm.graVh1}`, component-sum data processing)**: observing only the sum of
gradients within an honest component `C` never reveals more mutual information about `X_i` than
observing all individual honest node gradients `{∇f_j(W_j^{(t)})}_{j ∈ V_h, t}`. -/
theorem honestComponent_sum_mi_le {Ω V D E : Type*} [DecidableEq V]
    (G : SimpleGraph V) (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → V → D} {gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hg : Measurable gradVal) (C : HonestComponent G honest) (i : V) :
    mutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) ↦ ∑ j ∈ honestComponentNodes G honest C, gradVal ω t.1 j) P ≤
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1) P := by
  have hXi : Measurable fun ω ↦ X ω i := (measurable_pi_apply i).comp hX
  have hhon : Measurable fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦
      gradVal ω t.1 j.1 :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j.1).comp ((measurable_pi_apply t.1).comp hg)
  let sumFn : (Fin (tMax + 1) → {j : V // j ∈ honest} → E) → (Fin (tMax + 1) → E) :=
    fun g t ↦ ∑ j ∈ Finset.univ.filter (fun j : {j : V // j ∈ honest} ↦
      j.1 ∈ honestComponentNodes G honest C), g t j
  have hsumFn : Measurable sumFn := measurable_pi_iff.mpr fun t ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp (measurable_pi_apply t)
  have hcomp : (sumFn ∘ fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦
      gradVal ω t.1 j.1) =
      fun ω (t : Fin (tMax + 1)) ↦ ∑ j ∈ honestComponentNodes G honest C, gradVal ω t.1 j := by
    ext ω t
    dsimp only [Function.comp_apply, sumFn]
    exact Finset.sum_nbij Subtype.val
      (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, ((mem_honestComponentNodes G honest C).mp (Finset.mem_coe.mp hj)).1⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp hj⟩),
        rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hcomp]
  exact mutualInfoRV_comp_le hXi.aemeasurable hhon.aemeasurable measurable_id hsumFn

private def mapHonestComponent {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (honest : Finset V) (C₁ : HonestComponent G₁ honest) : HonestComponent G₂ honest :=
  SimpleGraph.ConnectedComponent.map
    ({ toFun := id
       map_rel' := fun {u v} huv ↦ (honestSubgraph_adj G₂ honest u v).mpr
         (hle ((honestSubgraph_adj G₁ honest u v).mp huv)) } :
      honestSubgraph G₁ honest →g honestSubgraph G₂ honest) C₁

private lemma mapHonestComponent_mk {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (honest : Finset V) (v : (honest : Set V)) :
    mapHonestComponent hle honest ((honestSubgraph G₁ honest).connectedComponentMk v) =
      (honestSubgraph G₂ honest).connectedComponentMk v := rfl

private lemma sum_honestComponentNodes_coarsen {V E : Type*} [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (honest : Finset V)
    [Finite (HonestComponent G₁ honest)] [DecidableEq (HonestComponent G₂ honest)]
    [AddCommMonoid E] (f : V → E) (C₂ : HonestComponent G₂ honest) :
    let _ : Fintype (HonestComponent G₁ honest) := Fintype.ofFinite (HonestComponent G₁ honest)
    ∑ j ∈ honestComponentNodes G₂ honest C₂, f j =
      ∑ C₁ ∈ Finset.univ.filter (fun C₁ : HonestComponent G₁ honest ↦
          mapHonestComponent hle honest C₁ = C₂),
        ∑ j ∈ honestComponentNodes G₁ honest C₁, f j := by
  classical
  let _ : Fintype (HonestComponent G₁ honest) := Fintype.ofFinite (HonestComponent G₁ honest)
  let s : Finset (HonestComponent G₁ honest) :=
    Finset.univ.filter (fun C₁ ↦ mapHonestComponent hle honest C₁ = C₂)
  have hbi : s.biUnion (honestComponentNodes G₁ honest) = honestComponentNodes G₂ honest C₂ := by
    ext j
    simp only [Finset.mem_biUnion, s, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_honestComponentNodes]
    refine ⟨?_, ?_⟩
    · rintro ⟨C₁, hmap, hj, hC₁⟩
      exact ⟨hj, by rw [← hmap, ← hC₁, mapHonestComponent_mk]⟩
    · rintro ⟨hj, hC₂⟩
      refine ⟨(honestSubgraph G₁ honest).connectedComponentMk ⟨j, hj⟩, ?_, hj, rfl⟩
      rw [mapHonestComponent_mk, hC₂]
  have hdisj : (s : Set (HonestComponent G₁ honest)).PairwiseDisjoint
      (honestComponentNodes G₁ honest) := by
    intro C₁ _ C₁' _ hne
    change Disjoint (honestComponentNodes G₁ honest C₁) (honestComponentNodes G₁ honest C₁')
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    obtain ⟨hj_hon, h1⟩ := (mem_honestComponentNodes G₁ honest C₁).mp hj1
    obtain ⟨_, h2⟩ := (mem_honestComponentNodes G₁ honest C₁').mp hj2
    exact hne (h1.symm.trans h2)
  rw [← hbi, Finset.sum_biUnion hdisj]

private lemma finite_honestComponent {V : Type*} (G : SimpleGraph V) (honest : Finset V) :
    Finite (HonestComponent G honest) := by
  have _ : Finite (honest : Set V) := Set.Finite.to_subtype (Finset.finite_toSet honest)
  exact Finite.of_surjective (honestSubgraph G honest).connectedComponentMk
    fun c ↦ Quot.exists_rep c

/-- Deterministic coarsening map sending `dflLowerObs G₁` to `dflLowerObs G₂` whenever `G₁ ≤ G₂`. -/
def dflLowerCoarsen {V D E : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    (obs : DflLowerObsSpace G₁ D E honest tMax) : DflLowerObsSpace G₂ D E honest tMax := by
  classical
  have _ := finite_honestComponent G₁ honest
  let _ : Fintype (HonestComponent G₁ honest) := Fintype.ofFinite (HonestComponent G₁ honest)
  exact (obs.1, obs.2.1, obs.2.2.1, obs.2.2.2.1, fun t C₂ ↦
    ∑ C₁ ∈ Finset.univ.filter (fun C₁ : HonestComponent G₁ honest ↦
      mapHonestComponent hle honest C₁ = C₂), obs.2.2.2.2 t C₁)

/-- Measurability of `dflLowerCoarsen`. -/
@[fun_prop] theorem measurable_dflLowerCoarsen {V D E : Type*}
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd₂ E] :
    Measurable (dflLowerCoarsen (D := D) (E := E) hle honest tMax) := by
  classical
  have _ := finite_honestComponent G₁ honest
  refine measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun C₂ ↦
          Finset.measurable_sum _ fun C₁ _ ↦
            (measurable_pi_apply C₁).comp ((measurable_pi_apply t).comp
              (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
                measurable_snd))))))))

/-- Correctness of `dflLowerCoarsen`:
`dflLowerCoarsen hle (dflLowerObs G₁ ...) = dflLowerObs G₂ ...`. -/
@[simp] theorem dflLowerCoarsen_eq {V D E : Type*} [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (honest : Finset V) (tMax : ℕ) [AddCommGroup E]
    (X : V → D) (W gradVal : ℕ → V → E) :
    dflLowerCoarsen hle honest tMax (dflLowerObs G₁ honest tMax X W gradVal) =
      dflLowerObs G₂ honest tMax X W gradVal := by
  classical
  have _ := finite_honestComponent G₁ honest
  dsimp only [dflLowerCoarsen]
  rw [dflLowerObs_def, dflLowerObs_def]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  ext t C₂
  dsimp only
  exact (sum_honestComponentNodes_coarsen hle honest (gradVal t.1) C₂).symm

/-- **Remark 5 (`\label{rm.graVh1}`, lower-bound monotonicity)**: adding edges (`G₁ ≤ G₂`, which
merges honest components into larger ones) never increases `I_P(X_i; dflLowerObs)`. -/
theorem dflLowerObs_mono_of_le {Ω V D E : Type*} [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V) :
    mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflLowerObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) P ≤
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflLowerObs G₁ honest tMax (X ω) (W ω) (gradVal ω)) P := by
  have heq : (fun ω ↦ dflLowerObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) =
      dflLowerCoarsen hle honest tMax ∘
        fun ω ↦ dflLowerObs G₁ honest tMax (X ω) (W ω) (gradVal ω) :=
    funext fun ω ↦ (dflLowerCoarsen_eq hle honest tMax (X ω) (W ω) (gradVal ω)).symm
  rw [heq]
  exact mutualInfoRV_comp_le ((measurable_pi_apply i).comp hX).aemeasurable
    (Measurable.dflLowerObs hX hW hg).aemeasurable measurable_id
    (measurable_dflLowerCoarsen hle honest tMax)

/-- **Remark 5 (`\label{rm.graVh1}`, no-corrupt-gradient lower-bound monotonicity)**: when
`G₁ ≤ G₂`, `I_P(X_i; dflLowerNoCorruptGradObs G₂) ≤ I_P(X_i; dflLowerNoCorruptGradObs G₁)`. -/
theorem dflLowerNoCorruptGradObs_mono_of_le {Ω V D E : Type*} [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V) :
    mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflLowerNoCorruptGradObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) P ≤
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflLowerNoCorruptGradObs G₁ honest tMax (X ω) (W ω) (gradVal ω)) P := by
  classical
  have _ := finite_honestComponent G₁ honest
  let coarsen : DflLowerNoCorruptGradSpace G₁ D E honest tMax →
      DflLowerNoCorruptGradSpace G₂ D E honest tMax := fun obs ↦
    let _ : Fintype (HonestComponent G₁ honest) := Fintype.ofFinite (HonestComponent G₁ honest)
    (obs.1, obs.2.1, obs.2.2.1, fun t C₂ ↦
      ∑ C₁ ∈ Finset.univ.filter (fun C₁ : HonestComponent G₁ honest ↦
        mapHonestComponent hle honest C₁ = C₂), obs.2.2.2 t C₁)
  have hcoarsen : Measurable coarsen :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun C₂ ↦
          Finset.measurable_sum _ fun C₁ _ ↦
            (measurable_pi_apply C₁).comp ((measurable_pi_apply t).comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  have heq : (fun ω ↦ dflLowerNoCorruptGradObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) =
      coarsen ∘ fun ω ↦ dflLowerNoCorruptGradObs G₁ honest tMax (X ω) (W ω) (gradVal ω) := by
    funext ω
    dsimp only [Function.comp_apply, coarsen]
    simp only [dflLowerNoCorruptGradObs_def]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    ext t C₂; dsimp only
    exact sum_honestComponentNodes_coarsen hle honest (gradVal ω t.1) C₂
  rw [heq]
  exact mutualInfoRV_comp_le ((measurable_pi_apply i).comp hX).aemeasurable
    (Measurable.dflLowerNoCorruptGradObs hX hW hg).aemeasurable measurable_id hcoarsen

/-- **Remark 5 (`\label{rm.graVh1}`, privacy-gap monotonicity)**: whenever `I_P(X_i; cflObs) < ∞`
and `G₁ ≤ G₂` (merging honest components increases component size), the privacy gap under `G₁` is
at most that under `G₂`. -/
theorem privacyGap_mono_of_le {Ω V D E : Type*} [Finite V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V)
    (hfin : mutualInfoRV (fun ω ↦ X ω i)
      (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P ≠ ∞) :
    condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G₁ honest tMax (X ω) (W ω) (gradVal ω)) P ≤
      condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) P := by
  have h1 := cflObs_mi_eq_dflLower_add_gap (P := P) G₁ honest tMax hX hW hg i
  have h2 := cflObs_mi_eq_dflLower_add_gap (P := P) G₂ honest tMax hX hW hg i
  have hle_low := dflLowerObs_mono_of_le (P := P) hle honest tMax hX hW hg i
  have hlt1 : mutualInfoRV (fun ω ↦ X ω i)
      (fun ω ↦ dflLowerObs G₁ honest tMax (X ω) (W ω) (gradVal ω)) P ≠ ∞ :=
    ne_top_of_le_ne_top hfin (h1 ▸ le_self_add)
  have hlt2 : mutualInfoRV (fun ω ↦ X ω i)
      (fun ω ↦ dflLowerObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) P ≠ ∞ :=
    ne_top_of_le_ne_top hfin (h2 ▸ le_self_add)
  have hgap1_fin : condMutualInfoRV (fun ω ↦ X ω i)
      (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
      (fun ω ↦ dflLowerObs G₁ honest tMax (X ω) (W ω) (gradVal ω)) P ≠ ∞ :=
    ne_top_of_le_ne_top hfin (h1 ▸ le_add_self)
  have hgap2_fin : condMutualInfoRV (fun ω ↦ X ω i)
      (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
      (fun ω ↦ dflLowerObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) P ≠ ∞ :=
    ne_top_of_le_ne_top hfin (h2 ▸ le_add_self)
  have heq_toReal :
      (mutualInfoRV (fun ω ↦ X ω i)
          (fun ω ↦ dflLowerObs G₁ honest tMax (X ω) (W ω) (gradVal ω)) P).toReal +
        (condMutualInfoRV (fun ω ↦ X ω i)
          (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
          (fun ω ↦ dflLowerObs G₁ honest tMax (X ω) (W ω) (gradVal ω)) P).toReal =
      (mutualInfoRV (fun ω ↦ X ω i)
          (fun ω ↦ dflLowerObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) P).toReal +
        (condMutualInfoRV (fun ω ↦ X ω i)
          (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
          (fun ω ↦ dflLowerObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) P).toReal := by
    rw [← ENNReal.toReal_add hlt1 hgap1_fin, ← h1, ← ENNReal.toReal_add hlt2 hgap2_fin, ← h2]
  have hle_toReal :
      (mutualInfoRV (fun ω ↦ X ω i)
          (fun ω ↦ dflLowerObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) P).toReal ≤
        (mutualInfoRV (fun ω ↦ X ω i)
          (fun ω ↦ dflLowerObs G₁ honest tMax (X ω) (W ω) (gradVal ω)) P).toReal :=
    ENNReal.toReal_mono hlt1 hle_low
  exact (ENNReal.toReal_le_toReal hgap1_fin hgap2_fin).mp (by linarith)

/-- **Remark 5 (`\label{rm.graVh1}`, no-corrupt-gradient gap monotonicity)**: monotonicity of the
`\label{eq.miGap}` privacy gap under graph inclusion `G₁ ≤ G₂`. -/
theorem privacyGap_noCorruptGrad_mono_of_le {Ω V D E : Type*} [Finite V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (honest : Finset V) (tMax : ℕ)
    [AddCommGroup E] [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → V → D} {W gradVal : Ω → ℕ → V → E}
    (gradFn : V → D → E → E)
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (i : V)
    (hgradFn_meas : ∀ j ∉ honest, Measurable (Function.uncurry (gradFn j)))
    (hgrad : ∀ᵐ ω ∂P, ∀ t ≤ tMax, ∀ j ∉ honest, gradVal ω t j = gradFn j (X ω j) (W ω t j))
    (hfin : mutualInfoRV (fun ω ↦ X ω i)
      (fun ω ↦ cflObs honest tMax (X ω) (W ω) (gradVal ω)) P ≠ ∞) :
    condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerNoCorruptGradObs G₁ honest tMax (X ω) (W ω) (gradVal ω)) P ≤
      condMutualInfoRV (fun ω ↦ X ω i)
        (fun ω (t : Fin (tMax + 1)) (j : {j : V // j ∈ honest}) ↦ gradVal ω t.1 j.1)
        (fun ω ↦ dflLowerNoCorruptGradObs G₂ honest tMax (X ω) (W ω) (gradVal ω)) P := by
  rw [← condMutualInfoRV_dflLowerObs_eq_noCorruptGrad G₁ honest tMax gradFn hX hW hg hgradFn_meas
      hgrad i,
    ← condMutualInfoRV_dflLowerObs_eq_noCorruptGrad G₂ honest tMax gradFn hX hW hg hgradFn_meas
      hgrad i]
  exact privacyGap_mono_of_le hle honest tMax hX hW hg i hfin

end Remark3AndRemark5


end Papers.arxiv_2407_09324
