module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sucker, Peter Ochs, "A
   Generalization Result for Convergence in Learning-to-Optimize", arXiv:2410.07704 (v1),
   https://arxiv.org/abs/2410.07704v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07704.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Markov Trajectory Law and PAC-Bayes Generalization

Probability-measure instances, initial and Markov transition marginals (`prelim.tex`, Eq. (1)),
joint measurability and Fubini disintegration of trajectory event probabilities, and Catoni's
PAC-Bayes generalization theorem for trajectory properties (`Thm:gen_property_trajectory`,
`prelim.tex:35-42`), from Michael Sucker and Peter Ochs, *"A Generalization Result for Convergence
in Learning-to-Optimize"* (`arXiv:2410.07704v1`).

## Main declarations

* `Papers.arxiv_2410_07704.isProbabilityMeasure_trajGivenHPMeasure`,
  `Papers.arxiv_2410_07704.isProbabilityMeasure_jointParamTrajGivenHMeasure`,
  `Papers.arxiv_2410_07704.isProbabilityMeasure_dataMeasure`: probability-measure instances
  for the conditional trajectory law, joint parameter-trajectory law, and data sample law.
* `Papers.arxiv_2410_07704.trajGivenHPMeasure_map_eval_zero`,
  `Papers.arxiv_2410_07704.trajGivenHPMeasure_map_restrict_succ`,
  `Papers.arxiv_2410_07704.trajGivenHPMeasure_map_eval_succ`,
  `Papers.arxiv_2410_07704.trajGivenHPMeasure_eval_succ_apply`: initial marginal and Markov
  step transition relations for `trajGivenHPMeasure` via independence of `r (t + 1)` from past
  randomizations.
* `Papers.arxiv_2410_07704.trajEventProb`, `Papers.arxiv_2410_07704.measurable_trajEventProb`,
  `Papers.arxiv_2410_07704.jointParamTrajGivenHMeasure_real_eq_integral`,
  `Papers.arxiv_2410_07704.empirical_trajEventProb_integral_eq`: conditional trajectory event
  probabilities, joint measurability, Fubini disintegration, and empirical average swap.
* `Papers.arxiv_2410_07704.thm_gen_property_trajectory`,
  `Papers.arxiv_2410_07704.thm_gen_property_trajectory_top`,
  `Papers.arxiv_2410_07704.thm_gen_property_trajectory_outer`,
  `Papers.arxiv_2410_07704.thm_gen_property_trajectory_polish`: Catoni PAC-Bayes trajectory
  generalization theorems (`Thm:gen_property_trajectory`) in finite-KL, extended `WithTop ℝ`,
  outer-measure, and Polish-space forms.

## Source correspondence

* `sections/prelim.tex`:
  - Eq. `\eqref{eq:markov_process}`: `trajGivenHPMeasure_map_eval_zero`,
    `trajGivenHPMeasure_map_restrict_succ`, `trajGivenHPMeasure_map_eval_succ`.
  - Assumptions `\ref{Ass:polish_spaces}`, `\ref{Ass:algorithm_measurable}`, Theorem 6.3:
    `thm_gen_property_trajectory`,
    `thm_gen_property_trajectory_top`, `thm_gen_property_trajectory_absCont`,
    `thm_gen_property_trajectory_outer`, `thm_gen_property_trajectory_polish`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2410_07704

/-! ### 1. Measurability and Probability Measures -/

section ProbabilityInstances

/-- Measurability of the trajectory map `(z₀, r) ↦ iterState algo h p z₀ r` for fixed `(h, p)`. -/
theorem measurable_iterState_apply {H P Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} {h : H} {p : P}
    (halgo : Measurable (fun zr : Z × R ↦ algo h p zr.1 zr.2)) :
    Measurable (fun zr : Z × (ℕ → R) ↦ iterState algo h p zr.1 zr.2) := by
  rw [measurable_pi_iff]
  intro t
  induction t with
  | zero =>
    simp only [iterState_zero]
    exact measurable_fst
  | succ k ih =>
    have hcomp :
        (fun zr : Z × (ℕ → R) ↦ iterState algo h p zr.1 zr.2 (k + 1)) =
        (fun y : Z × R ↦ algo h p y.1 y.2) ∘
          (fun zr : Z × (ℕ → R) ↦ (iterState algo h p zr.1 zr.2 k, zr.2 (k + 1))) := by
      ext zr
      simp only [Function.comp_apply, iterState_succ]
    rw [hcomp]
    exact halgo.comp (ih.prodMk ((measurable_pi_apply (k + 1)).comp measurable_snd))

/-- Measurability of `(p, z₀, r) ↦ iterState algo h p z₀ r` for fixed hyperparameter `h`. -/
theorem measurable_iterState_param {H P Z R : Type*}
    [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} {h : H}
    (halgo : Measurable (fun pzr : P × Z × R ↦ algo h pzr.1 pzr.2.1 pzr.2.2)) :
    Measurable (fun pzr : P × Z × (ℕ → R) ↦ iterState algo h pzr.1 pzr.2.1 pzr.2.2) := by
  rw [measurable_pi_iff]
  intro t
  induction t with
  | zero =>
    simp only [iterState_zero]
    exact measurable_fst.comp measurable_snd
  | succ k ih =>
    have hcomp :
        (fun pzr : P × Z × (ℕ → R) ↦ iterState algo h pzr.1 pzr.2.1 pzr.2.2 (k + 1)) =
        (fun y : P × Z × R ↦ algo h y.1 y.2.1 y.2.2) ∘
          (fun pzr : P × Z × (ℕ → R) ↦
            (pzr.1, iterState algo h pzr.1 pzr.2.1 pzr.2.2 k, pzr.2.2 (k + 1))) := by
      ext pzr
      simp only [Function.comp_apply, iterState_succ]
    rw [hcomp]
    exact halgo.comp (measurable_fst.prodMk
      (ih.prodMk ((measurable_pi_apply (k + 1)).comp (measurable_snd.comp measurable_snd))))

/-- Conditional trajectory law `trajGivenHPMeasure algo P_I P_R h p` is a probability measure. -/
scoped instance isProbabilityMeasure_trajGivenHPMeasure {H P Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R] (h : H) (p : P) :
    IsProbabilityMeasure (trajGivenHPMeasure algo P_I P_R h p) := by
  rw [trajGivenHPMeasure_def]
  have := isProbabilityMeasure_randSeqMeasure P_R
  infer_instance

/-- Conditional joint parameter-trajectory law `jointParamTrajGivenHMeasure` is a probability
measure. -/
scoped instance isProbabilityMeasure_jointParamTrajGivenHMeasure {H P Z R : Type*}
    [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R] (h : H) :
    IsProbabilityMeasure (jointParamTrajGivenHMeasure algo P_I P_P P_R h) := by
  rw [jointParamTrajGivenHMeasure_def]
  have := isProbabilityMeasure_randSeqMeasure P_R
  infer_instance

/-- Data-generating product law `dataMeasure P_P N` is a probability measure. -/
scoped instance isProbabilityMeasure_dataMeasure {P : Type*} [MeasurableSpace P]
    (P_P : Measure P) [IsProbabilityMeasure P_P] (N : ℕ) :
    IsProbabilityMeasure (dataMeasure P_P N) := by
  rw [dataMeasure_def]
  infer_instance

end ProbabilityInstances

/-! ### 2. Markov Marginals and Conditional Transition Relation -/

section MarkovMarginals

private lemma iterState_eq_of_eqOn_le {H P Z R : Type*}
    (algo : H → P → Z → R → Z) (h : H) (p : P) (z₀ : Z)
    {r r' : ℕ → R} {t : ℕ} (hrr' : ∀ k ≤ t, r k = r' k) :
    ∀ k ≤ t, iterState algo h p z₀ r k = iterState algo h p z₀ r' k := by
  intro k hk
  induction k with
  | zero => simp only [iterState_zero]
  | succ j ih =>
    simp only [iterState_succ]
    rw [ih (Nat.le_of_succ_le hk), hrr' (j + 1) hk]

private lemma indepFun_restrict_eval_succ_randSeq {R : Type*} [MeasurableSpace R]
    (P_R : Measure R) [IsProbabilityMeasure P_R] (t : ℕ) :
    IndepFun (fun r : ℕ → R ↦ (Finset.Iic t).restrict r)
      (fun r : ℕ → R ↦ r (t + 1)) (randSeqMeasure P_R) := by
  rw [randSeqMeasure_def]
  have hind : iIndepFun (fun (i : ℕ) (r : ℕ → R) ↦ r i) (Measure.infinitePi fun _ : ℕ ↦ P_R) :=
    iIndepFun_infinitePi (X := fun _ (r : R) ↦ r) (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.Iic t) {t + 1} :=
    Finset.disjoint_singleton_right.mpr (by simp)
  have hfin := hind.indepFun_finset (Finset.Iic t) {t + 1} hdisj
    (fun i ↦ measurable_pi_apply i)
  let evalSucc : (({t + 1} : Finset ℕ) → R) → R :=
    fun u ↦ u ⟨t + 1, Finset.mem_singleton_self (t + 1)⟩
  have heval : Measurable evalSucc :=
    measurable_pi_apply (⟨t + 1, Finset.mem_singleton_self (t + 1)⟩ : ({t + 1} : Finset ℕ))
  exact hfin.comp measurable_id heval

private lemma prod_randSeq_map_prefix_succ {Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R] (t : ℕ) :
    ((P_I.prod (randSeqMeasure P_R)).map
        (fun zr : Z × (ℕ → R) ↦ ((zr.1, (Finset.Iic t).restrict zr.2), zr.2 (t + 1)))) =
      (P_I.prod ((randSeqMeasure P_R).map (Finset.Iic t).restrict)).prod P_R := by
  have := isProbabilityMeasure_randSeqMeasure P_R
  have hmap_meas : Measurable
      (fun zr : Z × (ℕ → R) ↦ ((zr.1, (Finset.Iic t).restrict zr.2), zr.2 (t + 1))) :=
    (measurable_fst.prodMk ((Finset.measurable_restrict _).comp measurable_snd)).prodMk
      ((measurable_pi_apply (t + 1)).comp measurable_snd)
  refine Measure.ext_prod fun {s u} hs hu ↦ ?_
  rw [Measure.map_apply hmap_meas (hs.prod hu),
    Measure.prod_apply ((hs.prod hu).preimage hmap_meas), Measure.prod_prod]
  have hind := indepFun_restrict_eval_succ_randSeq P_R t
  have heval_map : (randSeqMeasure P_R).map (fun r : ℕ → R ↦ r (t + 1)) = P_R := by
    rw [randSeqMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ P_R) (t + 1)
  have hslice : ∀ z₀ : Z,
      (randSeqMeasure P_R)
        (Prod.mk z₀ ⁻¹'
          ((fun zr : Z × (ℕ → R) ↦ ((zr.1, (Finset.Iic t).restrict zr.2), zr.2 (t + 1))) ⁻¹'
            (s ×ˢ u))) =
        ((randSeqMeasure P_R).map (Finset.Iic t).restrict) (Prod.mk z₀ ⁻¹' s) * P_R u := by
    intro z₀
    have hpre :
        Prod.mk z₀ ⁻¹'
          ((fun zr : Z × (ℕ → R) ↦ ((zr.1, (Finset.Iic t).restrict zr.2), zr.2 (t + 1))) ⁻¹'
            (s ×ˢ u)) =
        ((Finset.Iic t).restrict ⁻¹' (Prod.mk z₀ ⁻¹' s)) ∩
          ((fun r : ℕ → R ↦ r (t + 1)) ⁻¹' u) := by
      ext r
      simp [Set.mem_preimage, Set.mem_prod]
    rw [hpre, hind.measure_inter_preimage_eq_mul _ _ (hs.preimage measurable_prodMk_left) hu,
      ← Measure.map_apply (Finset.measurable_restrict _) (hs.preimage measurable_prodMk_left),
      ← Measure.map_apply (measurable_pi_apply (t + 1)) hu, heval_map]
  simp_rw [hslice]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs), ← Measure.prod_apply hs]

private lemma prod_randSeq_map_iter_prefix_rand_succ {H P Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R] (h : H) (p : P)
    (halgo : Measurable (fun zr : Z × R ↦ algo h p zr.1 zr.2)) (t : ℕ) :
    ((P_I.prod (randSeqMeasure P_R)).map
        (fun zr : Z × (ℕ → R) ↦
          ((Finset.Iic t).restrict (iterState algo h p zr.1 zr.2), zr.2 (t + 1)))) =
      ((trajGivenHPMeasure algo P_I P_R h p).map (Finset.Iic t).restrict).prod P_R := by
  classical
  have := isProbabilityMeasure_randSeqMeasure P_R
  obtain ⟨r₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P_R
  let extR : (Finset.Iic t → R) → ℕ → R :=
    fun u m ↦ if hm : m ≤ t then u ⟨m, Finset.mem_Iic.mpr hm⟩ else r₀
  have hextR : Measurable extR := by
    rw [measurable_pi_iff]
    intro m
    by_cases hm : m ≤ t
    · simp only [extR, hm, ↓reduceDIte]
      exact measurable_pi_apply (⟨m, Finset.mem_Iic.mpr hm⟩ : Finset.Iic t)
    · simp only [extR, hm, ↓reduceDIte]
      exact measurable_const
  let G : Z × (Finset.Iic t → R) → (Finset.Iic t → Z) :=
    fun zu ↦ (Finset.Iic t).restrict (iterState algo h p zu.1 (extR zu.2))
  have hG : Measurable G :=
    (Finset.measurable_restrict _).comp
      ((measurable_iterState_apply halgo).comp
        (measurable_fst.prodMk (hextR.comp measurable_snd)))
  have hmap_base : Measurable
      (fun zr : Z × (ℕ → R) ↦ ((zr.1, (Finset.Iic t).restrict zr.2), zr.2 (t + 1))) :=
    (measurable_fst.prodMk ((Finset.measurable_restrict _).comp measurable_snd)).prodMk
      ((measurable_pi_apply (t + 1)).comp measurable_snd)
  have hcomp_lhs :
      Prod.map G id ∘
          (fun zr : Z × (ℕ → R) ↦ ((zr.1, (Finset.Iic t).restrict zr.2), zr.2 (t + 1))) =
        fun zr : Z × (ℕ → R) ↦
          ((Finset.Iic t).restrict (iterState algo h p zr.1 zr.2), zr.2 (t + 1)) := by
    ext zr k
    · dsimp [G, Finset.restrict]
      refine iterState_eq_of_eqOn_le algo h p zr.1 (fun m hm ↦ ?_) k.1 (Finset.mem_Iic.mp k.2)
      simp only [extR, hm, ↓reduceDIte, Finset.restrict]
    · rfl
  have hpush := congrArg (Measure.map (Prod.map G id)) (prod_randSeq_map_prefix_succ P_I P_R t)
  rw [Measure.map_map (hG.prodMap measurable_id) hmap_base, hcomp_lhs,
    ← Measure.map_prod_map _ _ hG measurable_id, Measure.map_id] at hpush
  refine hpush.trans ?_
  congr 1
  rw [trajGivenHPMeasure_def, Measure.map_map (Finset.measurable_restrict _)
    (measurable_iterState_apply halgo)]
  conv_lhs => enter [2, 1]; rw [← Measure.map_id (μ := P_I)]
  rw [Measure.map_prod_map _ _ measurable_id (Finset.measurable_restrict _),
    Measure.map_map hG (measurable_id.prodMap (Finset.measurable_restrict _))]
  congr 1
  ext zr k
  dsimp [G, Finset.restrict]
  refine (iterState_eq_of_eqOn_le algo h p zr.1 (fun m hm ↦ ?_) k.1 (Finset.mem_Iic.mp k.2)).symm
  simp only [extR, hm, ↓reduceDIte, Finset.restrict]

/-- Initial marginal of `trajGivenHPMeasure` at `t = 0` (`prelim.tex`, Eq. (1)). -/
theorem trajGivenHPMeasure_map_eval_zero {H P Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_R] (h : H) (p : P)
    (halgo : Measurable (fun zr : Z × R ↦ algo h p zr.1 zr.2)) :
    (trajGivenHPMeasure algo P_I P_R h p).map (fun ξ ↦ ξ 0) = P_I := by
  rw [trajGivenHPMeasure_def,
    Measure.map_map (measurable_pi_apply 0) (measurable_iterState_apply halgo)]
  have hcomp :
      (fun ξ : ℕ → Z ↦ ξ 0) ∘ (fun zr : Z × (ℕ → R) ↦ iterState algo h p zr.1 zr.2) =
        Prod.fst := by
    ext zr
    simp [iterState_zero]
  rw [hcomp]
  have := isProbabilityMeasure_randSeqMeasure P_R
  exact (measurePreserving_fst (μ := P_I) (ν := randSeqMeasure P_R)).map_eq

/-- Independence of the trajectory prefix `(ξ 0, ..., ξ t)` from the next randomization
`r (t + 1)` under `P_I.prod (randSeqMeasure P_R)`. -/
theorem indepFun_restrict_iterState_rand_succ {H P Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R] (h : H) (p : P)
    (halgo : Measurable (fun zr : Z × R ↦ algo h p zr.1 zr.2)) (t : ℕ) :
    IndepFun (fun zr : Z × (ℕ → R) ↦ (Finset.Iic t).restrict (iterState algo h p zr.1 zr.2))
      (fun zr : Z × (ℕ → R) ↦ zr.2 (t + 1)) (P_I.prod (randSeqMeasure P_R)) := by
  have := isProbabilityMeasure_randSeqMeasure P_R
  have hpref_meas : Measurable
      (fun zr : Z × (ℕ → R) ↦ (Finset.Iic t).restrict (iterState algo h p zr.1 zr.2)) :=
    (Finset.measurable_restrict _).comp (measurable_iterState_apply halgo)
  have hrand_meas : Measurable (fun zr : Z × (ℕ → R) ↦ zr.2 (t + 1)) :=
    (measurable_pi_apply (t + 1)).comp measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hpref_meas.aemeasurable hrand_meas.aemeasurable]
  have h1 :
      (P_I.prod (randSeqMeasure P_R)).map
          (fun zr : Z × (ℕ → R) ↦ (Finset.Iic t).restrict (iterState algo h p zr.1 zr.2)) =
        (trajGivenHPMeasure algo P_I P_R h p).map (Finset.Iic t).restrict := by
    rw [trajGivenHPMeasure_def,
      Measure.map_map (Finset.measurable_restrict _) (measurable_iterState_apply halgo)]
    rfl
  have h2 : (P_I.prod (randSeqMeasure P_R)).map (fun zr : Z × (ℕ → R) ↦ zr.2 (t + 1)) = P_R := by
    have hcomp :
        (fun zr : Z × (ℕ → R) ↦ zr.2 (t + 1)) =
          (fun r : ℕ → R ↦ r (t + 1)) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply (t + 1)) measurable_snd,
      (measurePreserving_snd (μ := P_I) (ν := randSeqMeasure P_R)).map_eq,
      randSeqMeasure_def, Measure.infinitePi_map_eval]
  rw [h1, h2]
  exact prod_randSeq_map_iter_prefix_rand_succ P_I P_R h p halgo t

/-- Joint Markov transition law at step `t + 1` given the history `(ξ 0, ..., ξ t)`
(`prelim.tex`, Eq. (1)). -/
theorem trajGivenHPMeasure_map_restrict_succ {H P Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R] (h : H) (p : P)
    (halgo : Measurable (fun zr : Z × R ↦ algo h p zr.1 zr.2)) (t : ℕ) :
    (trajGivenHPMeasure algo P_I P_R h p).map
        (fun ξ ↦ ((Finset.Iic t).restrict ξ, ξ (t + 1))) =
      (((trajGivenHPMeasure algo P_I P_R h p).map (Finset.Iic t).restrict).prod P_R).map
        (fun ur ↦ (ur.1, algo h p (ur.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ur.2)) := by
  let evalt : (Finset.Iic t → Z) × R → Z := fun ur ↦ ur.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩
  have hevalt : Measurable evalt :=
    (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic t)).comp measurable_fst
  let step : (Finset.Iic t → Z) × R → (Finset.Iic t → Z) × Z :=
    fun ur ↦ (ur.1, algo h p (evalt ur) ur.2)
  have hstep : Measurable step :=
    measurable_fst.prodMk (halgo.comp (hevalt.prodMk measurable_snd))
  have hLHS :
      (trajGivenHPMeasure algo P_I P_R h p).map
          (fun ξ ↦ ((Finset.Iic t).restrict ξ, ξ (t + 1))) =
        (P_I.prod (randSeqMeasure P_R)).map
          (step ∘ fun zr : Z × (ℕ → R) ↦
            ((Finset.Iic t).restrict (iterState algo h p zr.1 zr.2), zr.2 (t + 1))) := by
    rw [trajGivenHPMeasure_def, Measure.map_map
      ((Finset.measurable_restrict _).prodMk (measurable_pi_apply (t + 1)))
      (measurable_iterState_apply halgo)]
    congr 1
    ext zr
    · rfl
    · simp only [Function.comp_apply, step, evalt, Finset.restrict, iterState_succ]
  have hpref_meas : Measurable
      (fun zr : Z × (ℕ → R) ↦
        ((Finset.Iic t).restrict (iterState algo h p zr.1 zr.2), zr.2 (t + 1))) :=
    ((Finset.measurable_restrict _).comp (measurable_iterState_apply halgo)).prodMk
      ((measurable_pi_apply (t + 1)).comp measurable_snd)
  rw [hLHS, ← Measure.map_map hstep hpref_meas,
    prod_randSeq_map_iter_prefix_rand_succ P_I P_R h p halgo t]

/-- One-step marginal update relation at step `t + 1` for `trajGivenHPMeasure`
(`prelim.tex`, Eq. (1)). -/
theorem trajGivenHPMeasure_map_eval_succ {H P Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R] (h : H) (p : P)
    (halgo : Measurable (fun zr : Z × R ↦ algo h p zr.1 zr.2)) (t : ℕ) :
    (trajGivenHPMeasure algo P_I P_R h p).map (fun ξ ↦ ξ (t + 1)) =
      (((trajGivenHPMeasure algo P_I P_R h p).map (fun ξ ↦ ξ t)).prod P_R).map
        (fun zr ↦ algo h p zr.1 zr.2) := by
  have h1 := congrArg (Measure.map Prod.snd)
    (trajGivenHPMeasure_map_restrict_succ P_I P_R h p halgo t)
  have hpair_meas : Measurable (fun ξ : ℕ → Z ↦ ((Finset.Iic t).restrict ξ, ξ (t + 1))) :=
    (Finset.measurable_restrict _).prodMk (measurable_pi_apply (t + 1))
  let evalt : (Finset.Iic t → Z) × R → Z := fun ur ↦ ur.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩
  have hevalt : Measurable evalt :=
    (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic t)).comp measurable_fst
  have hstep_meas : Measurable
      (fun ur : (Finset.Iic t → Z) × R ↦
        (ur.1, algo h p (evalt ur) ur.2)) :=
    measurable_fst.prodMk (halgo.comp (hevalt.prodMk measurable_snd))
  rw [Measure.map_map measurable_snd hpair_meas,
    Measure.map_map measurable_snd hstep_meas] at h1
  refine h1.trans ?_
  have hcomp_rhs :
      (Prod.snd ∘ fun ur : (Finset.Iic t → Z) × R ↦
          (ur.1, algo h p (evalt ur) ur.2)) =
        (fun zr : Z × R ↦ algo h p zr.1 zr.2) ∘
          Prod.map (fun u : Finset.Iic t → Z ↦ u ⟨t, Finset.mem_Iic.mpr le_rfl⟩) id := rfl
  have hproj_meas : Measurable (fun u : Finset.Iic t → Z ↦ u ⟨t, Finset.mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic t)
  rw [hcomp_rhs, ← Measure.map_map halgo (hproj_meas.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hproj_meas measurable_id, Measure.map_id,
    Measure.map_map hproj_meas (Finset.measurable_restrict _)]
  rfl

/-- Fubini transition-kernel formula for the one-step marginal at `t + 1`. -/
theorem trajGivenHPMeasure_eval_succ_apply {H P Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R] (h : H) (p : P)
    (halgo : Measurable (fun zr : Z × R ↦ algo h p zr.1 zr.2))
    (t : ℕ) {B : Set Z} (hB : MeasurableSet B) :
    trajGivenHPMeasure algo P_I P_R h p {ξ | ξ (t + 1) ∈ B} =
      ∫⁻ z, P_R {r | algo h p z r ∈ B}
        ∂((trajGivenHPMeasure algo P_I P_R h p).map (fun ξ ↦ ξ t)) := by
  have hpre : {ξ : ℕ → Z | ξ (t + 1) ∈ B} = (fun ξ : ℕ → Z ↦ ξ (t + 1)) ⁻¹' B := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply (t + 1)) hB,
    trajGivenHPMeasure_map_eval_succ P_I P_R h p halgo t,
    Measure.map_apply halgo hB, Measure.prod_apply (hB.preimage halgo)]
  rfl

end MarkovMarginals

/-! ### 3. Trajectory Event Probabilities and Fubini Disintegration -/

section EventProbabilities

/-- Conditional trajectory event probability `P_{ξ | H=h, P=p}({ξ | (p, ξ) ∈ A})`. -/
def trajEventProb {H P Z R : Type*} [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_R : Measure R)
    (A : Set (P × (ℕ → Z))) (h : H) (p : P) : ℝ :=
  (trajGivenHPMeasure algo P_I P_R h p).real {ξ | (p, ξ) ∈ A}

/-- Definitional expansion of `trajEventProb`. -/
theorem trajEventProb_def {H P Z R : Type*} [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_R : Measure R)
    (A : Set (P × (ℕ → Z))) :
    trajEventProb algo P_I P_R A = fun h p ↦
      (trajGivenHPMeasure algo P_I P_R h p).real {ξ | (p, ξ) ∈ A} := by rfl

/-- Applied definitional expansion of `trajEventProb`. -/
@[simp] theorem trajEventProb_apply {H P Z R : Type*} [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_R : Measure R)
    (A : Set (P × (ℕ → Z))) (h : H) (p : P) :
    trajEventProb algo P_I P_R A h p =
      (trajGivenHPMeasure algo P_I P_R h p).real {ξ | (p, ξ) ∈ A} := by rfl

/-- Trajectory event probabilities always lie in `[0, 1]`. -/
theorem trajEventProb_mem_Icc {H P Z R : Type*} [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R]
    (A : Set (P × (ℕ → Z))) (h : H) (p : P) :
    trajEventProb algo P_I P_R A h p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [trajEventProb_apply]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Under conditioning on both hyperparameter `H = h` and sample parameter `P_n = p`, the joint
measure `(Measure.dirac p).prod (trajGivenHPMeasure algo P_I P_R h p)` (`P_{(P_n, ξ_n) | H, P_n}`
in `sections/prelim.tex:L39`) evaluates `.real A` to `trajEventProb algo P_I P_R A h p`. -/
theorem dirac_prod_trajGivenHPMeasure_real_eq_trajEventProb {H P Z R : Type*}
    [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R]
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A) (h : H) (p : P) :
    ((Measure.dirac p).prod (trajGivenHPMeasure algo P_I P_R h p)).real A =
      trajEventProb algo P_I P_R A h p := by
  rw [measureReal_def, Measure.prod_apply hA,
    lintegral_dirac' _ (measurable_measure_prodMk_left hA), trajEventProb_apply, measureReal_def]
  rfl

/-- Joint measurability of `(h, p) ↦ trajEventProb algo P_I P_R A h p` under joint measurability
of the algorithm update and measurability of `A`. -/
theorem measurable_trajEventProb {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R]
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2))
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A) :
    Measurable (Function.uncurry (trajEventProb algo P_I P_R A)) := by
  have := isProbabilityMeasure_randSeqMeasure P_R
  let Φ : (H × P) × (Z × (ℕ → R)) → P × (ℕ → Z) :=
    fun x ↦ (x.1.2, iterState algo x.1.1 x.1.2 x.2.1 x.2.2)
  have hΦ_traj : Measurable
      (fun x : (H × P) × (Z × (ℕ → R)) ↦ iterState algo x.1.1 x.1.2 x.2.1 x.2.2) := by
    have hcomp :
        (fun x : (H × P) × (Z × (ℕ → R)) ↦ iterState algo x.1.1 x.1.2 x.2.1 x.2.2) =
          (fun y : H × P × Z × (ℕ → R) ↦ iterState algo y.1 y.2.1 y.2.2.1 y.2.2.2) ∘
            (fun x : (H × P) × (Z × (ℕ → R)) ↦ (x.1.1, x.1.2, x.2.1, x.2.2)) := rfl
    rw [hcomp]
    exact (measurable_iterState halgo).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp measurable_snd))))
  have hΦ : Measurable Φ := (measurable_snd.comp measurable_fst).prodMk hΦ_traj
  have hS : MeasurableSet (Φ ⁻¹' A) := hA.preimage hΦ
  have hbase : Measurable
      (fun hp : H × P ↦ (P_I.prod (randSeqMeasure P_R)) (Prod.mk hp ⁻¹' (Φ ⁻¹' A))) :=
    measurable_measure_prodMk_left hS
  have heq : Function.uncurry (trajEventProb algo P_I P_R A) =
      fun hp : H × P ↦ ((P_I.prod (randSeqMeasure P_R)) (Prod.mk hp ⁻¹' (Φ ⁻¹' A))).toReal := by
    ext ⟨h, p⟩
    have halgo_hp : Measurable (fun zr : Z × R ↦ algo h p zr.1 zr.2) :=
      halgo.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hslice : MeasurableSet {ξ : ℕ → Z | (p, ξ) ∈ A} :=
      hA.preimage measurable_prodMk_left
    simp only [Function.uncurry_apply_pair, trajEventProb_apply, trajGivenHPMeasure_def,
      measureReal_def]
    rw [Measure.map_apply (measurable_iterState_apply halgo_hp) hslice]
    rfl
  rw [heq]
  exact hbase.ennreal_toReal

/-- Fubini disintegration of the joint parameter-trajectory probability
`(jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A = ∫ p, trajEventProb ... h p ∂P_P`. -/
theorem jointParamTrajGivenHMeasure_real_eq_integral {H P Z R : Type*}
    [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R] (h : H)
    (halgo : Measurable (fun pzr : P × Z × R ↦ algo h pzr.1 pzr.2.1 pzr.2.2))
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A) :
    (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A =
      ∫ p, trajEventProb algo P_I P_R A h p ∂P_P := by
  have := isProbabilityMeasure_randSeqMeasure P_R
  let ψ : P × (Z × (ℕ → R)) → P × (ℕ → Z) :=
    fun pzr ↦ (pzr.1, iterState algo h pzr.1 pzr.2.1 pzr.2.2)
  have hψ : Measurable ψ := measurable_fst.prodMk (measurable_iterState_param halgo)
  have hpre : MeasurableSet (ψ ⁻¹' A) := hA.preimage hψ
  let f : P → ℝ≥0∞ := fun p ↦ (P_I.prod (randSeqMeasure P_R)) (Prod.mk p ⁻¹' (ψ ⁻¹' A))
  have hf_meas : Measurable f := measurable_measure_prodMk_left hpre
  have hf_lt : ∀ᵐ p ∂P_P, f p < ∞ := ae_of_all P_P fun p ↦
    (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top _ Set.univ)
  have hval : ∀ p : P, (f p).toReal = trajEventProb algo P_I P_R A h p := fun p ↦ by
    have halgo_p : Measurable (fun zr : Z × R ↦ algo h p zr.1 zr.2) :=
      halgo.comp (measurable_const.prodMk measurable_id)
    have hslice : MeasurableSet {ξ : ℕ → Z | (p, ξ) ∈ A} :=
      hA.preimage measurable_prodMk_left
    rw [trajEventProb_apply, trajGivenHPMeasure_def, measureReal_def,
      Measure.map_apply (measurable_iterState_apply halgo_p) hslice]
    rfl
  rw [measureReal_def, jointParamTrajGivenHMeasure_def, Measure.map_apply hψ hA,
    Measure.prod_apply hpre, ← integral_toReal hf_meas.aemeasurable hf_lt]
  exact integral_congr_ae (ae_of_all P_P hval)

/-- Empirical average swap identity for trajectory event probabilities over sample `S : Fin N → P`
and posterior measure `ρ : Measure H`. -/
theorem empirical_trajEventProb_integral_eq {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z} (P_I : Measure Z) (P_R : Measure R)
    [IsProbabilityMeasure P_I] [IsProbabilityMeasure P_R]
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2))
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A)
    {N : ℕ} (S : Fin N → P) (ρ : Measure H) [IsFiniteMeasure ρ] :
    ((N : ℝ)⁻¹ * ∑ n : Fin N, ∫ h, trajEventProb algo P_I P_R A h (S n) ∂ρ) =
      ∫ h, ProbabilityTheory.empiricalExpectation S (trajEventProb algo P_I P_R A h) ∂ρ := by
  have hm : Measurable (Function.uncurry (trajEventProb algo P_I P_R A)) :=
    measurable_trajEventProb P_I P_R halgo hA
  have hint : ∀ n : Fin N, Integrable (fun h ↦ trajEventProb algo P_I P_R A h (S n)) ρ :=
    fun n ↦ Integrable.of_bound
      (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all ρ fun h ↦ by
        have hmem := trajEventProb_mem_Icc algo P_I P_R A h (S n)
        rw [Real.norm_of_nonneg hmem.1]
        exact hmem.2)
  simp_rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ hint n]

end EventProbabilities

/-! ### 4. PAC-Bayes Trajectory Generalization Theorems -/

section TrajectoryGeneralization

/-- **PAC-Bayes generalization theorem for trajectory properties** (`Thm:gen_property_trajectory`,
`prelim.tex:35-42`): for any measurable event `A ⊆ P × (ℕ → Z)`, sample size `N > 0`,
`lam > 0`, and `ε > 0`, with `dataMeasure P_P N`-probability at least `1 - ε`, simultaneously for
all posterior probability measures `ρ` with `klDiv ρ P_H ≠ ∞`, the posterior expected trajectory
probability under `jointParamTrajGivenHMeasure` is bounded by `catoniPhiInv (lam / N)` applied to
the posterior average empirical probability plus the KL complexity penalty. -/
theorem thm_gen_property_trajectory {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (P_H : Measure H) (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_I]
    [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    {N : ℕ} (hN : 0 < N)
    {algo : H → P → Z → R → Z}
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2))
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Fin N → P), MeasurableSet E ∧ 1 - ε ≤ (dataMeasure P_P N).real E ∧
      ∀ S ∈ E, ∀ (ρ : Measure H) [IsProbabilityMeasure ρ], InformationTheory.klDiv ρ P_H ≠ ∞ →
        ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A ∂ρ ≤
          ProbabilityTheory.catoniPhiInv (lam / (N : ℝ))
            ((N : ℝ)⁻¹ * ∑ n : Fin N, ∫ h, trajEventProb algo P_I P_R A h (S n) ∂ρ +
              ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / ε)) / lam) := by
  let L : H → P → ℝ := trajEventProb algo P_I P_R A
  have hL_meas : Measurable (Function.uncurry L) := measurable_trajEventProb P_I P_R halgo hA
  have hL_bdd : ∀ h p, L h p ∈ Set.Icc (0 : ℝ) 1 := fun h p ↦
    trajEventProb_mem_Icc algo P_I P_R A h p
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    ProbabilityTheory.pacBayes_catoni P_H P_P hN hL_meas hL_bdd hlam hε
  refine ⟨E, hE_meas, ?_, fun S hS ρ _ hkl ↦ ?_⟩
  · simpa only [dataMeasure_def] using hE_prob
  · have halgo_h : ∀ h : H, Measurable (fun pzr : P × Z × R ↦ algo h pzr.1 pzr.2.1 pzr.2.2) :=
      fun h ↦ halgo.comp (measurable_const.prodMk measurable_id)
    have hLHS :
        (fun h : H ↦ (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A) =
          fun h : H ↦ ∫ p, L h p ∂P_P := by
      ext h
      exact jointParamTrajGivenHMeasure_real_eq_integral P_I P_P P_R h (halgo_h h) hA
    have hRHS := empirical_trajEventProb_integral_eq P_I P_R halgo hA S ρ
    rw [hLHS, hRHS]
    exact hE_bd S hS ρ hkl

/-- Extended `WithTop ℝ` form of `thm_gen_property_trajectory` via `catoniPhiInvTop`, covering
`klDiv ρ P_H = ∞` without requiring a `klDiv ρ P_H ≠ ∞` hypothesis. -/
theorem thm_gen_property_trajectory_top {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (P_H : Measure H) (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_I]
    [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    {N : ℕ} (hN : 0 < N)
    {algo : H → P → Z → R → Z}
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2))
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Fin N → P), MeasurableSet E ∧ 1 - ε ≤ (dataMeasure P_P N).real E ∧
      ∀ S ∈ E, ∀ (ρ : Measure H) [IsProbabilityMeasure ρ],
        ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A ∂ρ ≤
          ProbabilityTheory.catoniPhiInvTop (lam / (N : ℝ))
            ((InformationTheory.klDiv ρ P_H).recTopCoe (⊤ : WithTop ℝ)
              (fun k : ℝ≥0 ↦
                (((N : ℝ)⁻¹ * ∑ n : Fin N,
                    ∫ h, trajEventProb algo P_I P_R A h (S n) ∂ρ +
                  ((k : ℝ) + Real.log (1 / ε)) / lam : ℝ) : WithTop ℝ))) := by
  let L : H → P → ℝ := trajEventProb algo P_I P_R A
  have hL_meas : Measurable (Function.uncurry L) := measurable_trajEventProb P_I P_R halgo hA
  have hL_bdd : ∀ h p, L h p ∈ Set.Icc (0 : ℝ) 1 := fun h p ↦
    trajEventProb_mem_Icc algo P_I P_R A h p
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    ProbabilityTheory.pacBayes_catoni_top P_H P_P hN hL_meas hL_bdd hlam hε
  refine ⟨E, hE_meas, ?_, fun S hS ρ _ ↦ ?_⟩
  · simpa only [dataMeasure_def] using hE_prob
  · have halgo_h : ∀ h : H, Measurable (fun pzr : P × Z × R ↦ algo h pzr.1 pzr.2.1 pzr.2.2) :=
      fun h ↦ halgo.comp (measurable_const.prodMk measurable_id)
    have hLHS :
        (fun h : H ↦ (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A) =
          fun h : H ↦ ∫ p, L h p ∂P_P := by
      ext h
      exact jointParamTrajGivenHMeasure_real_eq_integral P_I P_P P_R h (halgo_h h) hA
    have hRHS := empirical_trajEventProb_integral_eq P_I P_R halgo hA S ρ
    rw [hLHS, hRHS]
    exact hE_bd S hS ρ

/-- Outer-measure form of `thm_gen_property_trajectory` on `dataMeasure P_P N`, directly bounding
the possibly non-measurable set where Catoni's inequality holds for all posteriors `ρ`. -/
theorem thm_gen_property_trajectory_outer {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (P_H : Measure H) (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_I]
    [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    {N : ℕ} (hN : 0 < N)
    {algo : H → P → Z → R → Z}
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2))
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (1 - ε) ≤
      (dataMeasure P_P N)
        {S : Fin N → P | ∀ (ρ : Measure H) [IsProbabilityMeasure ρ],
          ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A ∂ρ ≤
            ProbabilityTheory.catoniPhiInvTop (lam / (N : ℝ))
              ((InformationTheory.klDiv ρ P_H).recTopCoe (⊤ : WithTop ℝ)
                (fun k : ℝ≥0 ↦
                  (((N : ℝ)⁻¹ * ∑ n : Fin N,
                      ∫ h, trajEventProb algo P_I P_R A h (S n) ∂ρ +
                    ((k : ℝ) + Real.log (1 / ε)) / lam : ℝ) : WithTop ℝ)))} := by
  obtain ⟨E, _, hE_prob, hE_bd⟩ :=
    thm_gen_property_trajectory_top P_H P_I P_P P_R hN halgo hA hlam hε
  exact (ENNReal.ofReal_le_of_le_toReal hE_prob).trans (measure_mono hE_bd)

/-- Exact `M_1(P_H)` formulation of `Theorem 6.3` (`\label{Thm:gen_property_trajectory}`,
`sections/prelim.tex:L35-42`) quantifying over all absolutely continuous posteriors
`ρ ∈ absContProbMeasures P_H` (allowing both finite and infinite `klDiv ρ P_H`). -/
theorem thm_gen_property_trajectory_absCont {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (P_H : Measure H) (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_I]
    [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_R]
    {N : ℕ} (hN : 0 < N)
    {algo : H → P → Z → R → Z}
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2))
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Fin N → P), MeasurableSet E ∧ 1 - ε ≤ (dataMeasure P_P N).real E ∧
      ∀ S ∈ E, ∀ ρ ∈ absContProbMeasures P_H,
        ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A ∂ρ ≤
          ProbabilityTheory.catoniPhiInvTop (lam / (N : ℝ))
            ((InformationTheory.klDiv ρ P_H).recTopCoe (⊤ : WithTop ℝ)
              (fun k : ℝ≥0 ↦
                (((N : ℝ)⁻¹ * ∑ n : Fin N,
                    ∫ h, trajEventProb algo P_I P_R A h (S n) ∂ρ +
                  ((k : ℝ) + Real.log (1 / ε)) / lam : ℝ) : WithTop ℝ))) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    thm_gen_property_trajectory_top P_H P_I P_P P_R hN halgo hA hlam hε
  refine ⟨E, hE_meas, hE_prob, fun S hS ρ hρ ↦ ?_⟩
  have _ : IsProbabilityMeasure ρ := (mem_absContProbMeasures_iff.mp hρ).2
  exact hE_bd S hS ρ

/-- Polish probability space specialization of `Theorem 6.3` (`\label{Thm:gen_property_trajectory}`,
`sections/prelim.tex:L14-42`) matching Assumptions 6.1 (`Ass:polish_spaces`) and 6.2
(`Ass:algorithm_measurable`) verbatim. -/
theorem thm_gen_property_trajectory_polish {H P Z R : Type*}
    [TopologicalSpace H] [MeasurableSpace H]
    [TopologicalSpace P] [MeasurableSpace P]
    [TopologicalSpace Z] [MeasurableSpace Z]
    [TopologicalSpace R] [MeasurableSpace R]
    {P_H : Measure H} {P_I : Measure Z} {P_P : Measure P} {P_R : Measure R}
    (hPH : IsPolishProbSpace P_H) (hPI : IsPolishProbSpace P_I)
    (hPP : IsPolishProbSpace P_P) (hPR : IsPolishProbSpace P_R)
    {N : ℕ} (hN : 0 < N)
    {ℓ : Z × P → ℝ≥0∞} {algo : H → P → Z → R → Z}
    (hAlg : IsAlgorithmMeasurable ℓ algo)
    {A : Set (P × (ℕ → Z))} (hA : MeasurableSet A)
    {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (Fin N → P), MeasurableSet E ∧ 1 - ε ≤ (dataMeasure P_P N).real E ∧
      ∀ S ∈ E, ∀ (ρ : Measure H) [IsProbabilityMeasure ρ], InformationTheory.klDiv ρ P_H ≠ ∞ →
        ∫ h, (jointParamTrajGivenHMeasure algo P_I P_P P_R h).real A ∂ρ ≤
          ProbabilityTheory.catoniPhiInv (lam / (N : ℝ))
            ((N : ℝ)⁻¹ * ∑ n : Fin N, ∫ h, trajEventProb algo P_I P_R A h (S n) ∂ρ +
              ((InformationTheory.klDiv ρ P_H).toReal + Real.log (1 / ε)) / lam) := by
  have _ : IsProbabilityMeasure P_H := hPH.isProbabilityMeasure
  have _ : IsProbabilityMeasure P_I := hPI.isProbabilityMeasure
  have _ : IsProbabilityMeasure P_P := hPP.isProbabilityMeasure
  have _ : IsProbabilityMeasure P_R := hPR.isProbabilityMeasure
  exact thm_gen_property_trajectory P_H P_I P_P P_R hN hAlg.measurable_algo hA hlam hε

end TrajectoryGeneralization

end Papers.arxiv_2410_07704
