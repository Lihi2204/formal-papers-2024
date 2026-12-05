module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Qi, Rundong Li, Pinghui Wang, Yufang
   Sun, Rui Xing, "QSketch: An Efficient Sketch for Weighted Cardinality Estimation in Streams",
   arXiv:2406.19143, https://arxiv.org/abs/2406.19143. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19143.Defs
public import Papers.arxiv_2406_19143.QSketchDyn

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.InverseGamma.Basic
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# QSketch-Dyn: Finite Variance (`m ≥ 2`), Appendix A.3 Bounds, and Witnesses

Finite $L^2$ integrability and real-valued variance formula for **Theorem 4** (`\label{theorem4}`,
§4.3 & Appendix A.3) for all register counts $m \ge 2$, the Appendix A.3 variance upper bound
(`≤` in general, strict `<` for non-constant weights, and `=` for constant weights), sharpness at
$m = 1$ via a concrete divergence counterexample, and an unconditional product-space joint
non-vacuity witness in `arXiv:2406.19143`.

## Main definitions

* `Papers.arxiv_2406_19143.qsketchDynCanonMeasure`: canonical product probability measure on
  `D → Fin m × ℝ` for a finite set `D` of distinct weighted stream elements.

## Main results

* `integrable_inv_qsketchDynChangeProb`, `integrable_one_sub_div_qsketchDynChangeProb`,
  `memLp_two_qsketchDynEst`: genuine $L^2$ integrability for all $m \ge 2$.
* `theorem4_variance`: exact real-valued variance
  $\mathrm{Var}[\hat{C}^{(t)}_\Pi] = \sum_{i \in T_s^{(t)}} (w^{(i)})^2
  \mathbb{E}[(1 - q_R^{(i)}) / q_R^{(i)}]$ for all $m \ge 2$ (Theorem 4, Part 2).
* `qsketchDyn_variance_le_bound`, `qsketchDyn_variance_lt_bound`,
  `qsketchDyn_variance_eq_bound_of_const_weight`: Appendix A.3 variance bound and equality case.
* `qsketchDyn_m_one_sharpness`: sharpness at $m = 1$ showing `evariance = ⊤`, `¬ MemLp _ 2`, and
  failure of the real-valued variance equality on a two-element stream.
* `qsketchDyn_nonvacuity_witness`: unconditional product-space witness inhabiting all hypotheses
  of Theorem 4 and the strict Appendix A.3 bound on a concrete multi-register weighted stream.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_19143

/-! ### $L^2$ Integrability and Real-Valued Variance for $m \ge 2$ (Theorem 4, Part 2) -/

section FiniteVariance

variable {α : Type*}

private lemma one_sub_exp_neg_ge_linear {a u : ℝ} (ha : 0 < a) (hu0 : 0 ≤ u) (hua : u ≤ a) :
    (1 - Real.exp (-a)) / a * u ≤ 1 - Real.exp (-u) := by
  have h1 : 0 ≤ 1 - u / a := sub_nonneg.mpr ((div_le_one ha).mpr hua)
  have h2 : 0 ≤ u / a := div_nonneg hu0 ha.le
  have hsum : (1 - u / a) + u / a = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-a)) h1 h2 hsum
  have harg : (1 - u / a) • (0 : ℝ) + (u / a) • (-a) = -u := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [ha.ne']
  rw [harg, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one] at hconv
  have hrhs : 1 - ((1 - u / a) + u / a * Real.exp (-a)) = (1 - Real.exp (-a)) / a * u := by
    field_simp [ha.ne']; ring
  linarith

private lemma iIndepFun_of_partition {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite ι] {m : ℕ}
    {r : ι → Ω → ℝ} (hr : iIndepFun r P) (hrm : ∀ i, AEMeasurable (r i) P)
    (φ : ι → Fin m) (F : ∀ j : Fin m, ({i : ι // φ i = j} → ℝ) → ℝ)
    (hF : ∀ j, Measurable (F j)) :
    iIndepFun (fun j ω ↦ F j (fun i ↦ r i.1 ω)) P := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert j₀ s hj₀ ih =>
    intro sets hsets
    rw [Finset.set_biInter_insert, Finset.prod_insert hj₀]
    let B₀ : Finset ι := Finset.univ.filter (fun i ↦ φ i = j₀)
    let Bs : Finset ι := Finset.univ.filter (fun i ↦ φ i ∈ s)
    have hdisj : Disjoint B₀ Bs := by
      rw [Finset.disjoint_left]
      intro i h0 hs
      simp only [B₀, Bs, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hs
      exact hj₀ (h0 ▸ hs)
    have hind := hr.indepFun_finset₀ B₀ Bs hdisj hrm
    let gL : (B₀ → ℝ) → ℝ := fun u ↦ F j₀ (fun i ↦ u ⟨i.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, i.2⟩⟩)
    let gR : (Bs → ℝ) → (s → ℝ) := fun u j ↦ F j.1 (fun i ↦ u ⟨i.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [i.2]; exact j.2⟩⟩)
    have hgL : Measurable gL :=
      (hF j₀).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have hgR : Measurable gR :=
      Measurable.of_eval fun j ↦ (hF j.1).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have hind' := hind.comp hgL hgR
    have hmeasA : MeasurableSet (sets j₀) := hsets j₀ (Finset.mem_insert_self j₀ s)
    have hmeasB : MeasurableSet (Set.univ.pi (fun j : s ↦ sets j.1)) :=
      MeasurableSet.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2)
    have hmul := hind'.measure_inter_preimage_eq_mul (sets j₀)
      (Set.univ.pi (fun j : s ↦ sets j.1)) hmeasA hmeasB
    have hpreR : (gR ∘ fun ω (i : Bs) ↦ r i.1 ω) ⁻¹' Set.univ.pi (fun j : s ↦ sets j.1) =
        ⋂ j ∈ s, (fun ω ↦ F j (fun i ↦ r i.1 ω)) ⁻¹' sets j := by
      ext ω
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ_pi, Set.mem_iInter,
        Subtype.forall, gR]
    have hpreL : (gL ∘ fun ω (i : B₀) ↦ r i.1 ω) ⁻¹' sets j₀ =
        (fun ω ↦ F j₀ (fun i ↦ r i.1 ω)) ⁻¹' sets j₀ := rfl
    rw [hpreL, hpreR] at hmul
    rw [hmul, ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]

private lemma hasLaw_r_of_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    {g : Ω → Fin m} {r : Ω → ℝ}
    (hlaw : HasLaw (fun ω ↦ (g ω, r ω))
      ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure w)) P) :
    HasLaw r (expMeasure w) P := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hprob_e : IsProbabilityMeasure (expMeasure w) := isProbabilityMeasure_expMeasure hw
  have hprob_u : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m))) := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  refine ⟨measurable_snd.comp_aemeasurable hlaw.aemeasurable, ?_⟩
  change Measure.map (Prod.snd ∘ fun ω ↦ (g ω, r ω)) P = expMeasure w
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlaw.aemeasurable,
    hlaw.map_eq, Measure.map_snd_prod, measure_univ, one_smul]

/-- For $m \ge 2$ registers, the reciprocal change probability $1 / q_R^{(k)}$ is integrable
at every time step $k \le t$ (ensuring finite variance in Theorem 4). -/
theorem integrable_inv_qsketchDynChangeProb [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m)
    (stream : ℕ → α) {w : α → ℝ} (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t k : ℕ} (hk : k ≤ t) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P) :
    Integrable (fun ω ↦
      (qsketchDynChangeProb m w₀
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k))⁻¹) P := by
  have hm_pos : 0 < m := by omega
  have hmeas_all : ∀ x ∈ distinctElements stream t, AEMeasurable (fun ω ↦ (g x ω, r x ω)) P :=
    fun x hx ↦ (hlaw x hx).aemeasurable
  have hZ_meas : AEMeasurable
      (fun ω ↦ qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k) P :=
    measurable_fst.comp_aemeasurable (aemeasurable_qsketchDynState stream w rMin hk hmeas_all)
  have hf_meas : AEStronglyMeasurable (fun ω ↦
      (qsketchDynChangeProb m w₀
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k))⁻¹) P :=
    ((measurable_of_countable (fun R : Fin m → ℤ ↦
      (qsketchDynChangeProb m w₀ R)⁻¹)).comp_aemeasurable hZ_meas).aestronglyMeasurable
  let D := distinctElements stream k
  by_cases hD : D.Nonempty
  · let W : ℝ := ∑ x ∈ D, w x
    have hD_sub : D ⊆ distinctElements stream t := distinctElements_mono stream hk
    have hwD : ∀ x ∈ D, 0 < w x := fun x hx ↦ hw x (hD_sub hx)
    have hW_pos : 0 < W := Finset.sum_pos hwD hD
    let c₀ : ℝ := (2 : ℝ) ^ (-(rMin + 1))
    have hc₀_pos : 0 < c₀ := zpow_pos (by norm_num) _
    have h1mc₀_pos : 0 < 1 - Real.exp (-w₀ * c₀) := by
      have : Real.exp (-w₀ * c₀) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    -- For each assignment φ : D → Fin m, build a globally integrable nonnegative dominator G φ
    have hdom_each : ∀ φ : D → Fin m,
        ∃ G : Ω → ℝ, Integrable G P ∧ (∀ ω, 0 ≤ G ω) ∧
          ∀ᵐ ω ∂P, (∀ x : D, g x.1 ω = φ x) →
            (qsketchDynChangeProb m w₀
              (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k))⁻¹ ≤ G ω := by
      intro φ
      by_cases hsurj : Function.Surjective φ
      · -- Surjective case: every register j has a nonempty fiber S_sub j
        have hS_ne : ∀ j : Fin m, (Finset.univ.filter (fun x : D ↦ φ x = j)).Nonempty := by
          intro j
          obtain ⟨x, hx⟩ := hsurj j
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        let S_sub : Fin m → Finset D := fun j ↦ Finset.univ.filter (fun x : D ↦ φ x = j)
        let Wj : Fin m → ℝ := fun j ↦ ∑ x ∈ S_sub j, w x.1
        have hWj_pos : ∀ j : Fin m, 0 < Wj j := fun j ↦
          Finset.sum_pos (fun x _ ↦ hwD x.1 x.2) (hS_ne j)
        have hWj_le : ∀ j : Fin m, Wj j ≤ W := by
          intro j
          have hsumD : W = ∑ x : D, w x.1 := (Finset.sum_attach D w).symm
          rw [hsumD]
          exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ (hwD x.1 x.2).le
        let X : Fin m → Ω → ℝ := fun j ω ↦ (S_sub j).inf' (hS_ne j) (fun x ↦ r x.1 ω)
        let Y : Fin m → Ω → ℝ := fun j ω ↦ (Wj j / W) * X j ω
        have hr_indep : iIndepFun (fun (x : D) ω ↦ r x.1 ω) P := by
          have hsub_ind : iIndepFun (fun (x : D) ω ↦ (g x.1 ω, r x.1 ω)) P :=
            iIndepFun.precomp
              (g := fun x : D ↦ (⟨x.1, hD_sub x.2⟩ : distinctElements stream t))
              (fun _ _ hab ↦ Subtype.ext
                (congrArg (Subtype.val : distinctElements stream t → α) hab))
              hindep
          exact hsub_ind.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
        have hr_law : ∀ x : D, HasLaw (r x.1) (expMeasure (w x.1)) P := fun x ↦
          hasLaw_r_of_pair hm_pos (hwD x.1 x.2) (hlaw x.1 (hD_sub x.2))
        have hX_law : ∀ j : Fin m, HasLaw (X j) (expMeasure (Wj j)) P := fun j ↦
          hasLaw_inf'_expMeasure_of_iIndepFun hr_indep (hS_ne j) (fun x _ ↦ hwD x.1 x.2)
            (fun x _ ↦ hr_law x)
        have hX_indep : iIndepFun X P := by
          let F : ∀ j : Fin m, ({x : D // φ x = j} → ℝ) → ℝ := fun j u ↦
            (Finset.univ : Finset {x : D // φ x = j}).inf'
              (Finset.univ_nonempty_iff.mpr (let ⟨x, hx⟩ := hsurj j; ⟨⟨x, hx⟩⟩)) u
          have hF_meas : ∀ j : Fin m, Measurable (F j) := by
            intro j
            have hne_u : (Finset.univ : Finset {x : D // φ x = j}).Nonempty :=
              Finset.univ_nonempty_iff.mpr (let ⟨x, hx⟩ := hsurj j; ⟨⟨x, hx⟩⟩)
            have haux : ∀ (u : Finset {x : D // φ x = j}) (hu : u.Nonempty),
                Measurable (fun f : {x : D // φ x = j} → ℝ ↦ u.inf' hu f) := by
              intro u hu
              induction hu using Finset.Nonempty.cons_induction with
              | singleton a => simpa using measurable_pi_apply a
              | cons a s has hs ih =>
                have heq : (fun f : {x : D // φ x = j} → ℝ ↦
                    (Finset.cons a s has).inf' (Finset.cons_nonempty has) f) =
                    fun f ↦ min (f a) (s.inf' hs f) := by
                  ext f; exact Finset.inf'_cons (f := f) hs
                rw [heq]; exact (measurable_pi_apply a).min ih
            exact haux Finset.univ hne_u
          have hpart := iIndepFun_of_partition hr_indep (fun x ↦ (hr_law x).aemeasurable) φ F
            hF_meas
          have hX_eq : (fun j ω ↦ F j (fun x ↦ r x.1.1 ω)) = X := by
            funext j ω
            apply le_antisymm
            · exact Finset.le_inf' (hS_ne j) _ fun x hx ↦
                Finset.inf'_le (fun y : {x : D // φ x = j} ↦ r y.1.1 ω)
                  (Finset.mem_univ ⟨x, (Finset.mem_filter.mp hx).2⟩)
            · exact Finset.le_inf' _ _ fun y _ ↦
                Finset.inf'_le (fun x : D ↦ r x.1 ω)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
          rwa [hX_eq] at hpart
        have hY_indep : iIndepFun Y P :=
          hX_indep.comp (fun j x ↦ (Wj j / W) * x) (fun _ ↦ measurable_const.mul measurable_id)
        have hY_law : ∀ j : Fin m, HasLaw (Y j) (expMeasure W) P := by
          intro j
          have hc : 0 < Wj j / W := div_pos (hWj_pos j) hW_pos
          have hlaw_j := hX_law j
          have hmul_meas : Measurable (fun x : ℝ ↦ (Wj j / W) * x) :=
            measurable_const.mul measurable_id
          refine ⟨hmul_meas.comp_aemeasurable hlaw_j.aemeasurable, ?_⟩
          change Measure.map ((fun x ↦ (Wj j / W) * x) ∘ X j) P = expMeasure W
          rw [← AEMeasurable.map_map_of_aemeasurable hmul_meas.aemeasurable hlaw_j.aemeasurable,
            hlaw_j.map_eq, TauCeti.Probability.expMeasure_map_const_mul hc]
          congr 1
          field_simp [(hWj_pos j).ne', hW_pos.ne']
        have hY_sum_law : HasLaw (fun ω ↦ ∑ j : Fin m, Y j ω) (gammaMeasure m W) P := by
          have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
          have hlaw_g : ∀ j ∈ (Finset.univ : Finset (Fin m)), HasLaw (Y j) (gammaMeasure 1 W) P :=
            fun j _ ↦ by simpa only [expMeasure_eq_gammaMeasure_one] using hY_law j
          have hsum := hY_indep.hasLaw_sum_gammaMeasure (s := (Finset.univ : Finset (Fin m)))
            hW_pos Finset.univ_nonempty (fun _ _ ↦ zero_lt_one) hlaw_g
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one] using hsum
        have hY_inv_law : HasLaw (fun ω ↦ (∑ j : Fin m, Y j ω)⁻¹)
            (TauCeti.Probability.inverseGammaMeasure m W) P := by
          refine ⟨measurable_inv.comp_aemeasurable hY_sum_law.aemeasurable, ?_⟩
          change Measure.map (Inv.inv ∘ fun ω ↦ ∑ j : Fin m, Y j ω) P = _
          rw [← AEMeasurable.map_map_of_aemeasurable measurable_inv.aemeasurable
            hY_sum_law.aemeasurable, hY_sum_law.map_eq,
            TauCeti.Probability.inverseGammaMeasure_of_pos (Nat.cast_pos.mpr hm_pos) hW_pos]
        have hY_inv_int : Integrable (fun ω ↦ |(∑ j : Fin m, Y j ω)⁻¹|) P := by
          have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
          have hid : Integrable id (TauCeti.Probability.inverseGammaMeasure m W) :=
            (TauCeti.Probability.integrable_id_inverseGammaMeasure_iff
              (Nat.cast_pos.mpr hm_pos) hW_pos).mpr hm1
          rw [← hY_inv_law.map_eq] at hid
          exact ((integrable_map_measure hid.aestronglyMeasurable hY_inv_law.aemeasurable).mp
            hid).abs
        let K : ℝ := (m : ℝ) * c₀ / (1 - Real.exp (-w₀ * c₀))
        have hK_pos : 0 < K := div_pos (mul_pos (Nat.cast_pos.mpr hm_pos) hc₀_pos) h1mc₀_pos
        refine ⟨fun ω ↦ K * (c₀⁻¹ + 2 * |(∑ j : Fin m, Y j ω)⁻¹|),
          ((integrable_const c₀⁻¹).add (hY_inv_int.const_mul 2)).const_mul K,
          fun ω ↦ mul_nonneg hK_pos.le (add_nonneg (inv_nonneg.mpr hc₀_pos.le)
            (mul_nonneg zero_le_two (abs_nonneg _))), ?_⟩
        have hae_pos : ∀ᵐ ω ∂P, ∀ x : D, 0 < r x.1 ω :=
          ae_all_iff.mpr fun x ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hr_law x)
        filter_upwards [hae_pos] with ω hpos hω
        have hX_pos : ∀ j : Fin m, 0 < X j ω := fun j ↦
          (Finset.lt_inf'_iff (hS_ne j)).mpr fun x _ ↦ hpos x
        have hY_pos : ∀ j : Fin m, 0 < Y j ω := fun j ↦
          mul_pos (div_pos (hWj_pos j) hW_pos) (hX_pos j)
        have hY_le_X : ∀ j : Fin m, Y j ω ≤ X j ω := fun j ↦ by
          have hdiv : Wj j / W ≤ 1 := (div_le_one hW_pos).mpr (hWj_le j)
          calc Y j ω = (Wj j / W) * X j ω := rfl
            _ ≤ 1 * X j ω := mul_le_mul_of_nonneg_right hdiv (hX_pos j).le
            _ = X j ω := one_mul _
        have hterm_lb : ∀ j : Fin m,
            (1 - Real.exp (-w₀ * c₀)) / c₀ * min c₀ (X j ω / 2) ≤
              1 - Real.exp (-w₀ * (2 : ℝ) ^
                (-(qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k j + 1))) := by
          intro j
          have hRj : qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k j =
              max rMin (quantize (X j ω)) := by
            rw [qsketchDynReg_eq_max_sup']
            let Sj := D.filter (fun x ↦ g x ω = j)
            have hSj_eq : Sj = (S_sub j).image Subtype.val := by
              ext x
              simp only [Sj, S_sub, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
                Subtype.exists]
              constructor
              · rintro ⟨hxD, hxg⟩
                exact ⟨x, hxD, (hω ⟨x, hxD⟩).symm.trans hxg, rfl⟩
              · rintro ⟨y, hyD, hyφ, rfl⟩
                exact ⟨hyD, (hω ⟨y, hyD⟩).trans hyφ⟩
            have hSj_ne : Sj.Nonempty := by
              rw [hSj_eq]
              exact (hS_ne j).image Subtype.val
            rw [dite_eq_left hSj_ne]
            congr 1
            have hinf_eq : Sj.inf' hSj_ne (fun x ↦ r x ω) = X j ω := by
              apply le_antisymm
              · refine Finset.le_inf' (hS_ne j) _ fun x hx ↦ ?_
                have hxSj : x.1 ∈ Sj := by
                  rw [hSj_eq]; exact Finset.mem_image_of_mem Subtype.val hx
                exact Finset.inf'_le (fun y ↦ r y ω) hxSj
              · refine Finset.le_inf' hSj_ne _ fun y hy ↦ ?_
                rw [hSj_eq] at hy
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
                exact Finset.inf'_le (fun z : D ↦ r z.1 ω) hx
            rw [← hinf_eq, quantize_inf' Sj hSj_ne (fun x ↦ r x ω) fun y hy ↦
              hpos ⟨y, (Finset.mem_filter.mp hy).1⟩]
          have hpow_ge : min c₀ (X j ω / 2) ≤
              (2 : ℝ) ^
                (-(qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k j + 1)) := by
            rw [hRj]
            by_cases hcmp : rMin ≤ quantize (X j ω)
            · rw [max_eq_right hcmp]
              exact (min_le_right _ _).trans (half_le_zpow_neg_quantize_add_one (hX_pos j))
            · rw [max_eq_left (le_of_not_ge hcmp)]
              exact min_le_left _ _
          have hu0 : 0 ≤ w₀ * min c₀ (X j ω / 2) :=
            mul_nonneg hw₀.le (le_min hc₀_pos.le (by linarith [hX_pos j]))
          have hua : w₀ * min c₀ (X j ω / 2) ≤ w₀ * c₀ :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hw₀.le
          have hlin := one_sub_exp_neg_ge_linear (mul_pos hw₀ hc₀_pos) hu0 hua
          have hmono_exp : 1 - Real.exp (-(w₀ * min c₀ (X j ω / 2))) ≤
              1 - Real.exp (-w₀ * (2 : ℝ) ^
                (-(qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k j + 1))) := by
            have : Real.exp (-w₀ * (2 : ℝ) ^
                (-(qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k j + 1))) ≤
                Real.exp (-(w₀ * min c₀ (X j ω / 2))) := by
              rw [Real.exp_le_exp]; nlinarith
            linarith
          have hcoeff : (1 - Real.exp (-(w₀ * c₀))) / (w₀ * c₀) * (w₀ * min c₀ (X j ω / 2)) =
              (1 - Real.exp (-w₀ * c₀)) / c₀ * min c₀ (X j ω / 2) := by
            have hneg : -(w₀ * c₀) = -w₀ * c₀ := by ring
            rw [hneg]
            field_simp [hw₀.ne', hc₀_pos.ne']
          rw [← hcoeff]
          exact hlin.trans hmono_exp
        have hq_lb : K⁻¹ * (∑ j : Fin m, min c₀ (X j ω / 2)) ≤
            qsketchDynChangeProb m w₀
              (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k) := by
          rw [qsketchDynChangeProb_eq_avg hm_pos]
          have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm_lb j
          rw [← Finset.mul_sum] at hsum
          have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg m)
          have hK_inv : K⁻¹ * (∑ j : Fin m, min c₀ (X j ω / 2)) =
              (1 - Real.exp (-w₀ * c₀)) / c₀ * (∑ j : Fin m, min c₀ (X j ω / 2)) / (m : ℝ) := by
            dsimp only [K]
            field_simp [hc₀_pos.ne', h1mc₀_pos.ne', (Nat.cast_pos.mpr hm_pos).ne']
          rwa [hK_inv]
        have hmin_sum_pos : 0 < ∑ j : Fin m, min c₀ (X j ω / 2) := by
          have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
          exact Finset.sum_pos (fun j _ ↦ lt_min hc₀_pos (half_pos (hX_pos j))) Finset.univ_nonempty
        have hinv_le : (qsketchDynChangeProb m w₀
            (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k))⁻¹ ≤
            K * (∑ j : Fin m, min c₀ (X j ω / 2))⁻¹ := by
          have h1 := inv_anti₀ (mul_pos (inv_pos.mpr hK_pos) hmin_sum_pos) hq_lb
          rwa [mul_inv, inv_inv] at h1
        have hsum_Y_pos : 0 < ∑ j : Fin m, Y j ω := by
          have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
          exact Finset.sum_pos (fun j _ ↦ hY_pos j) Finset.univ_nonempty
        have hrec_le : (∑ j : Fin m, min c₀ (X j ω / 2))⁻¹ ≤
            c₀⁻¹ + 2 * |(∑ j : Fin m, Y j ω)⁻¹| := by
          rw [abs_of_pos (inv_pos.mpr hsum_Y_pos)]
          by_cases hbig : ∃ j₀ : Fin m, c₀ ≤ X j₀ ω / 2
          · obtain ⟨j₀, hj₀⟩ := hbig
            have hge_c₀ : c₀ ≤ ∑ j : Fin m, min c₀ (X j ω / 2) := by
              have h1 := Finset.single_le_sum (s := (Finset.univ : Finset (Fin m)))
                (f := fun j ↦ min c₀ (X j ω / 2))
                (fun j _ ↦ le_min hc₀_pos.le (half_pos (hX_pos j)).le) (Finset.mem_univ j₀)
              rw [min_eq_left hj₀] at h1
              exact h1
            exact (inv_anti₀ hc₀_pos hge_c₀).trans (le_add_of_nonneg_right
              (mul_nonneg zero_le_two (inv_pos.mpr hsum_Y_pos).le))
          · push Not at hbig
            have heq_min : ∑ j : Fin m, min c₀ (X j ω / 2) = (∑ j : Fin m, X j ω) / 2 := by
              rw [Finset.sum_congr rfl fun j _ ↦ min_eq_right (hbig j).le, ← Finset.sum_div]
            have hge_Y : (∑ j : Fin m, Y j ω) / 2 ≤ ∑ j : Fin m, min c₀ (X j ω / 2) := by
              rw [heq_min]
              exact div_le_div_of_nonneg_right
                (Finset.sum_le_sum fun j _ ↦ hY_le_X j) zero_le_two
            have hinv := inv_anti₀ (half_pos hsum_Y_pos) hge_Y
            have h2inv : ((∑ j : Fin m, Y j ω) / 2)⁻¹ = 2 * (∑ j : Fin m, Y j ω)⁻¹ := by
              rw [inv_div, div_eq_mul_inv]
            rw [h2inv] at hinv
            exact hinv.trans (le_add_of_nonneg_left (inv_pos.mpr hc₀_pos).le)
        exact hinv_le.trans (mul_le_mul_of_nonneg_left hrec_le hK_pos.le)
      · -- Non-surjective case: some register j₀ stays at rMin
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, ∀ x : D, φ x ≠ j₀ := by
          by_contra hall
          push Not at hall
          exact hsurj hall
        refine ⟨fun _ ↦ (m : ℝ) / (1 - Real.exp (-w₀ * c₀)), integrable_const _,
          fun _ ↦ div_nonneg (Nat.cast_nonneg m) h1mc₀_pos.le,
          Filter.Eventually.of_forall fun ω hω ↦ ?_⟩
        have hRj₀ : qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k j₀ = rMin := by
          rw [qsketchDynReg_eq_max_sup']
          have hempty : ¬ ((distinctElements stream k).filter (fun x ↦ g x ω = j₀)).Nonempty := by
            rintro ⟨x, hx⟩
            simp only [Finset.mem_filter] at hx
            exact hj₀ ⟨x, hx.1⟩ ((hω ⟨x, hx.1⟩).symm.trans hx.2)
          rw [dite_eq_right hempty]
        have hq_ge : (1 - Real.exp (-w₀ * c₀)) / (m : ℝ) ≤
            qsketchDynChangeProb m w₀
              (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k) := by
          rw [qsketchDynChangeProb_eq_avg hm_pos]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
          have hterm_ge := Finset.single_le_sum (s := (Finset.univ : Finset (Fin m)))
            (f := fun j ↦ 1 - Real.exp (-w₀ * (2 : ℝ) ^
              (-(qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k j + 1))))
            (fun j _ ↦ by
              let e : ℤ := -(qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k j + 1)
              have h2 : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
              have : Real.exp (-w₀ * (2 : ℝ) ^ e) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
              linarith)
            (Finset.mem_univ j₀)
          simpa only [hRj₀, c₀] using hterm_ge
        have hinv_le := inv_anti₀ (div_pos h1mc₀_pos (Nat.cast_pos.mpr hm_pos)) hq_ge
        simpa only [inv_div] using hinv_le
    classical
    choose G hG_int hG_nn hG_bound using hdom_each
    have hsum_int : Integrable (fun ω ↦ ∑ φ : D → Fin m, G φ ω) P :=
      integrable_finsetSum _ fun φ _ ↦ hG_int φ
    refine hsum_int.mono' hf_meas ?_
    have hae_all : ∀ᵐ ω ∂P, ∀ φ : D → Fin m, (∀ x : D, g x.1 ω = φ x) →
        (qsketchDynChangeProb m w₀
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k))⁻¹ ≤ G φ ω :=
      ae_all_iff.mpr hG_bound
    filter_upwards [hae_all] with ω hω
    have hq_pos : 0 < qsketchDynChangeProb m w₀
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k) :=
      qsketchDynChangeProb_pos hm_pos hw₀ _
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
    let φ₀ : D → Fin m := fun x ↦ g x.1 ω
    exact (hω φ₀ fun _ ↦ rfl).trans
      (Finset.single_le_sum (fun φ _ ↦ hG_nn φ ω) (Finset.mem_univ φ₀))
  · -- Empty distinct set (k = 0): register array is constant `fun _ ↦ rMin`
    have hconst : (fun ω ↦ (qsketchDynChangeProb m w₀
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) k))⁻¹) =
        fun _ ↦ (qsketchDynChangeProb m w₀ (fun _ ↦ rMin))⁻¹ := by
      ext ω
      congr 2
      ext j
      rw [qsketchDynReg_eq_max_sup']
      have hempty : ¬ (D.filter (fun x ↦ g x ω = j)).Nonempty := by
        rintro ⟨x, hx⟩
        exact hD ⟨x, (Finset.mem_filter.mp hx).1⟩
      rw [dite_eq_right hempty]
    rw [hconst]
    exact integrable_const _

/-- For $m \ge 2$, the variance integrand $(1 - q_R^{(i)}) / q_R^{(i)}$ is integrable for every
`i < t`. -/
theorem integrable_one_sub_div_qsketchDynChangeProb [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m)
    (stream : ℕ → α) {w : α → ℝ} (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t i : ℕ} (hi : i < t)
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P) :
    Integrable (fun ω ↦
      (1 - qsketchDynChangeProb m (w (stream i))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
        qsketchDynChangeProb m (w (stream i))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) P := by
  have hm_pos : 0 < m := by omega
  have hwi : 0 < w (stream i) := hw (stream i) (mem_distinctElements.mpr ⟨i, hi, rfl⟩)
  have hinv := integrable_inv_qsketchDynChangeProb hm stream rMin hi.le hwi hw hindep hlaw
  have heq : (fun ω ↦ (1 - qsketchDynChangeProb m (w (stream i))
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
      qsketchDynChangeProb m (w (stream i))
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) =
      fun ω ↦ (qsketchDynChangeProb m (w (stream i))
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i))⁻¹ - 1 := by
    ext ω
    have hq := qsketchDynChangeProb_pos hm_pos hwi
      (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)
    field_simp [hq.ne']
  rw [heq]
  exact hinv.sub (integrable_const 1)

private lemma one_sub_div_qsketchDynChangeProb_pos {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (R : Fin m → ℤ) :
    0 < (1 - qsketchDynChangeProb m w R) / qsketchDynChangeProb m w R := by
  have hq := qsketchDynChangeProb_pos hm hw R
  have hq1 := qsketchDynChangeProb_lt_one hm w R
  exact div_pos (by linarith) hq

private lemma one_sub_div_qsketchDynChangeProb_nonneg {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (R : Fin m → ℤ) :
    0 ≤ (1 - qsketchDynChangeProb m w R) / qsketchDynChangeProb m w R :=
  (one_sub_div_qsketchDynChangeProb_pos hm hw R).le

private lemma integral_w_div_qsketchDynChangeProb_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    {R : Ω → Fin m → ℤ}
    (hint : Integrable (fun ω ↦ (qsketchDynChangeProb m w (R ω))⁻¹) P) :
    ∫ ω, w / qsketchDynChangeProb m w (R ω) ∂P - w =
      w * ∫ ω, (1 - qsketchDynChangeProb m w (R ω)) / qsketchDynChangeProb m w (R ω) ∂P := by
  have hfun1 : (fun ω ↦ w / qsketchDynChangeProb m w (R ω)) =
      fun ω ↦ w * (qsketchDynChangeProb m w (R ω))⁻¹ := by
    ext ω; rw [div_eq_mul_inv]
  have hfun2 : (fun ω ↦ (1 - qsketchDynChangeProb m w (R ω)) / qsketchDynChangeProb m w (R ω)) =
      fun ω ↦ (qsketchDynChangeProb m w (R ω))⁻¹ - 1 := by
    ext ω
    have hq := qsketchDynChangeProb_pos hm hw (R ω)
    field_simp [hq.ne']
  rw [hfun1, hfun2, integral_const_mul, integral_sub hint (integrable_const 1),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- For $m \ge 2$ registers, QSketch-Dyn's online estimator $\hat{C}^{(t)}_\Pi$ is genuinely
square-integrable (`MemLp _ 2 P`). -/
theorem memLp_two_qsketchDynEst [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m)
    (stream : ℕ → α) {w : α → ℝ} (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t : ℕ}
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P) :
    MemLp (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) t) 2 P := by
  have hm_pos : 0 < m := by omega
  have hint := integrable_qsketchDynEst hm_pos stream rMin hw hindep hlaw
  rw [← evariance_lt_top_iff_memLp hint.aestronglyMeasurable,
    theorem4_evariance hm_pos stream rMin hw hindep hlaw]
  refine ENNReal.sum_lt_top.mpr fun i hi ↦ ?_
  have hi_lt : i < t := (mem_firstTimestamps.mp hi).1
  have hwi : 0 < w (stream i) := hw (stream i) (mem_distinctElements.mpr ⟨i, hi_lt, rfl⟩)
  have hint_i := integrable_one_sub_div_qsketchDynChangeProb hm stream rMin hi_lt hw hindep hlaw
  rw [← ofReal_integral_eq_lintegral_ofReal hint_i
    (Filter.Eventually.of_forall fun ω ↦ one_sub_div_qsketchDynChangeProb_nonneg hm_pos hwi _)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Theorem 4, Part 2** (`\label{theorem4}`, §4.3 & Appendix A.3):
For $m \ge 2$ registers, the variance of QSketch-Dyn's online estimator is finite and equals
$\mathrm{Var}[\hat{C}^{(t)}_\Pi] = \sum_{i \in T_s^{(t)}} (w^{(i)})^2
\mathbb{E}\left[\frac{1 - q_R^{(i)}}{q_R^{(i)}}\right]$. -/
theorem theorem4_variance [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m)
    (stream : ℕ → α) {w : α → ℝ} (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t : ℕ}
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P) :
    variance (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) t) P =
      ∑ i ∈ firstTimestamps stream t, (w (stream i)) ^ 2 *
        ∫ ω, (1 - qsketchDynChangeProb m (w (stream i))
            (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
          qsketchDynChangeProb m (w (stream i))
            (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P := by
  have hm_pos : 0 < m := by omega
  rw [variance, theorem4_evariance hm_pos stream rMin hw hindep hlaw]
  have hterm : ∀ i ∈ firstTimestamps stream t,
      ENNReal.ofReal ((w (stream i)) ^ 2) *
        ∫⁻ ω, ENNReal.ofReal ((1 - qsketchDynChangeProb m (w (stream i))
            (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
          qsketchDynChangeProb m (w (stream i))
            (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) ∂P =
      ENNReal.ofReal ((w (stream i)) ^ 2 *
        ∫ ω, (1 - qsketchDynChangeProb m (w (stream i))
            (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
          qsketchDynChangeProb m (w (stream i))
            (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P) := by
    intro i hi
    have hi_lt : i < t := (mem_firstTimestamps.mp hi).1
    have hwi : 0 < w (stream i) := hw (stream i) (mem_distinctElements.mpr ⟨i, hi_lt, rfl⟩)
    have hint_i := integrable_one_sub_div_qsketchDynChangeProb hm stream rMin hi_lt hw hindep hlaw
    rw [← ofReal_integral_eq_lintegral_ofReal hint_i
        (Filter.Eventually.of_forall fun ω ↦ one_sub_div_qsketchDynChangeProb_nonneg hm_pos hwi _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hterm_nn : ∀ i ∈ firstTimestamps stream t, 0 ≤ (w (stream i)) ^ 2 *
      ∫ ω, (1 - qsketchDynChangeProb m (w (stream i))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
        qsketchDynChangeProb m (w (stream i))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P := by
    intro i hi
    have hi_lt : i < t := (mem_firstTimestamps.mp hi).1
    have hwi : 0 < w (stream i) := hw (stream i) (mem_distinctElements.mpr ⟨i, hi_lt, rfl⟩)
    exact mul_nonneg (sq_nonneg _)
      (integral_nonneg fun ω ↦ one_sub_div_qsketchDynChangeProb_nonneg hm_pos hwi _)
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hterm_nn,
    ENNReal.toReal_ofReal (Finset.sum_nonneg hterm_nn)]

/-- Appendix A.3 variance upper bound:
$\mathrm{Var}[\hat{C}^{(t)}_\Pi] \le w_{\max}^{(t)} \sum_{i \in T_s^{(t)}}
\mathbb{E}[w^{(i)} / q_R^{(i)}] - w_{\max}^{(t)} C^{(t)}_\Pi$. -/
theorem qsketchDyn_variance_le_bound [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m)
    (stream : ℕ → α) {w : α → ℝ} (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t : ℕ} (ht : 0 < t)
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P) :
    have hne : (firstTimestamps stream t).Nonempty :=
      ⟨0, mem_firstTimestamps.mpr ⟨ht, by simp⟩⟩
    let wMax := (firstTimestamps stream t).sup' hne (fun i ↦ w (stream i))
    variance (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) t) P ≤
      wMax * (∑ i ∈ firstTimestamps stream t,
        ∫ ω, w (stream i) / qsketchDynChangeProb m (w (stream i))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P) -
      wMax * weightedCardinality stream w t := by
  have hm_pos : 0 < m := by omega
  dsimp only
  have hne : (firstTimestamps stream t).Nonempty := ⟨0, mem_firstTimestamps.mpr ⟨ht, by simp⟩⟩
  let wMax := (firstTimestamps stream t).sup' hne (fun i ↦ w (stream i))
  rw [theorem4_variance hm stream rMin hw hindep hlaw,
    weightedCardinality_eq_sum_firstTimestamps, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_lt : i < t := (mem_firstTimestamps.mp hi).1
  have hwi : 0 < w (stream i) := hw (stream i) (mem_distinctElements.mpr ⟨i, hi_lt, rfl⟩)
  have hwi_le : w (stream i) ≤ wMax := Finset.le_sup' (fun j ↦ w (stream j)) hi
  have hint_inv := integrable_inv_qsketchDynChangeProb hm stream rMin hi_lt.le hwi hw hindep hlaw
  rw [integral_w_div_qsketchDynChangeProb_sub hm_pos hwi hint_inv]
  have hint_nn : 0 ≤ ∫ ω, (1 - qsketchDynChangeProb m (w (stream i))
      (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
      qsketchDynChangeProb m (w (stream i))
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P :=
    integral_nonneg fun ω ↦ one_sub_div_qsketchDynChangeProb_nonneg hm_pos hwi _
  have hsq_le : (w (stream i)) ^ 2 ≤ wMax * w (stream i) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hwi_le hwi.le
  calc (w (stream i)) ^ 2 * ∫ ω, _ ∂P
      ≤ (wMax * w (stream i)) * ∫ ω, _ ∂P := mul_le_mul_of_nonneg_right hsq_le hint_nn
    _ = wMax * (w (stream i) * ∫ ω, _ ∂P) := mul_assoc _ _ _

/-- Strict Appendix A.3 inequality when weights are not all equal:
if some `i ∈ T_s^{(t)}` has `w^{(i)} < w_{\max}^{(t)}`, then the variance bound is strict. -/
theorem qsketchDyn_variance_lt_bound [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m)
    (stream : ℕ → α) {w : α → ℝ} (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t : ℕ} (ht : 0 < t)
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P)
    (hstrict : ∃ i ∈ firstTimestamps stream t,
      w (stream i) < (firstTimestamps stream t).sup'
        ⟨0, mem_firstTimestamps.mpr ⟨ht, by simp⟩⟩ (fun j ↦ w (stream j))) :
    have hne : (firstTimestamps stream t).Nonempty :=
      ⟨0, mem_firstTimestamps.mpr ⟨ht, by simp⟩⟩
    let wMax := (firstTimestamps stream t).sup' hne (fun i ↦ w (stream i))
    variance (fun ω ↦ qsketchDynEst stream w rMin (fun x ↦ g x ω) (fun x ↦ r x ω) t) P <
      wMax * (∑ i ∈ firstTimestamps stream t,
        ∫ ω, w (stream i) / qsketchDynChangeProb m (w (stream i))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P) -
      wMax * weightedCardinality stream w t := by
  have hm_pos : 0 < m := by omega
  dsimp only
  have hne : (firstTimestamps stream t).Nonempty := ⟨0, mem_firstTimestamps.mpr ⟨ht, by simp⟩⟩
  let wMax := (firstTimestamps stream t).sup' hne (fun i ↦ w (stream i))
  rw [theorem4_variance hm stream rMin hw hindep hlaw,
    weightedCardinality_eq_sum_firstTimestamps, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  have hrew : ∀ i ∈ firstTimestamps stream t,
      wMax * (∫ ω, w (stream i) / qsketchDynChangeProb m (w (stream i))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P - w (stream i)) =
      (wMax * w (stream i)) * ∫ ω, (1 - qsketchDynChangeProb m (w (stream i))
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
        qsketchDynChangeProb m (w (stream i))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P := by
    intro i hi
    have hi_lt : i < t := (mem_firstTimestamps.mp hi).1
    have hwi : 0 < w (stream i) := hw (stream i) (mem_distinctElements.mpr ⟨i, hi_lt, rfl⟩)
    have hint_inv := integrable_inv_qsketchDynChangeProb hm stream rMin hi_lt.le hwi hw hindep hlaw
    rw [integral_w_div_qsketchDynChangeProb_sub hm_pos hwi hint_inv, mul_assoc]
  rw [Finset.sum_congr rfl hrew]
  refine Finset.sum_lt_sum ?_ ?_
  · intro i hi
    have hi_lt : i < t := (mem_firstTimestamps.mp hi).1
    have hwi : 0 < w (stream i) := hw (stream i) (mem_distinctElements.mpr ⟨i, hi_lt, rfl⟩)
    have hwi_le : w (stream i) ≤ wMax := Finset.le_sup' (fun j ↦ w (stream j)) hi
    exact mul_le_mul_of_nonneg_right
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hwi_le hwi.le)
      (integral_nonneg fun ω ↦ one_sub_div_qsketchDynChangeProb_nonneg hm_pos hwi _)
  · obtain ⟨i₀, hi₀, hlt⟩ := hstrict
    refine ⟨i₀, hi₀, ?_⟩
    have hi_lt : i₀ < t := (mem_firstTimestamps.mp hi₀).1
    have hwi : 0 < w (stream i₀) := hw (stream i₀) (mem_distinctElements.mpr ⟨i₀, hi_lt, rfl⟩)
    have hint_i := integrable_one_sub_div_qsketchDynChangeProb hm stream rMin hi_lt hw hindep hlaw
    have hint_pos : 0 < ∫ ω, (1 - qsketchDynChangeProb m (w (stream i₀))
        (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i₀)) /
        qsketchDynChangeProb m (w (stream i₀))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i₀) ∂P := by
      have hpos_pt : ∀ ω, 0 < (1 - qsketchDynChangeProb m (w (stream i₀))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i₀)) /
          qsketchDynChangeProb m (w (stream i₀))
            (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i₀) :=
        fun ω ↦ one_sub_div_qsketchDynChangeProb_pos hm_pos hwi _
      have hne_zero : (∫ ω, (1 - qsketchDynChangeProb m (w (stream i₀))
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i₀)) /
          qsketchDynChangeProb m (w (stream i₀))
            (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i₀) ∂P) ≠ 0 := by
        intro h0
        have hae0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hpos_pt ω).le) hint_i).mp h0
        have hae_false : ∀ᵐ ω ∂P, False := hae0.mono fun ω hω ↦ (hpos_pt ω).ne' hω
        rw [ae_iff] at hae_false
        simp at hae_false
      exact lt_of_le_of_ne (integral_nonneg fun ω ↦ (hpos_pt ω).le) hne_zero.symm
    exact mul_lt_mul_of_pos_right (by rw [sq]; exact mul_lt_mul_of_pos_right hlt hwi) hint_pos

/-- Equality holds in the Appendix A.3 variance bound whenever all distinct elements carry the
same positive weight `w₀`. -/
theorem qsketchDyn_variance_eq_bound_of_const_weight [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m)
    (stream : ℕ → α) {w₀ : ℝ} (hw₀ : 0 < w₀) (rMin : ℤ)
    {g : α → Ω → Fin m} {r : α → Ω → ℝ} {t : ℕ} (ht : 0 < t)
    (hindep : iIndepFun (fun (x : distinctElements stream t) ω ↦ (g x.1 ω, r x.1 ω)) P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure w₀)) P) :
    have hne : (firstTimestamps stream t).Nonempty :=
      ⟨0, mem_firstTimestamps.mpr ⟨ht, by simp⟩⟩
    let wMax := (firstTimestamps stream t).sup' hne (fun _ ↦ w₀)
    variance (fun ω ↦ qsketchDynEst stream (fun _ ↦ w₀) rMin
        (fun x ↦ g x ω) (fun x ↦ r x ω) t) P =
      wMax * (∑ i ∈ firstTimestamps stream t,
        ∫ ω, w₀ / qsketchDynChangeProb m w₀
          (qsketchDynReg stream rMin (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P) -
      wMax * weightedCardinality stream (fun _ ↦ w₀) t := by
  have hm_pos : 0 < m := by omega
  have hne : (firstTimestamps stream t).Nonempty := ⟨0, mem_firstTimestamps.mpr ⟨ht, by simp⟩⟩
  have hwMax : (firstTimestamps stream t).sup' hne (fun _ ↦ w₀) = w₀ := Finset.sup'_const hne w₀
  dsimp only
  rw [hwMax, theorem4_variance hm stream rMin (fun _ _ ↦ hw₀) hindep hlaw,
    weightedCardinality_eq_sum_firstTimestamps, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < t := (mem_firstTimestamps.mp hi).1
  have hint_inv := integrable_inv_qsketchDynChangeProb hm stream rMin hi_lt.le hw₀
    (fun _ _ ↦ hw₀) hindep hlaw
  rw [integral_w_div_qsketchDynChangeProb_sub hm_pos hw₀ hint_inv]
  ring

end FiniteVariance

/-! ### Canonical Product Space, $m = 1$ Sharpness Counterexample, and Non-Vacuity Witness -/

section Witnesses

/-- Canonical product probability measure for QSketch-Dyn on a finite set `D` of distinct
stream elements with positive weights `w` and `m` registers. -/
def qsketchDynCanonMeasure {α : Type*} (D : Finset α) (w : α → ℝ) (m : ℕ) :
    Measure (D → Fin m × ℝ) :=
  Measure.pi fun x : D ↦ (uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x.1))

/-- The canonical product measure is a probability measure whenever `m > 0` and all weights in `D`
are positive. -/
theorem isProbabilityMeasure_qsketchDynCanonMeasure {α : Type*} (D : Finset α) {w : α → ℝ}
    {m : ℕ} (hm : 0 < m) (hw : ∀ x ∈ D, 0 < w x) :
    IsProbabilityMeasure (qsketchDynCanonMeasure D w m) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hprob_u : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m))) := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  have hprob_each : ∀ x : D,
      IsProbabilityMeasure ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x.1))) :=
    fun x ↦ by
      have : IsProbabilityMeasure (expMeasure (w x.1)) :=
        isProbabilityMeasure_expMeasure (hw x.1 x.2)
      infer_instance
  unfold qsketchDynCanonMeasure
  infer_instance

/-- Coordinate hash projections on the canonical product space satisfy the mutual independence
and marginal product law hypotheses of Theorem 4. -/
theorem qsketchDynCanon_hypotheses {α : Type*} [DecidableEq α] (D : Finset α) {w : α → ℝ}
    {m : ℕ} (hm : 0 < m) (hw : ∀ x ∈ D, 0 < w x) :
    let P := qsketchDynCanonMeasure D w m
    let g : α → (D → Fin m × ℝ) → Fin m := fun x ω ↦
      if hx : x ∈ D then (ω ⟨x, hx⟩).1 else ⟨0, hm⟩
    let r : α → (D → Fin m × ℝ) → ℝ := fun x ω ↦
      if hx : x ∈ D then (ω ⟨x, hx⟩).2 else 1
    iIndepFun (fun (x : D) ω ↦ (g x.1 ω, r x.1 ω)) P ∧
      ∀ x ∈ D, HasLaw (fun ω ↦ (g x ω, r x ω))
        ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x))) P := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hprob_u : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m))) := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  have hprob_each : ∀ x : D,
      IsProbabilityMeasure ((uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x.1))) :=
    fun x ↦ by
      have : IsProbabilityMeasure (expMeasure (w x.1)) :=
        isProbabilityMeasure_expMeasure (hw x.1 x.2)
      infer_instance
  dsimp only
  have hfun : ∀ x : D, (fun ω : D → Fin m × ℝ ↦
      (if hx : x.1 ∈ D then (ω ⟨x.1, hx⟩).1 else ⟨0, hm⟩,
        if hx : x.1 ∈ D then (ω ⟨x.1, hx⟩).2 else 1)) = fun ω ↦ ω x := by
    intro x; ext ω <;> simp [x.2]
  constructor
  · have hpi := iIndepFun_pi (μ := fun x : D ↦
        (uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w x.1)))
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    rw [qsketchDynCanonMeasure]
    convert hpi using 1
    funext x ω
    exact congrFun (hfun x) ω
  · intro x hx
    have heq : (fun ω : D → Fin m × ℝ ↦
        (if hx' : x ∈ D then (ω ⟨x, hx'⟩).1 else ⟨0, hm⟩,
          if hx' : x ∈ D then (ω ⟨x, hx'⟩).2 else 1)) = fun ω ↦ ω ⟨x, hx⟩ := by
      ext ω <;> simp [hx]
    rw [heq]
    refine ⟨(measurable_pi_apply (⟨x, hx⟩ : D)).aemeasurable, ?_⟩
    exact (measurePreserving_eval (fun y : D ↦
      (uniformOn (Set.univ : Set (Fin m))).prod (expMeasure (w y.1))) (⟨x, hx⟩ : D)).map_eq

/-- **Sharpness of $m \ge 2$ in Theorem 4**: for $m = 1$ register and a two-element stream of
distinct unit-weight elements, the second-step variance integrand has infinite Lebesgue integral
and `evariance = ⊤` (`¬ MemLp _ 2`), so the real-valued variance equality of Theorem 4 fails at
$m = 1$. -/
theorem qsketchDyn_m_one_sharpness :
    let stream : ℕ → Fin 2 := fun n ↦ if n = 0 then 0 else 1
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let D := distinctElements stream 2
    let P := qsketchDynCanonMeasure D w 1
    let g : Fin 2 → (D → Fin 1 × ℝ) → Fin 1 := fun x ω ↦
      if hx : x ∈ D then (ω ⟨x, hx⟩).1 else 0
    let r : Fin 2 → (D → Fin 1 × ℝ) → ℝ := fun x ω ↦
      if hx : x ∈ D then (ω ⟨x, hx⟩).2 else 1
    let C_hat := fun ω ↦ qsketchDynEst stream w 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 2
    evariance C_hat P = ⊤ ∧
      ¬ MemLp C_hat 2 P ∧
      variance C_hat P ≠
        ∑ i ∈ firstTimestamps stream 2, (w (stream i)) ^ 2 *
          ∫ ω, (1 - qsketchDynChangeProb 1 (w (stream i))
              (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
            qsketchDynChangeProb 1 (w (stream i))
              (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P := by
  intro stream w D P g r C_hat
  have hw : ∀ x ∈ D, 0 < w x := fun _ _ ↦ zero_lt_one
  have hprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_qsketchDynCanonMeasure D zero_lt_one hw
  obtain ⟨hindep0, hlaw0⟩ := qsketchDynCanon_hypotheses D zero_lt_one hw
  have hindep : iIndepFun (fun (x : D) ω ↦ (g x.1 ω, r x.1 ω)) P := hindep0
  have hlaw : ∀ x ∈ D, HasLaw (fun ω ↦ (g x ω, r x ω))
      ((uniformOn (Set.univ : Set (Fin 1))).prod (expMeasure (w x))) P := hlaw0
  have h0D : (0 : Fin 2) ∈ D := mem_distinctElements.mpr ⟨0, by omega, rfl⟩
  have h1D : (1 : Fin 2) ∈ D := mem_distinctElements.mpr ⟨1, by omega, by simp [stream]⟩
  -- Step 1: Show ∫⁻ ofReal ((1 - q_1) / q_1) = ⊤
  have hr0_law : HasLaw (r 0) (expMeasure 1) P :=
    hasLaw_r_of_pair zero_lt_one zero_lt_one (hlaw 0 h0D)
  have hinv_not_int : ¬ Integrable (fun x : ℝ ↦ x⁻¹) (expMeasure 1) := by
    have hnot := TauCeti.Probability.not_integrable_id_inverseGammaMeasure
      zero_lt_one zero_lt_one le_rfl
    intro hint
    apply hnot
    rw [TauCeti.Probability.inverseGammaMeasure_of_pos zero_lt_one zero_lt_one,
      ← expMeasure_eq_gammaMeasure_one]
    exact (integrable_map_measure aestronglyMeasurable_id measurable_inv.aemeasurable).mpr hint
  have hlint_inv_top : ∫⁻ x : ℝ, ENNReal.ofReal x⁻¹ ∂expMeasure 1 = ⊤ := by
    have hae_nn : 0 ≤ᵐ[expMeasure 1] fun x : ℝ ↦ x⁻¹ :=
      (TauCeti.Probability.ae_pos_expMeasure 1).mono fun x hx ↦ inv_nonneg.mpr hx.le
    have hnot_fin : ¬ HasFiniteIntegral (fun x : ℝ ↦ x⁻¹) (expMeasure 1) :=
      fun hfin ↦ hinv_not_int ⟨measurable_inv.aestronglyMeasurable, hfin⟩
    rw [hasFiniteIntegral_iff_ofReal hae_nn] at hnot_fin
    exact top_unique (le_of_not_gt hnot_fin)
  have hlint_q1_top :
      ∫⁻ ω, ENNReal.ofReal
        ((1 - qsketchDynChangeProb 1 (w (stream 1))
            (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) /
          qsketchDynChangeProb 1 (w (stream 1))
            (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) ∂P = ⊤ := by
    have hbound : ∀ᵐ ω ∂P,
        ENNReal.ofReal ((r 0 ω)⁻¹) ≤
          ENNReal.ofReal ((1 - qsketchDynChangeProb 1 1
              (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) /
            qsketchDynChangeProb 1 1
              (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) +
          ENNReal.ofReal 3 := by
      filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hr0_law] with ω hpos
      have hreg1 : qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1 0 =
          max 0 (quantize (r 0 ω)) := by
        simp [stream, Fin.eq_zero (g 0 ω)]
      have hq1_eq : qsketchDynChangeProb 1 1
          (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1) =
          1 - Real.exp (-((2 : ℝ) ^ (-(max 0 (quantize (r 0 ω)) + 1)))) := by
        rw [qsketchDynChangeProb_one, hreg1]; simp
      have hq1_pos : 0 < qsketchDynChangeProb 1 1
          (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1) :=
        qsketchDynChangeProb_pos zero_lt_one zero_lt_one _
      have hq1_lt1 : qsketchDynChangeProb 1 1
          (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1) < 1 :=
        qsketchDynChangeProb_lt_one zero_lt_one 1 _
      rw [← ENNReal.ofReal_add (div_nonneg (by linarith) hq1_pos.le) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfrac : (1 - qsketchDynChangeProb 1 1
          (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) /
          qsketchDynChangeProb 1 1
            (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1) + 1 =
          (qsketchDynChangeProb 1 1
            (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1))⁻¹ := by
        field_simp [hq1_pos.ne']; ring
      by_cases hsmall : r 0 ω < 1 / 2
      · have hq_le : qsketchDynChangeProb 1 1
            (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1) ≤ r 0 ω := by
          rw [hq1_eq]
          have hquant_pos : 0 ≤ quantize (r 0 ω) := by
            rw [le_quantize_iff hpos 0]; norm_num; linarith
          rw [max_eq_right hquant_pos]
          have h1 : 1 - Real.exp (-((2 : ℝ) ^ (-(quantize (r 0 ω) + 1)))) ≤
              (2 : ℝ) ^ (-(quantize (r 0 ω) + 1)) := by
            have := Real.add_one_le_exp (-((2 : ℝ) ^ (-(quantize (r 0 ω) + 1))))
            linarith
          exact h1.trans (zpow_neg_quantize_add_one_lt hpos).le
        have hinv := inv_anti₀ hq1_pos hq_le
        linarith
      · push Not at hsmall
        have hinv_le2 : (r 0 ω)⁻¹ ≤ 2 := by
          have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsmall
          norm_num at h; exact h
        have hnn : 0 ≤ (1 - qsketchDynChangeProb 1 1
            (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) /
            qsketchDynChangeProb 1 1
              (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1) :=
          div_nonneg (by linarith) hq1_pos.le
        linarith
    have hle := lintegral_mono_ae hbound
    have hmap_r0 : ∫⁻ ω, ENNReal.ofReal ((r 0 ω)⁻¹) ∂P = ⊤ := by
      rw [← hlint_inv_top, ← hr0_law.map_eq,
        lintegral_map' (measurable_inv.ennreal_ofReal).aemeasurable hr0_law.aemeasurable]
    rw [hmap_r0] at hle
    have hadd_top : ∫⁻ ω, ENNReal.ofReal ((1 - qsketchDynChangeProb 1 1
          (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) /
        qsketchDynChangeProb 1 1
          (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) ∂P +
        ENNReal.ofReal 3 = ⊤ := by
      have hmeas_q1 : AEMeasurable (fun ω ↦ ENNReal.ofReal
          ((1 - qsketchDynChangeProb 1 1
              (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) /
            qsketchDynChangeProb 1 1
              (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1))) P :=
        ((measurable_of_countable (fun R : Fin 1 → ℤ ↦
          (1 - qsketchDynChangeProb 1 1 R) / qsketchDynChangeProb 1 1 R)).comp
          measurable_fst).ennreal_ofReal.comp_aemeasurable
          (aemeasurable_qsketchDynState stream w 0 (by omega : 1 ≤ 2)
            (fun x hx ↦ (hlaw x hx).aemeasurable))
      rw [lintegral_add_left' hmeas_q1, lintegral_const, measure_univ, mul_one] at hle
      exact top_unique hle
    have hne_top : ENNReal.ofReal (3 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
    simpa [w, ENNReal.add_eq_top, hne_top] using hadd_top
  -- Step 2: Deduce evariance = ⊤, ¬ MemLp 2, and real variance discrepancy
  have hts : firstTimestamps stream 2 = {0, 1} := by
    ext i
    simp only [mem_firstTimestamps, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, _⟩; omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · refine ⟨by omega, ?_⟩
        simp [mem_distinctElements, stream]
  have hevar_top : evariance C_hat P = ⊤ := by
    rw [theorem4_evariance zero_lt_one stream 0 hw hindep hlaw, hts,
      Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), hlint_q1_top]
    have hw1 : ENNReal.ofReal ((w (stream 1)) ^ 2) ≠ 0 := by simp [w]
    rw [ENNReal.mul_top hw1, add_top]
  have hnot_memLp : ¬ MemLp C_hat 2 P := by
    intro hmem
    have hlt := evariance_lt_top hmem
    rw [hevar_top] at hlt
    exact lt_irrefl ⊤ hlt
  have hnot_int_q1 : ¬ Integrable (fun ω ↦ (1 - qsketchDynChangeProb 1 (w (stream 1))
        (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) /
      qsketchDynChangeProb 1 (w (stream 1))
        (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) P := by
    intro hint
    have hnn : ∀ ω, 0 ≤ (1 - qsketchDynChangeProb 1 (w (stream 1))
        (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)) /
      qsketchDynChangeProb 1 (w (stream 1))
        (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1) := fun ω ↦ by
      have hq := qsketchDynChangeProb_pos zero_lt_one zero_lt_one
        (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)
      have hq1 := qsketchDynChangeProb_lt_one zero_lt_one 1
        (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 1)
      exact div_nonneg (by linarith) hq.le
    have hlt := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).mp
      hint.hasFiniteIntegral
    rw [hlint_q1_top] at hlt
    exact lt_irrefl ⊤ hlt
  refine ⟨hevar_top, hnot_memLp, ?_⟩
  rw [variance, hevar_top, ENNReal.toReal_top, hts,
    Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1),
    integral_undef hnot_int_q1, mul_zero, add_zero]
  have hq0_pos : 0 < qsketchDynChangeProb 1 (w (stream 0)) (fun _ ↦ 0) :=
    qsketchDynChangeProb_pos zero_lt_one zero_lt_one _
  have hq0_lt1 : qsketchDynChangeProb 1 (w (stream 0)) (fun _ ↦ 0) < 1 :=
    qsketchDynChangeProb_lt_one zero_lt_one _ _
  have hterm0 : (w (stream 0)) ^ 2 *
      ∫ ω, (1 - qsketchDynChangeProb 1 (w (stream 0))
          (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 0)) /
        qsketchDynChangeProb 1 (w (stream 0))
          (qsketchDynReg stream 0 (fun x ↦ g x ω) (fun x ↦ r x ω) 0) ∂P > 0 := by
    simp only [qsketchDynReg_zero, w, one_pow, one_mul, integral_const, probReal_univ, smul_eq_mul]
    exact div_pos (by linarith) hq0_pos
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 4:
a concrete stream `[0, 1, 0, 2, 1]` over `Fin 3` (with both distinct elements and duplicate
arrivals), distinct positive weights `![1, 2, 3]` (weighted cardinality `6`), `m = 4` registers,
and `rMin = -127` on the canonical product probability space simultaneously inhabits all
hypotheses of `theorem4_expectation`, `memLp_two_qsketchDynEst`, `theorem4_variance`, and
`qsketchDyn_variance_lt_bound`. -/
theorem qsketchDyn_nonvacuity_witness :
    let stream : ℕ → Fin 3 := fun n ↦
      match n with
      | 0 => 0
      | 1 => 1
      | 2 => 0
      | 3 => 2
      | _ => 1
    let w : Fin 3 → ℝ := ![1, 2, 3]
    let D := distinctElements stream 5
    let P := qsketchDynCanonMeasure D w 4
    let g : Fin 3 → (D → Fin 4 × ℝ) → Fin 4 := fun x ω ↦
      if hx : x ∈ D then (ω ⟨x, hx⟩).1 else 0
    let r : Fin 3 → (D → Fin 4 × ℝ) → ℝ := fun x ω ↦
      if hx : x ∈ D then (ω ⟨x, hx⟩).2 else 1
    let C_hat := fun ω ↦ qsketchDynEst stream w (-127) (fun x ↦ g x ω) (fun x ↦ r x ω) 5
    let hne : (firstTimestamps stream 5).Nonempty :=
      ⟨0, mem_firstTimestamps.mpr ⟨by omega, by simp⟩⟩
    let wMax := (firstTimestamps stream 5).sup' hne (fun i ↦ w (stream i))
    IsProbabilityMeasure P ∧
      weightedCardinality stream w 5 = 6 ∧
      (∫ ω, C_hat ω ∂P = 6) ∧
      MemLp C_hat 2 P ∧
      variance C_hat P =
        ∑ i ∈ firstTimestamps stream 5, (w (stream i)) ^ 2 *
          ∫ ω, (1 - qsketchDynChangeProb 4 (w (stream i))
              (qsketchDynReg stream (-127) (fun x ↦ g x ω) (fun x ↦ r x ω) i)) /
            qsketchDynChangeProb 4 (w (stream i))
              (qsketchDynReg stream (-127) (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P ∧
      variance C_hat P <
        wMax * (∑ i ∈ firstTimestamps stream 5,
          ∫ ω, w (stream i) / qsketchDynChangeProb 4 (w (stream i))
            (qsketchDynReg stream (-127) (fun x ↦ g x ω) (fun x ↦ r x ω) i) ∂P) -
        wMax * weightedCardinality stream w 5 := by
  intro stream w D P g r C_hat hne wMax
  have hw_all : ∀ x : Fin 3, 0 < w x := by
    intro x; fin_cases x <;> norm_num [w]
  have hw : ∀ x ∈ D, 0 < w x := fun x _ ↦ hw_all x
  have hprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_qsketchDynCanonMeasure D (m := 4) (by omega) hw
  obtain ⟨hindep0, hlaw0⟩ := qsketchDynCanon_hypotheses D (m := 4) (by omega) hw
  have hindep : iIndepFun (fun (x : D) ω ↦ (g x.1 ω, r x.1 ω)) P := hindep0
  have hlaw : ∀ x ∈ D, HasLaw (fun ω ↦ (g x ω, r x ω))
      ((uniformOn (Set.univ : Set (Fin 4))).prod (expMeasure (w x))) P := hlaw0
  have hD_eq : D = Finset.univ := by
    ext x
    simp only [D, mem_distinctElements, Finset.mem_univ, iff_true]
    fin_cases x
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
  have hC : weightedCardinality stream w 5 = 6 := by
    rw [weightedCardinality_eq_sum]
    change ∑ x ∈ D, w x = 6
    rw [hD_eq, Fin.sum_univ_three]
    norm_num [w]
  have hstrict : ∃ i ∈ firstTimestamps stream 5, w (stream i) < wMax := by
    refine ⟨0, mem_firstTimestamps.mpr ⟨by omega, by simp⟩, ?_⟩
    have h3mem : 3 ∈ firstTimestamps stream 5 := by
      rw [mem_firstTimestamps]
      refine ⟨by omega, ?_⟩
      simp only [mem_distinctElements, not_exists, not_and]
      intro j hj hjeq
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [stream] at hjeq
    have hle : w (stream 3) ≤ wMax := Finset.le_sup' (fun i ↦ w (stream i)) h3mem
    have hw0 : w (stream 0) = 1 := by norm_num [stream, w]
    have hw3 : w (stream 3) = 3 := by norm_num [stream, w]
    linarith
  refine ⟨hprob, hC, ?_, ?_, ?_, ?_⟩
  · rw [← hC]
    exact theorem4_expectation (by omega) stream (-127) hw hindep hlaw
  · exact memLp_two_qsketchDynEst (by omega) stream (-127) hw hindep hlaw
  · exact theorem4_variance (by omega) stream (-127) hw hindep hlaw
  · exact qsketchDyn_variance_lt_bound (by omega) stream (-127) (by omega) hw hindep hlaw hstrict

end Witnesses

end Papers.arxiv_2406_19143
