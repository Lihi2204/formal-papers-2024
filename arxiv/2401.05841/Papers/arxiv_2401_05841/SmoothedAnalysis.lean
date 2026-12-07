module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2401_05841.GaussianConcentration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# Smoothed Analysis of the DBA Algorithm (`arXiv:2401.05841`, Section 3)

This module proves the smoothed separation and iteration bounds from Section 3 of Frederik Brüning,
Anne Driemel, Alperen Ergür, and Heiko Röglin, *On the number of iterations of the DBA algorithm*
(`main.tex:301-368`).

## Main results

* `meanSeq_close_prob_le` and `separation_prob_ge` (**Lemma `sepep`**, `main.tex:317-336`):
  anti-concentration for distinct DBA average sequences and union bound over contiguous clusters.
* `discrete_separation_prob_ge` (**Remark**, `main.tex:366-368`): discrete center separation bound.
* `dba_smoothed_tail_bound` (**Lemma `prob_steps`**, `main.tex:339-348`): high-probability smoothed
  iteration bound.
* `expected_dba_iterations_bound` (**Theorem `thm:mainsmooth`**, `main.tex:301-304`): smoothed
  expected iteration bound `O(n² m^(8n/d + 6) d⁴ k⁶ (ln(nm))⁴ / σ²)` for `d ≥ 2`.
* `exists_nontrivial_smoothed_instance`: unconditional non-degenerate witness.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Topology TauCeti.Probability

/-! ### Part 3: Lemma `sepep` (`main.tex:317-336`) and Discrete Remark (`main.tex:366-368`) -/

private theorem continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun x ↦ by
        simp [Finset.sum_insert ha]

private theorem piLp_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (∑ i ∈ s, f i) r = ∑ i ∈ s, (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

/-- The mean of a nonempty cluster `S : Finset (Fin n × Fin m)` of points of `X`. -/
private noncomputable def clusterMean {d n m : ℕ} (X : PointSeqInstance d n m)
    (S : Finset (Fin n × Fin m)) : EuclideanSpace ℝ (Fin d) :=
  ((S.card : ℝ))⁻¹ • ∑ p ∈ S, X p.1 p.2

private theorem meanCenter_eq_clusterMean {d n m k : ℕ} (X : PointSeqInstance d n m)
    (α : AssignmentMap n m k) (i : Fin k) :
    meanCenter X α i = clusterMean X (clusterIndices α i) :=
  meanCenter_eq_smul_sum X α i

/-- Distinct assignment maps `α ≠ β` must differ on at least one cluster index set
`clusterIndices`. -/
private theorem exists_clusterIndices_ne {n m k : ℕ} {α β : AssignmentMap n m k} (hne : α ≠ β) :
    ∃ i : Fin k, clusterIndices α i ≠ clusterIndices β i := by
  by_contra hall
  push Not at hall
  apply hne
  funext j
  apply WarpingPath.toFinset_injective
  ext ⟨t, i⟩
  have h := congrArg ((j, t) ∈ ·) (hall i)
  simpa [WarpingPath.mem_toFinset, mem_clusterIndices_iff] using h

/-- Core anti-concentration step for any two distinct nonempty clusters `S₁ ≠ S₂`
(`main.tex:327-329`): `ℙ(‖clusterMean X S₁ - clusterMean X S₂‖² ≤ ε) ≤ (n * m * √ε / σ)^d`. -/
private theorem clusterMean_close_prob_le {d n m : ℕ} {X' : PointSeqInstance d n m}
    {σ ε : ℝ} (hσ : 0 < σ)
    {S₁ S₂ : Finset (Fin n × Fin m)} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hne : S₁ ≠ S₂) :
    (perturbedLaw X' σ).real {X | sqEuclidDist (clusterMean X S₁) (clusterMean X S₂) ≤ ε} ≤
      ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d := by
  -- WLOG `∃ p₀ ∈ S₁, p₀ ∉ S₂` (by symmetry of `sqEuclidDist`).
  suffices hsymm : ∀ (A B : Finset (Fin n × Fin m)), A.Nonempty → B.Nonempty →
      (∃ p₀ ∈ A, p₀ ∉ B) →
      (perturbedLaw X' σ).real {X | sqEuclidDist (clusterMean X A) (clusterMean X B) ≤ ε} ≤
        ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d by
    by_cases h1 : ∃ p₀ ∈ S₁, p₀ ∉ S₂
    · exact hsymm S₁ S₂ hS₁ hS₂ h1
    · push Not at h1
      have h2 : ∃ p₀ ∈ S₂, p₀ ∉ S₁ := by
        by_contra h2; push Not at h2
        exact hne (Finset.Subset.antisymm h1 h2)
      have heq : {X : PointSeqInstance d n m | sqEuclidDist (clusterMean X S₁) (clusterMean X S₂) ≤
        ε} =
          {X | sqEuclidDist (clusterMean X S₂) (clusterMean X S₁) ≤ ε} := by
        ext X; simp [sqEuclidDist_comm]
      rw [heq]; exact hsymm S₂ S₁ hS₂ hS₁ h2
  intro A B hA _ ⟨p₀, hp₀A, hp₀B⟩
  have := isProbabilityMeasure_noiseMeasure d n m σ
  have hmeas_ev : MeasurableSet
      {X : PointSeqInstance d n m | sqEuclidDist (clusterMean X A) (clusterMean X B) ≤ ε} := by
    have hcont : Continuous (fun X : PointSeqInstance d n m ↦
        sqEuclidDist (clusterMean X A) (clusterMean X B)) := by
      have hcm : ∀ S : Finset (Fin n × Fin m),
          Continuous (fun X : PointSeqInstance d n m ↦ clusterMean X S) := fun S ↦
        (continuous_finset_sum' S fun p _ ↦
          (continuous_apply p.2).comp (continuous_apply p.1)).const_smul ((S.card : ℝ)⁻¹)
      exact (continuous_norm.comp ((hcm A).sub (hcm B))).pow 2 |>.congr fun X ↦
        (sqEuclidDist_eq_norm_sq _ _).symm
    exact (isClosed_le hcont continuous_const).measurableSet
  rw [Measure.real, perturbedLaw_apply X' σ hmeas_ev]
  -- Split `Fin n × Fin m × Fin d` into `P` (coordinates of `p₀`) and `¬P` (all other coordinates).
  let P : Fin n × Fin m × Fin d → Prop := fun q ↦ q.1 = p₀.1 ∧ q.2.1 = p₀.2
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hv_ne : v ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; rw [hv_coe, NNReal.coe_zero] at this; nlinarith
  let μP : Measure (Subtype P → ℝ) := Measure.pi fun _ : Subtype P ↦ gaussianReal 0 v
  let μQ : Measure ({q // ¬P q} → ℝ) := Measure.pi fun _ : {q // ¬P q} ↦ gaussianReal 0 v
  have : IsProbabilityMeasure μP := by unfold μP; infer_instance
  have : IsProbabilityMeasure μQ := by unfold μQ; infer_instance
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n × Fin m × Fin d ↦ ℝ) P
  have hmp : MeasurePreserving e (noiseMeasure d n m σ) (μP.prod μQ) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (μ := fun _ : Fin n × Fin m × Fin d ↦ gaussianReal 0 v) P
  let E : Set ((Subtype P → ℝ) × ({q // ¬P q} → ℝ)) :=
    e.symm ⁻¹' ((perturbedInstance X') ⁻¹'
      {X | sqEuclidDist (clusterMean X A) (clusterMean X B) ≤ ε})
  have hE_meas : MeasurableSet E :=
    e.symm.measurable ((measurable_perturbedInstance X') hmeas_ev)
  have hpre_eq : (perturbedInstance X') ⁻¹'
      {X | sqEuclidDist (clusterMean X A) (clusterMean X B) ≤ ε} = e ⁻¹' E := by
    ext z; simp [E]
  have hcardA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hcardA_le : (A.card : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
    have : A.card ≤ Fintype.card (Fin n × Fin m) := Finset.card_le_univ A
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    exact_mod_cast this
  -- Use `Measure.prod_apply_symm` to integrate fiber measures over `z_other : {q // ¬P q} → ℝ`!
  have hprod_eq : noiseMeasure d n m σ (e ⁻¹' E) =
      ∫⁻ zQ, μP ((fun y ↦ (y, zQ)) ⁻¹' E) ∂μQ := by
    rw [hmp.measure_preimage hE_meas.nullMeasurableSet, Measure.prod_apply_symm hE_meas]
  rw [hpre_eq, hprod_eq]
  -- Bound EVERY fiber `μP ((fun y ↦ (y, zQ)) ⁻¹' E)` uniformly by
  -- `ENNReal.ofReal ((n * m * √ε / σ)^d)`!
  have hfiber : ∀ zQ : {q // ¬P q} → ℝ,
      μP ((fun y ↦ (y, zQ)) ⁻¹' E) ≤ ENNReal.ofReal (((n : ℝ) * (m : ℝ) * √ε / σ) ^ d) := by
    intro zQ
    -- Define the affine shift `center zQ : Subtype P → ℝ` determined purely by `zQ` and `X'`.
    let z0 : Fin n × Fin m × Fin d → ℝ := e.symm (0, zQ)
    let center : Subtype P → ℝ := fun q ↦
      -((A.card : ℝ) *
        (clusterMean (perturbedInstance X' z0) A q.1.2.2 -
          clusterMean (perturbedInstance X' z0) B q.1.2.2))
    have hsub : ((fun y ↦ (y, zQ)) ⁻¹' E) ⊆
        {y : Subtype P → ℝ | ∀ q : Subtype P, |y q - center q| ≤ (n : ℝ) * (m : ℝ) * √ε} := by
      intro y hy q
      -- Evaluate coordinate `r = q.1.2.2` of `clusterMean (perturbedInstance X' (e.symm (y, zQ)))`!
      set z := e.symm (y, zQ)
      have hz_diff : ∀ (p : Fin n × Fin m) (r : Fin d),
          perturbedInstance X' z p.1 p.2 r - perturbedInstance X' z0 p.1 p.2 r =
            if p = p₀ then y ⟨(p₀.1, p₀.2, r), rfl, rfl⟩ else 0 := by
        intro p r
        have hpert : ∀ w : Fin n × Fin m × Fin d → ℝ,
            perturbedInstance X' w p.1 p.2 r = X' p.1 p.2 r + w (p.1, p.2, r) := fun _ ↦ rfl
        rw [hpert z, hpert z0]
        have hz0_eq : z (p.1, p.2, r) - z0 (p.1, p.2, r) =
            if p = p₀ then y ⟨(p₀.1, p₀.2, r), rfl, rfl⟩ else 0 := by
          dsimp only [z, z0, e]
          by_cases hp : p = p₀
          · subst hp
            have hP : P (p.1, p.2, r) := ⟨rfl, rfl⟩
            simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hP]
          · have hP : ¬P (p.1, p.2, r) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
            simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hP, hp]
        linarith
      have hA_diff : clusterMean (perturbedInstance X' z) A q.1.2.2 -
          clusterMean (perturbedInstance X' z0) A q.1.2.2 =
          (A.card : ℝ)⁻¹ * y q := by
        have hq_eq : (⟨(p₀.1, p₀.2, q.1.2.2), rfl, rfl⟩ : Subtype P) = q :=
          Subtype.ext (Prod.ext q.2.1.symm (Prod.ext q.2.2.symm rfl))
        simp only [clusterMean, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply,
          ← mul_sub, ← Finset.sum_sub_distrib]
        have hsum : ∑ p ∈ A, (perturbedInstance X' z p.1 p.2 q.1.2.2 -
            perturbedInstance X' z0 p.1 p.2 q.1.2.2) = y q := by
          rw [Finset.sum_congr rfl fun p _ ↦ hz_diff p q.1.2.2, Finset.sum_ite_eq']
          simp only [hp₀A, ↓reduceIte, hq_eq]
        rw [hsum]
      have hB_diff : clusterMean (perturbedInstance X' z) B q.1.2.2 -
          clusterMean (perturbedInstance X' z0) B q.1.2.2 = 0 := by
        simp only [clusterMean, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply,
          ← mul_sub, ← Finset.sum_sub_distrib]
        have hsum : ∑ p ∈ B, (perturbedInstance X' z p.1 p.2 q.1.2.2 -
            perturbedInstance X' z0 p.1 p.2 q.1.2.2) = 0 := by
          rw [Finset.sum_congr rfl fun p _ ↦ hz_diff p q.1.2.2, Finset.sum_ite_eq']
          simp only [hp₀B, ↓reduceIte]
        rw [hsum, mul_zero]
      have hcoord : y q - center q = (A.card : ℝ) *
          (clusterMean (perturbedInstance X' z) A q.1.2.2 -
            clusterMean (perturbedInstance X' z) B q.1.2.2) := by
        dsimp only [center]
        have h1 : (A.card : ℝ) * (clusterMean (perturbedInstance X' z) A q.1.2.2 -
            clusterMean (perturbedInstance X' z0) A q.1.2.2) = y q := by
          rw [hA_diff, mul_inv_cancel_left₀ hcardA_pos.ne']
        have h2 : (A.card : ℝ) * (clusterMean (perturbedInstance X' z) B q.1.2.2 -
            clusterMean (perturbedInstance X' z0) B q.1.2.2) = 0 := by
          rw [hB_diff, mul_zero]
        linarith
      rw [hcoord, abs_mul, abs_of_pos hcardA_pos]
      have hnorm_le : ‖clusterMean (perturbedInstance X' z) A -
          clusterMean (perturbedInstance X' z) B‖ ≤ √ε := by
        have hsq : ‖clusterMean (perturbedInstance X' z) A -
            clusterMean (perturbedInstance X' z) B‖ ^ 2 ≤ ε := by
          simpa [E, z, sqEuclidDist_eq_norm_sq] using hy
        calc ‖clusterMean (perturbedInstance X' z) A -
              clusterMean (perturbedInstance X' z) B‖
            = √(‖clusterMean (perturbedInstance X' z) A -
                clusterMean (perturbedInstance X' z) B‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ √ε := Real.sqrt_le_sqrt hsq
      have hcoord_le : |clusterMean (perturbedInstance X' z) A q.1.2.2 -
          clusterMean (perturbedInstance X' z) B q.1.2.2| ≤ √ε := by
        have h1 : |clusterMean (perturbedInstance X' z) A q.1.2.2 -
            clusterMean (perturbedInstance X' z) B q.1.2.2| ≤
            ‖clusterMean (perturbedInstance X' z) A -
              clusterMean (perturbedInstance X' z) B‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (clusterMean (perturbedInstance X' z) A -
              clusterMean (perturbedInstance X' z) B) q.1.2.2
        exact h1.trans hnorm_le
      calc (A.card : ℝ) * |clusterMean (perturbedInstance X' z) A q.1.2.2 -
            clusterMean (perturbedInstance X' z) B q.1.2.2|
          ≤ (A.card : ℝ) * √ε := mul_le_mul_of_nonneg_left hcoord_le hcardA_pos.le
        _ ≤ (n : ℝ) * (m : ℝ) * √ε := mul_le_mul_of_nonneg_right hcardA_le (Real.sqrt_nonneg ε)
    have hsb := TauCeti.Probability.pi_gaussianReal_forall_abs_sub_le_le
      (fun _ : Subtype P ↦ (0 : ℝ)) (v := fun _ : Subtype P ↦ v) (fun _ ↦ hv_ne)
      center (fun _ ↦ (n : ℝ) * (m : ℝ) * √ε)
    have hcardP : Fintype.card (Subtype P) = d := by
      let eqv : Fin d ≃ Subtype P :=
        { toFun := fun r ↦ ⟨(p₀.1, p₀.2, r), rfl, rfl⟩
          invFun := fun q ↦ q.1.2.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨_, _, _⟩, hi, hj⟩ ↦
            Subtype.ext (Prod.ext hi.symm (Prod.ext hj.symm rfl)) }
      rw [← Fintype.card_congr eqv, Fintype.card_fin]
    refine (measure_mono hsub).trans (hsb.trans ?_)
    rw [Finset.prod_const, Finset.card_univ, hcardP, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ d)
    have hsqrt_le : √(2 / (Real.pi * (v : ℝ))) ≤ 1 / σ := by
      rw [hv_coe, Real.sqrt_div (by norm_num), Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_sq hσ.le, div_le_div_iff₀ (by positivity) hσ]
      have h2pi : √(2 : ℝ) ≤ √Real.pi := Real.sqrt_le_sqrt Real.two_le_pi
      nlinarith
    calc √(2 / (Real.pi * (v : ℝ))) * ((n : ℝ) * (m : ℝ) * √ε)
        ≤ (1 / σ) * ((n : ℝ) * (m : ℝ) * √ε) :=
          mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      _ = (n : ℝ) * (m : ℝ) * √ε / σ := by ring
  have hlint : ∫⁻ zQ, μP ((fun y ↦ (y, zQ)) ⁻¹' E) ∂μQ ≤
      ENNReal.ofReal (((n : ℝ) * (m : ℝ) * √ε / σ) ^ d) := by
    calc ∫⁻ zQ, μP ((fun y ↦ (y, zQ)) ⁻¹' E) ∂μQ
        ≤ ∫⁻ _zQ, ENNReal.ofReal (((n : ℝ) * (m : ℝ) * √ε / σ) ^ d) ∂μQ :=
          lintegral_mono hfiber
      _ = ENNReal.ofReal (((n : ℝ) * (m : ℝ) * √ε / σ) ^ d) := by
          rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans
    (by rw [ENNReal.toReal_ofReal (by positivity)])

/-- **Lemma `sepep` part 1** (`main.tex:317-319`): for two distinct assignment maps `α ≠ β`,
`ℙ(‖C_α - C_β‖² ≤ ε) ≤ (n * m * √ε / σ)^d`. -/
theorem meanSeq_close_prob_le {d n m k : ℕ} (hn : 1 ≤ n)
    {X' : PointSeqInstance d n m} {σ ε : ℝ} (hσ : 0 < σ)
    {α β : AssignmentMap n m k} (hne : α ≠ β) :
    (perturbedLaw X' σ).real {X | seqSqDist (meanSeq X α) (meanSeq X β) ≤ ε} ≤
      ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d := by
  obtain ⟨i, hi⟩ := exists_clusterIndices_ne hne
  have hS1 : (clusterIndices α i).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le hn (le_card_clusterIndices α i))
  have hS2 : (clusterIndices β i).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le hn (le_card_clusterIndices β i))
  have hsub : {X : PointSeqInstance d n m | seqSqDist (meanSeq X α) (meanSeq X β) ≤ ε} ⊆
      {X | sqEuclidDist (clusterMean X (clusterIndices α i))
        (clusterMean X (clusterIndices β i)) ≤ ε} := by
    intro X hX
    have hle : sqEuclidDist (meanSeq X α i) (meanSeq X β i) ≤
        seqSqDist (meanSeq X α) (meanSeq X β) := by
      rw [seqSqDist_eq_sum]
      exact Finset.single_le_sum (fun r _ ↦ sqEuclidDist_nonneg _ _) (Finset.mem_univ i)
    rw [meanSeq_apply, meanSeq_apply, meanCenter_eq_clusterMean, meanCenter_eq_clusterMean] at hle
    exact hle.trans hX
  have := isProbabilityMeasure_perturbedLaw X' σ
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (clusterMean_close_prob_le hσ hS1 hS2 hi)

/-- Nonempty contiguous interval `[a, b] ⊆ Fin m` (`a ≤ b`). Note there are `C(m + 1, 2) ≤ m²` such
intervals (including singletons `a = b`; `main.tex:332` writes `C(m, 2)` in prose, while the
concluding bound `m^(4n)` holds unchanged since `C(m + 1, 2) ≤ m²` for all `m ≥ 1`). -/
private abbrev IntervalPair (m : ℕ) : Type :=
  {p : Fin m × Fin m // p.1 ≤ p.2}

private theorem card_intervalPair_le_sq {m : ℕ} :
    Fintype.card (IntervalPair m) ≤ m ^ 2 := by
  -- Every `⟨(a, b), _⟩` embeds into `Fin m × Fin m`, whose cardinality is `m ^ 2`!
  have h1 : Fintype.card (IntervalPair m) ≤ Fintype.card (Fin m × Fin m) :=
    Fintype.card_subtype_le _
  simpa [Fintype.card_prod, Fintype.card_fin, sq] using h1

/-- Cluster of points in `Fin n × Fin m` determined by an interval `(u j)` on each sequence `j`. -/
private def intervalCluster {n m : ℕ} (u : Fin n → IntervalPair m) :
    Finset (Fin n × Fin m) :=
  Finset.univ.filter fun p ↦ (u p.1).1.1 ≤ p.2 ∧ p.2 ≤ (u p.1).1.2

private theorem intervalCluster_nonempty {n m : ℕ} (hn : 1 ≤ n) (u : Fin n → IntervalPair m) :
    (intervalCluster u).Nonempty := by
  let j₀ : Fin n := ⟨0, hn⟩
  exact ⟨(j₀, (u j₀).1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, (u j₀).2⟩⟩

/-- Every warping-path cluster `clusterIndices α i` is an `intervalCluster u` for some `u`. -/
private theorem exists_intervalCluster_eq_clusterIndices {n m k : ℕ}
    (α : AssignmentMap n m k) (i : Fin k) :
    ∃ u : Fin n → IntervalPair m, clusterIndices α i = intervalCluster u := by
  have hfib_ne : ∀ j : Fin n,
      (Finset.univ.filter fun t : Fin m ↦ (t, i) ∈ (α j).toList).Nonempty := by
    intro j
    obtain ⟨t, ht⟩ := (α j).exists_fst_mem i
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  let u : Fin n → IntervalPair m := fun j ↦
    let S := Finset.univ.filter fun t : Fin m ↦ (t, i) ∈ (α j).toList
    ⟨(S.min' (hfib_ne j), S.max' (hfib_ne j)),
      Finset.min'_le S _ (Finset.max'_mem S (hfib_ne j))⟩
  refine ⟨u, ?_⟩
  ext ⟨j, t⟩
  rw [mem_clusterIndices_iff]
  simp only [intervalCluster, Finset.mem_filter, Finset.mem_univ, true_and]
  set S := Finset.univ.filter fun t' : Fin m ↦ (t', i) ∈ (α j).toList
  constructor
  · intro ht
    have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    exact ⟨Finset.min'_le S t hmem, Finset.le_max' S t hmem⟩
  · rintro ⟨hlo, hhi⟩
    -- By monotonicity of `α j`, any `t` between `S.min'` and `S.max'` must pair with `i`!
    have hmin_mem : (S.min' (hfib_ne j), i) ∈ (α j).toList :=
      (Finset.mem_filter.mp (Finset.min'_mem S (hfib_ne j))).2
    have hmax_mem : (S.max' (hfib_ne j), i) ∈ (α j).toList :=
      (Finset.mem_filter.mp (Finset.max'_mem S (hfib_ne j))).2
    by_cases h1 : t = S.min' (hfib_ne j)
    · rwa [h1]
    · by_cases h2 : t = S.max' (hfib_ne j)
      · rwa [h2]
      · obtain ⟨c, htc⟩ := (α j).exists_snd_mem t
        obtain ⟨r1, hr1, heq1⟩ := List.getElem_of_mem hmin_mem
        obtain ⟨rt, hrt, heqt⟩ := List.getElem_of_mem htc
        obtain ⟨r2, hr2, heq2⟩ := List.getElem_of_mem hmax_mem
        have hlt1 : (S.min' (hfib_ne j)).val < t.val :=
          lt_of_le_of_ne hlo (fun h ↦ h1 (Fin.ext h.symm))
        have hlt2 : t.val < (S.max' (hfib_ne j)).val := lt_of_le_of_ne hhi (fun h ↦ h2 (Fin.ext h))
        have hr1t : r1 ≤ rt := by
          by_contra hgt
          have h := ((α j).coord_mono hrt hr1 (by omega)).1
          simp only [heq1, heqt] at h; omega
        have hrt2 : rt ≤ r2 := by
          by_contra hgt
          have h := ((α j).coord_mono hr2 hrt (by omega)).1
          simp only [heq2, heqt] at h; omega
        have hc1 := ((α j).coord_mono hr1 hrt hr1t).2
        have hc2 := ((α j).coord_mono hrt hr2 hrt2).2
        simp only [heq1, heqt] at hc1; simp only [heqt, heq2] at hc2
        have hci : c = i := Fin.ext (by omega)
        rwa [← hci]

/-- **Lemma `sepep` part 2** (`main.tex:320-322`): for `n ≥ 1` and `σ > 0`, the `ε`-separation
property holds with probability at least `1 - m^(4n) * (n * m * √ε / σ)^d`. -/
theorem separation_prob_ge {d n m k : ℕ} (hn : 1 ≤ n)
    {X' : PointSeqInstance d n m} {σ ε : ℝ} (hσ : 0 < σ) :
    1 - (m : ℝ) ^ (4 * n) * ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d ≤
      (perturbedLaw X' σ).real {X | IsSeparated (k := k) X ε} := by
  have := isProbabilityMeasure_perturbedLaw X' σ
  have hmeas_sep : MeasurableSet {X : PointSeqInstance d n m | IsSeparated (k := k) X ε} := by
    have heq : {X : PointSeqInstance d n m | IsSeparated (k := k) X ε} =
        ⋂ α : AssignmentMap n m k, ⋂ β : AssignmentMap n m k, ⋂ (_ : α ≠ β),
          {X | ε ≤ seqSqDist (meanSeq X α) (meanSeq X β)} := by
      ext X; simp [isSeparated_iff]
    rw [heq]
    refine MeasurableSet.iInter fun α ↦ MeasurableSet.iInter fun β ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hcont : Continuous (fun X : PointSeqInstance d n m ↦
        seqSqDist (meanSeq X α) (meanSeq X β)) := by
      simp_rw [seqSqDist_eq_sum]
      refine continuous_finset_sum' Finset.univ fun i _ ↦ ?_
      have hcm : ∀ γ : AssignmentMap n m k,
          Continuous (fun X : PointSeqInstance d n m ↦ meanSeq X γ i) := fun γ ↦ by
        simp_rw [meanSeq_apply, meanCenter_eq_clusterMean]
        exact (continuous_finset_sum' (clusterIndices γ i) fun p _ ↦
          (continuous_apply p.2).comp (continuous_apply p.1)).const_smul
            (((clusterIndices γ i).card : ℝ)⁻¹)
      exact (continuous_norm.comp ((hcm α).sub (hcm β))).pow 2 |>.congr fun X ↦
        (sqEuclidDist_eq_norm_sq _ _).symm
    exact (isClosed_le continuous_const hcont).measurableSet
  -- Complement bound via union over all pairs `(u, v)` of distinct `intervalCluster`s!
  have hcompl : (perturbedLaw X' σ).real {X | IsSeparated (k := k) X ε}ᶜ ≤
      (m : ℝ) ^ (4 * n) * ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d := by
    let BadPairs : Finset ((Fin n → IntervalPair m) × (Fin n → IntervalPair m)) :=
      Finset.univ.filter fun uv ↦ intervalCluster uv.1 ≠ intervalCluster uv.2
    have hsub : {X : PointSeqInstance d n m | IsSeparated (k := k) X ε}ᶜ ⊆
        ⋃ uv ∈ BadPairs,
          {X | sqEuclidDist (clusterMean X (intervalCluster uv.1))
            (clusterMean X (intervalCluster uv.2)) ≤ ε} := by
      intro X hX
      simp only [mem_compl_iff, mem_ofPred_eq, isSeparated_iff, not_forall, not_le] at hX
      obtain ⟨α, β, hne, hlt⟩ := hX
      obtain ⟨i, hi⟩ := exists_clusterIndices_ne hne
      obtain ⟨u, hu⟩ := exists_intervalCluster_eq_clusterIndices α i
      obtain ⟨v, hv⟩ := exists_intervalCluster_eq_clusterIndices β i
      refine mem_iUnion₂.mpr ⟨(u, v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hu, ← hv] using hi⟩, ?_⟩
      have hle : sqEuclidDist (meanSeq X α i) (meanSeq X β i) ≤
          seqSqDist (meanSeq X α) (meanSeq X β) := by
        rw [seqSqDist_eq_sum]
        exact Finset.single_le_sum (fun r _ ↦ sqEuclidDist_nonneg _ _) (Finset.mem_univ i)
      rw [meanSeq_apply, meanSeq_apply, meanCenter_eq_clusterMean, meanCenter_eq_clusterMean,
        hu, hv] at hle
      exact (hle.trans hlt.le)
    have hcard_bad : (BadPairs.card : ℝ) ≤ (m : ℝ) ^ (4 * n) := by
      have h1 : BadPairs.card ≤ Fintype.card ((Fin n → IntervalPair m) × (Fin n →
        IntervalPair m)) :=
        Finset.card_le_univ BadPairs
      have h2 : Fintype.card ((Fin n → IntervalPair m) × (Fin n →
        IntervalPair m)) ≤ m ^ (4 * n) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        have hsq := card_intervalPair_le_sq (m := m)
        calc Fintype.card (IntervalPair m) ^ n * Fintype.card (IntervalPair m) ^ n
            ≤ (m ^ 2) ^ n * (m ^ 2) ^ n :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hsq n) (Nat.pow_le_pow_left hsq n)
          _ = m ^ (4 * n) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      exact_mod_cast h1.trans h2
    calc (perturbedLaw X' σ).real {X | IsSeparated (k := k) X ε}ᶜ
        ≤ (perturbedLaw X' σ).real (⋃ uv ∈ BadPairs,
            {X | sqEuclidDist (clusterMean X (intervalCluster uv.1))
              (clusterMean X (intervalCluster uv.2)) ≤ ε}) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ uv ∈ BadPairs, (perturbedLaw X' σ).real
            {X | sqEuclidDist (clusterMean X (intervalCluster uv.1))
              (clusterMean X (intervalCluster uv.2)) ≤ ε} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _uv ∈ BadPairs, ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d :=
            Finset.sum_le_sum fun uv huv ↦
              clusterMean_close_prob_le hσ (intervalCluster_nonempty hn uv.1)
                (intervalCluster_nonempty hn uv.2) (Finset.mem_filter.mp huv).2
      _ = (BadPairs.card : ℝ) * ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ (4 * n) * ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d :=
            mul_le_mul_of_nonneg_right hcard_bad (by positivity)
  have htot := measureReal_compl (μ := perturbedLaw X' σ) hmeas_sep
  rw [probReal_univ] at htot
  linarith

/-- **Remark (`main.tex:366-368`, discrete center separation)**: when center points are restricted
to input points `X p₁, X p₂`, there are only `C(n * m, 2)` unordered pairs of distinct input
points, giving a polynomial-in-`n` separation probability lower bound. -/
theorem discrete_separation_prob_ge {d n m : ℕ}
    {X' : PointSeqInstance d n m} {σ ε : ℝ} (hσ : 0 < σ) :
    1 - (Nat.choose (n * m) 2 : ℝ) * ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d ≤
      (perturbedLaw X' σ).real
        {X | ∀ p₁ p₂ : Fin n × Fin m, p₁ ≠ p₂ → ε ≤ sqEuclidDist (X p₁.1 p₁.2) (X p₂.1 p₂.2)} := by
  have := isProbabilityMeasure_perturbedLaw X' σ
  have hmeas : MeasurableSet
      {X : PointSeqInstance d n m |
        ∀ p₁ p₂ : Fin n × Fin m, p₁ ≠ p₂ → ε ≤ sqEuclidDist (X p₁.1 p₁.2) (X p₂.1 p₂.2)} := by
    have heq : {X : PointSeqInstance d n m |
        ∀ p₁ p₂ : Fin n × Fin m, p₁ ≠ p₂ → ε ≤ sqEuclidDist (X p₁.1 p₁.2) (X p₂.1 p₂.2)} =
        ⋂ p₁ : Fin n × Fin m, ⋂ p₂ : Fin n × Fin m, ⋂ (_ : p₁ ≠ p₂),
          {X | ε ≤ sqEuclidDist (X p₁.1 p₁.2) (X p₂.1 p₂.2)} := by ext X; simp
    rw [heq]
    refine MeasurableSet.iInter fun p₁ ↦ MeasurableSet.iInter fun p₂ ↦
      MeasurableSet.iInter fun _ ↦ ?_
    have heval : ∀ p : Fin n × Fin m,
        Continuous (fun X : PointSeqInstance d n m ↦ X p.1 p.2) := fun p ↦
      (continuous_apply p.2).comp (continuous_apply p.1)
    have hcont : Continuous (fun X : PointSeqInstance d n m ↦
        sqEuclidDist (X p₁.1 p₁.2) (X p₂.1 p₂.2)) :=
      (continuous_norm.comp ((heval p₁).sub (heval p₂))).pow 2 |>.congr fun X ↦
        (sqEuclidDist_eq_norm_sq _ _).symm
    exact (isClosed_le continuous_const hcont).measurableSet
  -- Index unordered distinct pairs by `Finset.powersetCard 2 (Finset.univ : Finset (Fin n × Fin
  -- m))`.
  let Pairs := Finset.powersetCard 2 (Finset.univ : Finset (Fin n × Fin m))
  have hcard_pairs : Pairs.card = Nat.choose (n * m) 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  have hcompl : (perturbedLaw X' σ).real
      {X | ∀ p₁ p₂ : Fin n × Fin m, p₁ ≠ p₂ → ε ≤ sqEuclidDist (X p₁.1 p₁.2) (X p₂.1 p₂.2)}ᶜ ≤
      (Nat.choose (n * m) 2 : ℝ) * ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d := by
    let pairEv (s : Finset (Fin n × Fin m)) : Set (PointSeqInstance d n m) :=
      {X | ∃ p₁ ∈ s, ∃ p₂ ∈ s, p₁ ≠ p₂ ∧ sqEuclidDist (X p₁.1 p₁.2) (X p₂.1 p₂.2) ≤ ε}
    have hsub : {X : PointSeqInstance d n m |
        ∀ p₁ p₂ : Fin n × Fin m, p₁ ≠ p₂ → ε ≤ sqEuclidDist (X p₁.1 p₁.2) (X p₂.1 p₂.2)}ᶜ ⊆
        ⋃ s ∈ Pairs, pairEv s := by
      intro X hX
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hX
      obtain ⟨p₁, p₂, hne, hlt⟩ := hX
      refine mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair hne⟩) ⟨p₁, Finset.mem_insert_self _ _, p₂,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, hlt.le⟩
    have hpair_le : ∀ s ∈ Pairs, (perturbedLaw X' σ).real (pairEv s) ≤
        ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d := by
      intro s hs
      obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      have hev_eq : pairEv {p₁, p₂} =
          {X | sqEuclidDist (clusterMean X {p₁}) (clusterMean X {p₂}) ≤ ε} := by
        ext X
        simp only [pairEv, mem_ofPred_eq, clusterMean, Finset.card_singleton, Nat.cast_one,
          inv_one, one_smul, Finset.sum_singleton]
        constructor
        · rintro ⟨a, ha, b, hb, hab, hle⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hle
          · rwa [sqEuclidDist_comm] at hle
          · exact absurd rfl hab
        · intro hle
          exact ⟨p₁, Finset.mem_insert_self _ _, p₂,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, hle⟩
      rw [hev_eq]
      exact clusterMean_close_prob_le hσ (Finset.singleton_nonempty p₁)
        (Finset.singleton_nonempty p₂) (by intro h; exact hne (Finset.singleton_injective h))
    calc (perturbedLaw X' σ).real _
        ≤ (perturbedLaw X' σ).real (⋃ s ∈ Pairs, pairEv s) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ s ∈ Pairs, (perturbedLaw X' σ).real (pairEv s) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ Pairs, ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d := Finset.sum_le_sum hpair_le
      _ = (Nat.choose (n * m) 2 : ℝ) * ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_pairs]
  have htot := measureReal_compl (μ := perturbedLaw X' σ) hmeas
  rw [probReal_univ] at htot
  linarith

/-! ### Part 4: Measurability of `dbaMaxSteps`, Lemma `prob_steps`, and Theorem `thm:mainsmooth` -/

/-- When `m = 1`, `AssignmentMap n 1 k` is a subsingleton for all `k`, so `dbaMaxSteps k X = 0`. -/
private theorem dbaMaxSteps_eq_zero_of_m_one {d n k : ℕ} (X : PointSeqInstance d n 1) :
    dbaMaxSteps k X = 0 := by
  have hsub_wp : ∀ w₁ w₂ : WarpingPath 1 k, w₁ = w₂ := fun w₁ w₂ ↦ by
    apply WarpingPath.toFinset_injective
    ext ⟨t, c⟩
    have ht0 : t = 0 := Subsingleton.elim t 0
    subst ht0
    have hmem : ∀ w : WarpingPath 1 k, ((0 : Fin 1), c) ∈ w.toList := fun w ↦ by
      obtain ⟨i, hi⟩ := w.exists_fst_mem c
      rwa [Subsingleton.elim i 0] at hi
    simp [WarpingPath.mem_toFinset, hmem w₁, hmem w₂]
  have hno_pos : ∀ T (run : DBARun X k T), run.IsIrredundant → T ≤ 0 := by
    intro T run _
    by_contra hT
    have hpos : 0 < T := by omega
    have hdec := run.strict_decrease ⟨0, hpos⟩
    have heq : run.assign ⟨0, by omega⟩ = run.assign ⟨1, by omega⟩ :=
      funext fun j ↦ hsub_wp _ _
    simp only [Fin.castSucc_mk, Fin.succ_mk] at hdec
    rw [heq] at hdec
    exact lt_irrefl _ hdec
  exact Nat.eq_zero_of_le_zero (dbaMaxSteps_le hno_pos)

/-- Every `T`-step irredundant DBA run restricts to a `t`-step irredundant DBA run for `t ≤ T`. -/
private theorem exists_dbaRun_of_le {d n m k T t : ℕ} {X : PointSeqInstance d n m}
    (ht : t ≤ T) (hrun : ∃ run : DBARun X k T, run.IsIrredundant) :
    ∃ run : DBARun X k t, run.IsIrredundant := by
  obtain ⟨run, hirr⟩ := hrun
  refine ⟨{
    assign := fun r ↦ run.assign ⟨r.val, by omega⟩
    optimal_step := fun j ↦ run.optimal_step ⟨j.val, by omega⟩
    strict_decrease := fun j ↦ run.strict_decrease ⟨j.val, by omega⟩ },
    DBARun.isIrredundant_iff.mpr fun r ↦ DBARun.isIrredundant_iff.mp hirr ⟨r.val, by omega⟩⟩

/-- For every `t : ℕ`, `{X | t ≤ dbaMaxSteps k X}` is Borel measurable (finite union of
intersections of closed and open sets over `Fin (t + 1) → AssignmentMap n m k`). -/
private theorem measurableSet_le_dbaMaxSteps {d n m k : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    MeasurableSet {X : PointSeqInstance d n m | t ≤ dbaMaxSteps k X} := by
  by_cases ht0 : t = 0
  · subst ht0; simp [MeasurableSet.univ]
  · have hiff : ∀ X : PointSeqInstance d n m,
        t ≤ dbaMaxSteps k X ↔ ∃ run : DBARun X k t, run.IsIrredundant := by
      intro X
      constructor
      · intro hle
        by_contra hno
        have hupper : dbaMaxSteps k X ≤ t - 1 := by
          refine dbaMaxSteps_le fun T run hirr ↦ ?_
          by_contra hgt
          exact hno (exists_dbaRun_of_le (by omega) ⟨run, hirr⟩)
        omega
      · rintro ⟨run, hirr⟩
        refine le_dbaMaxSteps (N := Fintype.card (AssignmentMap n m k)) (fun T' run' _ ↦ ?_) run
          hirr
        have hinj : Function.Injective run'.assign := by
          intro a b hab
          rcases lt_trichotomy a b with h | rfl | h
          · have hlt := totalWarpingDist_meanSeq_strictAnti hn run' h
            dsimp only at hlt; rw [hab] at hlt; exact absurd hlt (lt_irrefl _)
          · rfl
          · have hlt := totalWarpingDist_meanSeq_strictAnti hn run' h
            dsimp only at hlt; rw [hab] at hlt; exact absurd hlt (lt_irrefl _)
        have hcard := Fintype.card_le_of_injective run'.assign hinj
        simp only [Fintype.card_fin] at hcard
        omega
    have heq : {X : PointSeqInstance d n m | t ≤ dbaMaxSteps k X} =
        ⋃ seq : Fin (t + 1) → AssignmentMap n m k,
          ({X | ∀ r : Fin t, (seq r.succ).IsIrredundant} ∩
            ⋂ j : Fin t,
              ((⋂ r : Fin n, ⋂ w' : WarpingPath m k,
                {X | warpingCost (X r) (meanSeq X (seq j.castSucc)) (seq j.succ r) ≤
                  warpingCost (X r) (meanSeq X (seq j.castSucc)) w'}) ∩
              {X | totalWarpingDist X (seq j.succ) (meanSeq X (seq j.castSucc)) <
                totalWarpingDist X (seq j.castSucc) (meanSeq X (seq j.castSucc))})) := by
      ext X
      rw [mem_ofPred_eq, hiff X]
      simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨run, hirr⟩
        refine ⟨run.assign, DBARun.isIrredundant_iff.mp hirr, fun j ↦ ⟨fun r w' ↦ ?_,
          run.strict_decrease j⟩⟩
        exact isOptimalWarpingPath_iff.mp (isOptimalAssignment_iff.mp (run.optimal_step j) r) w'
      · rintro ⟨seq, hirr, hstep⟩
        refine ⟨⟨seq, fun j ↦ isOptimalAssignment_iff.mpr fun r ↦
          isOptimalWarpingPath_iff.mpr fun w' ↦ (hstep j).1 r w',
          fun j ↦ (hstep j).2⟩, DBARun.isIrredundant_iff.mpr hirr⟩
    rw [heq]
    have hcont_wc : ∀ (r : Fin n) (α : AssignmentMap n m k) (w : WarpingPath m k),
        Continuous (fun X : PointSeqInstance d n m ↦ warpingCost (X r) (meanSeq X α) w) := by
      intro r α w
      have hcm : ∀ i : Fin k, Continuous (fun X : PointSeqInstance d n m ↦ meanSeq X α i) :=
        fun i ↦ by
          simp_rw [meanSeq_apply, meanCenter_eq_clusterMean]
          exact (continuous_finset_sum' (clusterIndices α i) fun p _ ↦
            (continuous_apply p.2).comp (continuous_apply p.1)).const_smul
              (((clusterIndices α i).card : ℝ)⁻¹)
      have heval : ∀ q : Fin m, Continuous (fun X : PointSeqInstance d n m ↦ X r q) := fun q ↦
        (continuous_apply q).comp (continuous_apply r)
      have hset : w.toFinset = w.toList.toFinset := by ext p; simp [WarpingPath.mem_toFinset]
      have heq_sum : (fun X : PointSeqInstance d n m ↦ warpingCost (X r) (meanSeq X α) w) =
          fun X ↦ ∑ p ∈ w.toFinset, ‖X r p.1 - meanSeq X α p.2‖ ^ 2 := by
        funext X
        rw [warpingCost_eq_list_sum, ← List.sum_toFinset _ w.nodup, ← hset]
        refine Finset.sum_congr rfl fun p _ ↦ sqEuclidDist_eq_norm_sq _ _
      rw [heq_sum]
      exact continuous_finset_sum' w.toFinset fun p _ ↦
        (continuous_norm.comp ((heval p.1).sub (hcm p.2))).pow 2
    have hcont_twd : ∀ (π α : AssignmentMap n m k),
        Continuous (fun X : PointSeqInstance d n m ↦ totalWarpingDist X π (meanSeq X α)) := by
      intro π α
      simp_rw [totalWarpingDist_eq_sum]
      exact continuous_finset_sum' Finset.univ fun r _ ↦ hcont_wc r α (π r)
    refine MeasurableSet.iUnion fun seq ↦ MeasurableSet.inter ?_ ?_
    · by_cases h : ∀ r : Fin t, (seq r.succ).IsIrredundant
      · simp [h]
      · simp [h]
    · refine MeasurableSet.iInter fun j ↦ MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun w' ↦ ?_
        exact (isClosed_le (hcont_wc r (seq j.castSucc) (seq j.succ r))
          (hcont_wc r (seq j.castSucc) w')).measurableSet
      · exact (isOpen_lt (hcont_twd (seq j.succ) (seq j.castSucc))
          (hcont_twd (seq j.castSucc) (seq j.castSucc))).measurableSet

/-- Sharpened high-probability tail bound with the tighter `K_tight` and product failure term
`s^(-d/2) + ((2n)^(dk) * 2^(8mdk²))⁻¹`, used to prove both Lemma `prob_steps` and Theorem
`thm:mainsmooth`. -/
private theorem dba_smoothed_tail_product {d n m k : ℕ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) (hnm : 2 ≤ n * m)
    {X' : PointSeqInstance d n m} {σ s : ℝ} (hX' : InUnitCube X') (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hs : 1 ≤ s) :
    1 - s ^ (-(d : ℝ) / 2) -
        (((2 * (n : ℝ)) ^ (d * k) * (2 : ℝ) ^ (8 * m * d * k ^ 2))⁻¹) ≤
      (perturbedLaw X' σ).real
        {X | (dbaMaxSteps k X : ℝ) ≤
          s * (112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
            (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * (Real.log ((n * m : ℕ) : ℝ)) ^ 2 / σ ^ 2)} := by
  have := isProbabilityMeasure_perturbedLaw X' σ
  set L : ℝ := Real.log ((n * m : ℕ) : ℝ)
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hnm)
  have hL_half : (1 / 2 : ℝ) < L := by linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set A : ℝ := (2 * (n : ℝ)) ^ (d * k) * (2 : ℝ) ^ (8 * m * d * k ^ 2)
  have hA_gt1 : 1 < A := by
    dsimp only [A]
    have h1 : (1 : ℝ) ≤ (2 * (n : ℝ)) ^ (d * k) := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (8 * m * d * k ^ 2) :=
      one_lt_pow₀ (by norm_num) (by positivity)
    nlinarith
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA_gt1.le
  set t : ℝ := √(1 + Real.log A)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = 1 + Real.log A := Real.sq_sqrt (by linarith)
  set B : ℝ := (√(d : ℝ) + t * σ * √(2 * (d : ℝ) * L)) ^ 2
  have hB_pos : 0 < B := by
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have h1 : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hdpos
    have h2 : 0 ≤ t * σ * √(2 * (d : ℝ) * L) := by positivity
    dsimp only [B]; positivity
  set ε : ℝ := σ ^ 2 / (s * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 2))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  -- Bound `log A ≤ 10 * m * d * k² * L` and hence `B ≤ 56 * m * d² * k² * L²`!
  have hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * L := by
    have h2n_le : 2 * n ≤ (n * m) ^ 2 := by
      rw [sq]; nlinarith
    have h1 : Real.log (2 * (n : ℝ)) ≤ Real.log (((n * m : ℕ) : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2n_le)
    rw [Real.log_pow] at h1
    simpa [L] using h1
  have hlogA_le : Real.log A ≤ 10 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by
    dsimp only [A]
    have h1 : Real.log ((2 * (n : ℝ)) ^ (d * k) * (2 : ℝ) ^ (8 * m * d * k ^ 2)) =
        (d : ℝ) * (k : ℝ) * Real.log (2 * (n : ℝ)) +
          8 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [h1]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hdk : (d : ℝ) * (k : ℝ) ≤ (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 := by
      have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hstep1 : (d : ℝ) * (k : ℝ) ≤ (d : ℝ) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hk2 (by positivity)
      have hstep2 : (d : ℝ) * (k : ℝ) ^ 2 ≤ (m : ℝ) * ((d : ℝ) * (k : ℝ) ^ 2) :=
        le_mul_of_one_le_left (by positivity) hm1
      linarith
    have hterm1 : (d : ℝ) * (k : ℝ) * Real.log (2 * (n : ℝ)) ≤
        2 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by
      calc (d : ℝ) * (k : ℝ) * Real.log (2 * (n : ℝ))
          ≤ ((m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2) * (2 * L) :=
            mul_le_mul hdk hlog2n (Real.log_nonneg (by linarith)) (by positivity)
        _ = 2 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by ring
    have hterm2 : 8 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * Real.log 2 ≤
        8 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L :=
      mul_le_mul_of_nonneg_left hL_ge (by positivity)
    linarith
  have hB_le : B ≤ 56 * (m : ℝ) * (d : ℝ) ^ 2 * (k : ℝ) ^ 2 * L ^ 2 := by
    have h1 : B ≤ 2 * (d : ℝ) + 2 * (t * σ * √(2 * (d : ℝ) * L)) ^ 2 := by
      dsimp only [B]
      have hsq : (√(d : ℝ) + t * σ * √(2 * (d : ℝ) * L)) ^ 2 ≤
          2 * (√(d : ℝ)) ^ 2 + 2 * (t * σ * √(2 * (d : ℝ) * L)) ^ 2 := by
        nlinarith [sq_nonneg (√(d : ℝ) - t * σ * √(2 * (d : ℝ) * L))]
      rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
    have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
    have h2 : (t * σ * √(2 * (d : ℝ) * L)) ^ 2 ≤ 2 * t ^ 2 * (d : ℝ) * L := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ 2 * (d : ℝ) * L by positivity)]
      have hmul : t ^ 2 * σ ^ 2 * (2 * (d : ℝ) * L) ≤ t ^ 2 * 1 * (2 * (d : ℝ) * L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ2 (sq_nonneg t)) (by positivity)
      linarith
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hmdk : (1 : ℝ) ≤ (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm1 hd1') (one_le_pow₀ hk1)
    have ht_le : t ^ 2 ≤ 12 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by
      rw [ht_sq]
      have h1L : (1 : ℝ) ≤ 2 * L := by linarith
      have hone_le : (1 : ℝ) ≤ 2 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ ((m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2) * (2 * L) :=
              mul_le_mul hmdk h1L (by norm_num) (by positivity)
          _ = 2 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by ring
      linarith
    have h2d : 2 * (d : ℝ) ≤ 8 * (m : ℝ) * (d : ℝ) ^ 2 * (k : ℝ) ^ 2 * L ^ 2 := by
      have h4L2 : (1 : ℝ) ≤ 4 * L ^ 2 := by nlinarith
      calc 2 * (d : ℝ) = 2 * (d : ℝ) * 1 * 1 := by ring
        _ ≤ 2 * (d : ℝ) * ((m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2) * (4 * L ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmdk (by positivity)) h4L2
              (by norm_num) (by positivity)
        _ = 8 * (m : ℝ) * (d : ℝ) ^ 2 * (k : ℝ) ^ 2 * L ^ 2 := by ring
    have h4t : 4 * t ^ 2 * (d : ℝ) * L ≤ 48 * (m : ℝ) * (d : ℝ) ^ 2 * (k : ℝ) ^ 2 * L ^ 2 := by
      calc 4 * t ^ 2 * (d : ℝ) * L = t ^ 2 * (4 * (d : ℝ) * L) := by ring
        _ ≤ (12 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L) * (4 * (d : ℝ) * L) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = 48 * (m : ℝ) * (d : ℝ) ^ 2 * (k : ℝ) ^ 2 * L ^ 2 := by ring
    linarith
  -- Compute `B * (m + k) / ε ≤ s * K_tight`!
  have hstep_bound : B * ((m : ℝ) + (k : ℝ)) / ε ≤
      s * (112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
        (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * L ^ 2 / σ ^ 2) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hmk : (m : ℝ) + (k : ℝ) ≤ 2 * (m : ℝ) * (k : ℝ) := by
      have hm_le : (m : ℝ) ≤ (m : ℝ) * (k : ℝ) := le_mul_of_one_le_right (by positivity) hk1
      have hk_le : (k : ℝ) ≤ (m : ℝ) * (k : ℝ) := le_mul_of_one_le_left (by positivity) hm1
      linarith
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmpow : (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 2) * (m : ℝ) * (m : ℝ) =
        (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) := by
      conv_rhs =>
        rw [show (8 * (n : ℝ) / (d : ℝ) + 4 : ℝ) = (8 * (n : ℝ) / (d : ℝ) + 2) + 1 + 1 by ring,
          Real.rpow_add hmpos, Real.rpow_add hmpos, Real.rpow_one]
    dsimp only [ε]
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    have hnum : B * ((m : ℝ) + (k : ℝ)) * (s * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) +
      2)) ≤
        s * (112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
          (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * L ^ 2) := by
      calc B * ((m : ℝ) + (k : ℝ)) * (s * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 2))
          ≤ (56 * (m : ℝ) * (d : ℝ) ^ 2 * (k : ℝ) ^ 2 * L ^ 2) * (2 * (m : ℝ) * (k : ℝ)) *
              (s * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 2)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul hB_le hmk (by positivity) (by positivity))
              (by positivity)
        _ = s * (112 * (n : ℝ) ^ 2 * ((m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 2) * (m : ℝ) * (m : ℝ)) *
              (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * L ^ 2) := by ring
        _ = s * (112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
              (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * L ^ 2) := by rw [hmpow]
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg σ)
    simpa [mul_div_assoc] using hdiv
  -- Compute the `sepep` failure probability: `m^(4n) * (n * m * √ε / σ)^d = s^(-d/2)`!
  have hsep_prob : (m : ℝ) ^ (4 * n) * ((n : ℝ) * (m : ℝ) * √ε / σ) ^ d =
      s ^ (-(d : ℝ) / 2) := by
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hsqrt_eps : (n : ℝ) * (m : ℝ) * √ε / σ =
        (√s * (m : ℝ) ^ (4 * (n : ℝ) / (d : ℝ)))⁻¹ := by
      dsimp only [ε]
      rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hnpos.le, Real.sqrt_eq_rpow ((m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 2)),
        ← Real.rpow_mul hmpos.le]
      have hexp : (8 * (n : ℝ) / (d : ℝ) + 2) * (1 / 2) = 4 * (n : ℝ) / (d : ℝ) + 1 := by ring
      rw [hexp, Real.rpow_add hmpos, Real.rpow_one]
      have hne1 : √s ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hne2 : (m : ℝ) ^ (4 * (n : ℝ) / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hmpos _).ne'
      field_simp
    rw [hsqrt_eps, inv_pow, mul_pow, ← Real.rpow_natCast (√s) d,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast ((m : ℝ) ^ (4 * (n : ℝ) / (d : ℝ))) d,
      ← Real.rpow_mul hmpos.le]
    have hexp_m : 4 * (n : ℝ) / (d : ℝ) * (d : ℝ) = ((4 * n : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [hexp_m, Real.rpow_natCast, mul_inv, ← mul_assoc, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hmpos.ne'), one_mul, ← Real.rpow_neg (by linarith)]
    congr 1; ring
  -- Combine `normalization_tail_bound` (`exp(1 - t²) = A⁻¹`) and `separation_prob_ge`!
  have hnorm_fail : (perturbedLaw X' σ).real {X | ¬IsNormalized X B} ≤ A⁻¹ := by
    have hsub : {X : PointSeqInstance d n m | ¬IsNormalized X B} ⊆
        {X | ∃ (i : Fin n) (j : Fin m),
          √(d : ℝ) + t * σ * √(2 * (d : ℝ) * L) ≤ ‖X i j‖} := by
      intro X hX
      simp only [mem_ofPred_eq, isNormalized_iff, not_forall, not_le] at hX
      obtain ⟨i, j, hgt⟩ := hX
      refine ⟨i, j, ?_⟩
      dsimp only [B] at hgt
      have h1 := Real.sqrt_lt_sqrt (by positivity) hgt
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1.le
    have htail := normalization_tail_bound (Or.inl ⟨hd, hnm⟩) hX' hσ ht_nn
    have hexp : Real.exp (1 - t ^ 2) = A⁻¹ := by
      rw [ht_sq, show 1 - (1 + Real.log A) = -Real.log A by ring, Real.exp_neg,
        Real.exp_log (by linarith)]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans (le_of_eq hexp))
  have hgood_sub : ({X : PointSeqInstance d n m | IsNormalized X B} ∩
        {X : PointSeqInstance d n m | IsSeparated (k := k) X ε}) ⊆
      {X : PointSeqInstance d n m | (dbaMaxSteps k X : ℝ) ≤
        s * (112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
          (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * L ^ 2 / σ ^ 2)} := by
    intro X ⟨hnorm, hsep⟩
    exact (dbaMaxSteps_le_of_normalized_separated hn hB_pos hε_pos hnorm hsep).trans hstep_bound
  have hmeas_norm : MeasurableSet {X : PointSeqInstance d n m | IsNormalized X B} := by
    have heq : {X : PointSeqInstance d n m | IsNormalized X B} =
        ⋂ i : Fin n, ⋂ j : Fin m, {X | ‖X i j‖ ^ 2 ≤ B} := by ext X; simp [isNormalized_iff]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    exact (isClosed_le ((continuous_norm.comp ((continuous_apply j).comp
      (continuous_apply i))).pow 2) continuous_const).measurableSet
  have hmeas_sep : MeasurableSet {X : PointSeqInstance d n m | IsSeparated (k := k) X ε} := by
    have heq : {X : PointSeqInstance d n m | IsSeparated (k := k) X ε} =
        ⋂ α : AssignmentMap n m k, ⋂ β : AssignmentMap n m k, ⋂ (_ : α ≠ β),
          {X | ε ≤ seqSqDist (meanSeq X α) (meanSeq X β)} := by ext X; simp [isSeparated_iff]
    rw [heq]
    refine MeasurableSet.iInter fun α ↦ MeasurableSet.iInter fun β ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hcont : Continuous (fun X : PointSeqInstance d n m ↦
        seqSqDist (meanSeq X α) (meanSeq X β)) := by
      simp_rw [seqSqDist_eq_sum]
      refine continuous_finset_sum' Finset.univ fun i _ ↦ ?_
      have hcm : ∀ γ : AssignmentMap n m k,
          Continuous (fun X : PointSeqInstance d n m ↦ meanSeq X γ i) := fun γ ↦ by
        simp_rw [meanSeq_apply, meanCenter_eq_clusterMean]
        exact (continuous_finset_sum' (clusterIndices γ i) fun p _ ↦
          (continuous_apply p.2).comp (continuous_apply p.1)).const_smul
            (((clusterIndices γ i).card : ℝ)⁻¹)
      exact (continuous_norm.comp ((hcm α).sub (hcm β))).pow 2 |>.congr fun X ↦
        (sqEuclidDist_eq_norm_sq _ _).symm
    exact (isClosed_le continuous_const hcont).measurableSet
  have hsep_ge := separation_prob_ge (k := k) hn (X' := X') (ε := ε) hσ
  rw [hsep_prob] at hsep_ge
  have hsep_fail : (perturbedLaw X' σ).real {X | IsSeparated (k := k) X ε}ᶜ ≤
      s ^ (-(d : ℝ) / 2) := by
    have hc := measureReal_compl (μ := perturbedLaw X' σ) hmeas_sep
    rw [probReal_univ] at hc; linarith
  have hinter_ge : 1 - s ^ (-(d : ℝ) / 2) - A⁻¹ ≤
      (perturbedLaw X' σ).real ({X | IsNormalized X B} ∩ {X | IsSeparated (k := k) X ε}) := by
    have hc := measureReal_compl (μ := perturbedLaw X' σ) (hmeas_norm.inter hmeas_sep)
    rw [probReal_univ, Set.compl_inter] at hc
    have hun := measureReal_union_le (μ := perturbedLaw X' σ)
      {X | IsNormalized X B}ᶜ {X | IsSeparated (k := k) X ε}ᶜ
    have hcn : {X : PointSeqInstance d n m | IsNormalized X B}ᶜ =
        {X | ¬IsNormalized X B} := rfl
    rw [hcn] at hc hun
    linarith
  exact hinter_ge.trans (measureReal_mono hgood_sub (measure_ne_top _ _))

/-- **Lemma `prob_steps`** (`main.tex:339-348`): there exists a universal constant `a₁ > 0`
(explicitly `a₁ = 224`) such that for all `d ≥ 2`, `1 ≤ n`, `1 ≤ m`, `1 ≤ k ≤ m`,
`X' ∈ ([0, 1]^d)^{nm}`, `0 < σ ≤ 1`, and `s ≥ 1`, DBA converges in at most
`s * (a₁ n² m^(8n/d + 5) d³ k⁵ (ln(nm))³ / σ²)` steps with probability at least
`1 - s^(-d/2) - (2n)^(-dk) - 2^(-8mdk²)`. -/
theorem dba_smoothed_tail_bound :
    ∃ a₁ : ℝ, 0 < a₁ ∧
      ∀ {d n m k : ℕ}, 2 ≤ d → 1 ≤ n → 1 ≤ m → 1 ≤ k → k ≤ m →
        ∀ {X' : PointSeqInstance d n m} {σ s : ℝ},
          InUnitCube X' → 0 < σ → σ ≤ 1 → 1 ≤ s →
          1 - s ^ (-(d : ℝ) / 2) - ((2 * (n : ℝ)) ^ (d * k))⁻¹ -
              ((2 : ℝ) ^ (8 * m * d * k ^ 2))⁻¹ ≤
            (perturbedLaw X' σ).real
              {X | (dbaMaxSteps k X : ℝ) ≤
                s * (a₁ * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 5) *
                  (d : ℝ) ^ 3 * (k : ℝ) ^ 5 *
                  (Real.log ((n * m : ℕ) : ℝ)) ^ 3 / σ ^ 2)} := by
  refine ⟨224, by norm_num, ?_⟩
  intro d n m k hd hn hm hk hkm X' σ s hX' hσ hσ1 hs
  have := isProbabilityMeasure_perturbedLaw X' σ
  by_cases hnm : 2 ≤ n * m
  · have hprod := dba_smoothed_tail_product hd hn hm hk hnm hX' hσ hσ1 hs
    have hL_half : (1 / 2 : ℝ) < Real.log ((n * m : ℕ) : ℝ) := by
      have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ ((n * m : ℕ) : ℝ) by exact_mod_cast hnm)
      linarith [Real.log_two_gt_d9]
    have hA_le : (((2 * (n : ℝ)) ^ (d * k) * (2 : ℝ) ^ (8 * m * d * k ^ 2))⁻¹) ≤
        ((2 * (n : ℝ)) ^ (d * k))⁻¹ + ((2 : ℝ) ^ (8 * m * d * k ^ 2))⁻¹ := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * m * d * k ^ 2) := one_le_pow₀ (by norm_num)
      have h2 : ((2 * (n : ℝ)) ^ (d * k) * (2 : ℝ) ^ (8 * m * d * k ^ 2))⁻¹ ≤
          ((2 * (n : ℝ)) ^ (d * k))⁻¹ := by
        rw [mul_inv]
        exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h1)
      linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (8 * m * d * k ^ 2))⁻¹ by positivity]
    have hK_le :
        s * (112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
          (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * (Real.log ((n * m : ℕ) : ℝ)) ^ 2 / σ ^ 2) ≤
        s * (224 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 5) *
          (d : ℝ) ^ 3 * (k : ℝ) ^ 5 * (Real.log ((n * m : ℕ) : ℝ)) ^ 3 / σ ^ 2) := by
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) ≤
          (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 5) :=
        Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      have h2 : (d : ℝ) ^ 2 * (k : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 * (k : ℝ) ^ 5 := by
        have hd3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
        have hk5 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 5 := pow_le_pow_right₀ hk1 (by norm_num : 3 ≤ 5)
        exact mul_le_mul hd3 hk5 (by positivity) (by positivity)
      have h3 : (112 : ℝ) * (Real.log ((n * m : ℕ) : ℝ)) ^ 2 ≤
          224 * (Real.log ((n * m : ℕ) : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ 2 * Real.log ((n * m : ℕ) : ℝ) := by linarith
        nlinarith [sq_nonneg (Real.log ((n * m : ℕ) : ℝ))]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg σ)) (by linarith)
      have hp1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n : ℝ))
      have hp2 := mul_le_mul hp1 h2 (by positivity) (by positivity)
      have hp3 := mul_le_mul hp2 h3 (by positivity) (by positivity)
      nlinarith
    have hsub : {X : PointSeqInstance d n m | (dbaMaxSteps k X : ℝ) ≤
          s * (112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
            (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * (Real.log ((n * m : ℕ) : ℝ)) ^ 2 / σ ^ 2)} ⊆
        {X | (dbaMaxSteps k X : ℝ) ≤
          s * (224 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 5) *
            (d : ℝ) ^ 3 * (k : ℝ) ^ 5 * (Real.log ((n * m : ℕ) : ℝ)) ^ 3 / σ ^ 2)} :=
      fun _ hX ↦ hX.trans hK_le
    linarith [measureReal_mono (μ := perturbedLaw X' σ) hsub (measure_ne_top _ _)]
  · -- Degenerate boundary `n * m = 1` (hence `n = m = k = 1`): `dbaMaxSteps 1 X = 0` everywhere!
    have hm1 : m = 1 := by nlinarith
    have hk1 : k = 1 := by omega
    subst hm1; subst hk1
    have huniv : {X : PointSeqInstance d n 1 | (dbaMaxSteps 1 X : ℝ) ≤
          s * (224 * (n : ℝ) ^ 2 * (1 : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 5) *
            (d : ℝ) ^ 3 * (1 : ℝ) ^ 5 * (Real.log ((n * 1 : ℕ) : ℝ)) ^ 3 / σ ^ 2)} = Set.univ := by
      ext X
      simp only [mem_ofPred_eq, mem_univ, iff_true, dbaMaxSteps_eq_zero_of_m_one, Nat.cast_zero]
      have hn1 : n = 1 := by nlinarith
      subst hn1; simp
    simp only [Nat.cast_one]
    rw [huniv, probReal_univ]
    have h1 : 0 ≤ s ^ (-(d : ℝ) / 2) := by positivity
    have h2 : 0 ≤ ((2 * (n : ℝ)) ^ (d * 1))⁻¹ := by positivity
    have h3 : 0 ≤ ((2 : ℝ) ^ (8 * 1 * d * 1 ^ 2))⁻¹ := by positivity
    linarith

/-- Elementary harmonic series bound `∑ r ∈ Icc 1 N, (r : ℝ)⁻¹ ≤ 1 + Real.log N` for `N ≥ 1`. -/
private theorem harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) by positivity)
      rw [Real.log_div hkpos.ne' (by positivity)] at h1
      have heq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(((k : ℝ) + 1)⁻¹) := by field_simp; ring
      push_cast
      linarith
    linarith

/-- Pure algebraic assembly for Step 4 of Theorem `thm:mainsmooth`. -/
private theorem expected_dba_step4_assembly {d n m k M_nat : ℕ} {C_wc σ : ℝ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) (hnm : 2 ≤ n * m)
    (hC_wc_ge1 : 1 ≤ C_wc) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hM_nat_ge1 : 1 ≤ M_nat)
    (hM_nat_le : (M_nat : ℝ) ≤ 2 * (C_wc * ((2 * (n : ℝ)) ^ (d * k) *
      (2 : ℝ) ^ (8 * m * d * k ^ 2)))) :
    let L := Real.log ((n * m : ℕ) : ℝ)
    let K_tight := 112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
      (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * L ^ 2 / σ ^ 2
    let Target := (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) *
      (d : ℝ) ^ 4 * (k : ℝ) ^ 6 * L ^ 4 / σ ^ 2
    2 * K_tight + (K_tight * (1 + Real.log (M_nat : ℝ)) + 2 * C_wc) ≤
      (448 + 224 * (12 + 2 * Real.log (2 * C_wc)) + 2 * C_wc) * Target := by
  intro L K_tight Target
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hnm)
  have hL_half : (1 / 2 : ℝ) < L := by linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hσ2_le : σ ^ 2 ≤ 1 := by
    have h := mul_le_mul hσ1 hσ1 hσ.le zero_le_one
    simpa [sq] using h
  have hlog2C_nn : 0 ≤ Real.log (2 * C_wc) := Real.log_nonneg (by linarith)
  set A : ℝ := (2 * (n : ℝ)) ^ (d * k) * (2 : ℝ) ^ (8 * m * d * k ^ 2)
  have hA_gt1 : 1 < A := by
    dsimp only [A]
    have h1 : (1 : ℝ) ≤ (2 * (n : ℝ)) ^ (d * k) := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (8 * m * d * k ^ 2) := one_lt_pow₀ (by norm_num) (by positivity)
    exact one_lt_mul_of_le_of_lt h1 h2
  have hmdk : (1 : ℝ) ≤ (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm1 (by linarith))
      (one_le_pow₀ hk1)
  have hlogM_le : 1 + Real.log (M_nat : ℝ) ≤
      (12 + 2 * Real.log (2 * C_wc)) * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by
    have h1 : Real.log (M_nat : ℝ) ≤ Real.log (2 * C_wc) + Real.log A := by
      have h := Real.log_le_log (Nat.cast_pos.mpr hM_nat_ge1) hM_nat_le
      rw [← mul_assoc, Real.log_mul (by positivity) (by linarith)] at h
      exact h
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * L := by
      have h2n_le : 2 * n ≤ (n * m) ^ 2 := by
        calc 2 * n ≤ (n * m) * n := Nat.mul_le_mul_right n hnm
          _ ≤ (n * m) * (n * m) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right n hm)
          _ = (n * m) ^ 2 := (sq _).symm
      have h := Real.log_le_log (by positivity)
        (show (2 * (n : ℝ)) ≤ ((n * m : ℕ) : ℝ) ^ 2 by exact_mod_cast h2n_le)
      rw [Real.log_pow] at h; simpa [L] using h
    have hlogA_le : Real.log A ≤ 10 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by
      dsimp only [A]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      have hdk : (d : ℝ) * (k : ℝ) ≤ (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 := by
        have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          simpa [sq] using mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg k)
        have hs1 : (d : ℝ) * (k : ℝ) ≤ (d : ℝ) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hk2 (by positivity)
        have hs2 : (d : ℝ) * (k : ℝ) ^ 2 ≤ (m : ℝ) * ((d : ℝ) * (k : ℝ) ^ 2) :=
          le_mul_of_one_le_left (by positivity) hm1
        linarith
      have ht1 : (d : ℝ) * (k : ℝ) * Real.log (2 * (n : ℝ)) ≤
          2 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by
        calc (d : ℝ) * (k : ℝ) * Real.log (2 * (n : ℝ))
            ≤ ((m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2) * (2 * L) :=
              mul_le_mul hdk hlog2n (Real.log_nonneg (by linarith)) (by positivity)
          _ = 2 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by ring
      have ht2 : 8 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * Real.log 2 ≤
          8 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L :=
        mul_le_mul_of_nonneg_left hL_ge (by positivity)
      linarith
    have h1L : (1 : ℝ) ≤ 2 * L := by linarith
    have hone_le : (1 : ℝ) ≤ 2 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2) * (2 * L) :=
            mul_le_mul hmdk h1L (by norm_num) (by positivity)
        _ = 2 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by ring
    have hlogC_le : Real.log (2 * C_wc) ≤
        2 * Real.log (2 * C_wc) * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by
      calc Real.log (2 * C_wc) = Real.log (2 * C_wc) * 1 := by ring
        _ ≤ Real.log (2 * C_wc) * (2 * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L) :=
            mul_le_mul_of_nonneg_left hone_le hlog2C_nn
        _ = 2 * Real.log (2 * C_wc) * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by ring
    linarith
  have hKT_le : K_tight * ((m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L) ≤ 224 * Target := by
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmpow : (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) * (m : ℝ) ≤
        (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) := by
      have heq5 : (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) * (m : ℝ) =
          (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 5) := by
        conv_rhs =>
          rw [show (8 * (n : ℝ) / (d : ℝ) + 5 : ℝ) = (8 * (n : ℝ) / (d : ℝ) + 4) + 1 by ring,
            Real.rpow_add hmpos, Real.rpow_one]
      rw [heq5]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hdk : (d : ℝ) ^ 3 * (k : ℝ) ^ 5 ≤ (d : ℝ) ^ 4 * (k : ℝ) ^ 6 :=
      mul_le_mul (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 4))
        (pow_le_pow_right₀ hk1 (by norm_num : 5 ≤ 6)) (by positivity) (by positivity)
    have hL34 : (112 : ℝ) * L ^ 3 ≤ 224 * L ^ 4 := by
      calc (112 : ℝ) * L ^ 3 = 112 * L ^ 3 * 1 := by ring
        _ ≤ 112 * L ^ 3 * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 224 * L ^ 4 := by ring
    dsimp only [K_tight, Target]
    rw [div_mul_eq_mul_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
    have hp1 := mul_le_mul_of_nonneg_left hmpow (sq_nonneg (n : ℝ))
    have hp2 := mul_le_mul hp1 hdk (by positivity) (by positivity)
    have hp3 := mul_le_mul hp2 hL34 (by positivity) (by positivity)
    calc 112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) * (d : ℝ) ^ 2 *
            (k : ℝ) ^ 3 * L ^ 2 * ((m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L)
        = (n : ℝ) ^ 2 * ((m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) * (m : ℝ)) *
            ((d : ℝ) ^ 3 * (k : ℝ) ^ 5) * (112 * L ^ 3) := by ring
      _ ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) *
            ((d : ℝ) ^ 4 * (k : ℝ) ^ 6) * (224 * L ^ 4) := hp3
      _ = 224 * ((n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) *
            (d : ℝ) ^ 4 * (k : ℝ) ^ 6 * L ^ 4) := by ring
  have hK_nn : 0 ≤ K_tight := by
    dsimp only [K_tight]
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hK_le_Target : K_tight ≤ 224 * Target := by
    have hmdkL : (1 : ℝ) ≤ (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L := by
      have hmdk2 : (2 : ℝ) ≤ (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 := by
        calc (2 : ℝ) = 1 * 2 * 1 := by ring
          _ ≤ (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 :=
              mul_le_mul (mul_le_mul hm1 hd2 (by norm_num) (by positivity))
                (one_le_pow₀ hk1) (by norm_num) (by positivity)
      calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
        _ ≤ ((m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2) * L :=
            mul_le_mul hmdk2 hL_half.le (by norm_num) (by positivity)
    exact (le_mul_of_one_le_right hK_nn hmdkL).trans hKT_le
  have hone_le_Target : 1 ≤ Target := by
    dsimp only [Target]
    have hmpow : (1 : ℝ) ≤ (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) :=
      Real.one_le_rpow hm1 (by positivity)
    have hL4 : (1 / 16 : ℝ) ≤ L ^ 4 := by
      calc (1 / 16 : ℝ) = (1 / 2) ^ 4 := by norm_num
        _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL_half.le 4
    have hd4 : (16 : ℝ) ≤ (d : ℝ) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (d : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hd2 4
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 4 * L ^ 4 := by
      calc (1 : ℝ) = 16 * (1 / 16) := by norm_num
        _ ≤ (d : ℝ) ^ 4 * L ^ 4 := mul_le_mul hd4 hL4 (by norm_num) (by positivity)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) * (k : ℝ) ^ 6 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) hmpow) (one_le_pow₀ hk1)
    have hnum : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) *
        (d : ℝ) ^ 4 * (k : ℝ) ^ 6 * L ^ 4 := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) * (k : ℝ) ^ 6) *
              ((d : ℝ) ^ 4 * L ^ 4) := mul_le_mul h2 h1 (by norm_num) (by positivity)
        _ = (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) *
              (d : ℝ) ^ 4 * (k : ℝ) ^ 6 * L ^ 4 := by ring
    exact (one_le_div (sq_pos_of_pos hσ)).mpr (hσ2_le.trans hnum)
  have hstep1 : K_tight * (1 + Real.log (M_nat : ℝ)) ≤
      (224 * (12 + 2 * Real.log (2 * C_wc))) * Target := by
    calc K_tight * (1 + Real.log (M_nat : ℝ))
        ≤ K_tight * ((12 + 2 * Real.log (2 * C_wc)) * (m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L) :=
          mul_le_mul_of_nonneg_left hlogM_le hK_nn
      _ = (12 + 2 * Real.log (2 * C_wc)) * (K_tight * ((m : ℝ) * (d : ℝ) * (k : ℝ) ^ 2 * L)) := by
          ring
      _ ≤ (12 + 2 * Real.log (2 * C_wc)) * (224 * Target) :=
          mul_le_mul_of_nonneg_left hKT_le (by positivity)
      _ = (224 * (12 + 2 * Real.log (2 * C_wc))) * Target := by ring
  have h2C : 2 * C_wc ≤ 2 * C_wc * Target :=
    le_mul_of_one_le_right (by linarith) hone_le_Target
  linarith

/-- **Theorem `thm:mainsmooth`** (`main.tex:301-304, 351-363`): there exists a universal constant
`C > 0` such that for all `d ≥ 2`, `1 ≤ n`, `1 ≤ m`, `1 ≤ k`, `X' ∈ ([0, 1]^d)^{nm}`, and
`0 < σ ≤ 1`, the expected number of iterations until DBA converges satisfies
`𝔼[dbaMaxSteps k X] ≤ C * (n² m^(8n/d + 6) d⁴ k⁶ (ln(nm))⁴ / σ²)`. -/
theorem expected_dba_iterations_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d n m k : ℕ}, 2 ≤ d → 1 ≤ n → 1 ≤ m → 1 ≤ k →
        ∀ {X' : PointSeqInstance d n m} {σ : ℝ},
          InUnitCube X' → 0 < σ → σ ≤ 1 →
          ∫ X, (dbaMaxSteps k X : ℝ) ∂perturbedLaw X' σ ≤
            C * ((n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) *
              (d : ℝ) ^ 4 * (k : ℝ) ^ 6 *
              (Real.log ((n * m : ℕ) : ℝ)) ^ 4 / σ ^ 2) := by
  obtain ⟨C_wc, hC_wc_ge1, hC_wc⟩ := dbaMaxSteps_le_exp_bound
  -- Explicit universal constant combining head `2 * K_tight`, harmonic `K_tight * (1 + log M_nat)`,
  -- and tail `2 * C_wc`!
  let C_smooth : ℝ := 448 + 224 * (12 + 2 * Real.log (2 * C_wc)) + 2 * C_wc
  have hlog2C_nn : 0 ≤ Real.log (2 * C_wc) := Real.log_nonneg (by linarith)
  refine ⟨C_smooth, by dsimp only [C_smooth]; positivity, ?_⟩
  intro d n m k hd hn hm hk X' σ hX' hσ hσ1
  have := isProbabilityMeasure_perturbedLaw X' σ
  by_cases hnm : 2 ≤ n * m
  · set L : ℝ := Real.log ((n * m : ℕ) : ℝ)
    have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hnm)
    have hL_half : (1 / 2 : ℝ) < L := by linarith [Real.log_two_gt_d9]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hσ2_le : σ ^ 2 ≤ 1 := by
      have h := mul_le_mul hσ1 hσ1 hσ.le zero_le_one
      simpa [sq] using h
    set A : ℝ := (2 * (n : ℝ)) ^ (d * k) * (2 : ℝ) ^ (8 * m * d * k ^ 2)
    have hA_gt1 : 1 < A := by
      dsimp only [A]
      have h1 : (1 : ℝ) ≤ (2 * (n : ℝ)) ^ (d * k) := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) < (2 : ℝ) ^ (8 * m * d * k ^ 2) := one_lt_pow₀ (by norm_num) (by positivity)
      exact one_lt_mul_of_le_of_lt h1 h2
    set M_wc : ℝ := C_wc * A
    have hM_wc_ge1 : 1 ≤ M_wc := one_le_mul_of_one_le_of_one_le hC_wc_ge1 hA_gt1.le
    set M_nat : ℕ := Nat.ceil M_wc
    have hM_nat_ge1 : 1 ≤ M_nat := Nat.one_le_iff_ne_zero.mpr (by
      intro h; have hle : M_wc ≤ (M_nat : ℝ) := Nat.le_ceil M_wc
      rw [h] at hle; norm_num at hle; linarith)
    have hM_nat_le : (M_nat : ℝ) ≤ 2 * M_wc := by
      have := Nat.ceil_lt_add_one (show 0 ≤ M_wc by linarith)
      linarith
    have hdba_le : ∀ X : PointSeqInstance d n m, dbaMaxSteps k X ≤ M_nat := fun X ↦ by
      have h1 := hC_wc (by omega : 1 ≤ d) hn hm hk X
      have h2 : (dbaMaxSteps k X : ℝ) ≤ M_wc := by simpa [M_wc, A, mul_assoc] using h1
      exact_mod_cast h2.trans (Nat.le_ceil M_wc)
    -- Step 1: Exact layer-cake identity `∫ X, dbaMaxSteps k X = ∑ i ∈ Icc 1 M_nat, ℙ(i ≤
    -- dbaMaxSteps)`.
    have hlayer : ∫ X, (dbaMaxSteps k X : ℝ) ∂perturbedLaw X' σ =
        ∑ i ∈ Finset.Icc 1 M_nat, (perturbedLaw X' σ).real {X | i ≤ dbaMaxSteps k X} := by
      have hfun : (fun X : PointSeqInstance d n m ↦ (dbaMaxSteps k X : ℝ)) =
          fun X ↦ ∑ i ∈ Finset.Icc 1 M_nat,
            ({Y : PointSeqInstance d n m | i ≤ dbaMaxSteps k Y}).indicator
              (1 : PointSeqInstance d n m → ℝ) X := by
        funext X
        have hsum_ind : ∑ i ∈ Finset.Icc 1 M_nat,
            ({Y : PointSeqInstance d n m | i ≤ dbaMaxSteps k Y}).indicator
              (1 : PointSeqInstance d n m → ℝ) X =
            ∑ i ∈ (Finset.Icc 1 M_nat).filter (fun i ↦ i ≤ dbaMaxSteps k X), (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : i ≤ dbaMaxSteps k X <;> simp [Set.indicator, h]
        have hfilt : (Finset.Icc 1 M_nat).filter (fun i ↦ i ≤ dbaMaxSteps k X) =
            Finset.Icc 1 (dbaMaxSteps k X) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
          have := hdba_le X; omega
        rw [hsum_ind, hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
          Nat.add_sub_cancel]
      rw [hfun, integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact integral_indicator_one (measurableSet_le_dbaMaxSteps hn i)
      · intro i _
        exact (integrable_const (1 : ℝ)).indicator (measurableSet_le_dbaMaxSteps hn i)
    rw [hlayer]
    -- Step 2: Split sum at `K_nat := Nat.ceil K_tight`!
    set K_tight : ℝ := 112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
      (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * L ^ 2 / σ ^ 2
    have hK_ge1 : 1 ≤ K_tight := by
      dsimp only [K_tight]
      have hm_pow : (1 : ℝ) ≤ (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) :=
        Real.one_le_rpow hm1 (by positivity)
      have hL2 : (1 / 4 : ℝ) ≤ L ^ 2 := by
        calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
          _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL_half.le 2
      have hd2_sq : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hd2 2
      have hdL : (1 : ℝ) ≤ (d : ℝ) ^ 2 * L ^ 2 := by
        calc (1 : ℝ) = 4 * (1 / 4) := by norm_num
          _ ≤ (d : ℝ) ^ 2 * L ^ 2 := mul_le_mul hd2_sq hL2 (by norm_num) (by positivity)
      have hnmk : (1 : ℝ) ≤ 112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
          (k : ℝ) ^ 3 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn1)) hm_pow)
          (one_le_pow₀ hk1)
      have hnum : (1 : ℝ) ≤ 112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
          (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * L ^ 2 := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) * (k : ℝ) ^ 3) *
                ((d : ℝ) ^ 2 * L ^ 2) := mul_le_mul hnmk hdL (by norm_num) (by positivity)
          _ = 112 * (n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 4) *
                (d : ℝ) ^ 2 * (k : ℝ) ^ 3 * L ^ 2 := by ring
      exact (one_le_div (sq_pos_of_pos hσ)).mpr (hσ2_le.trans hnum)
    set K_nat : ℕ := Nat.ceil K_tight
    have hK_nat_ge1 : 1 ≤ K_nat := Nat.one_le_iff_ne_zero.mpr (by
      intro h; have hle : K_tight ≤ (K_nat : ℝ) := Nat.le_ceil K_tight
      rw [h] at hle; norm_num at hle; linarith)
    have hK_nat_le : (K_nat : ℝ) ≤ 2 * K_tight := by
      have := Nat.ceil_lt_add_one (show 0 ≤ K_tight by linarith)
      linarith
    have hsplit :
        ∑ i ∈ Finset.Icc 1 M_nat, (perturbedLaw X' σ).real {X | i ≤ dbaMaxSteps k X} ≤
        (K_nat : ℝ) +
          ∑ i ∈ Finset.Icc (K_nat + 1) M_nat,
            (K_tight / ((i : ℝ) - 1) + A⁻¹) := by
      have hpart : Finset.Icc 1 M_nat =
          (Finset.Icc 1 (min K_nat M_nat)) ∪ (Finset.Icc (K_nat + 1) M_nat) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (min K_nat M_nat)) (Finset.Icc (K_nat + 1) M_nat) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      refine add_le_add ?_ ?_
      · calc ∑ i ∈ Finset.Icc 1 (min K_nat M_nat),
              (perturbedLaw X' σ).real {X | i ≤ dbaMaxSteps k X}
            ≤ ∑ _i ∈ Finset.Icc 1 (min K_nat M_nat), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
          _ = ((min K_nat M_nat : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
          _ ≤ (K_nat : ℝ) := by exact_mod_cast Nat.min_le_left K_nat M_nat
      · refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_gt : K_nat + 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi1_ge : K_tight ≤ (i : ℝ) - 1 := by
          have h1 : (K_nat : ℝ) ≤ (i : ℝ) - 1 := by
            have : K_nat + 1 ≤ i := hi_gt
            have : (K_nat : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast this
            linarith
          exact (Nat.le_ceil K_tight).trans h1
        set si : ℝ := ((i : ℝ) - 1) / K_tight
        have hsi_ge1 : 1 ≤ si := (one_le_div (by linarith)).mpr hi1_ge
        have htail := dba_smoothed_tail_product hd hn hm hk hnm hX' hσ hσ1 hsi_ge1
        have hsiK : si * K_tight = (i : ℝ) - 1 := div_mul_cancel₀ _ (by linarith)
        have hsub : {X : PointSeqInstance d n m | i ≤ dbaMaxSteps k X} ⊆
            {X | (dbaMaxSteps k X : ℝ) ≤ si * K_tight}ᶜ := by
          intro X hX
          simp only [mem_compl_iff, mem_ofPred_eq, not_le, hsiK]
          have : (i : ℝ) ≤ (dbaMaxSteps k X : ℝ) := by exact_mod_cast hX
          linarith
        have hmeas_good : MeasurableSet
            {X : PointSeqInstance d n m | (dbaMaxSteps k X : ℝ) ≤ si * K_tight} := by
          have heq : {X : PointSeqInstance d n m | (dbaMaxSteps k X : ℝ) ≤ si * K_tight} =
              {X | i ≤ dbaMaxSteps k X}ᶜ := by
            ext X
            simp only [mem_ofPred_eq, mem_compl_iff, not_le, hsiK]
            constructor
            · intro h; by_contra hle
              have : (i : ℝ) ≤ (dbaMaxSteps k X : ℝ) := by exact_mod_cast (not_lt.mp hle)
              linarith
            · intro h
              have : dbaMaxSteps k X + 1 ≤ i := h
              have : (dbaMaxSteps k X : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast this
              linarith
          rw [heq]
          exact (measurableSet_le_dbaMaxSteps hn i).compl
        have hprob_le : (perturbedLaw X' σ).real {X | i ≤ dbaMaxSteps k X} ≤
            si ^ (-(d : ℝ) / 2) + A⁻¹ := by
          have hc := measureReal_compl (μ := perturbedLaw X' σ) hmeas_good
          rw [probReal_univ] at hc
          have hm' := measureReal_mono (μ := perturbedLaw X' σ) hsub (measure_ne_top _ _)
          linarith
        have hsi_pow : si ^ (-(d : ℝ) / 2) ≤ K_tight / ((i : ℝ) - 1) := by
          have h1 : si ^ (-(d : ℝ) / 2) ≤ si ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hsi_ge1 (by linarith)
          rw [Real.rpow_neg_one] at h1
          simpa [si, inv_div] using h1
        linarith
    -- Step 3: Bound harmonic sum `≤ K_tight * (1 + log M_nat)` and tail sum `≤ 2 * C_wc`!
    have hharm : ∑ i ∈ Finset.Icc (K_nat + 1) M_nat, (K_tight / ((i : ℝ) - 1) + A⁻¹) ≤
        K_tight * (1 + Real.log (M_nat : ℝ)) + 2 * C_wc := by
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · have heq : ∑ i ∈ Finset.Icc (K_nat + 1) M_nat, K_tight / ((i : ℝ) - 1) =
            K_tight * ∑ i ∈ Finset.Icc (K_nat + 1) M_nat, ((i - 1 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have h1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
          rw [div_eq_mul_inv, Nat.cast_sub h1, Nat.cast_one]
        rw [heq]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have hshift : ∑ i ∈ Finset.Icc (K_nat + 1) M_nat, ((i - 1 : ℕ) : ℝ)⁻¹ ≤
            ∑ r ∈ Finset.Icc 1 M_nat, (r : ℝ)⁻¹ := by
          have hinj : ∑ r ∈ (Finset.Icc (K_nat + 1) M_nat).image (fun i : ℕ ↦ i - 1), (r : ℝ)⁻¹ =
              ∑ i ∈ Finset.Icc (K_nat + 1) M_nat, ((i - 1 : ℕ) : ℝ)⁻¹ :=
            Finset.sum_image fun a ha b hb hab ↦ by
              have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
          rw [← hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro r hr
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
          simp only [Finset.mem_Icc] at hi ⊢; omega
        exact hshift.trans (harmonic_sum_le_one_add_log hM_nat_ge1)
      · rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc (K_nat + 1) M_nat).card : ℝ) ≤ (M_nat : ℝ) := by
          have : (Finset.Icc (K_nat + 1) M_nat).card ≤ M_nat := by rw [Nat.card_Icc]; omega
          exact_mod_cast this
        calc ((Finset.Icc (K_nat + 1) M_nat).card : ℝ) * A⁻¹
            ≤ (M_nat : ℝ) * A⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ ≤ (2 * (C_wc * A)) * A⁻¹ := mul_le_mul_of_nonneg_right hM_nat_le (by positivity)
          _ = 2 * C_wc := by field_simp [show A ≠ 0 by linarith]
    -- Step 4: Combine via `expected_dba_step4_assembly`!
    have hstep4 := expected_dba_step4_assembly hd hn hm hk hnm hC_wc_ge1 hσ hσ1 hM_nat_ge1 hM_nat_le
    calc ∑ i ∈ Finset.Icc 1 M_nat, (perturbedLaw X' σ).real {X | i ≤ dbaMaxSteps k X}
        ≤ (K_nat : ℝ) + (K_tight * (1 + Real.log (M_nat : ℝ)) + 2 * C_wc) :=
          hsplit.trans (add_le_add le_rfl hharm)
      _ ≤ 2 * K_tight + (K_tight * (1 + Real.log (M_nat : ℝ)) + 2 * C_wc) :=
          add_le_add hK_nat_le le_rfl
      _ ≤ C_smooth * ((n : ℝ) ^ 2 * (m : ℝ) ^ (8 * (n : ℝ) / (d : ℝ) + 6) *
            (d : ℝ) ^ 4 * (k : ℝ) ^ 6 * L ^ 4 / σ ^ 2) := hstep4
  · -- Degenerate boundary `n * m = 1` (`n = m = 1`): `dbaMaxSteps k X = 0` everywhere!
    have hm1 : m = 1 := by nlinarith
    have hn1 : n = 1 := by nlinarith
    subst hm1; subst hn1
    simp [dbaMaxSteps_eq_zero_of_m_one]

/-! ### Part 5: Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate witness for Section 3 (`d = 2, n = 1, m = 2, k = 2, σ = 1/2`):
two distinct points `(0, 0)` and `(1, 1)` in `[0, 1]^2` with positive Gaussian perturbation. -/
theorem exists_nontrivial_smoothed_instance :
    ∃ (X' : PointSeqInstance 2 1 2) (σ : ℝ),
      InUnitCube X' ∧ 0 < σ ∧ σ ≤ 1 ∧ X' 0 0 ≠ X' 0 1 ∧
      IsProbabilityMeasure (perturbedLaw X' σ) := by
  let p0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  let X' : PointSeqInstance 2 1 2 := fun _ t ↦ match t with | 0 => p0 | 1 => p1
  refine ⟨X', 1 / 2, ?_, by norm_num, by norm_num, ?_, isProbabilityMeasure_perturbedLaw X' _⟩
  · intro i j r
    fin_cases i; fin_cases j <;> fin_cases r <;> simp [X', p0, p1]
  · intro h
    have h0 : X' 0 0 0 = X' 0 1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [X', p0, p1] at h0

end Papers.arxiv_2401_05841
