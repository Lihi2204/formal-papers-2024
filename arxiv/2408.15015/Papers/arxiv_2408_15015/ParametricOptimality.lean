module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.ParametricBase

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Double-Minimization Variational Characterization and Implicit OAM Optimality

Existence, strict positivity, and uniqueness of the optimal tilted channel `oamNextChannel` and
implicit output marginal `oamNextMarginal`, Newton root characterization
`namRootMap_oamNextMarginal`, global attainment of `rdpfDoubleObj`, and the parametric
double-minimization characterization `rdpfReal_eq_doubleMin` of the rate-distortion-perception
function.

## Main declarations
* `rdpfDoubleObjReal_sub_tilted_eq`, `isMin_rdpfDoubleObj_left_of_tilted_fixedPoint`,
  `existsUnique_minimizer_rdpfDoubleObj_left`, `existsUnique_oamImplicitMarginal`,
  `oamNextMarginal_spec`, `oamNextMarginal_eq`, `rdpfDoubleObj_oamNextChannel_le`,
  `namRootMap_oamNextMarginal`.
* `exists_minimizer_rdpfDoubleObj`, `rdpfReal_eq_doubleMin`.

## Source correspondence (`main.tex`)
* `\label{lemma:DoubleMinimization}`, `\label{eq: double_min}`, `\label{eq: optimization qx}`,
  `\label{eq: ParametricQ}`, `\label{eq: optimization Qxx - A}`, `\label{eq: MarginalQ}`, and
  `\label{proof: Minimization Conditions}` (`lines 287–313, 872–913`).
* `\label{eq:rec_unfold}` (`lines 371–378`) and `\label{lemma: Newton-Function Definition}`
  (`lines 388–397`): `existsUnique_oamImplicitMarginal`, `namRootMap_oamNextMarginal`.

## Formalization notes
* None in core parametric double-minimization and OAM step theory; dual reformulation, KKT
  coefficient optimality, and the stopping-criterion rate-bound note live in
  `Papers/arxiv-2408.15015/StoppingBounds.lean`. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Variational Tilted-Channel Optimality and Implicit OAM Step -/

section ImplicitOAMStep
variable {X : Type*} [Fintype X]

private def jointChannelKLReal (p_X : PMF X) (Q' Q : DiscreteChannel X X) : ℝ :=
  ∑ x : X, ∑ y : X, (p_X x).toReal * (Q' x y).toReal * Real.log ((Q' x y).toReal / (Q x y).toReal)

private lemma jointChannelKLReal_nonneg_and_eq_zero_iff {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (Q' : DiscreteChannel X X) {Q : DiscreteChannel X X} (hQ : ∀ x y, Q x y ≠ 0) :
    0 ≤ jointChannelKLReal p_X Q' Q ∧ (jointChannelKLReal p_X Q' Q = 0 ↔ Q' = Q) := by
  have hrow_eq (x : X) :
      ∑ y : X, (Q' x y).toReal * Real.log ((Q' x y).toReal / (Q x y).toReal) =
        ∑ y : X, (Q x y).toReal * klFun ((Q' x y).toReal / (Q x y).toReal) := by
    have hpt (y : X) : (Q' x y).toReal * Real.log ((Q' x y).toReal / (Q x y).toReal) =
        (Q x y).toReal * klFun ((Q' x y).toReal / (Q x y).toReal) -
          (Q x y).toReal + (Q' x y).toReal := by
      have hw := ENNReal.toReal_pos (hQ x y) ((Q x).apply_ne_top y)
      rcases (ENNReal.toReal_nonneg (a := Q' x y)).eq_or_lt with hu0 | _
      · simp [← hu0, klFun_zero]
      · rw [klFun_apply]; field_simp [hw.ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, (Q x).sum_toReal_eq_one,
      (Q' x).sum_toReal_eq_one, sub_add_cancel]
  have hterm_nn (x y : X) : 0 ≤ (p_X x).toReal * ((Q x y).toReal *
      klFun ((Q' x y).toReal / (Q x y).toReal)) :=
    mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
  have hsum_eq : jointChannelKLReal p_X Q' Q = ∑ x : X, ∑ y : X,
      (p_X x).toReal * ((Q x y).toReal * klFun ((Q' x y).toReal / (Q x y).toReal)) := by
    dsimp [jointChannelKLReal]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, hrow_eq x]
  rw [hsum_eq]
  refine ⟨Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hterm_nn x y, fun h0 ↦ ?_,
    fun heq ↦ ?_⟩
  · ext x y
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
      Finset.sum_nonneg fun y' _ ↦ hterm_nn x' y').mp h0 x (Finset.mem_univ x)
    have hxy := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hterm_nn x y').mp hx y
      (Finset.mem_univ y)
    have hpx := ENNReal.toReal_pos (hp x) (p_X.apply_ne_top x)
    have hQx := ENNReal.toReal_pos (hQ x y) ((Q x).apply_ne_top y)
    have hkl0 : klFun ((Q' x y).toReal / (Q x y).toReal) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left hpx.ne')).resolve_left hQx.ne'
    exact (ENNReal.toReal_eq_toReal_iff' ((Q' x).apply_ne_top y) ((Q x).apply_ne_top y)).mp
      ((div_eq_one_iff_eq hQx.ne').mp
        ((klFun_eq_zero_iff (div_nonneg ENNReal.toReal_nonneg hQx.le)).mp hkl0))
  · subst Q'; refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rw [div_self (ENNReal.toReal_pos (hQ x y) ((Q x).apply_ne_top y)).ne', klFun_one,
      mul_zero, mul_zero]

private lemma sum_two_point_dir [DecidableEq X] {y₁ y₂ : X} (hy : y₁ ≠ y₂) (g : X → ℝ) :
    ∑ y : X, (if y = y₁ then (1 : ℝ) else if y = y₂ then -1 else 0) * g y = g y₁ - g y₂ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hy, Finset.mem_univ y₂⟩)]
  have hrest : ∑ y ∈ (Finset.univ.erase y₁).erase y₂,
      (if y = y₁ then (1 : ℝ) else if y = y₂ then -1 else 0) * g y = 0 :=
    Finset.sum_eq_zero fun y hy_mem ↦ by
      have hy2 : y ≠ y₂ := (Finset.mem_erase.mp hy_mem).1
      have hy1 : y ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).1
      simp [hy1, hy2]
  rw [hrest]; simp only [↓reduceIte, Ne.symm hy]; ring

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Bregman–KL variational identity for the tilted `Q`-step**: whenever
$Q = \mathrm{rdpfTiltedChannel}\,d\,f\,p_X\,s_D\,s_P\,h\,q$ with
$q = \mathrm{channelOutputPMF}\,p_X\,Q$ and $\forall y, h(y) \neq 0$, the difference
`rdpfDoubleObjReal ... Q' h - rdpfDoubleObjReal ... Q h` equals conditional KL plus
$s_P \cdot B_f(q' \Vert q; p_X)$. -/
theorem rdpfDoubleObjReal_sub_tilted_eq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0) (d : X → X → ℝ) (D P s_D s_P : ℝ)
    {h : PMF X} (hh : ∀ y, h y ≠ 0) {Q : DiscreteChannel X X}
    (hQ_eq : Q = rdpfTiltedChannel d f p_X s_D s_P h
      (fun y ↦ (channelOutputPMF p_X Q y).toReal)) (Q' : DiscreteChannel X X) :
    rdpfDoubleObjReal d f p_X D P s_D s_P Q' h - rdpfDoubleObjReal d f p_X D P s_D s_P Q h =
      (∑ x : X, ∑ y : X, (p_X x).toReal * (Q' x y).toReal *
          Real.log ((Q' x y).toReal / (Q x y).toReal)) +
        s_P * pmfFDivBregman f p_X (channelOutputPMF p_X Q')
          (fun y ↦ (channelOutputPMF p_X Q y).toReal) := by
  set q := channelOutputPMF p_X Q; set q' := channelOutputPMF p_X Q'
  set v : X → ℝ := fun y ↦ (q y).toReal
  have hQ_pos : ∀ x y, Q x y ≠ 0 := fun x y ↦ by
    rw [hQ_eq, Ne, rdpfTiltedChannel_eq_zero_iff]; exact hh y
  have hq_eq_m : q = rdpfTiltedMarginal d f p_X s_D s_P h v := by
    dsimp [q, v]; rw [rdpfTiltedMarginal_def, ← hQ_eq]
  have hq_ne : ∀ y, q y ≠ 0 := fun y ↦ by
    rw [hq_eq_m, Ne, rdpfTiltedMarginal_eq_zero_iff]; exact hh y
  have hKL_Q : (channelKL p_X Q h).toReal =
      -s_D * expectedDistortion p_X Q d -
        s_P * (∑ y : X, (q y).toReal * fDivDualTilt f (p_X y).toReal (v y)) -
        ∑ x : X, (p_X x).toReal *
          Real.log (∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i) := by
    have h := (channelKL_rdpfTiltedChannel_toReal d f p_X s_D s_P h v).2
    rwa [← hQ_eq, ← hq_eq_m] at h
  have hKL_Q' : (channelKL p_X Q' h).toReal =
      (∑ x : X, ∑ y : X, (p_X x).toReal * (Q' x y).toReal *
          Real.log ((Q' x y).toReal / (Q x y).toReal)) -
        s_D * expectedDistortion p_X Q' d -
        s_P * (∑ y : X, (q' y).toReal * fDivDualTilt f (p_X y).toReal (v y)) -
        ∑ x : X, (p_X x).toReal *
          Real.log (∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i) := by
    rw [(channelKL_toReal_eq_sum (p_X := p_X) (Q := Q') (h := h) fun _ _ _ _ ↦ hh _).2]
    have hpt (x y : X) : (p_X x).toReal * (Q' x y).toReal *
        Real.log ((Q' x y).toReal / (h y).toReal) =
        (p_X x).toReal * (Q' x y).toReal * Real.log ((Q' x y).toReal / (Q x y).toReal) -
          s_D * ((p_X x).toReal * (Q' x y).toReal * d x y) -
          s_P * ((p_X x).toReal * ((Q' x y).toReal * fDivDualTilt f (p_X y).toReal (v y))) -
          (p_X x).toReal * ((Q' x y).toReal *
            Real.log (∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i)) := by
      by_cases hW0 : (Q' x y).toReal = 0; · simp [hW0]
      · have hhy := ENNReal.toReal_pos (hh y) (h.apply_ne_top y)
        have hQxy := ENNReal.toReal_pos (hQ_pos x y) ((Q x).apply_ne_top y)
        have hZ := sum_pmf_mul_rdpfTiltA_pos d f p_X s_D s_P h v x
        have hA := rdpfTiltA_pos d f p_X s_D s_P v x y
        have hsplit : Real.log ((Q' x y).toReal / (h y).toReal) =
            Real.log ((Q' x y).toReal / (Q x y).toReal) +
              Real.log ((Q x y).toReal / (h y).toReal) := by
          rw [← Real.log_mul (div_ne_zero hW0 hQxy.ne') (div_ne_zero hQxy.ne' hhy.ne')]
          congr 1; field_simp [hQxy.ne', hhy.ne']
        have hdivQ : (Q x y).toReal / (h y).toReal = rdpfTiltA d f p_X s_D s_P v x y /
            ∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i := by
          conv_lhs => rw [hQ_eq, rdpfTiltedChannel_toReal]
          field_simp [hhy.ne', hZ.ne']
        rw [hsplit, hdivQ, Real.log_div hA.ne' hZ.ne', log_rdpfTiltA]; ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hd_sum : ∑ x : X, ∑ y : X, s_D * ((p_X x).toReal * (Q' x y).toReal * d x y) =
        s_D * expectedDistortion p_X Q' d := by
      rw [expectedDistortion_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    have hmarg_sum : ∑ x : X, ∑ y : X,
        s_P * ((p_X x).toReal * ((Q' x y).toReal * fDivDualTilt f (p_X y).toReal (v y))) =
        s_P * ∑ y : X, (q' y).toReal * fDivDualTilt f (p_X y).toReal (v y) := by
      have hs1 : (∑ x : X, ∑ y : X,
          s_P * ((p_X x).toReal * ((Q' x y).toReal * fDivDualTilt f (p_X y).toReal (v y)))) =
          s_P * ∑ x : X, ∑ y : X,
            (p_X x).toReal * ((Q' x y).toReal * fDivDualTilt f (p_X y).toReal (v y)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      rw [hs1]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [q']; rw [toReal_channelOutputPMF_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc ..).symm
    have hZ_sum : ∑ x : X, ∑ y : X, (p_X x).toReal * ((Q' x y).toReal *
        Real.log (∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i)) =
        ∑ x : X, (p_X x).toReal *
          Real.log (∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, (Q' x).sum_toReal_eq_one, one_mul]
    rw [hd_sum, hmarg_sum, hZ_sum]
  have hfdiv_Q : pmfFDivReal f p_X q = fDivCoordSum f (fun y ↦ (p_X y).toReal) v := by
    rw [(pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_ne).2, fDivCoordSum_def]
  have hlin : (∑ y : X, ((q' y).toReal - v y) * fDivDualTilt f (p_X y).toReal (v y)) =
      (∑ y : X, (q' y).toReal * fDivDualTilt f (p_X y).toReal (v y)) -
        ∑ y : X, (q y).toReal * fDivDualTilt f (p_X y).toReal (v y) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by dsimp [v]; ring
  rw [rdpfDoubleObjReal_def, rdpfDoubleObjReal_def, hKL_Q', hKL_Q, pmfFDivBregman_def, hfdiv_Q,
    hlin]; ring

/-- Any channel $Q$ satisfying `Q = rdpfTiltedChannel d f p_X s_D s_P h q_Y` (with $\forall y,
h(y) \neq 0$) strictly minimizes `Q' ↦ rdpfDoubleObj d f p_X D P s_D s_P Q' h`. -/
theorem isMin_rdpfDoubleObj_left_of_tilted_fixedPoint {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) (D P : ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh : ∀ y, h y ≠ 0) {Q : DiscreteChannel X X}
    (hQ_eq : Q = rdpfTiltedChannel d f p_X s_D s_P h
      (fun y ↦ (channelOutputPMF p_X Q y).toReal)) (Q' : DiscreteChannel X X) :
    rdpfDoubleObj d f p_X D P s_D s_P Q h ≤ rdpfDoubleObj d f p_X D P s_D s_P Q' h ∧
      (rdpfDoubleObj d f p_X D P s_D s_P Q' h ≤ rdpfDoubleObj d f p_X D P s_D s_P Q h →
        Q' = Q) := by
  have hQ_pos : ∀ x y, Q x y ≠ 0 := fun x y ↦ by
    rw [hQ_eq, Ne, rdpfTiltedChannel_eq_zero_iff]; exact hh y
  have hq_ne : ∀ y, channelOutputPMF p_X Q y ≠ 0 := fun y ↦ by
    obtain ⟨x₀, _⟩ := p_X.support_nonempty; intro h0
    rw [channelOutputPMF_apply_fintype, Finset.sum_eq_zero_iff] at h0
    exact mul_ne_zero (hp x₀) (hQ_pos x₀ y) (h0 x₀ (Finset.mem_univ x₀))
  have hQ_fin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_ne).1
  by_cases hQ'_fin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q') = ⊤
  · rw [(rdpfDoubleObj_eq_top_iff d f p_X D P s_D s_P Q' h).mpr (Or.inr hQ'_fin)]
    refine ⟨le_top, fun hle ↦ ?_⟩
    rw [rdpfDoubleObj_eq_coe d f p_X D P hsP (channelKL_ne_top fun _ _ _ _ ↦ hh _) hQ_fin] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  · rw [rdpfDoubleObj_eq_coe d f p_X D P hsP (channelKL_ne_top fun _ _ _ _ ↦ hh _) hQ_fin,
      rdpfDoubleObj_eq_coe d f p_X D P hsP (channelKL_ne_top fun _ _ _ _ ↦ hh _) hQ'_fin,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    have hid := rdpfDoubleObjReal_sub_tilted_eq hf hf1 hp d D P s_D s_P hh hQ_eq Q'
    have hv_pos : ∀ y, 0 < (channelOutputPMF p_X Q y).toReal := fun y ↦
      ENNReal.toReal_pos (hq_ne y) ((channelOutputPMF p_X Q).apply_ne_top y)
    have hbreg_nn : 0 ≤ s_P * pmfFDivBregman f p_X (channelOutputPMF p_X Q')
        (fun y ↦ (channelOutputPMF p_X Q y).toReal) := by
      rcases hsP.eq_or_lt with rfl | hsP_pos; · simp
      · have hdiv_ne : pmfFDiv f p_X (channelOutputPMF p_X Q') ≠ ⊤ := fun ht ↦
          hQ'_fin (by rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsP_pos).ne'])
        exact mul_nonneg hsP_pos.le (pmfFDivBregman_nonneg hf hf1 hdiff hp hdiv_ne hv_pos)
    obtain ⟨hj_nn, hj_iff⟩ := jointChannelKLReal_nonneg_and_eq_zero_iff hp Q' hQ_pos
    change _ - _ = jointChannelKLReal p_X Q' Q + _ at hid
    exact ⟨by linarith, fun hle ↦ hj_iff.mp (le_antisymm (by linarith) hj_nn)⟩

end ImplicitOAMStep

section ChannelMinFintype
variable {X : Type*} [Fintype X]

private lemma continuous_sum_fintype {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    {g : ι → α → ℝ} (hg : ∀ i, Continuous (g i)) : Continuous (fun a : α ↦ ∑ i : ι, g i a) := by
  classical
  have hind : ∀ s : Finset ι, Continuous (fun a : α ↦ ∑ i ∈ s, g i a) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i₀ J hi₀ ih => simp_rw [Finset.sum_insert hi₀]; exact (hg i₀).add ih
  exact hind Finset.univ

private lemma exists_min_channel_add_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {s_P : ℝ} (hsP : 0 ≤ s_P) (p_X : PMF X) {baseFn : (X → X → ℝ) → ℝ}
    (hbase_cont : Continuous baseFn) :
    ∃ Qstar : DiscreteChannel X X,
      ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤ ∧
      ∀ Q : DiscreteChannel X X, ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤ →
        baseFn (fun x y ↦ (Qstar x y).toReal) +
            s_P * pmfFDivReal f p_X (channelOutputPMF p_X Qstar) ≤
          baseFn (fun x y ↦ (Q x y).toReal) +
            s_P * pmfFDivReal f p_X (channelOutputPMF p_X Q) := by
  let S : Set (X → X → ℝ) := {W | (∀ x y, 0 ≤ W x y) ∧ ∀ x, ∑ y : X, W x y = 1}
  have hcoord : ∀ x y : X, Continuous (fun W : X → X → ℝ ↦ W x y) := fun x y ↦
    (continuous_apply y).comp (continuous_apply (i := x))
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {W : X → X → ℝ | ∀ x y, 0 ≤ W x y} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦
        isClosed_iInter fun y ↦ isClosed_le continuous_const (hcoord x y)
    have h2 : IsClosed {W : X → X → ℝ | ∀ x, ∑ y : X, W x y = 1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_eq (continuous_sum_fintype fun y ↦ hcoord x y)
        continuous_const
    exact h1.inter h2
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ : X ↦ isCompact_univ_pi fun _ : X ↦ isCompact_Icc).of_isClosed_subset
      hS_closed fun W hW x _ y _ ↦ ⟨hW.1 x y,
        (Finset.single_le_sum (fun y' _ ↦ hW.1 x y') (Finset.mem_univ y)).trans_eq (hW.2 x)⟩
  let toPMF (W : X → X → ℝ) (hW : W ∈ S) : DiscreteChannel X X := fun x ↦
    PMF.ofFintype (fun y ↦ ENNReal.ofReal (W x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hW.1 x y, hW.2 x, ENNReal.ofReal_one])
  let Q₁ : DiscreteChannel X X := fun _ ↦ p_X
  have hQ₁_marg : channelOutputPMF p_X Q₁ = p_X := by
    ext y; rw [channelOutputPMF_apply_fintype]; simp_rw [Q₁, ← Finset.sum_mul]
    rw [(tsum_fintype fun x ↦ p_X x).symm.trans p_X.tsum_coe, one_mul]
  let W₁ : X → X → ℝ := fun x y ↦ (Q₁ x y).toReal
  have hW₁_S : W₁ ∈ S := ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (Q₁ x).sum_toReal_eq_one⟩
  rcases hsP.eq_or_lt with rfl | hsP_pos
  · obtain ⟨Wstar, hWS, hmin⟩ := hS_compact.exists_isMinOn ⟨W₁, hW₁_S⟩ hbase_cont.continuousOn
    let Qstar := toPMF Wstar hWS
    have hW_eq : (fun x y ↦ (Qstar x y).toReal) = Wstar := by
      ext x y; dsimp [Qstar, toPMF]; exact ENNReal.toReal_ofReal (hWS.1 x y)
    refine ⟨Qstar, by simp, fun Q _ ↦ ?_⟩; simp only [zero_mul, add_zero]; rw [hW_eq]
    exact isMinOn_iff.mp hmin _ ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (Q x).sum_toReal_eq_one⟩
  · obtain ⟨Wmin, _, hWmin⟩ := hS_compact.exists_isMinOn ⟨W₁, hW₁_S⟩ hbase_cont.continuousOn
    let Pmax : ℝ := max 0 ((baseFn W₁ - baseFn Wmin) / s_P)
    let margMap (W : X → X → ℝ) (y : X) : ℝ := ∑ x : X, (p_X x).toReal * W x y
    have hmarg_cont : Continuous margMap := continuous_pi fun y ↦
      continuous_sum_fintype fun x ↦ continuous_const.mul (hcoord x y)
    let sublvl (r : ℝ) : Set (X → ℝ) :=
      {w | ∃ q : PMF X, (∀ y, (q y).toReal = w y) ∧ pmfFDiv f p_X q ≤ ENNReal.ofReal r}
    let F : Set (X → X → ℝ) := S ∩ (margMap ⁻¹' sublvl Pmax)
    have hF_closed : IsClosed F :=
      hS_closed.inter ((isClosed_pmfFDiv_sublevel hf hf1 p_X Pmax).preimage hmarg_cont)
    have hW₁_F : W₁ ∈ F := ⟨hW₁_S, ⟨p_X, fun y ↦ by rw [← hQ₁_marg, toReal_channelOutputPMF_apply],
      by rw [pmfFDiv_self hf1]; exact bot_le⟩⟩
    let divFn (W : X → X → ℝ) : ℝ :=
      @dite ℝ (W ∈ S) (Classical.propDecidable _)
        (fun hW ↦ s_P * pmfFDivReal f p_X (channelOutputPMF p_X (toPMF W hW))) (fun _ ↦ 0)
    have hmarg_toPMF (W : X → X → ℝ) (hW : W ∈ S) (y : X) :
        (channelOutputPMF p_X (toPMF W hW) y).toReal = margMap W y := by
      rw [toReal_channelOutputPMF_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [toPMF]; rw [ENNReal.toReal_ofReal (hW.1 x y)]
    have hdiv_fin_of_F (W : X → X → ℝ) (hWF : W ∈ F) :
        pmfFDiv f p_X (channelOutputPMF p_X (toPMF W hWF.1)) ≠ ⊤ := by
      obtain ⟨q, hqw, hqle⟩ := hWF.2
      have hqm : q = channelOutputPMF p_X (toPMF W hWF.1) := by
        ext y; exact (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top y)
          ((channelOutputPMF p_X (toPMF W hWF.1)).apply_ne_top y)).mp
          ((hqw y).trans (hmarg_toPMF W hWF.1 y).symm)
      rw [← hqm]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hqle
    have hdiv_lsc : LowerSemicontinuousOn divFn F := by
      rw [lowerSemicontinuousOn_iff_preimage_Iic]; intro b
      rcases lt_or_ge b 0 with hb_neg | hb_nn
      · refine ⟨∅, isClosed_empty, ?_⟩; ext W; simp only [mem_inter_iff, mem_preimage, mem_Iic,
          mem_empty_iff_false, and_false, iff_false, not_and]; intro hWF
        dsimp [divFn]; rw [dite_eq_left hWF.1]
        exact not_le_of_gt (hb_neg.trans_le (mul_nonneg hsP_pos.le (pmfFDivReal_nonneg ..)))
      · refine ⟨F ∩ (margMap ⁻¹' sublvl (b / s_P)),
          hF_closed.inter
            ((isClosed_pmfFDiv_sublevel hf hf1 p_X (b / s_P)).preimage hmarg_cont), ?_⟩
        ext W; simp only [mem_inter_iff, mem_preimage, mem_Iic]
        refine ⟨fun ⟨hWF, hle⟩ ↦ ⟨hWF, hWF, ?_⟩, fun ⟨hWF, _, ⟨q, hqw, hqle⟩⟩ ↦ ⟨hWF, ?_⟩⟩
        · dsimp [divFn] at hle; rw [dite_eq_left hWF.1] at hle
          refine ⟨channelOutputPMF p_X (toPMF W hWF.1), hmarg_toPMF W hWF.1, ?_⟩
          rw [← ENNReal.ofReal_toReal (hdiv_fin_of_F W hWF), ← pmfFDivReal_def]
          exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hsP_pos).mpr (by linarith))
        · dsimp [divFn]; rw [dite_eq_left hWF.1]
          have hqm : q = channelOutputPMF p_X (toPMF W hWF.1) := by
            ext y; exact (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top y)
              ((channelOutputPMF p_X (toPMF W hWF.1)).apply_ne_top y)).mp
              ((hqw y).trans (hmarg_toPMF W hWF.1 y).symm)
          rw [hqm] at hqle
          have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hqle
          rw [ENNReal.toReal_ofReal (div_nonneg hb_nn hsP_pos.le), ← pmfFDivReal_def,
            le_div_iff₀ hsP_pos] at htr; linarith
    obtain ⟨Wstar, hWF, hmin⟩ :=
      (hbase_cont.continuousOn.lowerSemicontinuousOn.add hdiv_lsc).exists_isMinOn ⟨W₁, hW₁_F⟩
        (hS_compact.of_isClosed_subset hF_closed inter_subset_left)
    let Qstar := toPMF Wstar hWF.1
    have hWstar_eq : (fun x y ↦ (Qstar x y).toReal) = Wstar := by
      ext x y; dsimp [Qstar, toPMF]; exact ENNReal.toReal_ofReal (hWF.1.1 x y)
    have hto_Q (Q : DiscreteChannel X X) (hWS : (fun x y ↦ (Q x y).toReal) ∈ S) :
        toPMF (fun x y ↦ (Q x y).toReal) hWS = Q := by
      ext x y; simp [toPMF, ENNReal.ofReal_toReal ((Q x).apply_ne_top y)]
    have hQstar_le_B :
        baseFn Wstar + s_P * pmfFDivReal f p_X (channelOutputPMF p_X Qstar) ≤ baseFn W₁ := by
      have hm := isMinOn_iff.mp hmin W₁ hW₁_F; dsimp [divFn] at hm
      rwa [dite_eq_left hWF.1, dite_eq_left hW₁_S, hto_Q Q₁ hW₁_S, hQ₁_marg,
        pmfFDivReal_self hf1, mul_zero, add_zero] at hm
    refine ⟨Qstar, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hdiv_fin_of_F Wstar hWF),
      fun Q hQ_prod ↦ ?_⟩
    have hQ_div_fin : pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤ := fun ht ↦
      hQ_prod (by rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsP_pos).ne'])
    let WQ : X → X → ℝ := fun x y ↦ (Q x y).toReal
    have hWQ_S : WQ ∈ S := ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (Q x).sum_toReal_eq_one⟩
    rw [hWstar_eq]
    by_cases hle_Pmax : pmfFDivReal f p_X (channelOutputPMF p_X Q) ≤ Pmax
    · have hWQ_F : WQ ∈ F := ⟨hWQ_S, ⟨channelOutputPMF p_X Q, toReal_channelOutputPMF_apply p_X Q,
        by rw [← ENNReal.ofReal_toReal hQ_div_fin, ← pmfFDivReal_def]
           exact ENNReal.ofReal_le_ofReal hle_Pmax⟩⟩
      have hm := isMinOn_iff.mp hmin WQ hWQ_F; dsimp [divFn] at hm
      rwa [dite_eq_left hWF.1, dite_eq_left hWQ_S, hto_Q Q hWQ_S] at hm
    · push Not at hle_Pmax
      have hmul := (div_lt_iff₀ hsP_pos).mp ((le_max_right 0 _).trans_lt hle_Pmax)
      linarith [isMinOn_iff.mp hWmin WQ hWQ_S]
end ChannelMinFintype

section ImplicitOAMStepComplete
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma exists_minimizer_doubleObj_left {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (d : X → X → ℝ) (D P : ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hh : ∀ y, h y ≠ 0) :
    ∃ Qstar : DiscreteChannel X X,
      ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤ ∧
      ∀ Q : DiscreteChannel X X, rdpfDoubleObj d f p_X D P s_D s_P Qstar h ≤
        rdpfDoubleObj d f p_X D P s_D s_P Q h := by
  have hcoord : ∀ x y : X, Continuous (fun W : X → X → ℝ ↦ W x y) := fun x y ↦
    (continuous_apply y).comp (continuous_apply (i := x))
  let klDistFn (W : X → X → ℝ) : ℝ :=
    (∑ x : X, ∑ y : X, (p_X x).toReal * (-Real.negMulLog (W x y) -
      W x y * Real.log (h y).toReal)) +
      s_D * ((∑ x : X, ∑ y : X, (p_X x).toReal * W x y * d x y) - D) - s_P * P
  have hcont : Continuous klDistFn :=
    ((continuous_sum_fintype fun x ↦ continuous_sum_fintype fun y ↦
      continuous_const.mul ((Real.continuous_negMulLog.comp (hcoord x y)).neg.sub
        ((hcoord x y).mul continuous_const))).add
      (continuous_const.mul ((continuous_sum_fintype fun x ↦ continuous_sum_fintype fun y ↦
        (continuous_const.mul (hcoord x y)).mul continuous_const).sub continuous_const))).sub
      continuous_const
  have heq (Q : DiscreteChannel X X) : klDistFn (fun x y ↦ (Q x y).toReal) +
      s_P * pmfFDivReal f p_X (channelOutputPMF p_X Q) =
      rdpfDoubleObjReal d f p_X D P s_D s_P Q h := by
    rw [rdpfDoubleObjReal_def,
      (channelKL_toReal_eq_sum (p_X := p_X) (Q := Q) (h := h) fun _ _ _ _ ↦ hh _).2,
      expectedDistortion_def]; dsimp [klDistFn]
    have hkl : (∑ x : X, ∑ y : X, (p_X x).toReal * (-Real.negMulLog (Q x y).toReal -
        (Q x y).toReal * Real.log (h y).toReal)) =
        ∑ x : X, ∑ y : X, (p_X x).toReal * (Q x y).toReal *
          Real.log ((Q x y).toReal / (h y).toReal) :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        by_cases hQ0 : (Q x y).toReal = 0; · simp [hQ0]
        · rw [Real.log_div hQ0 (ENNReal.toReal_pos (hh y) (h.apply_ne_top y)).ne', Real.negMulLog]
          ring
    rw [hkl]; ring
  obtain ⟨Qstar, hfin, hmin⟩ := exists_min_channel_add_fDiv hf hf1 hsP p_X hcont
  refine ⟨Qstar, hfin, fun Q ↦ ?_⟩
  by_cases hQ_fin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) = ⊤
  · rw [(rdpfDoubleObj_eq_top_iff d f p_X D P s_D s_P Q h).mpr (Or.inr hQ_fin)]; exact le_top
  · rw [rdpfDoubleObj_eq_coe d f p_X D P hsP (channelKL_ne_top fun _ _ _ _ ↦ hh _) hfin,
      rdpfDoubleObj_eq_coe d f p_X D P hsP (channelKL_ne_top fun _ _ _ _ ↦ hh _) hQ_fin,
      EReal.coe_le_coe_iff, ← heq Qstar, ← heq Q]
    exact hmin Q hQ_fin

private lemma minimizer_doubleObj_left_pos {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (d : X → X → ℝ) (D P : ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh : ∀ y, h y ≠ 0) {Q : DiscreteChannel X X}
    (hfin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤)
    (hmin : ∀ Q' : DiscreteChannel X X, rdpfDoubleObj d f p_X D P s_D s_P Q h ≤
      rdpfDoubleObj d f p_X D P s_D s_P Q' h) : ∀ x y, Q x y ≠ 0 := by
  intro x₀ y₀ hQ0
  let Q₁ : DiscreteChannel X X := fun _ ↦ p_X
  have hQ₁_marg : channelOutputPMF p_X Q₁ = p_X := by
    ext y; rw [channelOutputPMF_apply_fintype]; simp_rw [Q₁, ← Finset.sum_mul]
    rw [(tsum_fintype fun x ↦ p_X x).symm.trans p_X.tsum_coe, one_mul]
  let termKL (u w : ℝ) : ℝ := u * Real.log (u / w)
  have hterm_cvx {u₁ u₂ w t : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hw : 0 < w)
      (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      termKL (t * u₁ + (1 - t) * u₂) w ≤ t * termKL u₁ w + (1 - t) * termKL u₂ w := by
    have hmul_eq (u : ℝ) (hu : 0 ≤ u) : termKL u w = w * klFun (u / w) - w + u := by
      dsimp [termKL]; rcases hu.eq_or_lt with rfl | _
      · simp [klFun_zero]
      · rw [klFun_apply]; field_simp [hw.ne']; ring
    rw [hmul_eq _ (by positivity), hmul_eq u₁ hu₁, hmul_eq u₂ hu₂]
    have hcomb : (t * u₁ + (1 - t) * u₂) / w = t • (u₁ / w) + (1 - t) • (u₂ / w) := by
      simp only [smul_eq_mul]; ring
    have hcvx := convexOn_klFun.2 (div_nonneg hu₁ hw.le) (div_nonneg hu₂ hw.le)
      ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    rw [← hcomb] at hcvx; simp only [smul_eq_mul] at hcvx
    linarith [mul_le_mul_of_nonneg_left hcvx hw.le]
  classical
  let M : ℝ := (∑ z ∈ Finset.univ.erase (x₀, y₀),
      (p_X z.1).toReal * (termKL (p_X z.2).toReal (h z.2).toReal -
        termKL (Q z.1 z.2).toReal (h z.2).toReal)) +
    s_D * (expectedDistortion p_X Q₁ d - expectedDistortion p_X Q d)
  have hpx₀ := ENNReal.toReal_pos (hp x₀) (p_X.apply_ne_top x₀)
  have hpy₀ := ENNReal.toReal_pos (hp y₀) (p_X.apply_ne_top y₀)
  have hhy₀ := ENNReal.toReal_pos (hh y₀) (h.apply_ne_top y₀)
  let K : ℝ := (|M| + 1) / ((p_X x₀).toReal * (p_X y₀).toReal)
  let tval : ℝ := min (1 / 2) (((h y₀).toReal / (p_X y₀).toReal) * Real.exp (-K))
  have ht_pos : 0 < tval := lt_min (by norm_num) (mul_pos (div_pos hhy₀ hpy₀) (Real.exp_pos _))
  have ht_lt1 : tval < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let a : ℝ≥0 := ⟨tval, ht_pos.le⟩
  let b : ℝ≥0 := ⟨1 - tval, sub_nonneg.mpr ht_lt1.le⟩
  have ha_coe : (a : ℝ) = tval := rfl
  have hb_coe : (b : ℝ) = 1 - tval := rfl
  have hab : a + b = 1 := NNReal.eq (by rw [NNReal.coe_add, NNReal.coe_one, ha_coe, hb_coe]; ring)
  let Qt : DiscreteChannel X X := channelMix hab Q₁ Q
  have hQt_toReal (x y : X) :
      (Qt x y).toReal = tval * (p_X y).toReal + (1 - tval) * (Q x y).toReal := by
    dsimp only [Qt]
    rw [channelMix_apply, PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((Q₁ x).apply_ne_top y))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((Q x).apply_ne_top y)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      ha_coe, hb_coe]
  have hQt_div_le : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qt) ≤
      ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) := by
    refine mul_le_mul_right ?_ _; rw [channelOutputPMF_channelMix, hQ₁_marg]
    calc pmfFDiv f p_X (p_X.mix hab (channelOutputPMF p_X Q))
        ≤ (a : ℝ≥0∞) * pmfFDiv f p_X p_X +
            (b : ℝ≥0∞) * pmfFDiv f p_X (channelOutputPMF p_X Q) :=
          pmfFDiv_mix_right_le hf hf1 hab p_X p_X (channelOutputPMF p_X Q)
      _ = (b : ℝ≥0∞) * pmfFDiv f p_X (channelOutputPMF p_X Q) := by
          rw [pmfFDiv_self hf1, mul_zero, zero_add]
      _ ≤ 1 * pmfFDiv f p_X (channelOutputPMF p_X Q) :=
          mul_le_mul_left (ENNReal.coe_le_one_iff.mpr (by rw [← hab]; exact le_add_self)) _
      _ = pmfFDiv f p_X (channelOutputPMF p_X Q) := one_mul _
  have hQt_fin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qt) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hQt_div_le
  have hdiv_real_le : s_P * pmfFDivReal f p_X (channelOutputPMF p_X Qt) ≤
      s_P * pmfFDivReal f p_X (channelOutputPMF p_X Q) := by
    have htr := ENNReal.toReal_mono hfin hQt_div_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hsP,
      ← pmfFDivReal_def, ← pmfFDivReal_def] at htr
  have hkl_diff : (channelKL p_X Qt h).toReal - (channelKL p_X Q h).toReal ≤
      tval * (∑ z ∈ Finset.univ.erase (x₀, y₀),
        (p_X z.1).toReal * (termKL (p_X z.2).toReal (h z.2).toReal -
          termKL (Q z.1 z.2).toReal (h z.2).toReal)) +
        tval * ((p_X x₀).toReal * (p_X y₀).toReal *
          Real.log (tval * (p_X y₀).toReal / (h y₀).toReal)) := by
    rw [(channelKL_toReal_eq_sum (p_X := p_X) (Q := Qt) (h := h) fun _ _ _ _ ↦ hh _).2,
      (channelKL_toReal_eq_sum (p_X := p_X) (Q := Q) (h := h) fun _ _ _ _ ↦ hh _).2,
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (x₀, y₀)), Finset.mul_sum]
    have h0_eq : (p_X x₀).toReal * (Qt x₀ y₀).toReal *
          Real.log ((Qt x₀ y₀).toReal / (h y₀).toReal) -
        (p_X x₀).toReal * (Q x₀ y₀).toReal * Real.log ((Q x₀ y₀).toReal / (h y₀).toReal) =
        tval * ((p_X x₀).toReal * (p_X y₀).toReal *
          Real.log (tval * (p_X y₀).toReal / (h y₀).toReal)) := by
      have hQt0 : (Qt x₀ y₀).toReal = tval * (p_X y₀).toReal := by
        rw [hQt_toReal, hQ0, ENNReal.toReal_zero, mul_zero, add_zero]
      rw [hQt0, hQ0, ENNReal.toReal_zero, mul_zero, zero_mul, sub_zero]; ring
    rw [h0_eq]
    have hrest_le : (∑ z ∈ Finset.univ.erase (x₀, y₀),
        ((p_X z.1).toReal * (Qt z.1 z.2).toReal * Real.log ((Qt z.1 z.2).toReal / (h z.2).toReal) -
          (p_X z.1).toReal * (Q z.1 z.2).toReal * Real.log ((Q z.1 z.2).toReal / (h z.2).toReal))) ≤
        ∑ z ∈ Finset.univ.erase (x₀, y₀),
          tval * ((p_X z.1).toReal * (termKL (p_X z.2).toReal (h z.2).toReal -
            termKL (Q z.1 z.2).toReal (h z.2).toReal)) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hcvx := hterm_cvx (ENNReal.toReal_nonneg (a := p_X z.2))
        (ENNReal.toReal_nonneg (a := Q z.1 z.2))
        (ENNReal.toReal_pos (hh z.2) (h.apply_ne_top z.2)) ht_pos.le ht_lt1.le
      rw [mul_assoc, mul_assoc]
      change (p_X z.1).toReal * termKL (Qt z.1 z.2).toReal (h z.2).toReal -
          (p_X z.1).toReal * termKL (Q z.1 z.2).toReal (h z.2).toReal ≤ _
      rw [hQt_toReal]
      linarith [mul_le_mul_of_nonneg_left hcvx (ENNReal.toReal_nonneg (a := p_X z.1))]
    linarith
  have hlog_le : Real.log (tval * (p_X y₀).toReal / (h y₀).toReal) ≤ -K := by
    rw [Real.log_le_iff_le_exp (div_pos (mul_pos ht_pos hpy₀) hhy₀)]
    have htle : tval ≤ ((h y₀).toReal / (p_X y₀).toReal) * Real.exp (-K) := min_le_right _ _
    calc tval * (p_X y₀).toReal / (h y₀).toReal
        = tval * ((p_X y₀).toReal / (h y₀).toReal) := mul_div_assoc ..
      _ ≤ ((h y₀).toReal / (p_X y₀).toReal) * Real.exp (-K) *
            ((p_X y₀).toReal / (h y₀).toReal) :=
          mul_le_mul_of_nonneg_right htle (div_nonneg hpy₀.le hhy₀.le)
      _ = Real.exp (-K) := by field_simp [hpy₀.ne', hhy₀.ne']
  have hlog_prod : (p_X x₀).toReal * (p_X y₀).toReal *
      Real.log (tval * (p_X y₀).toReal / (h y₀).toReal) ≤ -(|M| + 1) :=
    (mul_le_mul_of_nonneg_left hlog_le (mul_pos hpx₀ hpy₀).le).trans_eq (by
      dsimp [K]; have hpos := mul_pos hpx₀ hpy₀; field_simp [hpos.ne'])
  have hdist_diff : s_D * (expectedDistortion p_X Qt d - D) -
      s_D * (expectedDistortion p_X Q d - D) =
      tval * (s_D * (expectedDistortion p_X Q₁ d - expectedDistortion p_X Q d)) := by
    dsimp only [Qt]; rw [expectedDistortion_channelMix, ha_coe, hb_coe]; ring
  have htot_lt : rdpfDoubleObjReal d f p_X D P s_D s_P Qt h <
      rdpfDoubleObjReal d f p_X D P s_D s_P Q h := by
    have hM_le : M ≤ |M| := le_abs_self M
    have hsum_neg : tval * M + tval * (-(|M| + 1)) ≤ -tval := by nlinarith [ht_pos]
    have hkl_M : (channelKL p_X Qt h).toReal - (channelKL p_X Q h).toReal +
        (s_D * (expectedDistortion p_X Qt d - D) - s_D * (expectedDistortion p_X Q d - D)) ≤
        tval * M + tval * (-(|M| + 1)) := by
      rw [hdist_diff]; dsimp [M]; linarith [mul_le_mul_of_nonneg_left hlog_prod ht_pos.le]
    rw [rdpfDoubleObjReal_def, rdpfDoubleObjReal_def]; linarith
  have hmin_Qt := hmin Qt
  rw [rdpfDoubleObj_eq_coe d f p_X D P hsP (channelKL_ne_top fun _ _ _ _ ↦ hh _) hfin,
    rdpfDoubleObj_eq_coe d f p_X D P hsP (channelKL_ne_top fun _ _ _ _ ↦ hh _) hQt_fin,
    EReal.coe_le_coe_iff] at hmin_Qt
  linarith

private lemma minimizer_doubleObj_left_eq_tilted {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) (D P : ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh : ∀ y, h y ≠ 0) {Q : DiscreteChannel X X}
    (hQ_pos : ∀ x y, Q x y ≠ 0)
    (hmin : ∀ Q' : DiscreteChannel X X, rdpfDoubleObj d f p_X D P s_D s_P Q h ≤
      rdpfDoubleObj d f p_X D P s_D s_P Q' h) :
    Q = rdpfTiltedChannel d f p_X s_D s_P h (fun y ↦ (channelOutputPMF p_X Q y).toReal) := by
  classical
  set q := channelOutputPMF p_X Q; set v : X → ℝ := fun y ↦ (q y).toReal
  have hq_ne : ∀ y, q y ≠ 0 := fun y ↦ by
    obtain ⟨x₀, _⟩ := p_X.support_nonempty; intro h0
    rw [channelOutputPMF_apply_fintype, Finset.sum_eq_zero_iff] at h0
    exact mul_ne_zero (hp x₀) (hQ_pos x₀ y) (h0 x₀ (Finset.mem_univ x₀))
  have hv_pos : ∀ y, 0 < v y := fun y ↦ ENNReal.toReal_pos (hq_ne y) (q.apply_ne_top y)
  have hp_pos : ∀ x, 0 < (p_X x).toReal := fun x ↦ ENNReal.toReal_pos (hp x) (p_X.apply_ne_top x)
  have hh_pos : ∀ y, 0 < (h y).toReal := fun y ↦ ENNReal.toReal_pos (hh y) (h.apply_ne_top y)
  have hQ_real_pos : ∀ x y, 0 < (Q x y).toReal := fun x y ↦
    ENNReal.toReal_pos (hQ_pos x y) ((Q x).apply_ne_top y)
  have hratio_eq (x₀ y₁ y₂ : X) :
      (Q x₀ y₁).toReal / ((h y₁).toReal * rdpfTiltA d f p_X s_D s_P v x₀ y₁) =
        (Q x₀ y₂).toReal / ((h y₂).toReal * rdpfTiltA d f p_X s_D s_P v x₀ y₂) := by
    by_cases hy : y₁ = y₂; · subst hy; rfl
    let δ : ℝ := min ((Q x₀ y₁).toReal / 2) ((Q x₀ y₂).toReal / 2)
    have hδ : 0 < δ := lt_min (half_pos (hQ_real_pos x₀ y₁)) (half_pos (hQ_real_pos x₀ y₂))
    let dir (x y : X) : ℝ := if x = x₀ then (if y = y₁ then 1 else if y = y₂ then -1 else 0) else 0
    let pertW (t : ℝ) (x y : X) : ℝ := (Q x y).toReal + t * dir x y
    let margPert (t : ℝ) : X → ℝ := fun y ↦ ∑ x : X, (p_X x).toReal * pertW t x y
    let φ (t : ℝ) : ℝ :=
      (∑ x : X, ∑ y : X, (p_X x).toReal * (pertW t x y * Real.log (pertW t x y / (h y).toReal))) +
        s_D * ((∑ x : X, ∑ y : X, (p_X x).toReal * pertW t x y * d x y) - D) +
        s_P * (fDivCoordSum f (fun y ↦ (p_X y).toReal) (margPert t) - P)
    have hpert0 (x y : X) : pertW 0 x y = (Q x y).toReal := by simp [pertW]
    have hmarg0 : margPert 0 = v := by
      ext y; dsimp [margPert, v]; rw [toReal_channelOutputPMF_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hpert0]
    have hloc_min : IsLocalMin φ 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
      have hpert_pos (x y : X) : 0 < pertW t x y := by
        dsimp [pertW, dir]; split_ifs with hx hy1 hy2
        · rcases hx with rfl; rcases hy1 with rfl
          have : -((Q x y).toReal / 2) < t := (neg_le_neg (min_le_left _ _)).trans_lt ht.1
          linarith [hQ_real_pos x y]
        · rcases hx with rfl; rcases hy2 with rfl
          have : t < (Q x y).toReal / 2 := ht.2.trans_le (min_le_right _ _)
          linarith [hQ_real_pos x y]
        · linarith [hQ_real_pos x y]
        · linarith [hQ_real_pos x y]
      have hpert_sum (x : X) : ∑ y : X, pertW t x y = 1 := by
        dsimp [pertW]; rw [Finset.sum_add_distrib, (Q x).sum_toReal_eq_one, ← Finset.mul_sum]
        by_cases hx : x = x₀
        · simp only [dir, hx, ↓reduceIte]
          have h0 := sum_two_point_dir hy (fun _ ↦ (1 : ℝ))
          simp only [mul_one, sub_self] at h0; rw [h0, mul_zero, add_zero]
        · simp [dir, hx]
      let Qt : DiscreteChannel X X := fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (pertW t x y))
        (by rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ (hpert_pos x y).le, hpert_sum x,
              ENNReal.ofReal_one])
      have hQt_real (x y : X) : (Qt x y).toReal = pertW t x y :=
        ENNReal.toReal_ofReal (hpert_pos x y).le
      have hQt_pos (x y : X) : Qt x y ≠ 0 := fun h0 ↦
        (hpert_pos x y).ne' (by rw [← hQt_real x y, h0, ENNReal.toReal_zero])
      have hqt_ne (y : X) : channelOutputPMF p_X Qt y ≠ 0 := fun h0 ↦ by
        rw [channelOutputPMF_apply_fintype, Finset.sum_eq_zero_iff] at h0
        exact mul_ne_zero (hp x₀) (hQt_pos x₀ y) (h0 x₀ (Finset.mem_univ x₀))
      have hmarg_eq : (fun y ↦ (channelOutputPMF p_X Qt y).toReal) = margPert t := by
        ext y; rw [toReal_channelOutputPMF_apply]; simp_rw [hQt_real]; rfl
      have hφt : φ t = rdpfDoubleObjReal d f p_X D P s_D s_P Qt h := by
        rw [rdpfDoubleObjReal_def,
          (channelKL_toReal_eq_sum (p_X := p_X) (Q := Qt) (h := h) fun _ _ _ _ ↦ hh _).2,
          expectedDistortion_def, (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hqt_ne).2]
        dsimp [φ]; rw [← hmarg_eq, fDivCoordSum_def]; simp_rw [hQt_real, mul_assoc]
      have hφ0 : φ 0 = rdpfDoubleObjReal d f p_X D P s_D s_P Q h := by
        rw [rdpfDoubleObjReal_def,
          (channelKL_toReal_eq_sum (p_X := p_X) (Q := Q) (h := h) fun _ _ _ _ ↦ hh _).2,
          expectedDistortion_def, (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_ne).2]
        dsimp [φ]; rw [hmarg0, fDivCoordSum_def]; simp_rw [hpert0, mul_assoc]; rfl
      have hQ_div_fin := (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_ne).1
      have hQt_div_fin := (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hqt_ne).1
      have hm := hmin Qt
      rw [rdpfDoubleObj_eq_coe d f p_X D P hsP (channelKL_ne_top fun _ _ _ _ ↦ hh _)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ_div_fin),
        rdpfDoubleObj_eq_coe d f p_X D P hsP (channelKL_ne_top fun _ _ _ _ ↦ hh _)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQt_div_fin), EReal.coe_le_coe_iff] at hm
      rwa [hφ0, hφt]
    have hpert_deriv (x y : X) : HasDerivAt (fun t ↦ pertW t x y) (dir x y) 0 := by
      simpa [pertW] using ((hasDerivAt_id (0 : ℝ)).mul_const (dir x y)).const_add (Q x y).toReal
    have hkl_deriv : HasDerivAt
        (fun t ↦ ∑ x : X, ∑ y : X,
          (p_X x).toReal * (pertW t x y * Real.log (pertW t x y / (h y).toReal)))
        (∑ x : X, ∑ y : X,
          (p_X x).toReal * (dir x y * (Real.log ((Q x y).toReal / (h y).toReal) + 1))) 0 := by
      refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun y _ ↦ ?_
      have hu := hpert_deriv x y
      have hlog : HasDerivAt (fun t ↦ Real.log (pertW t x y / (h y).toReal))
          ((dir x y / (h y).toReal) / ((Q x y).toReal / (h y).toReal)) 0 := by
        have hpos : pertW 0 x y / (h y).toReal ≠ 0 := by
          rw [hpert0]; exact (div_pos (hQ_real_pos x y) (hh_pos y)).ne'
        simpa [hpert0] using (hu.div_const (h y).toReal).log hpos
      refine ((hu.mul hlog).const_mul (p_X x).toReal).congr_deriv ?_
      rw [hpert0]; have hQy := (hQ_real_pos x y).ne'; have hhy := (hh_pos y).ne'
      field_simp [hQy, hhy]
    have hdist_deriv : HasDerivAt
        (fun t ↦ s_D * ((∑ x : X, ∑ y : X, (p_X x).toReal * pertW t x y * d x y) - D))
        (s_D * ∑ x : X, ∑ y : X, (p_X x).toReal * (dir x y * d x y)) 0 := by
      have hs : HasDerivAt (fun t ↦ ∑ x : X, ∑ y : X, (p_X x).toReal * pertW t x y * d x y)
          (∑ x : X, ∑ y : X, (p_X x).toReal * (dir x y * d x y)) 0 :=
        HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun y _ ↦ by
          simpa [mul_assoc] using ((hpert_deriv x y).const_mul (p_X x).toReal).mul_const (d x y)
      simpa using (hs.sub_const D).const_mul s_D
    let margDir : X → ℝ := fun y ↦ ∑ x : X, (p_X x).toReal * dir x y
    have hmarg_deriv : HasDerivAt margPert margDir 0 :=
      hasDerivAt_pi.mpr fun y ↦ HasDerivAt.fun_sum fun x _ ↦
        (hpert_deriv x y).const_mul (p_X x).toReal
    have hfdiv_deriv : HasDerivAt
        (fun t ↦ s_P * (fDivCoordSum f (fun y ↦ (p_X y).toReal) (margPert t) - P))
        (s_P * ∑ y : X, margDir y * fDivDualTilt f (p_X y).toReal (v y)) 0 := by
      have hcomp := (hasFDerivAt_fDivCoordSum hdiff hp_pos (hmarg0 ▸ hv_pos)).comp_hasDerivAt 0
        hmarg_deriv
      rw [hmarg0, fDivCoordGradCLM_apply] at hcomp
      simpa using (hcomp.sub_const P).const_mul s_P
    have hzero := hloc_min.hasDerivAt_eq_zero ((hkl_deriv.add hdist_deriv).add hfdiv_deriv)
    have hsum_dir (G : X → X → ℝ) :
        ∑ x : X, ∑ y : X, (p_X x).toReal * (dir x y * G x y) =
          (p_X x₀).toReal * (G x₀ y₁ - G x₀ y₂) := by
      rw [Finset.sum_eq_single x₀]
      · rw [← Finset.mul_sum]; simp only [dir, ↓reduceIte]; rw [sum_two_point_dir hy (G x₀)]
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [dir, hx]
      · intro hx; exact absurd (Finset.mem_univ x₀) hx
    have hfdiv_eval : (∑ y : X, margDir y * fDivDualTilt f (p_X y).toReal (v y)) =
        (p_X x₀).toReal * (fDivDualTilt f (p_X y₁).toReal (v y₁) -
          fDivDualTilt f (p_X y₂).toReal (v y₂)) := by
      have hcomm : (∑ y : X, margDir y * fDivDualTilt f (p_X y).toReal (v y)) =
          ∑ x : X, ∑ y : X, (p_X x).toReal * (dir x y * fDivDualTilt f (p_X y).toReal (v y)) := by
        dsimp [margDir]; simp_rw [Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      rw [hcomm, hsum_dir (fun _ y ↦ fDivDualTilt f (p_X y).toReal (v y))]
    rw [hsum_dir (fun x y ↦ Real.log ((Q x y).toReal / (h y).toReal) + 1), hsum_dir d,
      hfdiv_eval] at hzero
    have hstat : Real.log ((Q x₀ y₁).toReal / (h y₁).toReal) + s_D * d x₀ y₁ +
          s_P * fDivDualTilt f (p_X y₁).toReal (v y₁) =
        Real.log ((Q x₀ y₂).toReal / (h y₂).toReal) + s_D * d x₀ y₂ +
          s_P * fDivDualTilt f (p_X y₂).toReal (v y₂) := by
      have hmul0 : (p_X x₀).toReal *
          ((Real.log ((Q x₀ y₁).toReal / (h y₁).toReal) + s_D * d x₀ y₁ +
            s_P * fDivDualTilt f (p_X y₁).toReal (v y₁)) -
          (Real.log ((Q x₀ y₂).toReal / (h y₂).toReal) + s_D * d x₀ y₂ +
            s_P * fDivDualTilt f (p_X y₂).toReal (v y₂))) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (hp_pos x₀).ne')
    have hlog_eq : Real.log ((Q x₀ y₁).toReal /
          ((h y₁).toReal * rdpfTiltA d f p_X s_D s_P v x₀ y₁)) =
        Real.log ((Q x₀ y₂).toReal /
          ((h y₂).toReal * rdpfTiltA d f p_X s_D s_P v x₀ y₂)) := by
      have hl (y : X) : Real.log ((Q x₀ y).toReal /
          ((h y).toReal * rdpfTiltA d f p_X s_D s_P v x₀ y)) =
          Real.log ((Q x₀ y).toReal / (h y).toReal) + s_D * d x₀ y +
            s_P * fDivDualTilt f (p_X y).toReal (v y) := by
        rw [← div_div, Real.log_div (div_pos (hQ_real_pos x₀ y) (hh_pos y)).ne'
          (rdpfTiltA_pos d f p_X s_D s_P v x₀ y).ne', log_rdpfTiltA]; ring
      rw [hl y₁, hl y₂, hstat]
    exact Real.log_injOn_pos
      (div_pos (hQ_real_pos x₀ y₁) (mul_pos (hh_pos y₁) (rdpfTiltA_pos ..)))
      (div_pos (hQ_real_pos x₀ y₂) (mul_pos (hh_pos y₂) (rdpfTiltA_pos ..))) hlog_eq
  ext x₀ y₁
  rw [← ENNReal.toReal_eq_toReal_iff' ((Q x₀).apply_ne_top y₁)
    ((rdpfTiltedChannel ..).apply_ne_top y₁), rdpfTiltedChannel_toReal]
  have hZ := sum_pmf_mul_rdpfTiltA_pos d f p_X s_D s_P h v x₀
  have hsum_Q : ∑ y₂ : X, (Q x₀ y₂).toReal =
      ((Q x₀ y₁).toReal / ((h y₁).toReal * rdpfTiltA d f p_X s_D s_P v x₀ y₁)) *
        ∑ y₂ : X, (h y₂).toReal * rdpfTiltA d f p_X s_D s_P v x₀ y₂ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [hratio_eq x₀ y₁ y₂, div_mul_cancel₀ _
      (mul_pos (hh_pos y₂) (rdpfTiltA_pos d f p_X s_D s_P v x₀ y₂)).ne']
  rw [(Q x₀).sum_toReal_eq_one] at hsum_Q
  have h1 := mul_pos (hh_pos y₁) (rdpfTiltA_pos d f p_X s_D s_P v x₀ y₁)
  rw [eq_div_iff hZ.ne']
  have h2 := congrArg (· * ((h y₁).toReal * rdpfTiltA d f p_X s_D s_P v x₀ y₁)) hsum_Q.symm
  rwa [one_mul, mul_right_comm, div_mul_cancel₀ _ h1.ne'] at h2

/-- **Existence and uniqueness of the implicit OAM channel update**: for smooth convex $f$ on
$(0, \infty)$ with $f(1) = 0$, full-support source $p_X$ and prior $h$, and $0 \le s_P$, there
exists a **unique** channel $Q_{\mathrm{next}}$ minimizing
`Q ↦ rdpfDoubleObj d f p_X D P s_D s_P Q h`, and it has strictly positive entries and satisfies
`Q_next = rdpfTiltedChannel d f p_X s_D s_P h q_next`. -/
theorem existsUnique_minimizer_rdpfDoubleObj_left {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) (D P : ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh : ∀ y, h y ≠ 0) :
    ∃! Qnext : DiscreteChannel X X,
      (∀ Q : DiscreteChannel X X, rdpfDoubleObj d f p_X D P s_D s_P Qnext h ≤
        rdpfDoubleObj d f p_X D P s_D s_P Q h) ∧
      (∀ x y, Qnext x y ≠ 0) ∧
      Qnext = rdpfTiltedChannel d f p_X s_D s_P h
        (fun y ↦ (channelOutputPMF p_X Qnext y).toReal) := by
  obtain ⟨Qnext, hfin, hmin⟩ := exists_minimizer_doubleObj_left hf hf1 d D P hsP hh
  have hpos := minimizer_doubleObj_left_pos hf hf1 d D P hsP hp hh hfin hmin
  have hfp := minimizer_doubleObj_left_eq_tilted hf hf1 hdiff d D P hsP hp hh hpos hmin
  exact ⟨Qnext, ⟨hmin, hpos, hfp⟩, fun Q' ⟨hmin', _, _⟩ ↦
    (isMin_rdpfDoubleObj_left_of_tilted_fixedPoint hf hf1 hdiff d D P hsP hp hh hfp Q').2
      (hmin' Qnext)⟩

/-- **Existence and uniqueness of the implicit OAM marginal**: there exists a **unique**
$q_{\mathrm{next}} : \mathrm{PMF}\,X$ solving
$q_{\mathrm{next}} = \mathrm{rdpfTiltedMarginal}\,d\,f\,p_X\,s_D\,s_P\,h\,q_{\mathrm{next}}$. -/
theorem existsUnique_oamImplicitMarginal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh : ∀ y, h y ≠ 0) :
    ∃! qnext : PMF X,
      qnext = rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (qnext y).toReal) := by
  obtain ⟨Qnext, ⟨_, _, hfp⟩, huniq⟩ :=
    existsUnique_minimizer_rdpfDoubleObj_left hf hf1 hdiff d 0 0 (s_D := s_D) hsP hp hh
  refine ⟨channelOutputPMF p_X Qnext, ?_, fun q' hq' ↦ ?_⟩
  · dsimp only; rw [rdpfTiltedMarginal_def, ← hfp]
  · let Q' := rdpfTiltedChannel d f p_X s_D s_P h (fun y ↦ (q' y).toReal)
    have hmarg' : channelOutputPMF p_X Q' = q' := (hq'.trans (rdpfTiltedMarginal_def ..)).symm
    have hQ'_fp : Q' = rdpfTiltedChannel d f p_X s_D s_P h
        (fun y ↦ (channelOutputPMF p_X Q' y).toReal) := by rw [hmarg']
    have hQ'_pos : ∀ x y, Q' x y ≠ 0 := fun x y ↦ by
      rw [Ne, rdpfTiltedChannel_eq_zero_iff]; exact hh y
    have hQ'_eq := huniq Q'
      ⟨fun W ↦ (isMin_rdpfDoubleObj_left_of_tilted_fixedPoint hf hf1 hdiff d 0 0 hsP hp hh
        hQ'_fp W).1, hQ'_pos, hQ'_fp⟩
    rw [← hmarg', hQ'_eq]

/-- Fixed-point specification of `oamNextMarginal` and `oamNextChannel`. -/
theorem oamNextMarginal_spec {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh : ∀ y, h y ≠ 0) :
    oamNextMarginal d f p_X s_D s_P h = rdpfTiltedMarginal d f p_X s_D s_P h
        (fun y ↦ (oamNextMarginal d f p_X s_D s_P h y).toReal) ∧
      channelOutputPMF p_X (oamNextChannel d f p_X s_D s_P h) =
        oamNextMarginal d f p_X s_D s_P h ∧
      (∀ y, oamNextMarginal d f p_X s_D s_P h y ≠ 0) ∧
      (∀ x y, oamNextChannel d f p_X s_D s_P h x y ≠ 0) := by
  obtain ⟨q₀, hq₀, _⟩ := existsUnique_oamImplicitMarginal hf hf1 hdiff d (s_D := s_D) hsP hp hh
  have hex : ∃ q : PMF X, q = rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (q y).toReal) :=
    ⟨q₀, hq₀⟩
  have hfp : oamNextMarginal d f p_X s_D s_P h = rdpfTiltedMarginal d f p_X s_D s_P h
      (fun y ↦ (oamNextMarginal d f p_X s_D s_P h y).toReal) := by
    rw [oamNextMarginal_def, dite_eq_left hex]; exact Classical.choose_spec hex
  refine ⟨hfp, by rw [oamNextChannel_def, ← rdpfTiltedMarginal_def]; exact hfp.symm,
    fun y ↦ by rw [hfp, Ne, rdpfTiltedMarginal_eq_zero_iff]; exact hh y,
    fun x y ↦ by rw [oamNextChannel_def, Ne, rdpfTiltedChannel_eq_zero_iff]; exact hh y⟩

/-- Uniqueness characterization of `oamNextMarginal`. -/
theorem oamNextMarginal_eq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh : ∀ y, h y ≠ 0) {q : PMF X}
    (hq : q = rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (q y).toReal)) :
    q = oamNextMarginal d f p_X s_D s_P h :=
  (existsUnique_oamImplicitMarginal hf hf1 hdiff d (s_D := s_D) hsP hp hh).unique hq
    (oamNextMarginal_spec hf hf1 hdiff d hsP hp hh).1

/-- `oamNextChannel` strictly minimizes `Q ↦ rdpfDoubleObj d f p_X D P s_D s_P Q h`. -/
theorem rdpfDoubleObj_oamNextChannel_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) (D P : ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh : ∀ y, h y ≠ 0) (Q : DiscreteChannel X X) :
    rdpfDoubleObj d f p_X D P s_D s_P (oamNextChannel d f p_X s_D s_P h) h ≤
        rdpfDoubleObj d f p_X D P s_D s_P Q h ∧
      (rdpfDoubleObj d f p_X D P s_D s_P Q h ≤
        rdpfDoubleObj d f p_X D P s_D s_P (oamNextChannel d f p_X s_D s_P h) h →
        Q = oamNextChannel d f p_X s_D s_P h) := by
  obtain ⟨_, hmarg, _, _⟩ := oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp hh
  refine isMin_rdpfDoubleObj_left_of_tilted_fixedPoint hf hf1 hdiff d D P hsP hp hh ?_ Q
  rw [hmarg, ← oamNextChannel_def]

/-- **Newton root characterization of `oamNextMarginal`**: `oamNextMarginal` is the unique
probability mass function solving `namRootMap ... h q = 0`. -/
theorem namRootMap_oamNextMarginal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh : ∀ y, h y ≠ 0) :
    namRootMap d f p_X s_D s_P (fun i ↦ (h i).toReal)
        (fun i ↦ (oamNextMarginal d f p_X s_D s_P h i).toReal) = 0 ∧
      ∀ q : PMF X, namRootMap d f p_X s_D s_P (fun i ↦ (h i).toReal)
        (fun i ↦ (q i).toReal) = 0 → q = oamNextMarginal d f p_X s_D s_P h :=
  ⟨(namRootMap_eq_zero_iff ..).mpr (oamNextMarginal_spec hf hf1 hdiff d hsP hp hh).1,
    fun _ h0 ↦ oamNextMarginal_eq hf hf1 hdiff d hsP hp hh ((namRootMap_eq_zero_iff ..).mp h0)⟩

/-- **Global attainment of the double-minimization objective**: for convex $f$ on $(0, \infty)$
with $f(1) = 0$ and $0 \le s_P$, `rdpfDoubleObj` attains its global minimum over all pairs
$(Q, h)$ at a pair $(Q^*, h^*)$ with $h^* = \mathrm{channelOutputPMF}\,p_X\,Q^*$. -/
theorem exists_minimizer_rdpfDoubleObj {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (d : X → X → ℝ) (D P s_D : ℝ) {s_P : ℝ} (hsP : 0 ≤ s_P) (p_X : PMF X) :
    ∃ (Qstar : DiscreteChannel X X) (hstar : PMF X), hstar = channelOutputPMF p_X Qstar ∧
      ENNReal.ofReal s_P * pmfFDiv f p_X hstar ≠ ⊤ ∧
      ∀ (Q : DiscreteChannel X X) (h : PMF X), rdpfDoubleObj d f p_X D P s_D s_P Qstar hstar ≤
        rdpfDoubleObj d f p_X D P s_D s_P Q h := by
  have hcoord : ∀ x y : X, Continuous (fun W : X → X → ℝ ↦ W x y) := fun x y ↦
    (continuous_apply y).comp (continuous_apply (i := x))
  let miDistFn (W : X → X → ℝ) : ℝ :=
    ((∑ y : X, Real.negMulLog (∑ x : X, (p_X x).toReal * W x y)) -
      ∑ x : X, ∑ y : X, (p_X x).toReal * Real.negMulLog (W x y)) +
      s_D * ((∑ x : X, ∑ y : X, (p_X x).toReal * W x y * d x y) - D) - s_P * P
  have hcont : Continuous miDistFn :=
    (((continuous_sum_fintype fun y ↦ Real.continuous_negMulLog.comp
        (continuous_sum_fintype fun x ↦ continuous_const.mul (hcoord x y))).sub
      (continuous_sum_fintype fun x ↦ continuous_sum_fintype fun y ↦
        continuous_const.mul (Real.continuous_negMulLog.comp (hcoord x y)))).add
      (continuous_const.mul ((continuous_sum_fintype fun x ↦ continuous_sum_fintype fun y ↦
        (continuous_const.mul (hcoord x y)).mul continuous_const).sub continuous_const))).sub
      continuous_const
  have hmi_eq (Q : DiscreteChannel X X) :
      (∑ y : X, Real.negMulLog (∑ x : X, (p_X x).toReal * (Q x y).toReal)) -
        (∑ x : X, ∑ y : X, (p_X x).toReal * Real.negMulLog (Q x y).toReal) =
      channelMutualInfoNat p_X Q := by
    symm
    rw [channelMutualInfoNat_def, Finset.sum_comm,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun x y ↦ (p_X x).toReal * Real.negMulLog (Q x y).toReal), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; set qy := (channelOutputPMF p_X Q y).toReal
    have hqy_sum : qy = ∑ x : X, (p_X x).toReal * (Q x y).toReal :=
      toReal_channelOutputPMF_apply p_X Q y
    rw [← hqy_sum]; by_cases hqy0 : qy = 0
    · have hterm0 : ∀ x : X, (p_X x).toReal * (Q x y).toReal = 0 := fun x ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp (hqy_sum.symm.trans hqy0) x
          (Finset.mem_univ x)
      rw [Finset.sum_eq_zero fun x _ ↦ by rw [hterm0 x, zero_mul], Finset.sum_eq_zero fun x _ ↦ by
        rcases mul_eq_zero.mp (hterm0 x) with hp0 | hQ0 <;> [simp [hp0]; simp [hQ0]]]
      simp [hqy0]
    · have hsplit (x : X) : (p_X x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / qy) =
          -(p_X x).toReal * Real.negMulLog (Q x y).toReal -
            (p_X x).toReal * (Q x y).toReal * Real.log qy := by
        by_cases hQ0 : (Q x y).toReal = 0; · simp [hQ0]
        rw [Real.log_div hQ0 hqy0, Real.negMulLog]; ring
      simp_rw [hsplit]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hqy_sum, Real.negMulLog]
      simp only [neg_mul, Finset.sum_neg_distrib]; ring
  have heq (Q : DiscreteChannel X X) : miDistFn (fun x y ↦ (Q x y).toReal) +
      s_P * pmfFDivReal f p_X (channelOutputPMF p_X Q) =
      rdpfDoubleObjReal d f p_X D P s_D s_P Q (channelOutputPMF p_X Q) := by
    dsimp [miDistFn]; rw [hmi_eq Q, rdpfDoubleObjReal_def, ← toReal_channelMutualInfoENN,
      channelMutualInfoENN_eq_channelKL_outputPMF, expectedDistortion_def]; ring
  obtain ⟨Qstar, hfin, hmin⟩ := exists_min_channel_add_fDiv hf hf1 hsP p_X hcont
  refine ⟨Qstar, channelOutputPMF p_X Qstar, rfl, hfin, fun Q h ↦ ?_⟩
  refine le_trans ?_ (rdpfDoubleObj_marginal_le d f p_X D P s_D s_P Q h)
  have hKL_ne : ∀ W : DiscreteChannel X X,
      channelKL p_X W (channelOutputPMF p_X W) ≠ ⊤ := fun W ↦ by
    rw [← channelMutualInfoENN_eq_channelKL_outputPMF]; exact channelMutualInfoENN_ne_top p_X W
  by_cases hQ_fin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) = ⊤
  · rw [(rdpfDoubleObj_eq_top_iff d f p_X D P s_D s_P Q _).mpr (Or.inr hQ_fin)]; exact le_top
  · rw [rdpfDoubleObj_eq_coe d f p_X D P hsP (hKL_ne Qstar) hfin,
      rdpfDoubleObj_eq_coe d f p_X D P hsP (hKL_ne Q) hQ_fin, EReal.coe_le_coe_iff,
      ← heq Qstar, ← heq Q]
    exact hmin Q hQ_fin

/-- **Parametric double-minimization characterization of the RDPF**: if $0 \le s_D$, $0 \le s_P$,
and $(Q^*, h^*)$ globally minimizes `rdpfDoubleObj` with
`pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤`, then $h^* = \mathrm{channelOutputPMF}\,p_X\,Q^*$
and at $(D_s, P_s) = (\mathbb{E}_{Q^*}[d], D_{f,\mathbb{R}}(p_X \Vert h^*))$, $Q^*$ achieves
`rdpfReal p_X d (pmfFDiv f) D_s P_s = channelMutualInfoNat p_X Qstar`, which equals the double
minimum of `rdpfDoubleObj d f p_X D_s P_s s_D s_P`. -/
theorem rdpfReal_eq_doubleMin (d : X → X → ℝ) (f : ℝ → ℝ) (D₀ P₀ : ℝ)
    {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) {p_X : PMF X}
    {Qstar : DiscreteChannel X X} {hstar : PMF X}
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X),
      rdpfDoubleObj d f p_X D₀ P₀ s_D s_P Qstar hstar ≤
        rdpfDoubleObj d f p_X D₀ P₀ s_D s_P Q h)
    (hdiv_fin : pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤) :
    let D_s := expectedDistortion p_X Qstar d
    let P_s := pmfFDivReal f p_X hstar
    hstar = channelOutputPMF p_X Qstar ∧
      Qstar ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D_s P_s ∧
      rdpfReal p_X d (pmfFDiv f) D_s P_s = channelMutualInfoNat p_X Qstar ∧
      rdpfDoubleObj d f p_X D_s P_s s_D s_P Qstar hstar =
        ((rdpfReal p_X d (pmfFDiv f) D_s P_s : ℝ) : EReal) ∧
      ∀ (Q : DiscreteChannel X X) (h : PMF X),
        ((rdpfReal p_X d (pmfFDiv f) D_s P_s : ℝ) : EReal) ≤
          rdpfDoubleObj d f p_X D_s P_s s_D s_P Q h := by
  intro D_s P_s
  have hprod_fin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiv_fin
  have hh_eq : hstar = channelOutputPMF p_X Qstar :=
    (rdpfDoubleObj_eq_marginal_iff d f p_X D₀ P₀ s_D s_P hprod_fin).mp
      (le_antisymm (hmin Qstar (channelOutputPMF p_X Qstar))
        (rdpfDoubleObj_marginal_le d f p_X D₀ P₀ s_D s_P Qstar hstar))
  have hfeas : Qstar ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D_s P_s := by
    rw [mem_rdpfFeasibleSet_iff]; refine ⟨le_rfl, pmfFDivReal_nonneg .., ?_⟩
    dsimp [P_s]; rw [hh_eq, pmfFDivReal_def, ENNReal.ofReal_toReal hdiv_fin]
  have hKL_Qstar : channelKL p_X Qstar hstar ≠ ⊤ := by
    rw [hh_eq, ← channelMutualInfoENN_eq_channelKL_outputPMF]
    exact channelMutualInfoENN_ne_top p_X Qstar
  have hval_Qstar : rdpfDoubleObj d f p_X D_s P_s s_D s_P Qstar hstar =
      ((channelMutualInfoNat p_X Qstar : ℝ) : EReal) := by
    rw [rdpfDoubleObj_eq_coe d f p_X D_s P_s hsP hKL_Qstar hprod_fin, EReal.coe_eq_coe_iff,
      rdpfDoubleObjReal_def, hh_eq, ← channelMutualInfoENN_eq_channelKL_outputPMF,
      toReal_channelMutualInfoENN]
    dsimp [D_s, P_s]; rw [hh_eq]; ring
  have hmin_shift (Q : DiscreteChannel X X) (h : PMF X) :
      rdpfDoubleObj d f p_X D_s P_s s_D s_P Qstar hstar ≤
        rdpfDoubleObj d f p_X D_s P_s s_D s_P Q h :=
    (rdpfDoubleObj_le_iff_shift d f p_X D₀ P₀ D_s P_s s_D s_P Qstar Q hstar h).mp (hmin Q h)
  have hrdpf_eq : rdpfReal p_X d (pmfFDiv f) D_s P_s = channelMutualInfoNat p_X Qstar := by
    refine le_antisymm (rdpfReal_le_of_mem hfeas)
      ((le_rdpfReal_iff ⟨Qstar, hfeas⟩).mpr fun Q hQ ↦ ?_)
    obtain ⟨hdQ, _, hpQ⟩ := mem_rdpfFeasibleSet_iff.mp hQ
    have hQ_div_fin : pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpQ
    have hQ_prod_fin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ_div_fin
    have hKL_Q : channelKL p_X Q (channelOutputPMF p_X Q) ≠ ⊤ := by
      rw [← channelMutualInfoENN_eq_channelKL_outputPMF]; exact channelMutualInfoENN_ne_top p_X Q
    have hle := hmin_shift Q (channelOutputPMF p_X Q)
    rw [hval_Qstar, rdpfDoubleObj_eq_coe d f p_X D_s P_s hsP hKL_Q hQ_prod_fin,
      EReal.coe_le_coe_iff, rdpfDoubleObjReal_def, ← channelMutualInfoENN_eq_channelKL_outputPMF,
      toReal_channelMutualInfoENN] at hle
    have hpQ_real : pmfFDivReal f p_X (channelOutputPMF p_X Q) ≤ P_s := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpQ
      rwa [ENNReal.toReal_ofReal (pmfFDivReal_nonneg ..), ← pmfFDivReal_def] at htr
    linarith [mul_nonpos_of_nonneg_of_nonpos hsD (sub_nonpos.mpr hdQ),
      mul_nonpos_of_nonneg_of_nonpos hsP (sub_nonpos.mpr hpQ_real)]
  exact ⟨hh_eq, hfeas, hrdpf_eq, by rw [hval_Qstar, hrdpf_eq],
    fun Q h ↦ by rw [hrdpf_eq, ← hval_Qstar]; exact hmin_shift Q h⟩

end ImplicitOAMStepComplete
end Papers.arxiv_2408_15015
end
