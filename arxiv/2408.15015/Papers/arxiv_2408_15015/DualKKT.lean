module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.ParametricOptimality

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Dual Reformulation and KKT Optimality Conditions for the RDPF

Dual reformulation of the single-letter rate-distortion-perception function (RDPF) after minimizing
out the transition channel $Q[h]$, and necessary and sufficient Karush–Kuhn–Tucker (KKT) optimality
conditions in terms of the scaling coefficient vector $c[h, q_Y]$.

## Main declarations
* `rdpfDualObjReal`, `rdpfDoubleObjReal_oamNextChannel_eq`, `sInf_rdpfDualObjReal_eq_rdpfReal`,
  `rdpfDualObjReal_eq_rdpfReal_of_forall_ne_zero`.
* `isMin_rdpfDoubleObj_of_rdpfCoeffC`, `isMin_rdpfDoubleObj_iff_rdpfCoeffC`,
  `isMin_rdpfDoubleObj_iff_rdpfCoeffC_zero_sP`.

## Source correspondence (`main.tex`)
* `\label{cor: Minimization Conditions}` and `\label{eq: dual after Q optimization}`
  (`lines 317–333`): `rdpfDualObjReal`, `rdpfDoubleObjReal_oamNextChannel_eq`,
  `sInf_rdpfDualObjReal_eq_rdpfReal`, and `rdpfDualObjReal_eq_rdpfReal_of_forall_ne_zero`.
* `\label{lemma: opt_condition_q}` and `\label{proof: opt_condition_q}` (`lines 337–347, 915–929`):
  `isMin_rdpfDoubleObj_of_rdpfCoeffC`, `isMin_rdpfDoubleObj_iff_rdpfCoeffC`, and the
  boundary-inclusive classical Blahut–Arimoto specialization
  `isMin_rdpfDoubleObj_iff_rdpfCoeffC_zero_sP`. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Dual Reformulation after Channel Optimization -/

section DualReformulation
variable {X : Type*} [Fintype X]

/-- Dual functional
$-s_D D - s_P P + s_P \sum_y p_X(y) f'(p_X(y)/q_Y[h](y)) -
\sum_x p_X(x) \log(\sum_y h(y) A[q_Y[h]](x, y, s))$ obtained after minimizing out $Q$. -/
def rdpfDualObjReal (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (D P s_D s_P : ℝ) (h : PMF X) : ℝ :=
  -s_D * D - s_P * P +
    s_P * (∑ y : X, (p_X y).toReal *
      deriv f ((p_X y).toReal / (oamNextMarginal d f p_X s_D s_P h y).toReal)) -
    ∑ x : X, (p_X x).toReal * Real.log (∑ y : X, (h y).toReal *
      rdpfTiltA d f p_X s_D s_P (fun i ↦ (oamNextMarginal d f p_X s_D s_P h i).toReal) x y)

/-- Definitional unfolding of `rdpfDualObjReal`. -/
theorem rdpfDualObjReal_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (D P s_D s_P : ℝ)
    (h : PMF X) : rdpfDualObjReal d f p_X D P s_D s_P h =
      -s_D * D - s_P * P +
        s_P * (∑ y : X, (p_X y).toReal *
          deriv f ((p_X y).toReal / (oamNextMarginal d f p_X s_D s_P h y).toReal)) -
        ∑ x : X, (p_X x).toReal * Real.log (∑ y : X, (h y).toReal *
          rdpfTiltA d f p_X s_D s_P (fun i ↦ (oamNextMarginal d f p_X s_D s_P h i).toReal) x y) :=
  by rfl
end DualReformulation

section DualAndKKT
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Dual reformulation identity**: substituting $Q[h] = \mathrm{oamNextChannel}$ into
`rdpfDoubleObjReal` yields `rdpfDualObjReal`. -/
theorem rdpfDoubleObjReal_oamNextChannel_eq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) (D P : ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (hh : ∀ y, h y ≠ 0) :
    rdpfDoubleObjReal d f p_X D P s_D s_P (oamNextChannel d f p_X s_D s_P h) h =
      rdpfDualObjReal d f p_X D P s_D s_P h := by
  obtain ⟨hfp, hmarg, hq_pos, _⟩ := oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp hh
  set q := oamNextMarginal d f p_X s_D s_P h; set v : X → ℝ := fun y ↦ (q y).toReal
  have hKL := (channelKL_rdpfTiltedChannel_toReal d f p_X s_D s_P h v).2
  rw [← oamNextChannel_def, ← hfp] at hKL
  have hfdiv := (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_pos).2
  have hcancel : (∑ y : X, (q y).toReal * f ((p_X y).toReal / (q y).toReal)) -
      (∑ y : X, (q y).toReal * fDivDualTilt f (p_X y).toReal (v y)) =
      ∑ y : X, (p_X y).toReal * deriv f ((p_X y).toReal / (q y).toReal) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hqy := (ENNReal.toReal_pos (hq_pos y) (q.apply_ne_top y)).ne'
    dsimp [v]; rw [fDivDualTilt_def]; field_simp [hqy]; ring
  rw [rdpfDoubleObjReal_def, hKL, hmarg, hfdiv, rdpfDualObjReal_def]
  linear_combination s_P * hcancel

/-- **Dual reformulation of the RDPF**: the infimum of `rdpfDualObjReal` over full-support priors
$h \in \mathrm{PMF}\,X$ equals `rdpfReal p_X d (pmfFDiv f) D_s P_s`. -/
theorem sInf_rdpfDualObjReal_eq_rdpfReal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P)
    {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0) {Qstar : DiscreteChannel X X} {hstar : PMF X}
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X), rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar hstar ≤
      rdpfDoubleObj d f p_X 0 0 s_D s_P Q h)
    (hdiv_fin : pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤) :
    let D_s := expectedDistortion p_X Qstar d
    let P_s := pmfFDivReal f p_X hstar
    let posPriors : Set (PMF X) := {h | ∀ y, h y ≠ 0}
    posPriors.Nonempty ∧ BddBelow (rdpfDualObjReal d f p_X D_s P_s s_D s_P '' posPriors) ∧
      sInf (rdpfDualObjReal d f p_X D_s P_s s_D s_P '' posPriors) =
        rdpfReal p_X d (pmfFDiv f) D_s P_s := by
  intro D_s P_s posPriors
  obtain ⟨hh_eq, _, hrdpf_eq, _, hlow⟩ := rdpfReal_eq_doubleMin d f 0 0 hsD hsP hmin hdiv_fin
  have hne : posPriors.Nonempty := ⟨p_X, hp⟩
  have hle_dual : ∀ h ∈ posPriors,
      rdpfReal p_X d (pmfFDiv f) D_s P_s ≤ rdpfDualObjReal d f p_X D_s P_s s_D s_P h := by
    intro h hh
    rw [← rdpfDoubleObjReal_oamNextChannel_eq hf hf1 hdiff d D_s P_s hsP hp hh]
    obtain ⟨_, hmarg, hq_pos, _⟩ := oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp hh
    have hfin : ENNReal.ofReal s_P * pmfFDiv f p_X
        (channelOutputPMF p_X (oamNextChannel d f p_X s_D s_P h)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp (hmarg ▸ hq_pos)).1
    have hE := hlow (oamNextChannel d f p_X s_D s_P h) h
    rwa [rdpfDoubleObj_eq_coe d f p_X D_s P_s hsP (channelKL_ne_top fun _ _ _ _ ↦ hh _) hfin,
      EReal.coe_le_coe_iff] at hE
  have hbdd : BddBelow (rdpfDualObjReal d f p_X D_s P_s s_D s_P '' posPriors) :=
    ⟨rdpfReal p_X d (pmfFDiv f) D_s P_s, by rintro _ ⟨h, hh, rfl⟩; exact hle_dual h hh⟩
  refine ⟨hne, hbdd, le_antisymm ?_
    (le_csInf (hne.image _) (by rintro _ ⟨h, hh, rfl⟩; exact hle_dual h hh))⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hkl_p_ne : klDiv hstar.toMeasure p_X.toMeasure ≠ ⊤ :=
    klDiv_ne_top (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by
      rw [p_X.toMeasure_apply_singleton y (measurableSet_singleton y)]; exact hp y)
      Integrable.of_finite
  set K := (klDiv hstar.toMeasure p_X.toMeasure).toReal
  have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
  let tval : ℝ := min (1 / 2) (ε / (K + 1))
  have ht_pos : 0 < tval := lt_min (by norm_num) (div_pos hε (by linarith))
  have ht_lt1 : tval < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let a : ℝ≥0 := ⟨tval, ht_pos.le⟩
  let b : ℝ≥0 := ⟨1 - tval, sub_nonneg.mpr ht_lt1.le⟩
  have ha_coe : (a : ℝ) = tval := rfl
  have hb_coe : (b : ℝ) = 1 - tval := rfl
  have hab : a + b = 1 := NNReal.eq (by rw [NNReal.coe_add, NNReal.coe_one, ha_coe, hb_coe]; ring)
  let ht_pmf : PMF X := p_X.mix hab hstar
  have hht_pos : ht_pmf ∈ posPriors := fun y ↦ by
    have htr : 0 < (ht_pmf y).toReal := by
      dsimp only [ht_pmf]
      rw [PMF.mix_apply, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (p_X.apply_ne_top y))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hstar.apply_ne_top y)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
        ha_coe, hb_coe]
      exact add_pos_of_pos_of_nonneg
        (mul_pos ht_pos (ENNReal.toReal_pos (hp y) (p_X.apply_ne_top y)))
        (mul_nonneg (sub_nonneg.mpr ht_lt1.le) ENNReal.toReal_nonneg)
    exact fun h0 ↦ htr.ne' (by simp [h0])
  have hdual_le_Qstar : rdpfDualObjReal d f p_X D_s P_s s_D s_P ht_pmf ≤
      rdpfDoubleObjReal d f p_X D_s P_s s_D s_P Qstar ht_pmf := by
    rw [← rdpfDoubleObjReal_oamNextChannel_eq hf hf1 hdiff d D_s P_s hsP hp hht_pos]
    obtain ⟨_, hmarg, hq_pos, _⟩ := oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp hht_pos
    have h1 : ENNReal.ofReal s_P * pmfFDiv f p_X
        (channelOutputPMF p_X (oamNextChannel d f p_X s_D s_P ht_pmf)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp (hmarg ▸ hq_pos)).1
    have h2 : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiv_fin
    have hle :=
      (rdpfDoubleObj_oamNextChannel_le hf hf1 hdiff d D_s P_s (s_D := s_D) hsP hp hht_pos Qstar).1
    rwa [rdpfDoubleObj_eq_coe d f p_X D_s P_s hsP (channelKL_ne_top fun _ _ _ _ ↦ hht_pos _) h1,
      rdpfDoubleObj_eq_coe d f p_X D_s P_s hsP (channelKL_ne_top fun _ _ _ _ ↦ hht_pos _) h2,
      EReal.coe_le_coe_iff] at hle
  have hkl_mix : (klDiv hstar.toMeasure ht_pmf.toMeasure).toReal ≤ tval * K := by
    have hle := klDiv_mix_right_le hab hstar p_X hstar
    rw [klDiv_self, mul_zero, add_zero] at hle
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_p_ne) hle
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ha_coe] at htr
  have hobj_Qstar : rdpfDoubleObjReal d f p_X D_s P_s s_D s_P Qstar ht_pmf =
      rdpfReal p_X d (pmfFDiv f) D_s P_s + (klDiv hstar.toMeasure ht_pmf.toMeasure).toReal := by
    have hkl_ht_ne : klDiv hstar.toMeasure ht_pmf.toMeasure ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_p_ne)
        ((klDiv_mix_right_le hab hstar p_X hstar).trans_eq (by rw [klDiv_self, mul_zero, add_zero]))
    rw [rdpfDoubleObjReal_def, channelKL_eq_channelMutualInfoENN_add_klDiv, ← hh_eq,
      ENNReal.toReal_add (channelMutualInfoENN_ne_top p_X Qstar) hkl_ht_ne,
      toReal_channelMutualInfoENN, ← hrdpf_eq]
    dsimp [D_s, P_s]; ring
  have htK_lt : tval * K < ε :=
    calc tval * K ≤ (ε / (K + 1)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK_nn
      _ < (ε / (K + 1)) * (K + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
      _ = ε := div_mul_cancel₀ ε (by linarith)
  exact lt_of_le_of_lt (csInf_le hbdd ⟨ht_pmf, hht_pos, rfl⟩) (by linarith)

/-- When the optimal marginal $h^*$ has full support, $Q^* = Q[h^*]$, $h^* = q_Y[h^*]$, and $h^*$
directly achieves `rdpfDualObjReal = rdpfReal`. -/
theorem rdpfDualObjReal_eq_rdpfReal_of_forall_ne_zero {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P)
    {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0) {Qstar : DiscreteChannel X X} {hstar : PMF X}
    (hhstar : ∀ y, hstar y ≠ 0)
    (hmin : ∀ (Q : DiscreteChannel X X) (h : PMF X), rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar hstar ≤
      rdpfDoubleObj d f p_X 0 0 s_D s_P Q h) :
    let D_s := expectedDistortion p_X Qstar d
    let P_s := pmfFDivReal f p_X hstar
    Qstar = oamNextChannel d f p_X s_D s_P hstar ∧
      hstar = oamNextMarginal d f p_X s_D s_P hstar ∧
      rdpfDualObjReal d f p_X D_s P_s s_D s_P hstar = rdpfReal p_X d (pmfFDiv f) D_s P_s := by
  intro D_s P_s
  have hQ₁_ne : rdpfDoubleObj d f p_X 0 0 s_D s_P (fun _ ↦ p_X) p_X ≠ ⊤ := by
    have hm : channelOutputPMF p_X (fun _ ↦ p_X) = p_X := by
      ext y; rw [channelOutputPMF_apply_fintype]; simp_rw [← Finset.sum_mul]
      rw [(tsum_fintype fun x ↦ p_X x).symm.trans p_X.tsum_coe, one_mul]
    rw [Ne, rdpfDoubleObj_eq_top_iff, not_or]
    exact ⟨channelKL_ne_top fun _ _ _ _ ↦ hp _, by rw [hm, pmfFDiv_self hf1, mul_zero]; simp⟩
  have hstar_ne_top : rdpfDoubleObj d f p_X 0 0 s_D s_P Qstar hstar ≠ ⊤ :=
    ne_top_of_le_ne_top hQ₁_ne (hmin (fun _ ↦ p_X) p_X)
  have hprod_fin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤ :=
    fun ht ↦ hstar_ne_top ((rdpfDoubleObj_eq_top_iff ..).mpr (Or.inr ht))
  have hh_eq : hstar = channelOutputPMF p_X Qstar :=
    (rdpfDoubleObj_eq_marginal_iff d f p_X 0 0 s_D s_P hprod_fin).mp
      (le_antisymm (hmin Qstar (channelOutputPMF p_X Qstar))
        (rdpfDoubleObj_marginal_le d f p_X 0 0 s_D s_P Qstar hstar))
  have hdiv_fin : pmfFDiv f p_X (channelOutputPMF p_X Qstar) ≠ ⊤ :=
    hh_eq ▸ (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hhstar).1
  obtain ⟨_, _, _, hval_eq, _⟩ := rdpfReal_eq_doubleMin d f 0 0 hsD hsP hmin hdiv_fin
  have hQ_eq : Qstar = oamNextChannel d f p_X s_D s_P hstar :=
    (rdpfDoubleObj_oamNextChannel_le hf hf1 hdiff d 0 0 hsP hp hhstar Qstar).2
      (hmin (oamNextChannel d f p_X s_D s_P hstar) hstar)
  have hm_eq : hstar = oamNextMarginal d f p_X s_D s_P hstar := by
    conv_lhs => rw [hh_eq, hQ_eq]
    exact (oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp hhstar).2.1
  have hdual_eq : rdpfDualObjReal d f p_X D_s P_s s_D s_P hstar =
      rdpfReal p_X d (pmfFDiv f) D_s P_s := by
    rw [← rdpfDoubleObjReal_oamNextChannel_eq hf hf1 hdiff d D_s P_s hsP hp hhstar, ← hQ_eq]
    have hE := hval_eq
    rw [rdpfDoubleObj_eq_coe d f p_X D_s P_s hsP (channelKL_ne_top fun _ _ _ _ ↦ hhstar _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiv_fin), EReal.coe_eq_coe_iff] at hE
    exact hE
  exact ⟨hQ_eq, hm_eq, hdual_eq⟩

/-! ### 2. Necessary and Sufficient KKT Optimality Conditions via $c[h, q_Y]$ -/

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma tilted_log_sum_nonneg (d : X → X → ℝ) (f : ℝ → ℝ) {p_X : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (s_D s_P : ℝ) (h : PMF X) (v : X → ℝ)
    (hc_le : ∀ y : X, rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) v y ≤ 1)
    (Q' : DiscreteChannel X X) :
    0 ≤ channelMutualInfoNat p_X Q' +
      (∑ x : X, (p_X x).toReal *
        Real.log (∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i)) +
      s_D * expectedDistortion p_X Q' d +
      s_P * (∑ y : X, (channelOutputPMF p_X Q' y).toReal *
        fDivDualTilt f (p_X y).toReal (v y)) := by
  set q' := channelOutputPMF p_X Q'
  let Z (x : X) : ℝ := ∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D s_P v x i
  have hZ_pos (x : X) : 0 < Z x := sum_pmf_mul_rdpfTiltA_pos d f p_X s_D s_P h v x
  have hpt (x y : X) :
      (p_X x).toReal * (Q' x y).toReal -
          (p_X x).toReal * (q' y).toReal * rdpfTiltA d f p_X s_D s_P v x y / Z x ≤
        (p_X x).toReal * (Q' x y).toReal * Real.log ((Q' x y).toReal / (q' y).toReal) +
          (p_X x).toReal * (Q' x y).toReal * Real.log (Z x) +
          s_D * ((p_X x).toReal * (Q' x y).toReal * d x y) +
          s_P * ((p_X x).toReal * (Q' x y).toReal * fDivDualTilt f (p_X y).toReal (v y)) := by
    by_cases hQ0 : Q' x y = 0
    · simp only [hQ0, ENNReal.toReal_zero, mul_zero, zero_mul, add_zero, zero_sub]
      have hnn : 0 ≤ (p_X x).toReal * (q' y).toReal * rdpfTiltA d f p_X s_D s_P v x y / Z x :=
        div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (rdpfTiltA_pos ..).le) (hZ_pos x).le
      linarith
    · have hQ_pos := ENNReal.toReal_pos hQ0 ((Q' x).apply_ne_top y)
      have hpx_pos := ENNReal.toReal_pos (hp x) (p_X.apply_ne_top x)
      have hq'_ne : q' y ≠ 0 := fun h0 ↦ by
        dsimp [q'] at h0; rw [channelOutputPMF_apply_fintype, Finset.sum_eq_zero_iff] at h0
        exact mul_ne_zero (hp x) hQ0 (h0 x (Finset.mem_univ x))
      have hq'_pos := ENNReal.toReal_pos hq'_ne (q'.apply_ne_top y)
      have hA_pos := rdpfTiltA_pos d f p_X s_D s_P v x y
      let r : ℝ := (q' y).toReal * rdpfTiltA d f p_X s_D s_P v x y / ((Q' x y).toReal * Z x)
      have hr_pos : 0 < r := div_pos (mul_pos hq'_pos hA_pos) (mul_pos hQ_pos (hZ_pos x))
      have hlog_r : Real.log r = -Real.log ((Q' x y).toReal / (q' y).toReal) - Real.log (Z x) -
          s_D * d x y - s_P * fDivDualTilt f (p_X y).toReal (v y) := by
        dsimp [r]
        rw [Real.log_div (mul_pos hq'_pos hA_pos).ne' (mul_pos hQ_pos (hZ_pos x)).ne',
          Real.log_mul hq'_pos.ne' hA_pos.ne', Real.log_mul hQ_pos.ne' (hZ_pos x).ne',
          Real.log_div hQ_pos.ne' hq'_pos.ne', log_rdpfTiltA]; ring
      have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr_pos)
        (mul_pos hpx_pos hQ_pos).le
      have hr_mul : (p_X x).toReal * (Q' x y).toReal * (r - 1) =
          (p_X x).toReal * (q' y).toReal * rdpfTiltA d f p_X s_D s_P v x y / Z x -
            (p_X x).toReal * (Q' x y).toReal := by
        dsimp [r]; field_simp [hQ_pos.ne', (hZ_pos x).ne']
      rw [hlog_r, hr_mul] at hmul; linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun y _ ↦ hpt x y
  have hrhs : (∑ x : X, ∑ y : X,
      ((p_X x).toReal * (Q' x y).toReal * Real.log ((Q' x y).toReal / (q' y).toReal) +
        (p_X x).toReal * (Q' x y).toReal * Real.log (Z x) +
        s_D * ((p_X x).toReal * (Q' x y).toReal * d x y) +
        s_P * ((p_X x).toReal * (Q' x y).toReal * fDivDualTilt f (p_X y).toReal (v y)))) =
      channelMutualInfoNat p_X Q' + (∑ x : X, (p_X x).toReal * Real.log (Z x)) +
        s_D * expectedDistortion p_X Q' d +
        s_P * (∑ y : X, (q' y).toReal * fDivDualTilt f (p_X y).toReal (v y)) := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ x : X, ∑ y : X, (p_X x).toReal * (Q' x y).toReal * Real.log (Z x) =
        ∑ x : X, (p_X x).toReal * Real.log (Z x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h2 : ∑ y : X, (p_X x).toReal * (Q' x y).toReal * Real.log (Z x) =
          (p_X x).toReal * (∑ y : X, (Q' x y).toReal) * Real.log (Z x) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [h2, (Q' x).sum_toReal_eq_one, mul_one]
    have h2 : ∑ x : X, ∑ y : X, s_D * ((p_X x).toReal * (Q' x y).toReal * d x y) =
        s_D * expectedDistortion p_X Q' d := by
      rw [expectedDistortion_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    have h3 : ∑ x : X, ∑ y : X,
        s_P * ((p_X x).toReal * (Q' x y).toReal * fDivDualTilt f (p_X y).toReal (v y)) =
        s_P * ∑ y : X, (q' y).toReal * fDivDualTilt f (p_X y).toReal (v y) := by
      have hs1 : (∑ x : X, ∑ y : X,
          s_P * ((p_X x).toReal * (Q' x y).toReal * fDivDualTilt f (p_X y).toReal (v y))) =
          s_P * ∑ x : X, ∑ y : X,
            (p_X x).toReal * (Q' x y).toReal * fDivDualTilt f (p_X y).toReal (v y) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      rw [hs1]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [q']; rw [toReal_channelOutputPMF_apply, Finset.sum_mul]
    rw [← channelMutualInfoNat_def, h1, h2, h3]
  have hlhs : (∑ x : X, ∑ y : X, ((p_X x).toReal * (Q' x y).toReal -
      (p_X x).toReal * (q' y).toReal * rdpfTiltA d f p_X s_D s_P v x y / Z x)) =
      1 - ∑ y : X, (q' y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) v y := by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : ∑ x : X, ∑ y : X, (p_X x).toReal * (Q' x y).toReal = 1 := by
      simp_rw [← Finset.mul_sum, (Q' _).sum_toReal_eq_one, mul_one]; exact p_X.sum_toReal_eq_one
    have h2 : ∑ x : X, ∑ y : X,
        (p_X x).toReal * (q' y).toReal * rdpfTiltA d f p_X s_D s_P v x y / Z x =
        ∑ y : X, (q' y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) v y := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [rdpfCoeffC_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [Z]; ring
    rw [h1, h2]
  have hc_sum : ∑ y : X, (q' y).toReal *
      rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) v y ≤ 1 :=
    calc ∑ y : X, (q' y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) v y
        ≤ ∑ y : X, (q' y).toReal * 1 := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hc_le y) ENNReal.toReal_nonneg
      _ = 1 := by simp [q'.sum_toReal_eq_one]
  rw [hlhs, hrhs] at hsum; linarith

/-- **Sufficiency of the KKT scaling condition**: if $h : \mathrm{PMF}\,X$ and
$Q = \mathrm{rdpfTiltedChannel}\,d\,f\,p_X\,s_D\,s_P\,h\,u$ (with
$u = \mathrm{channelOutputPMF}\,p_X\,Q$ having full support) satisfy $c[h, u](y) \le 1$ for all
$y \in X$ with equality whenever $h(y) \neq 0$, then $u = h$ and $(Q, h)$ globally minimizes
`rdpfDoubleObj`. -/
theorem isMin_rdpfDoubleObj_of_rdpfCoeffC {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) (D P : ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) {u : PMF X} (hu : ∀ y, u y ≠ 0)
    (hu_eq : u = rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (u y).toReal))
    (hc_le : ∀ y : X,
      rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) (fun i ↦ (u i).toReal) y ≤ 1)
    (hc_eq : ∀ y : X, h y ≠ 0 →
      rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) (fun i ↦ (u i).toReal) y = 1) :
    let Q := rdpfTiltedChannel d f p_X s_D s_P h (fun y ↦ (u y).toReal)
    u = h ∧ ∀ (Q' : DiscreteChannel X X) (h' : PMF X),
      rdpfDoubleObj d f p_X D P s_D s_P Q h ≤ rdpfDoubleObj d f p_X D P s_D s_P Q' h' := by
  intro Q
  have hu_eq_h : u = h := by
    ext y; refine (ENNReal.toReal_eq_toReal_iff' (u.apply_ne_top y) (h.apply_ne_top y)).mp ?_
    rw [hu_eq, rdpfTiltedMarginal_toReal_eq_mul_rdpfCoeffC]
    by_cases hhy : h y = 0; · simp [hhy]
    · rw [hc_eq y hhy, mul_one]
  refine ⟨hu_eq_h, fun Q' h' ↦ le_trans ?_ (rdpfDoubleObj_marginal_le d f p_X D P s_D s_P Q' h')⟩
  set q' := channelOutputPMF p_X Q'; set v : X → ℝ := fun y ↦ (u y).toReal
  have hQ_marg : channelOutputPMF p_X Q = u := by rw [hu_eq, rdpfTiltedMarginal_def]
  have hQ_div_fin : pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤ :=
    hQ_marg ▸ (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hu).1
  have hQ_prod_fin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ_div_fin
  have hKL_Q : channelKL p_X Q h ≠ ⊤ := (channelKL_rdpfTiltedChannel_toReal d f p_X s_D s_P h v).1
  have hKL_Q' : channelKL p_X Q' q' ≠ ⊤ := by
    rw [← channelMutualInfoENN_eq_channelKL_outputPMF]; exact channelMutualInfoENN_ne_top p_X Q'
  by_cases hQ'_prod : ENNReal.ofReal s_P * pmfFDiv f p_X q' = ⊤
  · rw [(rdpfDoubleObj_eq_top_iff d f p_X D P s_D s_P Q' q').mpr (Or.inr hQ'_prod)]; exact le_top
  · rw [rdpfDoubleObj_eq_coe d f p_X D P hsP hKL_Q hQ_prod_fin,
      rdpfDoubleObj_eq_coe d f p_X D P hsP hKL_Q' hQ'_prod, EReal.coe_le_coe_iff]
    have hKL_Q_val := (channelKL_rdpfTiltedChannel_toReal d f p_X s_D s_P h v).2
    rw [← hu_eq] at hKL_Q_val
    have hlog := tilted_log_sum_nonneg d f hp s_D s_P h v hc_le Q'
    have hbreg : 0 ≤ s_P * pmfFDivBregman f p_X q' v := by
      rcases hsP.eq_or_lt with rfl | hsP_pos; · simp
      · have hdiv_ne : pmfFDiv f p_X q' ≠ ⊤ := fun ht ↦
          hQ'_prod (by rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsP_pos).ne'])
        exact mul_nonneg hsP_pos.le (pmfFDivBregman_nonneg hf hf1 hdiff hp hdiv_ne
          fun y ↦ ENNReal.toReal_pos (hu y) (u.apply_ne_top y))
    have hfdiv_Q : pmfFDivReal f p_X u = fDivCoordSum f (fun y ↦ (p_X y).toReal) v := by
      rw [(pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hu).2, fDivCoordSum_def]
    have hlin : (∑ y : X, ((q' y).toReal - v y) * fDivDualTilt f (p_X y).toReal (v y)) =
        (∑ y : X, (q' y).toReal * fDivDualTilt f (p_X y).toReal (v y)) -
          ∑ y : X, (u y).toReal * fDivDualTilt f (p_X y).toReal (v y) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by dsimp [v]; ring
    rw [pmfFDivBregman_def, ← hfdiv_Q, hlin] at hbreg
    rw [rdpfDoubleObjReal_def, rdpfDoubleObjReal_def, hKL_Q_val,
      ← channelMutualInfoENN_eq_channelKL_outputPMF, toReal_channelMutualInfoENN, hQ_marg]
    linarith

/-- **Necessary and sufficient KKT optimality condition (`\label{lemma: opt_condition_q}`)**:
for smooth convex $f$ on $(0, \infty)$ with $f(1) = 0$, full-support $p_X$, $0 \le s_P$, and a
prior $h : \mathrm{PMF}\,X$ with tilted channel $Q = \mathrm{rdpfTiltedChannel}\,d\,f\,p_X\,s_D\,
s_P\,h\,u$ whose marginal $u = \mathrm{channelOutputPMF}\,p_X\,Q$ has full support:
$(Q, h)$ globally minimizes `rdpfDoubleObj` **if and only if** $c[h, u](y) \le 1$ for every
$y \in X$ and $c[h, u](y) = 1$ whenever $h(y) \neq 0$. -/
theorem isMin_rdpfDoubleObj_iff_rdpfCoeffC {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) (D P : ℝ) {s_D s_P : ℝ} (hsP : 0 ≤ s_P)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) {u : PMF X} (hu : ∀ y, u y ≠ 0)
    (hu_eq : u = rdpfTiltedMarginal d f p_X s_D s_P h (fun y ↦ (u y).toReal)) :
    let Q := rdpfTiltedChannel d f p_X s_D s_P h (fun y ↦ (u y).toReal)
    (∀ (Q' : DiscreteChannel X X) (h' : PMF X),
      rdpfDoubleObj d f p_X D P s_D s_P Q h ≤ rdpfDoubleObj d f p_X D P s_D s_P Q' h') ↔
      (∀ y : X, rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) (fun i ↦ (u i).toReal) y ≤ 1) ∧
      (∀ y : X, h y ≠ 0 →
        rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal) (fun i ↦ (u i).toReal) y = 1) := by
  intro Q
  refine ⟨fun hmin ↦ ?_, fun ⟨hc_le, hc_eq⟩ ↦
    (isMin_rdpfDoubleObj_of_rdpfCoeffC hf hf1 hdiff d D P hsP hp hu hu_eq hc_le hc_eq).2⟩
  have hQ_marg : channelOutputPMF p_X Q = u := by rw [hu_eq, rdpfTiltedMarginal_def]
  have hQ_prod_fin : ENNReal.ofReal s_P * pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hQ_marg ▸ (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hu).1)
  have hh_eq_u : h = u := by
    have heq := le_antisymm (hmin Q (channelOutputPMF p_X Q))
      (rdpfDoubleObj_marginal_le d f p_X D P s_D s_P Q h)
    rwa [rdpfDoubleObj_eq_marginal_iff d f p_X D P s_D s_P hQ_prod_fin, hQ_marg] at heq
  have hh_pos : ∀ y, h y ≠ 0 := hh_eq_u ▸ hu
  have hc_one (y : X) : rdpfCoeffC d f p_X s_D s_P (fun i ↦ (h i).toReal)
      (fun i ↦ (u i).toReal) y = 1 := by
    have hdiv := rdpfTiltedMarginal_div_eq_rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal)
      (hh_pos y)
    rw [← hu_eq] at hdiv
    have heq : (u y).toReal / (h y).toReal = 1 := by
      rw [hh_eq_u, div_self (ENNReal.toReal_pos (hu y) (u.apply_ne_top y)).ne']
    exact hdiv.symm.trans heq
  exact ⟨fun y ↦ (hc_one y).le, fun y _ ↦ hc_one y⟩

private lemma zero_sP_boundary_perturbation_lt (d : X → X → ℝ) (f : ℝ → ℝ) (D P s_D : ℝ)
    {p_X h : PMF X} (v : X → ℝ) {y₀ : X} (hy₀ : h y₀ = 0)
    (hgt : 1 < rdpfCoeffC d f p_X s_D 0 (fun i ↦ (h i).toReal) v y₀) :
    let Q := rdpfTiltedChannel d f p_X s_D 0 h v
    ∃ (Qε : DiscreteChannel X X) (hε : PMF X),
      rdpfDoubleObj d f p_X D P s_D 0 Qε hε < rdpfDoubleObj d f p_X D P s_D 0 Q h := by
  classical
  intro Q
  have hKL_Q := channelKL_rdpfTiltedChannel_toReal d f p_X s_D 0 h v
  set Z : X → ℝ := fun x ↦ ∑ i : X, (h i).toReal * rdpfTiltA d f p_X s_D 0 v x i
  have hZ_pos (x : X) : 0 < Z x := sum_pmf_mul_rdpfTiltA_pos d f p_X s_D 0 h v x
  set c := rdpfCoeffC d f p_X s_D 0 (fun i ↦ (h i).toReal) v y₀
  have hc_pos : 0 < c := zero_lt_one.trans hgt
  let α (x : X) : ℝ := rdpfTiltA d f p_X s_D 0 v x y₀ / Z x / c
  have hα_pos (x : X) : 0 < α x := div_pos (div_pos (rdpfTiltA_pos ..) (hZ_pos x)) hc_pos
  have hα_sum : ∑ x : X, (p_X x).toReal * α x = 1 := by
    have h1 : ∑ x : X, (p_X x).toReal * α x = c / c := by
      dsimp [α, c]; rw [rdpfCoeffC_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, div_self hc_pos.ne']
  let Amax : ℝ := 1 + ∑ x : X, α x
  have hAmax_gt (x : X) : α x < Amax := by
    have hle := Finset.single_le_sum (fun i _ ↦ (hα_pos i).le) (Finset.mem_univ x)
    dsimp [Amax]; linarith
  have hAmax_gt1 : 1 < Amax := by
    obtain ⟨x₀, _⟩ := p_X.support_nonempty
    have hpos := (hα_pos x₀).trans_le
      (Finset.single_le_sum (fun x _ ↦ (hα_pos x).le) (Finset.mem_univ x₀))
    dsimp [Amax]; linarith
  let M : ℝ := 1 + ∑ x : X, (p_X x).toReal * (α x) ^ 2
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ x : X, (p_X x).toReal * (α x) ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    dsimp [M]; linarith
  let ε : ℝ := min (1 / (2 * Amax)) (Real.log c / (4 * M))
  have hlogc_pos : 0 < Real.log c := Real.log_pos hgt
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le1 : ε ≤ 1 / (2 * Amax) := min_le_left _ _
  have hε_le2 : ε ≤ Real.log c / (4 * M) := min_le_right _ _
  have hε_lt_half : ε < 1 / 2 :=
    hε_le1.trans_lt (by rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith)
  have hεα_lt_half (x : X) : ε * α x < 1 / 2 :=
    calc ε * α x ≤ (1 / (2 * Amax)) * α x := mul_le_mul_of_nonneg_right hε_le1 (hα_pos x).le
      _ < (1 / (2 * Amax)) * Amax := mul_lt_mul_of_pos_left (hAmax_gt x) (by positivity)
      _ = 1 / 2 := by field_simp [(zero_lt_one.trans hAmax_gt1).ne']
  have hQ_erase (x : X) : ∑ y ∈ Finset.univ.erase y₀, (Q x y).toReal = 1 := by
    have h1 := (Q x).sum_toReal_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀),
      (rdpfTiltedChannel_eq_zero_iff ..).mpr hy₀, ENNReal.toReal_zero, zero_add] at h1
    exact h1
  have hh_erase : ∑ y ∈ Finset.univ.erase y₀, (h y).toReal = 1 := by
    have h1 := h.sum_toReal_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀), hy₀, ENNReal.toReal_zero, zero_add] at h1
    exact h1
  let Qε : DiscreteChannel X X := fun x ↦ PMF.ofFintype
    (fun y ↦ ENNReal.ofReal (if y = y₀ then ε * α x else (1 - ε * α x) * (Q x y).toReal)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by
        split_ifs
        · exact mul_nonneg hε_pos.le (hα_pos x).le
        · exact mul_nonneg (by linarith [hεα_lt_half x]) ENNReal.toReal_nonneg,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀), ite_eq_left rfl]
      rw [Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.mem_erase.mp hy).1,
        ← Finset.mul_sum, hQ_erase x, mul_one, add_sub_cancel, ENNReal.ofReal_one])
  let hε : PMF X := PMF.ofFintype
    (fun y ↦ ENNReal.ofReal (if y = y₀ then ε else (1 - ε) * (h y).toReal)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by
        split_ifs
        · exact hε_pos.le
        · exact mul_nonneg (by linarith [hε_lt_half]) ENNReal.toReal_nonneg,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀), ite_eq_left rfl]
      rw [Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.mem_erase.mp hy).1,
        ← Finset.mul_sum, hh_erase, mul_one, add_sub_cancel, ENNReal.ofReal_one])
  have hQε_real (x y : X) : (Qε x y).toReal =
      if y = y₀ then ε * α x else (1 - ε * α x) * (Q x y).toReal :=
    ENNReal.toReal_ofReal (by
      split_ifs
      · exact mul_nonneg hε_pos.le (hα_pos x).le
      · exact mul_nonneg (by linarith [hεα_lt_half x]) ENNReal.toReal_nonneg)
  have hhε_real (y : X) : (hε y).toReal = if y = y₀ then ε else (1 - ε) * (h y).toReal :=
    ENNReal.toReal_ofReal (by
      split_ifs
      · exact hε_pos.le
      · exact mul_nonneg (by linarith [hε_lt_half]) ENNReal.toReal_nonneg)
  have hsupp_ε : ∀ x y, p_X x ≠ 0 → Qε x y ≠ 0 → hε y ≠ 0 := fun x y _ hQne h0 ↦ by
    have htr : (hε y).toReal = 0 := by simp [h0]
    rw [hhε_real] at htr; by_cases hy : y = y₀
    · rw [ite_eq_left hy] at htr; exact hε_pos.ne' htr
    · rw [ite_eq_right hy, mul_eq_zero] at htr
      have hhy0 : h y = 0 := ((ENNReal.toReal_eq_zero_iff _).mp
        (htr.resolve_left (by linarith [hε_lt_half]))).resolve_right (h.apply_ne_top y)
      have hQε0 : (Qε x y).toReal = 0 := by
        rw [hQε_real, ite_eq_right hy, (rdpfTiltedChannel_eq_zero_iff ..).mpr hhy0]; simp
      exact hQne (((ENNReal.toReal_eq_zero_iff _).mp hQε0).resolve_right ((Qε x).apply_ne_top y))
  refine ⟨Qε, hε, ?_⟩
  rw [rdpfDoubleObj_eq_coe d f p_X D P le_rfl (channelKL_ne_top hsupp_ε) (by simp),
    rdpfDoubleObj_eq_coe d f p_X D P le_rfl hKL_Q.1 (by simp), EReal.coe_lt_coe_iff]
  have hdiff_eq : rdpfDoubleObjReal d f p_X D P s_D 0 Qε hε -
      rdpfDoubleObjReal d f p_X D P s_D 0 Q h =
      -ε * Real.log c + ∑ x : X, (p_X x).toReal * (1 - ε * α x) *
        Real.log ((1 - ε * α x) / (1 - ε)) := by
    rw [rdpfDoubleObjReal_def, rdpfDoubleObjReal_def, hKL_Q.2,
      (channelKL_toReal_eq_sum (p_X := p_X) (Q := Qε) (h := hε) hsupp_ε).2, expectedDistortion_def]
    simp only [zero_mul, sub_zero, add_zero]
    have hcomb : (∑ x : X, ∑ y : X, (p_X x).toReal * (Qε x y).toReal *
          Real.log ((Qε x y).toReal / (hε y).toReal)) +
        s_D * (∑ x : X, ∑ y : X, (p_X x).toReal * (Qε x y).toReal * d x y) =
        ∑ x : X, ((p_X x).toReal * (ε * α x) * (Real.log (α x) + s_D * d x y₀) +
          (p_X x).toReal * (1 - ε * α x) *
            (Real.log ((1 - ε * α x) / (1 - ε)) - Real.log (Z x))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
      have h0 : (p_X x).toReal * (Qε x y₀).toReal * Real.log ((Qε x y₀).toReal / (hε y₀).toReal) +
          s_D * ((p_X x).toReal * (Qε x y₀).toReal * d x y₀) =
          (p_X x).toReal * (ε * α x) * (Real.log (α x) + s_D * d x y₀) := by
        rw [hQε_real, hhε_real, ite_eq_left rfl, ite_eq_left rfl, mul_div_cancel_left₀ _ hε_pos.ne']
        ring
      have hpt (y : X) (hy : y ∈ Finset.univ.erase y₀) :
          (p_X x).toReal * (Qε x y).toReal * Real.log ((Qε x y).toReal / (hε y).toReal) +
            s_D * ((p_X x).toReal * (Qε x y).toReal * d x y) =
          (p_X x).toReal * (1 - ε * α x) * (Q x y).toReal *
            (Real.log ((1 - ε * α x) / (1 - ε)) - Real.log (Z x)) := by
        have hne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
        rw [hQε_real, hhε_real, ite_eq_right hne, ite_eq_right hne]
        by_cases hhy : h y = 0
        · have hQxy0 : Q x y = 0 := (rdpfTiltedChannel_eq_zero_iff ..).mpr hhy
          simp [hQxy0]
        · have hhy_pos := ENNReal.toReal_pos hhy (h.apply_ne_top y)
          have hA_pos := rdpfTiltA_pos d f p_X s_D 0 v x y
          have hdiv : (1 - ε * α x) * (Q x y).toReal / ((1 - ε) * (h y).toReal) =
              ((1 - ε * α x) / (1 - ε)) * (rdpfTiltA d f p_X s_D 0 v x y / Z x) := by
            dsimp [Q, Z]; rw [rdpfTiltedChannel_toReal]
            field_simp [hhy_pos.ne', (hZ_pos x).ne', (show 1 - ε ≠ 0 by linarith [hε_lt_half])]
          have hlogA : Real.log (rdpfTiltA d f p_X s_D 0 v x y) = -s_D * d x y := by
            rw [log_rdpfTiltA]; ring
          rw [hdiv,
            Real.log_mul (div_pos (by linarith [hεα_lt_half x]) (by linarith [hε_lt_half])).ne'
              (div_pos hA_pos (hZ_pos x)).ne',
            Real.log_div hA_pos.ne' (hZ_pos x).ne', hlogA]; ring
      rw [h0, Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← Finset.mul_sum, hQ_erase x, mul_one]
    have hlin_c : ∑ x : X, (p_X x).toReal * (ε * α x) *
          (Real.log (α x) + s_D * d x y₀ + Real.log (Z x)) = -ε * Real.log c := by
      have hpt (x : X) : (p_X x).toReal * (ε * α x) *
          (Real.log (α x) + s_D * d x y₀ + Real.log (Z x)) =
          (-ε * Real.log c) * ((p_X x).toReal * α x) := by
        have hA_pos := rdpfTiltA_pos d f p_X s_D 0 v x y₀
        have hlogα : Real.log (α x) = -s_D * d x y₀ - Real.log (Z x) - Real.log c := by
          dsimp [α]; rw [Real.log_div (div_pos hA_pos (hZ_pos x)).ne' hc_pos.ne',
            Real.log_div hA_pos.ne' (hZ_pos x).ne', log_rdpfTiltA]; ring
        rw [hlogα]; ring
      rw [Finset.sum_congr rfl fun x _ ↦ hpt x, ← Finset.mul_sum, hα_sum, mul_one]
    have hsplit : ∑ x : X, ((p_X x).toReal * (ε * α x) * (Real.log (α x) + s_D * d x y₀) +
        (p_X x).toReal * (1 - ε * α x) * (Real.log ((1 - ε * α x) / (1 - ε)) - Real.log (Z x))) +
        ∑ x : X, (p_X x).toReal * Real.log (Z x) =
        (∑ x : X, (p_X x).toReal * (ε * α x) * (Real.log (α x) + s_D * d x y₀ + Real.log (Z x))) +
        ∑ x : X, (p_X x).toReal * (1 - ε * α x) * Real.log ((1 - ε * α x) / (1 - ε)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hstep : (∑ x : X, ∑ y : X, (p_X x).toReal * (Qε x y).toReal *
          Real.log ((Qε x y).toReal / (hε y).toReal)) +
        s_D * ((∑ x : X, ∑ y : X, (p_X x).toReal * (Qε x y).toReal * d x y) - D) -
        (-s_D * expectedDistortion p_X Q d - (∑ x : X, (p_X x).toReal * Real.log (Z x)) +
          s_D * (expectedDistortion p_X Q d - D)) =
        ((∑ x : X, ∑ y : X, (p_X x).toReal * (Qε x y).toReal *
            Real.log ((Qε x y).toReal / (hε y).toReal)) +
          s_D * (∑ x : X, ∑ y : X, (p_X x).toReal * (Qε x y).toReal * d x y)) +
        ∑ x : X, (p_X x).toReal * Real.log (Z x) := by ring
    rw [hstep, hcomb, hsplit, hlin_c]
  have hrem_le : ∑ x : X, (p_X x).toReal * (1 - ε * α x) *
      Real.log ((1 - ε * α x) / (1 - ε)) ≤ 2 * ε ^ 2 * M := by
    have hpt (x : X) : (p_X x).toReal * (1 - ε * α x) * Real.log ((1 - ε * α x) / (1 - ε)) ≤
        (ε / (1 - ε)) * ((p_X x).toReal * (1 - α x) +
          ε * ((p_X x).toReal * (α x) ^ 2 - (p_X x).toReal * α x)) := by
      have h1me : 0 < 1 - ε := by linarith [hε_lt_half]
      have h1mea : 0 < 1 - ε * α x := by linarith [hεα_lt_half x]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h1mea h1me))
        (mul_nonneg (ENNReal.toReal_nonneg (a := p_X x)) h1mea.le)).trans_eq
        (by field_simp [h1me.ne']; ring)
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      at hsum_le
    have h0 : ∑ x : X, (p_X x).toReal * (1 - α x) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, p_X.sum_toReal_eq_one, hα_sum, sub_self]
    rw [h0, zero_add, hα_sum] at hsum_le
    have hdiv_le : ε / (1 - ε) ≤ 2 * ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - ε)]; nlinarith [hε_pos, hε_lt_half]
    calc _ ≤ (ε / (1 - ε)) * (ε * ((∑ x : X, (p_X x).toReal * (α x) ^ 2) - 1)) := hsum_le
      _ ≤ (ε / (1 - ε)) * (ε * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hε_pos.le)
            (div_nonneg hε_pos.le (by linarith))
      _ ≤ (2 * ε) * (ε * M) := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = 2 * ε ^ 2 * M := by ring
  have hstrict : 2 * ε ^ 2 * M < ε * Real.log c :=
    calc 2 * ε ^ 2 * M = ε * (2 * ε * M) := by ring
      _ ≤ ε * (2 * (Real.log c / (4 * M)) * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_le2 two_pos.le) hM_pos.le)
            hε_pos.le
      _ = ε * (Real.log c / 2) := by field_simp [hM_pos.ne']; ring
      _ < ε * Real.log c := mul_lt_mul_of_pos_left (by linarith) hε_pos
  linarith

/-- **Boundary-inclusive KKT optimality condition at $s_P = 0$ (classical Blahut–Arimoto)**:
for arbitrary $h : \mathrm{PMF}\,X$ (including boundary distributions with zero-mass coordinates)
and $Q = \mathrm{rdpfTiltedChannel}\,d\,f\,p_X\,s_D\,0\,h\,v$, $(Q, h)$ globally minimizes
`rdpfDoubleObj d f p_X D P s_D 0` **if and only if** $c[h, v](y) \le 1$ for all $y \in X$ and
$c[h, v](y) = 1$ whenever $h(y) \neq 0$. -/
theorem isMin_rdpfDoubleObj_iff_rdpfCoeffC_zero_sP (d : X → X → ℝ) (f : ℝ → ℝ) (D P s_D : ℝ)
    {p_X h : PMF X} (hp : ∀ x, p_X x ≠ 0) (v : X → ℝ) :
    let Q := rdpfTiltedChannel d f p_X s_D 0 h v
    (∀ (Q' : DiscreteChannel X X) (h' : PMF X),
      rdpfDoubleObj d f p_X D P s_D 0 Q h ≤ rdpfDoubleObj d f p_X D P s_D 0 Q' h') ↔
      (∀ y : X, rdpfCoeffC d f p_X s_D 0 (fun i ↦ (h i).toReal) v y ≤ 1) ∧
      (∀ y : X, h y ≠ 0 → rdpfCoeffC d f p_X s_D 0 (fun i ↦ (h i).toReal) v y = 1) := by
  intro Q
  have hKL_Q := channelKL_rdpfTiltedChannel_toReal d f p_X s_D 0 h v
  constructor
  · intro hmin
    have hh_eq : h = channelOutputPMF p_X Q :=
      (rdpfDoubleObj_eq_marginal_iff d f p_X D P s_D 0 (by simp)).mp
        (le_antisymm (hmin Q (channelOutputPMF p_X Q))
          (rdpfDoubleObj_marginal_le d f p_X D P s_D 0 Q h))
    have hc_eq : ∀ y : X, h y ≠ 0 → rdpfCoeffC d f p_X s_D 0 (fun i ↦ (h i).toReal) v y = 1 :=
      fun y hy ↦ by
        have hdiv := rdpfTiltedMarginal_div_eq_rdpfCoeffC d f p_X s_D 0 v hy
        rw [rdpfTiltedMarginal_def, ← hh_eq,
          div_self (ENNReal.toReal_pos hy (h.apply_ne_top y)).ne'] at hdiv
        exact hdiv.symm
    refine ⟨fun y₀ ↦ ?_, hc_eq⟩
    by_cases hy₀ : h y₀ = 0
    · by_contra hgt; push Not at hgt
      obtain ⟨Qε, hε, hlt⟩ := zero_sP_boundary_perturbation_lt d f D P s_D v hy₀ hgt
      exact not_le_of_gt hlt (hmin Qε hε)
    · exact (hc_eq y₀ hy₀).le
  · rintro ⟨hc_le, _⟩ Q' h'
    refine le_trans ?_ (rdpfDoubleObj_marginal_le d f p_X D P s_D 0 Q' h')
    have hKL_Q' : channelKL p_X Q' (channelOutputPMF p_X Q') ≠ ⊤ := by
      rw [← channelMutualInfoENN_eq_channelKL_outputPMF]; exact channelMutualInfoENN_ne_top p_X Q'
    rw [rdpfDoubleObj_eq_coe d f p_X D P le_rfl hKL_Q.1 (by simp),
      rdpfDoubleObj_eq_coe d f p_X D P le_rfl hKL_Q' (by simp), EReal.coe_le_coe_iff,
      rdpfDoubleObjReal_def, rdpfDoubleObjReal_def, hKL_Q.2,
      ← channelMutualInfoENN_eq_channelKL_outputPMF, toReal_channelMutualInfoENN]
    have hlog := tilted_log_sum_nonneg d f hp s_D 0 h v hc_le Q'
    simp only [zero_mul, sub_zero, add_zero] at hlog ⊢; linarith

end DualAndKKT

end Papers.arxiv_2408_15015
end
