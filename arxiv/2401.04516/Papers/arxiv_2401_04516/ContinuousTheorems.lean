module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević,
   "Hyers-Ulam stability for finite-dimensional nonautonomous dynamics",
   arXiv:2401.04516 (v1), https://arxiv.org/abs/2401.04516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/
public import Papers.arxiv_2401_04516.ContinuousAdmissibility
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Hyers–Ulam Stability Theorems (Theorems 3 and 4)
Main characterization theorems for continuous-time linear differential equations $x' = A(t)x$ on a
real finite-dimensional normed space $E$ (covering $\mathbb{R}^d$ with any norm and operator norm):
bounded inhomogeneous solvability under a summable trichotomy (Lemma 9), equivalence of
continuous-time Hyers–Ulam stability with admitting a summable trichotomy
(Theorem 3), gluing of a summable trichotomy with $P^+(0) = P^-(0)$ into a global
summable dichotomy on $\mathbb{R}$, and equivalence of Hyers–Ulam stability with uniqueness with
admitting a global summable dichotomy on $\mathbb{R}$ (Theorem 4).

## Main declarations

- **Inhomogeneous admissibility under summable trichotomy (Lemma 9)**:
  `exists_bounded_inhomogeneous_of_summableTrichotomy`.
- **Theorem 3**:
  `isContHyersUlamStable_iff_admitsSummableTrichotomy`.
- **Global dichotomy gluing and Theorem 4**:
  `HasSummableTrichotomy.hasSummableDichotomyOn_univ`,
  `isContHyersUlamStableUnique_iff_admitsSummableDichotomyOn_univ`.

## Source correspondence

Section 3 (Lemma 9, Theorem 3 `\label{yyy}`, and Theorem 4 `\label{qq}`) of Davor Dragičević,
"Hyers-Ulam stability for finite-dimensional nonautonomous dynamics", arXiv:2401.04516v1.

## Formalization Notes

- In the proof of Lemma 9 (`main.tex:562`), the backward uniform bound for $t \le 0$ is written as
  $\|T(t, 0) P^-(0)\| \le N$; the operator bounded for $t \le 0$ is $T(t, 0)(\mathrm{Id} - P^-(0))$
  (`norm_linearODEEvol_comp_id_sub_proj_le_of_summableDichotomyOn`), which is what applies to
  $x_1(0) \in \ker P^+(0) \subseteq \ker P^-(0)$ (`ContinuousExamples.lean` exhibits `negIdGen`
  where $\|T(t, 0) P^-(0)\| = e^{-t}$ is unbounded as $t \to -\infty$).
- Theorem 3 uses complements $Z \subseteq \mathcal{U}$ of $\mathcal{S}$ and
  $Z' \subseteq \mathcal{S}$ of $\mathcal{U}$ extracted from the repaired subspace sum
  $E = \mathcal{S} + \mathcal{U}$ (`contStableSubspace_sup_contUnstableSubspace_eq_top`).
-/

@[expose] public section
namespace Papers.arxiv_2401_04516
open Dynamics Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Inhomogeneous admissibility under summable trichotomy and Hyers–Ulam equivalence -/

section Theorem3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma trichotomy_fwd_part [CompleteSpace E] {A P_pos P_neg : ℝ → E →L[ℝ] E}
    (hA : Continuous A) {K N : ℝ} (hK : HasSummableDichotomyOnWith (Ici 0) A P_pos K)
    (hP_eq : P_neg 0 = (P_neg 0).comp (P_pos 0)) (hN1 : 1 ≤ N)
    (hN : ∀ t ≤ (0 : ℝ), ‖(linearODEEvol A t 0).comp (ContinuousLinearMap.id ℝ E - P_neg 0)‖ ≤ N)
    {z : ℝ → E} (hz : Continuous z) {M : ℝ} (hM0 : 0 ≤ M) (hz_bd : ∀ t : ℝ, ‖z t‖ ≤ M) :
    ∃ x₁ : ℝ → E, (∀ t : ℝ, ‖x₁ t‖ ≤ N * K * M) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt x₁ (A t (x₁ t) + z t) (Ici 0) t) ∧
      (∀ t ≤ (0 : ℝ), HasDerivWithinAt x₁ (A t (x₁ t)) (Iic 0) t) := by
  have hT := isLinearODEEvol_linearODEEvol hA
  rcases hK with ⟨hK_pos, hidem, hcomm, hint⟩
  have hP_cont : ContinuousOn P_pos (Ici 0) :=
    continuousOn_proj_of_intertwining hA hcomm
  let x₁_pos : ℝ → E := fun t ↦
    (∫ s in (0 : ℝ)..t, linearODEEvol A t s (P_pos s (z s))) -
      ∫ s in Ici t, linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))
  let x₁ : ℝ → E := fun t ↦ if 0 ≤ t then x₁_pos t else linearODEEvol A t 0 (x₁_pos 0)
  have hint_tail : ∀ t ≥ (0 : ℝ),
      IntegrableOn (fun s : ℝ ↦
        linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) (Ici t) ∧
        ‖∫ s in Ici t, linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))‖ ≤
          (∫ s in Ici t, ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P_pos s)‖) *
            M := by
    intro t ht
    obtain ⟨-, hi2, _⟩ := hint t ht
    rw [inter_eq_right.mpr (Ici_subset_Ici.mpr ht)] at hi2
    have hc : ContinuousOn (fun s : ℝ ↦
        linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) (Ici 0) :=
      (continuous_linearODEEvol_snd hA t).continuousOn.clm_apply
        ((continuousOn_const.sub hP_cont).clm_apply hz.continuousOn)
    have hpt_bd : ∀ s : ℝ, ‖linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))‖ ≤
        ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P_pos s)‖ * M := fun s ↦
      (ContinuousLinearMap.le_opNorm
        ((linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P_pos s)) (z s)).trans
        (mul_le_mul_of_nonneg_left (hz_bd s) (norm_nonneg _))
    have hi_vec : IntegrableOn (fun s : ℝ ↦
        linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) (Ici t) :=
      (hi2.const_mul M).mono'
        ((hc.mono (Ici_subset_Ici.mpr ht)).aestronglyMeasurable measurableSet_Ici)
        (Eventually.of_forall fun s ↦ (hpt_bd s).trans_eq (mul_comm _ _))
    refine ⟨hi_vec, (norm_integral_le_integral_norm _).trans ?_⟩
    rw [← integral_mul_const]
    exact setIntegral_mono_on hi_vec.norm (hi2.mul_const M) measurableSet_Ici fun s _ ↦ hpt_bd s
  have hx₁_pos_bd : ∀ t ≥ (0 : ℝ), ‖x₁_pos t‖ ≤ K * M := fun t ht ↦ by
    obtain ⟨hi1, hi2, hleK⟩ := hint t ht
    rw [show Ici (0 : ℝ) ∩ Iic t = Icc 0 t from rfl] at hi1 hleK
    rw [inter_eq_right.mpr (Ici_subset_Ici.mpr ht)] at hi2 hleK
    have hc1 : ContinuousOn (fun s : ℝ ↦ linearODEEvol A t s (P_pos s (z s))) (Icc 0 t) :=
      ((continuous_linearODEEvol_snd hA t).continuousOn.clm_apply
        (hP_cont.clm_apply hz.continuousOn)).mono Icc_subset_Ici_self
    have hpart1 : ‖∫ s in (0 : ℝ)..t, linearODEEvol A t s (P_pos s (z s))‖ ≤
        (∫ s in Icc 0 t, ‖(linearODEEvol A t s).comp (P_pos s)‖) * M := by
      rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      refine setIntegral_mono_on hc1.integrableOn_Icc.norm (hi1.mul_const M)
        measurableSet_Icc fun s _ ↦ ?_
      exact (ContinuousLinearMap.le_opNorm ((linearODEEvol A t s).comp (P_pos s)) (z s)).trans
        (mul_le_mul_of_nonneg_left (hz_bd s) (norm_nonneg _))
    dsimp only [x₁_pos]
    calc ‖(∫ s in (0 : ℝ)..t, linearODEEvol A t s (P_pos s (z s))) -
            ∫ s in Ici t, linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))‖
        ≤ ‖∫ s in (0 : ℝ)..t, linearODEEvol A t s (P_pos s (z s))‖ +
            ‖∫ s in Ici t, linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))‖ :=
          norm_sub_le _ _
      _ ≤ ((∫ s in Icc 0 t, ‖(linearODEEvol A t s).comp (P_pos s)‖) +
            (∫ s in Ici t,
              ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P_pos s)‖)) * M := by
          rw [add_mul]; exact add_le_add hpart1 (hint_tail t ht).2
      _ ≤ K * M := mul_le_mul_of_nonneg_right hleK hM0
  have hx₁_zero_eq : x₁ 0 = x₁_pos 0 := by dsimp only [x₁]; split_ifs <;> [rfl; linarith]
  have hx₁_pos0_ker : (ContinuousLinearMap.id ℝ E - P_neg 0) (x₁_pos 0) = x₁_pos 0 := by
    have hPpos_x0 : P_pos 0 (x₁_pos 0) = 0 := by
      dsimp only [x₁_pos]
      rw [intervalIntegral.integral_same, zero_sub, map_neg,
        ← (P_pos 0).integral_comp_comm (hint_tail 0 le_rfl).1]
      have hint0 : ∫ s in Ici (0 : ℝ),
          P_pos 0 (linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hc := DFunLike.congr_fun (hcomm 0 le_rfl s hs)
          ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))
        have hPP : P_pos s (P_pos s (z s)) = P_pos s (z s) :=
          DFunLike.congr_fun (comp_self_of_idem (hidem s hs)) (z s)
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hc
        rw [← hc]; simp [hPP]
      rw [hint0, neg_zero]
    simp only [sub_apply, ContinuousLinearMap.id_apply, sub_eq_self]
    rw [hP_eq, ContinuousLinearMap.comp_apply, hPpos_x0, map_zero]
  have hx₁_bd : ∀ t : ℝ, ‖x₁ t‖ ≤ N * K * M := fun t ↦ by
    dsimp only [x₁]
    split_ifs with ht
    · calc ‖x₁_pos t‖ ≤ K * M := hx₁_pos_bd t ht
        _ = 1 * (K * M) := (one_mul _).symm
        _ ≤ N * (K * M) := mul_le_mul_of_nonneg_right hN1 (mul_nonneg hK_pos.le hM0)
        _ = N * K * M := (mul_assoc _ _ _).symm
    · have ht_le : t ≤ 0 := (not_le.mp ht).le
      rw [← hx₁_pos0_ker]
      calc ‖linearODEEvol A t 0 ((ContinuousLinearMap.id ℝ E - P_neg 0) (x₁_pos 0))‖
          ≤ ‖(linearODEEvol A t 0).comp (ContinuousLinearMap.id ℝ E - P_neg 0)‖ * ‖x₁_pos 0‖ :=
            ContinuousLinearMap.le_opNorm
              ((linearODEEvol A t 0).comp (ContinuousLinearMap.id ℝ E - P_neg 0)) (x₁_pos 0)
        _ ≤ N * (K * M) :=
            mul_le_mul (hN t ht_le) (hx₁_pos_bd 0 le_rfl) (norm_nonneg _) (zero_le_one.trans hN1)
        _ = N * K * M := (mul_assoc _ _ _).symm
  have hx₁_voc : ∀ t ≥ (0 : ℝ),
      x₁_pos t = linearODEEvol A t 0 (x₁ 0) + ∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s) := by
    intro t ht
    have hsplit_tail : (∫ s in Ici (0 : ℝ),
          linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) =
        (∫ s in (0 : ℝ)..t,
          linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) +
        ∫ s in Ici t, linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s)) := by
      have hi0 := (hint_tail 0 le_rfl).1
      rw [← setIntegral_congr_set Ioi_ae_eq_Ici, ← Ioc_union_Ioi_eq_Ioi ht,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hi0.mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self))
          (hi0.mono_set (Ioi_subset_Ioi ht |>.trans Ioi_subset_Ici_self)),
        setIntegral_congr_set Ioi_ae_eq_Ici, ← intervalIntegral.integral_of_le ht]
    have hx0_val : x₁ 0 = - ∫ s in Ici (0 : ℝ),
        linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s)) := by
      rw [hx₁_zero_eq]; dsimp only [x₁_pos]; rw [intervalIntegral.integral_same, zero_sub]
    have hc_p1 : ContinuousOn (fun s : ℝ ↦ linearODEEvol A 0 s (P_pos s (z s))) (Icc 0 t) :=
      ((continuous_linearODEEvol_snd hA 0).continuousOn.clm_apply
        (hP_cont.clm_apply hz.continuousOn)).mono Icc_subset_Ici_self
    have hc_p2 : ContinuousOn (fun s : ℝ ↦
        linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) (Icc 0 t) :=
      ((continuous_linearODEEvol_snd hA 0).continuousOn.clm_apply
        ((continuousOn_const.sub hP_cont).clm_apply hz.continuousOn)).mono Icc_subset_Ici_self
    have hw_eq : (∫ s in (0 : ℝ)..t, linearODEEvol A 0 s (P_pos s (z s))) -
          (∫ s in Ici t, linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) =
        x₁ 0 + ∫ s in (0 : ℝ)..t, linearODEEvol A 0 s (z s) := by
      have hsub_tail : -(∫ s in Ici t,
            linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) =
          x₁ 0 + ∫ s in (0 : ℝ)..t,
            linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s)) := by
        rw [hx0_val, hsplit_tail]; abel
      rw [sub_eq_add_neg, hsub_tail, ← add_assoc, add_comm _ (x₁ 0), add_assoc,
        ← intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hc_p1.integrableOn_Icc)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hc_p2.integrableOn_Icc)]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by rw [← map_add]; simp
    have hpull1 : (∫ s in (0 : ℝ)..t, linearODEEvol A t s (P_pos s (z s))) =
        linearODEEvol A t 0 (∫ s in (0 : ℝ)..t, linearODEEvol A 0 s (P_pos s (z s))) := by
      rw [show (fun s : ℝ ↦ linearODEEvol A t s (P_pos s (z s))) =
          fun s ↦ linearODEEvol A t 0 (linearODEEvol A 0 s (P_pos s (z s))) from
        funext fun s ↦ (hT.comp_apply hA t 0 s _).symm]
      exact (linearODEEvol A t 0).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hc_p1.integrableOn_Icc)
    have hpull2 : (∫ s in Ici t,
          linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) =
        linearODEEvol A t 0
          (∫ s in Ici t, linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) := by
      rw [show (fun s : ℝ ↦ linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) =
          fun s ↦ linearODEEvol A t 0
            (linearODEEvol A 0 s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s))) from
        funext fun s ↦ (hT.comp_apply hA t 0 s _).symm]
      exact (linearODEEvol A t 0).integral_comp_comm
        ((hint_tail 0 le_rfl).1.mono_set (Ici_subset_Ici.mpr ht))
    have hpull3 : (∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s)) =
        linearODEEvol A t 0 (∫ s in (0 : ℝ)..t, linearODEEvol A 0 s (z s)) := by
      rw [show (fun s : ℝ ↦ linearODEEvol A t s (z s)) =
          fun s ↦ linearODEEvol A t 0 (linearODEEvol A 0 s (z s)) from
        funext fun s ↦ (hT.comp_apply hA t 0 s _).symm]
      exact (linearODEEvol A t 0).intervalIntegral_comp_comm
        (((continuous_linearODEEvol_snd hA 0).clm_apply hz).intervalIntegrable 0 t)
    dsimp only [x₁_pos]
    rw [hpull1, hpull2, ← map_sub, hw_eq, map_add, hpull3]
  refine ⟨x₁, hx₁_bd, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have heqOn : EqOn x₁ (fun r ↦ linearODEEvol A r 0 (x₁_pos 0) +
        ∫ s in (0 : ℝ)..r, linearODEEvol A r s (z s)) (Ici 0) := fun r hr ↦ by
      change (if 0 ≤ r then x₁_pos r else linearODEEvol A r 0 (x₁_pos 0)) = _
      split_ifs with hr'
      · rw [← hx₁_zero_eq]; exact hx₁_voc r hr
      · exact False.elim (hr' hr)
    have hd := (hasDerivAt_linearODEEvol_add_integral hA hz 0 (x₁_pos 0) t).hasDerivWithinAt
      (s := Ici 0)
    exact (hd.congr_of_eventuallyEq
      (eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ heqOn hr) (heqOn ht)).congr_deriv
      (congrArg (fun v ↦ A t v + z t) (heqOn ht).symm)
  · have heqOn : EqOn x₁ (fun r ↦ linearODEEvol A r 0 (x₁_pos 0)) (Iic 0) := fun r hr ↦ by
      change (if 0 ≤ r then x₁_pos r else linearODEEvol A r 0 (x₁_pos 0)) = _
      split_ifs with hr0
      · have hreq : r = 0 := le_antisymm hr hr0
        dsimp only
        rw [hreq, DFunLike.congr_fun (hT.diag 0) (x₁_pos 0), ContinuousLinearMap.id_apply]
      · rfl
    have hd := ((isLinearODESol_iff_hasDerivAt hA).mp
      (isLinearODESol_linearODEEvol_apply hA 0 (x₁_pos 0)) t).hasDerivWithinAt (s := Iic 0)
    exact (hd.congr_of_eventuallyEq
      (eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ heqOn hr) (heqOn ht)).congr_deriv
      (congrArg (A t) (heqOn ht).symm)

private lemma trichotomy_bwd_part [CompleteSpace E] {A P_pos P_neg : ℝ → E →L[ℝ] E}
    (hA : Continuous A) {K N : ℝ} (hK : HasSummableDichotomyOnWith (Iic 0) A P_neg K)
    (hP_eq : P_neg 0 = (P_neg 0).comp (P_pos 0))
    (hP_comm0 : (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0)) (hN1 : 1 ≤ N)
    (hN : ∀ t ≥ (0 : ℝ), ‖(linearODEEvol A t 0).comp (P_pos 0)‖ ≤ N)
    {z : ℝ → E} (hz : Continuous z) {M : ℝ} (hM0 : 0 ≤ M) (hz_bd : ∀ t : ℝ, ‖z t‖ ≤ M) :
    ∃ x₂ : ℝ → E, (∀ t : ℝ, ‖x₂ t‖ ≤ N * K * M) ∧
      (∀ t ≤ (0 : ℝ), HasDerivWithinAt x₂ (A t (x₂ t) + z t) (Iic 0) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt x₂ (A t (x₂ t)) (Ici 0) t) := by
  let A_rev : ℝ → E →L[ℝ] E := fun r ↦ -A (-r)
  have hA_rev_cont : Continuous A_rev := (hA.comp continuous_neg).neg
  let P_rev_pos : ℝ → E →L[ℝ] E := fun r ↦ ContinuousLinearMap.id ℝ E - P_neg (-r)
  let P_rev_neg : ℝ → E →L[ℝ] E := fun r ↦ ContinuousLinearMap.id ℝ E - P_pos (-r)
  have hK_rev : HasSummableDichotomyOnWith (Ici 0) A_rev P_rev_pos K :=
    (hasSummableDichotomyOn_Ici_timeRev_iff hA).mpr hK
  have hP_rev_eq : P_rev_neg 0 = (P_rev_neg 0).comp (P_rev_pos 0) := by
    ext v
    simp only [P_rev_neg, P_rev_pos, neg_zero, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_sub]
    have h1 : P_pos 0 (P_neg 0 v) = P_neg 0 v := by
      have hcomm_v := DFunLike.congr_fun hP_comm0 v
      have heq_v := DFunLike.congr_fun hP_eq v
      simpa only [ContinuousLinearMap.comp_apply] using hcomm_v.symm.trans heq_v.symm
    rw [h1]; abel
  have hN_rev : ∀ t ≤ (0 : ℝ),
      ‖(linearODEEvol A_rev t 0).comp (ContinuousLinearMap.id ℝ E - P_rev_neg 0)‖ ≤ N := by
    intro t ht
    have heq : (linearODEEvol A_rev t 0).comp (ContinuousLinearMap.id ℝ E - P_rev_neg 0) =
        (linearODEEvol A (-t) 0).comp (P_pos 0) := by
      dsimp only [A_rev, P_rev_neg]; simp only [linearODEEvol_timeRev hA, neg_zero, sub_sub_cancel]
    rw [heq]; exact hN (-t) (neg_nonneg.mpr ht)
  obtain ⟨y₁, hy₁_bd, hy₁_pos, hy₁_neg⟩ := trichotomy_fwd_part hA_rev_cont hK_rev hP_rev_eq hN1
    hN_rev (hz.comp continuous_neg).neg hM0 fun t ↦ by
      simp only [Pi.neg_apply, Function.comp_apply, norm_neg]; exact hz_bd (-t)
  refine ⟨fun t ↦ y₁ (-t), fun t ↦ hy₁_bd (-t), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := (hy₁_pos (-t) (neg_nonneg.mpr ht)).scomp t
      ((hasDerivAt_neg t).hasDerivWithinAt (s := Iic 0)) (fun _ hr ↦ neg_nonneg.mpr hr)
    refine hd.congr_deriv ?_
    dsimp only [A_rev, Pi.neg_apply, Function.comp_apply]
    rw [neg_one_smul, neg_neg, neg_add, neg_apply, neg_neg, neg_neg]
  · have hd := (hy₁_neg (-t) (neg_nonpos.mpr ht)).scomp t
      ((hasDerivAt_neg t).hasDerivWithinAt (s := Ici 0)) (fun _ hr ↦ neg_nonpos.mpr hr)
    refine hd.congr_deriv ?_
    dsimp only [A_rev]; rw [neg_one_smul, neg_neg, neg_apply, neg_neg]

/-- If $x' = A(t)x$ admits a summable trichotomy on $\mathbb{R}$ and $A$ is continuous, then there
exists $L > 0$ such that for every continuous $z : \mathbb{R} \to E$ bounded by $M \ge 0$, the
inhomogeneous equation $x'(t) = A(t)x(t) + z(t)$ has a $C^1$ solution $x$ bounded by $LM$ on
$\mathbb{R}$. -/
theorem exists_bounded_inhomogeneous_of_summableTrichotomy [CompleteSpace E]
    {A P_pos P_neg : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (htrich : HasSummableTrichotomy A P_pos P_neg) :
    ∃ L > (0 : ℝ), ∀ {z : ℝ → E}, Continuous z → ∀ {M : ℝ}, 0 ≤ M →
      (∀ t : ℝ, ‖z t‖ ≤ M) →
      ∃ x : ℝ → E, ContDiff ℝ 1 x ∧ (∀ t : ℝ, deriv x t = A t (x t) + z t) ∧
        ∀ t : ℝ, ‖x t‖ ≤ L * M := by
  obtain ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩, hP_eq, hP_comm0⟩ := htrich
  obtain ⟨N₁, hN₁1, hN₁⟩ := norm_linearODEEvol_comp_proj_le_of_summableDichotomyOn hA hK₁
  obtain ⟨N₂, hN₂1, hN₂⟩ := norm_linearODEEvol_comp_id_sub_proj_le_of_summableDichotomyOn hA hK₂
  set K : ℝ := max K₁ K₂; set N : ℝ := max N₁ N₂
  have hK1_le : HasSummableDichotomyOnWith (Ici 0) A P_pos K :=
    ⟨lt_of_lt_of_le hK₁.1 (le_max_left _ _), hK₁.2.1, hK₁.2.2.1, fun t ht ↦
      ⟨(hK₁.2.2.2 t ht).1, (hK₁.2.2.2 t ht).2.1, (hK₁.2.2.2 t ht).2.2.trans (le_max_left _ _)⟩⟩
  have hK2_le : HasSummableDichotomyOnWith (Iic 0) A P_neg K :=
    ⟨lt_of_lt_of_le hK₂.1 (le_max_right _ _), hK₂.2.1, hK₂.2.2.1, fun t ht ↦
      ⟨(hK₂.2.2.2 t ht).1, (hK₂.2.2.2 t ht).2.1, (hK₂.2.2.2 t ht).2.2.trans (le_max_right _ _)⟩⟩
  have hN1 : 1 ≤ N := hN₁1.trans (le_max_left _ _)
  refine ⟨2 * N * K, by have := hK1_le.1; positivity, fun {z} hz {M} hM0 hz_bd ↦ ?_⟩
  obtain ⟨x₁, hx₁_bd, hx₁_pos, hx₁_neg⟩ := trichotomy_fwd_part hA hK1_le hP_eq hN1
    (fun t ht ↦ (hN₂ t ht).trans (le_max_right _ _)) hz hM0 hz_bd
  obtain ⟨x₂, hx₂_bd, hx₂_neg, hx₂_pos⟩ := trichotomy_bwd_part hA hK2_le hP_eq hP_comm0 hN1
    (fun t ht ↦ (hN₁ t ht).trans (le_max_left _ _)) hz hM0 hz_bd
  let x : ℝ → E := fun t ↦ x₁ t + x₂ t
  have hx_hd : ∀ t : ℝ, HasDerivAt x (A t (x t) + z t) t := fun t ↦ by
    have hd_nonneg : ∀ r ≥ (0 : ℝ), HasDerivWithinAt x (A r (x r) + z r) (Ici 0) r := fun r hr ↦
      ((hx₁_pos r hr).add (hx₂_pos r hr)).congr_deriv (by dsimp only [x]; rw [map_add]; abel)
    have hd_nonpos : ∀ r ≤ (0 : ℝ), HasDerivWithinAt x (A r (x r) + z r) (Iic 0) r := fun r hr ↦
      ((hx₁_neg r hr).add (hx₂_neg r hr)).congr_deriv (by dsimp only [x]; rw [map_add]; abel)
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact (hd_nonpos t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
    · have hu := (hd_nonpos 0 le_rfl).union (hd_nonneg 0 le_rfl)
      rw [Iic_union_Ici] at hu; exact hu.hasDerivAt Filter.univ_mem
    · exact (hd_nonneg t hgt.le).hasDerivAt (Ici_mem_nhds hgt)
  have hx_diff : Differentiable ℝ x := fun t ↦ (hx_hd t).differentiableAt
  have hx_c1 : ContDiff ℝ 1 x := contDiff_one_iff_deriv.mpr ⟨hx_diff, by
    rw [show deriv x = fun t : ℝ ↦ A t (x t) + z t from funext fun t ↦ (hx_hd t).deriv]
    exact (hA.clm_apply hx_diff.continuous).add hz⟩
  refine ⟨x, hx_c1, fun t ↦ (hx_hd t).deriv, fun t ↦ ?_⟩
  calc ‖x t‖ ≤ ‖x₁ t‖ + ‖x₂ t‖ := norm_add_le _ _
    _ ≤ N * K * M + N * K * M := add_le_add (hx₁_bd t) (hx₂_bd t)
    _ = 2 * N * K * M := by ring

private lemma exists_submodule_isCompl_le {S U : Submodule ℝ E} (hsup : S ⊔ U = ⊤) :
    ∃ Z : Submodule ℝ E, Z ≤ U ∧ IsCompl S Z := by
  obtain ⟨Z₀, hZ₀⟩ := Submodule.exists_isCompl ((S ⊓ U).submoduleOf U)
  refine ⟨Z₀.map U.subtype, ?_, { disjoint := ?_, codisjoint := codisjoint_iff.mpr ?_ }⟩
  · rintro _ ⟨y, _, rfl⟩; exact y.2
  · rw [Submodule.disjoint_def]; rintro x hxS ⟨y, hyZ₀, rfl⟩
    exact by simp [Submodule.disjoint_def.mp hZ₀.disjoint y ⟨hxS, y.2⟩ hyZ₀]
  · rw [eq_top_iff]; intro x _
    obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : x ∈ S ⊔ U)
    obtain ⟨a, ha, z, hz, haz⟩ := Submodule.mem_sup.mp
      (hZ₀.sup_eq_top ▸ Submodule.mem_top : (⟨u, hu⟩ : U) ∈ (S ⊓ U).submoduleOf U ⊔ Z₀)
    have hu_eq : u = (a : E) + (z : E) := (congrArg Subtype.val haz).symm
    rw [hu_eq, ← add_assoc]
    exact Submodule.add_mem_sup (S.add_mem hs ha.1) ⟨z, hz, rfl⟩

/-- For a continuous linear system $x' = A(t)x$ on a real finite-dimensional normed space $E$,
continuous-time Hyers–Ulam stability on $\mathbb{R}$ is equivalent to admitting a summable
trichotomy. -/
theorem isContHyersUlamStable_iff_admitsSummableTrichotomy [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    IsContHyersUlamStable A ↔ AdmitsSummableTrichotomy A := by
  refine ⟨fun hHU ↦ ?_, fun ⟨P_pos, P_neg, htrich⟩ ↦ ?_⟩
  · have hsup := contStableSubspace_sup_contUnstableSubspace_eq_top hA hHU
    have hsup_comm : contUnstableSubspace A ⊔ contStableSubspace A = ⊤ :=
      (sup_comm (a := contUnstableSubspace A) (b := contStableSubspace A)).trans hsup
    obtain ⟨Z, hZ_le, hcompl_Z⟩ := exists_submodule_isCompl_le hsup
    obtain ⟨Z', hZ'_le, hcompl_Z'⟩ := exists_submodule_isCompl_le hsup_comm
    obtain ⟨P_pos, hdich_pos, hrange_pos, hker_pos⟩ :=
      hasSummableDichotomyOn_Ici_of_contHyersUlam hA hHU hZ_le hcompl_Z
    obtain ⟨P_neg, hdich_neg, hrange_neg, hker_neg⟩ :=
      hasSummableDichotomyOn_Iic_of_contHyersUlam hA hHU hZ'_le hcompl_Z'.symm
    have hP_eq : P_neg 0 = (P_neg 0).comp (P_pos 0) := by
      ext v
      have hsub : v - P_pos 0 v ∈ LinearMap.ker (P_neg 0 : E →ₗ[ℝ] E) := by
        rw [hker_neg]; apply hZ_le
        rw [← hker_pos, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
        obtain ⟨K, hPK⟩ := hdich_pos
        have hPP : P_pos 0 (P_pos 0 v) = P_pos 0 v :=
          DFunLike.congr_fun (comp_self_of_idem (hPK.2.1 0 le_rfl)) v
        rw [hPP, sub_self]
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hsub
      exact hsub
    have hP_comm0 : (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0) := by
      rw [← hP_eq]; ext v
      have hmem : P_neg 0 v ∈ LinearMap.range (P_pos 0 : E →ₗ[ℝ] E) := by
        rw [hrange_pos]; apply hZ'_le; rw [← hrange_neg]; exact ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hmem; change P_pos 0 w = P_neg 0 v at hw
      obtain ⟨K, hPK⟩ := hdich_pos
      have hPP : P_pos 0 (P_pos 0 w) = P_pos 0 w :=
        DFunLike.congr_fun (comp_self_of_idem (hPK.2.1 0 le_rfl)) w
      rw [ContinuousLinearMap.comp_apply, ← hw, hPP]
    exact ⟨P_pos, P_neg, hdich_pos, hdich_neg, hP_eq, hP_comm0⟩
  · obtain ⟨L, hLpos, hL⟩ := exists_bounded_inhomogeneous_of_summableTrichotomy hA htrich
    refine ⟨L, hLpos, fun δ hδ y hy hres ↦ ?_⟩
    let z : ℝ → E := fun t ↦ A t (y t) - deriv y t
    have hz_cont : Continuous z := (hA.clm_apply hy.continuous).sub (contDiff_one_iff_deriv.mp hy).2
    obtain ⟨x_tilde, hx_c1, hx_eq, hx_bd⟩ := hL hz_cont hδ.le fun t ↦ by
      dsimp only [z]; rw [norm_sub_rev]; exact hres t
    refine ⟨x_tilde + y, ⟨hx_c1.add hy, fun t ↦ ?_⟩, fun t ↦ by simpa using hx_bd t⟩
    have hd := ((hx_eq t ▸ (hx_c1.differentiable one_ne_zero t).hasDerivAt).add
      ((hy.differentiable one_ne_zero t).hasDerivAt)).deriv
    rw [hd, Pi.add_apply, map_add]; dsimp only [z]; abel
end Theorem3

/-! ### 2. Global dichotomy gluing and Hyers–Ulam stability with uniqueness -/

section Theorem4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma univ_glued_bound_of_nonneg [CompleteSpace E] {A P_pos P_neg : ℝ → E →L[ℝ] E}
    (hA : Continuous A) {K₁ K₂ N₁ : ℝ}
    (hK₁ : HasSummableDichotomyOnWith (Ici 0) A P_pos K₁)
    (hK₂ : HasSummableDichotomyOnWith (Iic 0) A P_neg K₂)
    (hP0 : P_pos 0 = P_neg 0) (hN₁1 : 1 ≤ N₁)
    (hN₁ : ∀ t ≥ (0 : ℝ), ‖(linearODEEvol A t 0).comp (P_pos 0)‖ ≤ N₁)
    {t : ℝ} (ht : 0 ≤ t) :
    let P : ℝ → E →L[ℝ] E := fun r ↦ if 0 ≤ r then P_pos r else P_neg r
    IntegrableOn (fun s ↦ ‖(linearODEEvol A t s).comp (P s)‖) (Iic t) ∧
      IntegrableOn (fun s ↦ ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖)
        (Ici t) ∧
      (∫ s in Iic t, ‖(linearODEEvol A t s).comp (P s)‖) +
        (∫ s in Ici t, ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖) ≤
        2 * K₁ + N₁ * K₂ := by
  intro P
  rcases hK₁ with ⟨hK₁_pos, -, hcomm1, hint1⟩
  rcases hK₂ with ⟨-, hidem2, hcomm2, hint2⟩
  have hT := isLinearODEEvol_linearODEEvol hA
  have hP_eq_conj : P = fun r ↦
      (linearODEEvol A r 0).comp ((P_pos 0).comp (linearODEEvol A 0 r)) := by
    ext r v; dsimp only [P]; split_ifs with hr
    · rw [proj_eq_conj_of_intertwining hA hcomm1 le_rfl hr]
    · rw [proj_eq_conj_of_intertwining hA hcomm2 le_rfl (not_le.mp hr).le, hP0]
  have hP_cont : Continuous P := by
    rw [hP_eq_conj]
    exact (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
      ((continuous_linearODEEvol_fst hA 0).prodMk
        ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
          (continuous_const.prodMk (continuous_linearODEEvol_snd hA 0))))
  have hc1 : Continuous fun s : ℝ ↦ ‖(linearODEEvol A t s).comp (P s)‖ :=
    ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
      ((continuous_linearODEEvol_snd hA t).prodMk hP_cont)).norm
  obtain ⟨hi1_t, hi2_t, hleK₁⟩ := hint1 t ht
  obtain ⟨hi1_0, -, hleK₂⟩ := hint2 0 le_rfl
  rw [Ici_inter_Iic] at hi1_t hleK₁
  rw [inter_eq_right.mpr (Ici_subset_Ici.mpr ht)] at hi2_t hleK₁
  rw [inter_self] at hi1_0 hleK₂
  have h_iic0_le : ∀ s ≤ (0 : ℝ),
      ‖(linearODEEvol A t s).comp (P s)‖ ≤ N₁ * ‖(linearODEEvol A 0 s).comp (P_neg s)‖ := by
    intro s hs
    have hPs : P s = P_neg s := by
      dsimp only [P]; split_ifs with hs0
      · have hseq : s = 0 := le_antisymm hs hs0; rw [hseq, hP0]
      · rfl
    have hfac : (linearODEEvol A t s).comp (P_neg s) =
        ((linearODEEvol A t 0).comp (P_pos 0)).comp ((linearODEEvol A 0 s).comp (P_neg s)) := by
      have hP0_idem' : (P_neg 0).comp (P_neg 0) = P_neg 0 := comp_self_of_idem (hidem2 0 le_rfl)
      calc (linearODEEvol A t s).comp (P_neg s)
          = ((linearODEEvol A t 0).comp (linearODEEvol A 0 s)).comp (P_neg s) := by
              rw [hT.comp hA t 0 s]
        _ = (linearODEEvol A t 0).comp ((linearODEEvol A 0 s).comp (P_neg s)) :=
              ContinuousLinearMap.comp_assoc _ _ _
        _ = (linearODEEvol A t 0).comp ((P_neg 0).comp (linearODEEvol A 0 s)) := by
              rw [hcomm2 0 le_rfl s hs]
        _ = (linearODEEvol A t 0).comp (((P_neg 0).comp (P_neg 0)).comp (linearODEEvol A 0 s)) := by
              rw [hP0_idem']
        _ = ((linearODEEvol A t 0).comp (P_neg 0)).comp ((P_neg 0).comp (linearODEEvol A 0 s)) := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = ((linearODEEvol A t 0).comp (P_pos 0)).comp ((linearODEEvol A 0 s).comp (P_neg s)) := by
              rw [hP0, hcomm2 0 le_rfl s hs]
    rw [hPs, hfac]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hN₁ t ht) (norm_nonneg _))
  have hi_iic0 : IntegrableOn (fun s : ℝ ↦ ‖(linearODEEvol A t s).comp (P s)‖) (Iic 0) :=
    (hi1_0.const_mul N₁).mono' hc1.aestronglyMeasurable <|
      (ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact h_iic0_le s hs
  have hi_left : IntegrableOn (fun s : ℝ ↦ ‖(linearODEEvol A t s).comp (P s)‖) (Iic t) := by
    rw [← Iic_union_Ioc_eq_Iic ht]; exact hi_iic0.union hc1.integrableOn_Ioc
  have hi_right : IntegrableOn
      (fun s : ℝ ↦ ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖) (Ici t) :=
    hi2_t.congr_fun (fun s hs ↦ by
      have hPs : P s = P_pos s := by dsimp only [P]; split_ifs <;> [rfl; linarith [ht.trans hs]]
      rw [hPs]) measurableSet_Ici
  have hleft_le : (∫ s in Iic t, ‖(linearODEEvol A t s).comp (P s)‖) ≤ N₁ * K₂ + K₁ := by
    rw [← Iic_union_Ioc_eq_Iic ht,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi_iic0 hc1.integrableOn_Ioc]
    have h0_nn : 0 ≤ ∫ s in Iic (0 : ℝ) ∩ Ici 0,
        ‖(linearODEEvol A 0 s).comp (ContinuousLinearMap.id ℝ E - P_neg s)‖ :=
      setIntegral_nonneg (measurableSet_Iic.inter measurableSet_Ici) fun _ _ ↦ norm_nonneg _
    have h1 : (∫ s in Iic 0, ‖(linearODEEvol A t s).comp (P s)‖) ≤ N₁ * K₂ :=
      (setIntegral_mono_on hi_iic0 (hi1_0.const_mul N₁) measurableSet_Iic h_iic0_le).trans <| by
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hN₁1)
    have h2_nn : 0 ≤ ∫ s in Ici t,
        ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P_pos s)‖ :=
      setIntegral_nonneg measurableSet_Ici fun _ _ ↦ norm_nonneg _
    have h2 : (∫ s in Ioc 0 t, ‖(linearODEEvol A t s).comp (P s)‖) ≤ K₁ := by
      rw [← integral_Icc_eq_integral_Ioc]
      refine (setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_).trans_le (by linarith)
      have hPs : P s = P_pos s := by dsimp only [P]; split_ifs <;> [rfl; linarith [hs.1]]
      rw [hPs]
    exact add_le_add h1 h2
  have h1_nn : 0 ≤ ∫ s in Icc 0 t, ‖(linearODEEvol A t s).comp (P_pos s)‖ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hright_le : (∫ s in Ici t,
        ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖) ≤ K₁ := by
    refine (setIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_).trans_le (by linarith)
    have hPs : P s = P_pos s := by dsimp only [P]; split_ifs <;> [rfl; linarith [ht.trans hs]]
    rw [hPs]
  exact ⟨hi_left, hi_right, by linarith⟩

/-- If $x' = A(t)x$ admits a summable trichotomy with $P^+(0) = P^-(0)$, then gluing $P^+$ on
$[0, \infty)$ and $P^-$ on $(-\infty, 0)$ yields a global summable dichotomy on $\mathbb{R}$. -/
theorem HasSummableTrichotomy.hasSummableDichotomyOn_univ [CompleteSpace E]
    {A P_pos P_neg : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (htrich : HasSummableTrichotomy A P_pos P_neg) (hP0 : P_pos 0 = P_neg 0) :
    HasSummableDichotomyOn Set.univ A (fun t ↦ if 0 ≤ t then P_pos t else P_neg t) := by
  obtain ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩, -, -⟩ := htrich
  obtain ⟨N₁, hN₁1, hN₁⟩ := norm_linearODEEvol_comp_proj_le_of_summableDichotomyOn hA hK₁
  obtain ⟨N₂, hN₂1, hN₂⟩ := norm_linearODEEvol_comp_id_sub_proj_le_of_summableDichotomyOn hA hK₂
  let P : ℝ → E →L[ℝ] E := fun t ↦ if 0 ≤ t then P_pos t else P_neg t
  have hP_zero : P 0 = P_pos 0 := by dsimp only [P]; split_ifs <;> [rfl; linarith]
  have hP_conj : ∀ t : ℝ, P t = (linearODEEvol A t 0).comp ((P 0).comp (linearODEEvol A 0 t)) := by
    intro t
    change (if 0 ≤ t then P_pos t else P_neg t) =
      (linearODEEvol A t 0).comp ((P 0).comp (linearODEEvol A 0 t))
    split_ifs with ht
    · rw [hP_zero]; exact proj_eq_conj_of_intertwining hA hK₁.2.2.1 le_rfl ht
    · rw [hP_zero, hP0]; exact proj_eq_conj_of_intertwining hA hK₂.2.2.1 le_rfl (not_le.mp ht).le
  have hidem : ∀ t : ℝ, IsIdempotentElem (P t) := fun t ↦ by
    rw [hP_conj t]; exact conj_proj_idempotent hA (hP_zero ▸ hK₁.2.1 0 le_rfl) t
  have hcomm : ∀ t s : ℝ, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s) :=
    fun t s ↦ by rw [hP_conj t, hP_conj s]; exact conj_proj_intertwining hA (P 0) t s
  set K : ℝ := 2 * (K₁ + K₂) + N₁ * K₂ + N₂ * K₁
  have hK₁_pos := hK₁.1; have hK₂_pos := hK₂.1
  have hN₁_nn : 0 ≤ N₁ := zero_le_one.trans hN₁1
  have hN₂_nn : 0 ≤ N₂ := zero_le_one.trans hN₂1
  refine ⟨K, by positivity, fun t _ ↦ hidem t, fun t _ s _ ↦ hcomm t s, fun t _ ↦ ?_⟩
  rw [univ_inter, univ_inter]
  rcases le_or_gt 0 t with ht | ht
  · obtain ⟨hi1, hi2, hle⟩ := univ_glued_bound_of_nonneg hA hK₁ hK₂ hP0 hN₁1 hN₁ ht
    exact ⟨hi1, hi2, by linarith [mul_nonneg hN₂_nn hK₁_pos.le]⟩
  · let A_rev : ℝ → E →L[ℝ] E := fun r ↦ -A (-r)
    have hA_rev_cont : Continuous A_rev := (hA.comp continuous_neg).neg
    let P_rev_pos : ℝ → E →L[ℝ] E := fun r ↦ ContinuousLinearMap.id ℝ E - P_neg (-r)
    let P_rev_neg : ℝ → E →L[ℝ] E := fun r ↦ ContinuousLinearMap.id ℝ E - P_pos (-r)
    have hK_rev1 : HasSummableDichotomyOnWith (Ici 0) A_rev P_rev_pos K₂ :=
      (hasSummableDichotomyOn_Ici_timeRev_iff hA).mpr hK₂
    have hK_rev2 : HasSummableDichotomyOnWith (Iic 0) A_rev P_rev_neg K₁ := by
      refine (hasSummableDichotomyOn_Ici_timeRev_iff hA_rev_cont).mp ?_
      have hA_eq : (fun r : ℝ ↦ -A_rev (-r)) = A := by ext r v; simp [A_rev]
      have hP_eq : (fun r : ℝ ↦ ContinuousLinearMap.id ℝ E - P_rev_neg (-r)) = P_pos := by
        ext r v; simp [P_rev_neg]
      rw [hA_eq, hP_eq]; exact hK₁
    have hP_rev0 : P_rev_pos 0 = P_rev_neg 0 := by simp [P_rev_pos, P_rev_neg, hP0]
    have hN_rev : ∀ r ≥ (0 : ℝ), ‖(linearODEEvol A_rev r 0).comp (P_rev_pos 0)‖ ≤ N₂ := by
      intro r hr
      have heq : (linearODEEvol A_rev r 0).comp (P_rev_pos 0) =
          (linearODEEvol A (-r) 0).comp (ContinuousLinearMap.id ℝ E - P_neg 0) := by
        dsimp only [A_rev, P_rev_pos]; simp [linearODEEvol_timeRev hA]
      rw [heq]; exact hN₂ (-r) (neg_nonpos.mpr hr)
    obtain ⟨hi1_r, hi2_r, hle_r⟩ := univ_glued_bound_of_nonneg hA_rev_cont hK_rev1 hK_rev2
      hP_rev0 hN₂1 hN_rev (neg_nonneg.mpr ht.le)
    let P_rev : ℝ → E →L[ℝ] E := fun r ↦ if 0 ≤ r then P_rev_pos r else P_rev_neg r
    have hP_rev_eq : ∀ s : ℝ, P_rev (-s) = ContinuousLinearMap.id ℝ E - P s := fun s ↦ by
      dsimp only [P_rev, P, P_rev_pos, P_rev_neg]
      split_ifs with h1 h2 h3
      · have hs0 : s = 0 := by linarith
        subst hs0; simp [hP0]
      · simp only [neg_neg]
      · simp only [neg_neg]
      · exfalso; linarith
    have hnorm1 : (fun s : ℝ ↦ ‖(linearODEEvol A t s).comp (P s)‖) =
        fun s : ℝ ↦ ‖(linearODEEvol A_rev (-t) (-s)).comp
          (ContinuousLinearMap.id ℝ E - P_rev (-s))‖ := by
      ext s; simp only [A_rev, linearODEEvol_timeRev hA, hP_rev_eq, sub_sub_cancel, neg_neg]
    have hnorm2 : (fun s : ℝ ↦
          ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖) =
        fun s : ℝ ↦ ‖(linearODEEvol A_rev (-t) (-s)).comp (P_rev (-s))‖ := by
      ext s; simp only [A_rev, linearODEEvol_timeRev hA, hP_rev_eq, neg_neg]
    have himg1 : Neg.neg ⁻¹' Ici (-t) = Iic t := by
      ext s; simp only [mem_preimage, mem_Ici, mem_Iic]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have himg2 : Neg.neg ⁻¹' Iic (-t) = Ici t := by
      ext s; simp only [mem_preimage, mem_Iic, mem_Ici]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hmp (g : ℝ → ℝ) (s : Set ℝ) :
        IntegrableOn (g ∘ Neg.neg) (Neg.neg ⁻¹' s) volume ↔ IntegrableOn g s volume :=
      (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hsi (g : ℝ → ℝ) (s : Set ℝ) :
        (∫ x in Neg.neg ⁻¹' s, g (-x)) = ∫ x in s, g x :=
      (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding g s
    rw [hnorm1, hnorm2, ← himg1, ← himg2]
    exact ⟨(hmp (fun r ↦ ‖(linearODEEvol A_rev (-t) r).comp
        (ContinuousLinearMap.id ℝ E - P_rev r)‖) (Ici (-t))).mpr hi2_r,
      (hmp (fun r ↦ ‖(linearODEEvol A_rev (-t) r).comp (P_rev r)‖) (Iic (-t))).mpr hi1_r, by
        rw [hsi (fun r ↦ ‖(linearODEEvol A_rev (-t) r).comp
              (ContinuousLinearMap.id ℝ E - P_rev r)‖) (Ici (-t)),
          hsi (fun r ↦ ‖(linearODEEvol A_rev (-t) r).comp (P_rev r)‖) (Iic (-t))]
        linarith [mul_nonneg hN₁_nn hK₂_pos.le]⟩

/-- For a continuous linear system $x' = A(t)x$ on a real finite-dimensional normed space $E$,
continuous-time Hyers–Ulam stability with uniqueness on $\mathbb{R}$ is equivalent to admitting
a global summable dichotomy on $\mathbb{R}$. -/
theorem isContHyersUlamStableUnique_iff_admitsSummableDichotomyOn_univ [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    IsContHyersUlamStableUnique A ↔ AdmitsSummableDichotomyOn Set.univ A := by
  refine ⟨fun hU ↦ ?_, fun ⟨P, K, hK⟩ ↦ ?_⟩
  · have hHU := hU.isContHyersUlamStable
    have hcompl := isCompl_contStableSubspace_contUnstableSubspace_of_unique hA hU
    obtain ⟨P_pos, hdich_pos, hrange_pos, hker_pos⟩ :=
      hasSummableDichotomyOn_Ici_of_contHyersUlam hA hHU le_rfl hcompl
    obtain ⟨P_neg, hdich_neg, hrange_neg, hker_neg⟩ :=
      hasSummableDichotomyOn_Iic_of_contHyersUlam hA hHU le_rfl hcompl
    have hP0_eq : P_pos 0 = P_neg 0 := by
      ext v
      obtain ⟨K₁, hPK₁⟩ := hdich_pos; obtain ⟨K₂, hPK₂⟩ := hdich_neg
      have h1 : P_neg 0 (P_pos 0 v) = P_pos 0 v := by
        obtain ⟨w, hw⟩ := (hrange_neg.trans hrange_pos.symm ▸ ⟨v, rfl⟩ :
          P_pos 0 v ∈ LinearMap.range (P_neg 0 : E →ₗ[ℝ] E))
        change P_neg 0 w = P_pos 0 v at hw
        have hPP : P_neg 0 (P_neg 0 w) = P_neg 0 w :=
          DFunLike.congr_fun (comp_self_of_idem (hPK₂.2.1 0 le_rfl)) w
        rw [← hw, hPP]
      have h2 : P_neg 0 (v - P_pos 0 v) = 0 := by
        have hmem_ker_pos : v - P_pos 0 v ∈ LinearMap.ker (P_pos 0 : E →ₗ[ℝ] E) := by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
          have hPP : P_pos 0 (P_pos 0 v) = P_pos 0 v :=
            DFunLike.congr_fun (comp_self_of_idem (hPK₁.2.1 0 le_rfl)) v
          rw [hPP, sub_self]
        exact (LinearMap.mem_ker (f := (P_neg 0 : E →ₗ[ℝ] E))).mp
          (hker_neg.symm ▸ hker_pos ▸ hmem_ker_pos)
      rw [map_sub, h1, sub_eq_zero] at h2; exact h2.symm
    obtain ⟨K₁, hPK₁⟩ := hdich_pos
    have hP0_idem : (P_pos 0).comp (P_pos 0) = P_pos 0 := comp_self_of_idem (hPK₁.2.1 0 le_rfl)
    exact ⟨_, HasSummableTrichotomy.hasSummableDichotomyOn_univ hA
      ⟨⟨K₁, hPK₁⟩, hdich_neg, by rw [← hP0_eq, hP0_idem], by rw [← hP0_eq]⟩ hP0_eq⟩
  · have hsub : ∀ J : Set ℝ, HasSummableDichotomyOnWith J A P K := fun J ↦
      ⟨hK.1, fun t _ ↦ hK.2.1 t (mem_univ t), fun t _ s _ ↦ hK.2.2.1 t (mem_univ t) s (mem_univ s),
        fun t _ ↦ by
          obtain ⟨hi1, hi2, hleK⟩ := hK.2.2.2 t (mem_univ t)
          simp only [univ_inter] at hi1 hi2 hleK
          exact ⟨hi1.mono_set inter_subset_right, hi2.mono_set inter_subset_right,
            (add_le_add
              (setIntegral_mono_set hi1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun _ h ↦ inter_subset_right h))
              (setIntegral_mono_set hi2 (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun _ h ↦ inter_subset_right h))).trans hleK⟩⟩
    have hdich_pos := hsub (Ici 0); have hdich_neg := hsub (Iic 0)
    have hP0_idem : (P 0).comp (P 0) = P 0 := comp_self_of_idem (hK.2.1 0 (mem_univ 0))
    obtain ⟨L, hLpos, hL⟩ := (isContHyersUlamStable_iff_admitsSummableTrichotomy hA).mpr
      ⟨P, P, ⟨K, hdich_pos⟩, ⟨K, hdich_neg⟩, hP0_idem.symm, rfl⟩
    refine ⟨L, hLpos, fun δ hδ y hy hres ↦ ?_⟩
    obtain ⟨x, hx_sol, hx_bd⟩ := hL δ hδ y hy hres
    refine ⟨x, ⟨hx_sol, hx_bd⟩, fun x' ⟨hx'_sol, hx'_bd⟩ ↦ ?_⟩
    have hw_sol : IsLinearODESol A (x' - x) := hx'_sol.sub hx_sol
    have hw_bd : ∀ t : ℝ, ‖(x' - x) t‖ ≤ 2 * L * δ := fun t ↦ by
      rw [Pi.sub_apply, show x' t - x t = (x' t - y t) - (x t - y t) by abel]
      exact (norm_sub_le _ _).trans <| (add_le_add (hx'_bd t) (hx_bd t)).trans_eq (by ring)
    have hw_evol : ∀ t : ℝ, (x' - x) t = linearODEEvol A t 0 ((x' - x) 0) :=
      fun t ↦ hw_sol.eq_linearODEEvol_apply hA t 0
    have hw0_S : (x' - x) 0 ∈ contStableSubspace A :=
      ⟨2 * L * δ, fun t _ ↦ by rw [← hw_evol t]; exact hw_bd t⟩
    have hw0_U : (x' - x) 0 ∈ contUnstableSubspace A :=
      ⟨2 * L * δ, fun t _ ↦ by rw [← hw_evol t]; exact hw_bd t⟩
    have hP_w0 : P 0 ((x' - x) 0) = (x' - x) 0 := by
      rw [← range_proj_zero_eq_contStableSubspace hA hdich_pos, LinearMap.mem_range,
        ContinuousLinearMap.coe_coe] at hw0_S
      obtain ⟨u, hu⟩ := hw0_S; rw [← hu]; exact DFunLike.congr_fun hP0_idem u
    have hP_w0_zero : P 0 ((x' - x) 0) = 0 := by
      rw [← ker_proj_zero_eq_contUnstableSubspace hA hdich_neg, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe] at hw0_U
      exact hw0_U
    have hw0_eq : (x' - x) 0 = 0 := hP_w0.symm.trans hP_w0_zero
    funext t; exact sub_eq_zero.mp (by change (x' - x) t = 0; rw [hw_evol t, hw0_eq, map_zero])
end Theorem4

end Papers.arxiv_2401_04516
