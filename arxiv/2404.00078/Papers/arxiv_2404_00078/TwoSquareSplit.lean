module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.TwoSquare

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fair 2-Cyclic Split and Forward Capture Equations (Theorem 1, Steps 3–4a)

Part 1 of the proof of Theorem 1 of `arXiv:2404.00078` (*Irreversible and dissipative systems*,
J. Beck, W. W. L. Chen, Y. Yang) for the modified 2-square torus `twoSquareSystem B hB`:

- **Fair 2-cyclic split**: `twoSquareSwap` preserves `phaseMeasure` and swaps `openSyncCore` and
  `reverseFlowZone` almost everywhere, proving `phaseMeasure = 1` for `openSyncCore`,
  `reverseFlowZone`, `recurrentSet`, and `transientSet`.
- **Extended reverse flow and equations `(2.5)`–`(2.6)`**: strict forward invariance of
  `(fullReverseFlowZone B hB α)ᶜ` and a.e. identification of `fwdSweepFromA` with
  `P.reverseFlowComplement α` and `P.recurrentSet α`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

lemma twoSquare_σb_pow (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (n : ℕ)
    (c : twoSquareRegion.squares) :
    ((twoSquareSystem B hB).origami.σb ^ n) c = c := twoSquare_σb_pow_apply n c

lemma twoSquare_σb_pow_inv (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (n : ℕ)
    (c : twoSquareRegion.squares) :
    ((twoSquareSystem B hB).origami.σb ^ n)⁻¹ c = c := twoSquare_σb_pow_inv_apply n c

lemma twoSquare_σa_eq0 (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (twoSquareSystem B hB).origami.σa twoSq0 = twoSq1 := twoSquare_σa_twoSq0

lemma twoSquare_σa_eq1 (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (twoSquareSystem B hB).origami.σa twoSq1 = twoSq0 := twoSquare_σa_twoSq1

lemma twoSquare_σa_eq_iff_ne (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (c d : twoSquareRegion.squares) :
    (twoSquareSystem B hB).origami.σa c = d ↔ c ≠ d := by
  change twoSquareRegion.toOrigami.σa c = d ↔ c ≠ d
  rcases twoSquare_cases c with rfl | rfl <;> rcases twoSquare_cases d with rfl | rfl
  · rw [twoSquare_σa_twoSq0]
    exact ⟨fun h ↦ False.elim (twoSq0_ne_twoSq1 h.symm), fun h ↦ (h rfl).elim⟩
  · rw [twoSquare_σa_twoSq0]; exact ⟨fun _ ↦ twoSq0_ne_twoSq1, fun _ ↦ rfl⟩
  · rw [twoSquare_σa_twoSq1]; exact ⟨fun _ ↦ twoSq0_ne_twoSq1.symm, fun _ ↦ rfl⟩
  · rw [twoSquare_σa_twoSq1]; exact ⟨fun h ↦ False.elim (twoSq0_ne_twoSq1 h), fun h ↦ (h rfl).elim⟩

lemma twoSquare_origamiBackwardStep' (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ)
    (q : (twoSquareSystem B hB).PhaseSpace) :
    origamiBackwardStep (twoSquareSystem B hB).origami α q =
      (q.1, Int.fract (q.2.2 - α * q.2.1)) :=
  twoSquare_origamiBackwardStep B hB α q.1 q.2.1 q.2.2

lemma twoSquare_backwardHit_eq' (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ)
    (j : ℕ) (q : (twoSquareSystem B hB).PhaseSpace) :
    (twoSquareSystem B hB).backwardHit α j q =
      ((((twoSquareSystem B hB).origami.σa⁻¹) ^ j) q.1,
        Int.fract (q.2.2 - α * q.2.1 - (j : ℝ) * α)) :=
  twoSquare_backwardHit_eq B hB α j q

lemma twoSquare_edgeMapWith_sync_step' (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) (c : twoSquareRegion.squares) (y : ℝ) :
    ((edgeMapWith (twoSquareSystem B hB).origami (twoSquareSystem B hB).edgeTarget α (c, y)).1 =
      by classical exact if Int.fract (y + α) ∈ B then (twoSq0 : _) else
        (twoSquareSystem B hB).origami.σa c) ∧
    (edgeMapWith (twoSquareSystem B hB).origami (twoSquareSystem B hB).edgeTarget α (c, y)).2 =
      Int.fract (y + α) :=
  twoSquare_edgeMapWith_sync_step B hB α c y

lemma twoSquare_edgeTarget_of_notMem' (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (c : twoSquareRegion.squares) {y' : ℝ} (hy' : y' ∉ B) :
    (twoSquareSystem B hB).edgeTarget c y' = (twoSquareSystem B hB).origami.σa c :=
  twoSquareSystem_edgeTarget_of_notMem B hB c hy'

lemma twoSquare_flowWithHoriz_of_lt (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α h : ℝ} {p : (twoSquareSystem B hB).PhaseSpace} (hlt : p.2.1 + h < 1) :
    flowWithHoriz (twoSquareSystem B hB).origami (twoSquareSystem B hB).edgeTarget α h p =
      (p.1, p.2.1 + h, Int.fract (p.2.2 + α * h)) := by
  simp only [flowWithHoriz_def, ite_eq_left hlt, twoSquare_σb_pow]

lemma twoSquare_flowWithHoriz_of_not_lt (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α h : ℝ} {p : (twoSquareSystem B hB).PhaseSpace} (hlt : ¬ p.2.1 + h < 1) :
    let P := twoSquareSystem B hB
    let y₁ := Int.fract (p.2.2 + α * (1 - p.2.1))
    let afterSteps := (edgeMapWith P.origami P.edgeTarget α)^[⌊p.2.1 + h⌋.toNat - 1]
      (P.edgeTarget p.1 y₁, y₁)
    flowWithHoriz P.origami P.edgeTarget α h p =
      (afterSteps.1, Int.fract (p.2.1 + h), Int.fract (afterSteps.2 + α * Int.fract (p.2.1 + h))) :=
  by simp only [flowWithHoriz_def, ite_eq_right hlt, twoSquare_σb_pow]

/-! ### Part 1: Measurability, Sheet Swap, and Fair 2-Cyclic Split -/

section FairCyclicSplit

private lemma twoSquare_phaseMeasure_univ (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (twoSquareSystem B hB).phaseMeasure univ = 2 := by
  let P := twoSquareSystem B hB
  rw [P.phaseMeasure_apply, show (Subtype.val '' (univ : Set P.SystemDomain)) =
      univ ×ˢ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) from by
    ext ⟨c, x, y⟩
    simp only [Subtype.coe_image_univ, P.mem_systemDomain_iff,
      mem_prod, mem_univ, true_and, mem_Ico, and_assoc],
    Measure.prod_prod, Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    show Fintype.card twoSquareRegion.squares = 2 from card_twoSquareRegion_squares,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one, mul_one, mul_one]
  norm_num

private lemma measurable_twoSquare_backwardHit (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) (j : ℕ) : Measurable ((twoSquareSystem B hB).backwardHit α j) := by
  rw [show (twoSquareSystem B hB).backwardHit α j = fun q ↦
      ((((twoSquareSystem B hB).origami.σa⁻¹) ^ j) q.1,
        Int.fract (q.2.2 - α * q.2.1 - (j : ℝ) * α)) from
    funext (twoSquare_backwardHit_eq' B hB α j)]
  exact ((measurable_of_countable _).comp measurable_fst).prodMk
    (measurable_fract.comp (((measurable_snd.comp measurable_snd).sub
      (measurable_const.mul (measurable_fst.comp measurable_snd))).sub measurable_const))

lemma measurableSet_openSyncCore (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    MeasurableSet (openSyncCore B hB α) := by
  let P := twoSquareSystem B hB
  have hx : Measurable fun p : P.SystemDomain ↦ p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
  have hm (j : ℕ) : Measurable fun p : P.SystemDomain ↦ P.backwardHit α j p.1 :=
    (measurable_twoSquare_backwardHit B hB α j).comp measurable_subtype_coe
  have hset : openSyncCore B hB α = { p : P.SystemDomain | 0 < p.1.2.1 } ∩
      ⋃ k : ℕ, ({ p | (P.backwardHit α k p.1).1 = P.jumpTargetSquare } ∩
        { p | (P.backwardHit α k p.1).2 ∈ P.openBarrierSet }) ∩
        ⋂ j : ℕ, ⋂ (_ : j < k), { p | 0 < (P.backwardHit α j p.1).2 } ∩
          { p | (P.backwardHit α j p.1).2 ∉ closure P.barrierSet } := by
    ext p; rw [mem_openSyncCore_iff]
    simp only [mem_inter_iff, mem_iUnion, mem_iInter, and_assoc]; rfl
  rw [hset]
  refine (measurableSet_lt measurable_const hx).inter (MeasurableSet.iUnion fun k ↦ ?_)
  refine (((measurable_fst.comp (hm k)) (measurableSet_singleton _)).inter
    ((measurable_snd.comp (hm k)) isOpen_interior.measurableSet)).inter ?_
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_lt measurable_const (measurable_snd.comp (hm j))).inter
      ((measurable_snd.comp (hm j)) isClosed_closure.measurableSet.compl)

private lemma measurableSet_reverseFlowZone (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) : MeasurableSet ((twoSquareSystem B hB).reverseFlowZone α) := by
  let P := twoSquareSystem B hB
  have hx : Measurable fun p : P.SystemDomain ↦ p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
  have hm (j : ℕ) : Measurable fun p : P.SystemDomain ↦ P.backwardHit α j p.1 :=
    (measurable_twoSquare_backwardHit B hB α j).comp measurable_subtype_coe
  have hset : P.reverseFlowZone α = { p : P.SystemDomain | 0 < p.1.2.1 } ∩
      ⋃ k : ℕ, ({ p | (P.backwardHit α k p.1).1 = P.origami.σa P.barrierSquare } ∩
        { p | (P.backwardHit α k p.1).2 ∈ P.openBarrierSet }) ∩
        ⋂ j : ℕ, ⋂ (_ : j < k), { p | 0 < (P.backwardHit α j p.1).2 } ∩
          (({ p | (P.backwardHit α j p.1).1 = P.origami.σa P.barrierSquare } ∩
            { p | (P.backwardHit α j p.1).2 ∈ closure P.barrierSet })ᶜ ∩
           ({ p | (P.backwardHit α j p.1).1 = P.jumpTargetSquare } ∩
            { p | (P.backwardHit α j p.1).2 ∈ closure P.barrierSet })ᶜ) := by
    ext p; simp only [P.reverseFlowZone_def, mem_inter_iff, mem_iUnion, mem_iInter, mem_compl_iff,
      mem_ofPred_eq, and_assoc]
  rw [hset]
  refine (measurableSet_lt measurable_const hx).inter (MeasurableSet.iUnion fun k ↦ ?_)
  refine (((measurable_fst.comp (hm k)) (measurableSet_singleton _)).inter
    ((measurable_snd.comp (hm k)) isOpen_interior.measurableSet)).inter ?_
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_lt measurable_const (measurable_snd.comp (hm j))).inter
      ((((measurable_fst.comp (hm j)) (measurableSet_singleton _)).inter
        ((measurable_snd.comp (hm j)) isClosed_closure.measurableSet)).compl.inter
        (((measurable_fst.comp (hm j)) (measurableSet_singleton _)).inter
          ((measurable_snd.comp (hm j)) isClosed_closure.measurableSet)).compl)

/-- Horizontal 1-square sheet swap `(c, x, y) ↦ (σ_a c, x, y)` on
`(twoSquareSystem B hB).SystemDomain`. -/
@[expose] def twoSquareSwap (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (p : (twoSquareSystem B hB).SystemDomain) : (twoSquareSystem B hB).SystemDomain :=
  ⟨((twoSquareSystem B hB).origami.σa p.1.1, p.1.2),
    (twoSquareSystem B hB).mem_systemDomain_iff.mpr
      ((twoSquareSystem B hB).mem_systemDomain_iff.mp p.2)⟩

lemma twoSquareSwap_def (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (p : (twoSquareSystem B hB).SystemDomain) :
    twoSquareSwap B hB p =
      ⟨((twoSquareSystem B hB).origami.σa p.1.1, p.1.2),
        (twoSquareSystem B hB).mem_systemDomain_iff.mpr
          ((twoSquareSystem B hB).mem_systemDomain_iff.mp p.2)⟩ := rfl

@[simp]
lemma twoSquareSwap_fst (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (p : (twoSquareSystem B hB).SystemDomain) :
    (twoSquareSwap B hB p).1 = ((twoSquareSystem B hB).origami.σa p.1.1, p.1.2) := rfl

@[simp]
lemma twoSquareSwap_involutive (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (p : (twoSquareSystem B hB).SystemDomain) :
    twoSquareSwap B hB (twoSquareSwap B hB p) = p := by
  apply Subtype.ext; refine Prod.ext ?_ rfl
  simp only [twoSquareSwap_fst]
  rcases twoSquare_cases p.1.1 with h | h <;> rw [h]
  · rw [twoSquare_σa_eq0, twoSquare_σa_eq1]
  · rw [twoSquare_σa_eq1, twoSquare_σa_eq0]

lemma twoSquareSwap_ne (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (p : (twoSquareSystem B hB).SystemDomain) :
    (twoSquareSwap B hB p).1.1 ≠ p.1.1 := by
  rw [twoSquareSwap_fst]
  exact ((twoSquare_σa_eq_iff_ne B hB p.1.1 _).mp rfl).symm

lemma measurable_twoSquareSwap (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    Measurable (twoSquareSwap B hB) :=
  ((measurable_of_countable (twoSquareSystem B hB).origami.σa).comp
    (measurable_fst.comp measurable_subtype_coe)).prodMk
    (measurable_snd.comp measurable_subtype_coe) |>.subtype_mk

theorem measurePreserving_twoSquareSwap (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    MeasurePreserving (twoSquareSwap B hB)
      (twoSquareSystem B hB).phaseMeasure (twoSquareSystem B hB).phaseMeasure := by
  let P := twoSquareSystem B hB
  refine ⟨measurable_twoSquareSwap B hB, ?_⟩; ext S hSm
  rw [Measure.map_apply (measurable_twoSquareSwap B hB) hSm, P.phaseMeasure_apply,
    P.phaseMeasure_apply]
  have himg : Subtype.val '' (twoSquareSwap B hB ⁻¹' S) =
      (fun x : P.PhaseSpace ↦ (P.origami.σa x.1, x.2)) ⁻¹' (Subtype.val '' S) := by
    ext ⟨c, x, y⟩; simp only [mem_image, mem_preimage, Subtype.exists]
    refine ⟨fun ⟨_, hdom, hqS, rfl⟩ ↦
        ⟨(twoSquareSwap B hB ⟨(c, x, y), hdom⟩).1,
          (twoSquareSwap B hB ⟨(c, x, y), hdom⟩).2, hqS, rfl⟩,
      fun ⟨q, hqdom, hqS, hpeq⟩ ↦ ?_⟩
    have hdom : (c, x, y) ∈ P.systemDomain := by
      rw [P.mem_systemDomain_iff, (congrArg Prod.snd hpeq).symm]
      exact P.mem_systemDomain_iff.mp hqdom
    exact ⟨(c, x, y), hdom,
      (Subtype.ext hpeq.symm : twoSquareSwap B hB ⟨(c, x, y), hdom⟩ = ⟨q, hqdom⟩) ▸ hqS, rfl⟩
  have hme : MeasurableEmbedding (Subtype.val : P.SystemDomain → P.PhaseSpace) :=
    MeasurableEmbedding.subtype_coe
      (MeasurableSet.univ.prod (measurableSet_Ico.prod measurableSet_Ico))
  have hSm_img : MeasurableSet (Subtype.val '' S) := hme.measurableSet_image.mpr hSm
  have hm_pre : MeasurableSet
      ((fun x : P.PhaseSpace ↦ (P.origami.σa x.1, x.2)) ⁻¹' (Subtype.val '' S)) :=
    ((measurable_of_countable _).comp measurable_fst |>.prodMk measurable_snd) hSm_img
  rw [himg, Measure.prod_apply hm_pre, Measure.prod_apply hSm_img, lintegral_count, lintegral_count]
  exact P.origami.σa.tsum_eq fun c ↦ (volume : Measure (ℝ × ℝ)) (Prod.mk c ⁻¹' (Subtype.val '' S))

/-- `openSyncCore B hB α ∪ P.reverseFlowZone α` has full `phaseMeasure`. -/
theorem openSyncCore_union_reverseFlowZone_ae_univ (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (openSyncCore B hB α ∪ (twoSquareSystem B hB).reverseFlowZone α :
      Set (twoSquareSystem B hB).SystemDomain) =ᵐ[(twoSquareSystem B hB).phaseMeasure] univ := by
  obtain ⟨N₀, _, hN₀_back, _⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
  filter_upwards [twoSquare_phaseMeasure_clean B hB α] with p ⟨hx_pos, hclean⟩
  obtain ⟨k, _, hk_int⟩ := hN₀_back (p.1.2.2 - α * p.1.2.1)
  have hiff := openSyncCore_iff_swap_mem_reverseFlowZone B hB α p hclean ⟨k, hk_int⟩ hx_pos
  exact iff_true _ |>.mpr
    ((em (p.1.1 = syncSheet B α p.1.2.1 p.1.2.2)).elim (Or.inl ∘ hiff.1.mpr)
      (Or.inr ∘ hiff.2.mpr))

/-- `twoSquareSwap` pulls `openSyncCore` back to `reverseFlowZone` up to a `phaseMeasure`-null
set. -/
theorem twoSquareSwap_preimage_openSyncCore_ae_eq_reverseFlowZone (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) :
    twoSquareSwap B hB ⁻¹' openSyncCore B hB α =ᵐ[(twoSquareSystem B hB).phaseMeasure]
      (twoSquareSystem B hB).reverseFlowZone α := by
  obtain ⟨N₀, _, hN₀_back, _⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
  filter_upwards [twoSquare_phaseMeasure_clean B hB α] with p ⟨hx_pos, hclean⟩
  obtain ⟨k, _, hk_int⟩ := hN₀_back (p.1.2.2 - α * p.1.2.1)
  have hiff_p := openSyncCore_iff_swap_mem_reverseFlowZone B hB α p hclean ⟨k, hk_int⟩ hx_pos
  have hiff_sw := openSyncCore_iff_swap_mem_reverseFlowZone B hB α (twoSquareSwap B hB p)
    hclean ⟨k, hk_int⟩ hx_pos
  change (twoSquareSwap B hB p ∈ openSyncCore B hB α) ↔
    (p ∈ (twoSquareSystem B hB).reverseFlowZone α)
  rw [hiff_sw.1, hiff_p.2, twoSquareSwap_fst]
  exact twoSquare_σa_eq_iff_ne B hB p.1.1 (syncSheet B α p.1.2.1 p.1.2.2)

/-- Fair 2-cyclic measure split: `P.phaseMeasure (openSyncCore B hB α) = 1` and
`P.phaseMeasure (P.reverseFlowZone α) = 1`. -/
theorem phaseMeasure_openSyncCore_and_reverseFlowZone (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).phaseMeasure (openSyncCore B hB α) = 1 ∧
    (twoSquareSystem B hB).phaseMeasure ((twoSquareSystem B hB).reverseFlowZone α) = 1 := by
  let P := twoSquareSystem B hB
  have hswap_eq : P.phaseMeasure (openSyncCore B hB α) = P.phaseMeasure (P.reverseFlowZone α) := by
    rw [← (measurePreserving_twoSquareSwap B hB).measure_preimage
      (measurableSet_openSyncCore B hB α).nullMeasurableSet]
    exact measure_congr
      (twoSquareSwap_preimage_openSyncCore_ae_eq_reverseFlowZone B hB hB_ne hα0 hα)
  have hunion_eq : P.phaseMeasure (openSyncCore B hB α ∪ P.reverseFlowZone α) = 2 := by
    rw [measure_congr (openSyncCore_union_reverseFlowZone_ae_univ B hB hB_ne hα0 hα),
      twoSquare_phaseMeasure_univ B hB]
  rw [measure_union (openSyncCore_disjoint_reverseFlowZone B hB α)
    (measurableSet_reverseFlowZone B hB α), ← hswap_eq, ← two_mul] at hunion_eq
  have hm1 : P.phaseMeasure (openSyncCore B hB α) = 1 :=
    (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp (hunion_eq.trans (mul_one 2).symm)
  exact ⟨hm1, hswap_eq.symm.trans hm1⟩

theorem phaseMeasure_openSyncCore (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).phaseMeasure (openSyncCore B hB α) = 1 :=
  (phaseMeasure_openSyncCore_and_reverseFlowZone B hB hB_ne hα0 hα).1

theorem phaseMeasure_reverseFlowZone (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).phaseMeasure ((twoSquareSystem B hB).reverseFlowZone α) = 1 :=
  (phaseMeasure_openSyncCore_and_reverseFlowZone B hB hB_ne hα0 hα).2

theorem phaseMeasure_reverseFlowComplement (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).phaseMeasure ((twoSquareSystem B hB).reverseFlowComplement α) = 1 := by
  let P := twoSquareSystem B hB
  rw [P.reverseFlowComplement_def, measure_compl (measurableSet_reverseFlowZone B hB α)
    (by rw [phaseMeasure_reverseFlowZone B hB hB_ne hα0 hα]; exact ENNReal.one_ne_top),
    twoSquare_phaseMeasure_univ, phaseMeasure_reverseFlowZone B hB hB_ne hα0 hα]
  exact ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)

theorem openSyncCore_ae_eq_reverseFlowComplement (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    openSyncCore B hB α =ᵐ[(twoSquareSystem B hB).phaseMeasure]
      (twoSquareSystem B hB).reverseFlowComplement α := by
  let P := twoSquareSystem B hB
  filter_upwards [openSyncCore_union_reverseFlowZone_ae_univ B hB hB_ne hα0 hα] with p hp
  have hp' : p ∈ openSyncCore B hB α ∨ p ∈ P.reverseFlowZone α := hp.mpr (mem_univ p)
  rw [P.mem_reverseFlowComplement_iff]
  exact ⟨fun ho hr ↦ disjoint_left.mp (openSyncCore_disjoint_reverseFlowZone B hB α) ho hr,
    hp'.resolve_right⟩

theorem openSyncCore_ae_eq_recurrentSet (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    openSyncCore B hB α =ᵐ[(twoSquareSystem B hB).phaseMeasure]
      (twoSquareSystem B hB).recurrentSet α := by
  filter_upwards [openSyncCore_ae_eq_reverseFlowComplement B hB hB_ne hα0 hα] with p hp
  exact ⟨fun ho ↦ openSyncCore_subset_recurrentSet B hB hB_ne hα0 hα ho,
    fun hr ↦ hp.mpr ((twoSquareSystem B hB).recurrentSet_subset_reverseFlowComplement hα0.le hr)⟩

theorem recurrentSet_ae_eq_reverseFlowComplement (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).recurrentSet α =ᵐ[(twoSquareSystem B hB).phaseMeasure]
      (twoSquareSystem B hB).reverseFlowComplement α :=
  (openSyncCore_ae_eq_recurrentSet B hB hB_ne hα0 hα).symm.trans
    (openSyncCore_ae_eq_reverseFlowComplement B hB hB_ne hα0 hα)

theorem transientSet_ae_eq_reverseFlowZone (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).transientSet α =ᵐ[(twoSquareSystem B hB).phaseMeasure]
      (twoSquareSystem B hB).reverseFlowZone α := by
  filter_upwards [recurrentSet_ae_eq_reverseFlowComplement B hB hB_ne hα0 hα] with p hp
  have h1 : p ∈ (twoSquareSystem B hB).recurrentSet α ↔
      p ∈ (twoSquareSystem B hB).reverseFlowComplement α := hp
  rw [DissipativeSystem.mem_recurrentSet_iff, ← DissipativeSystem.mem_transientSet_iff,
    DissipativeSystem.mem_reverseFlowComplement_iff] at h1
  exact not_iff_not.mp h1

theorem phaseMeasure_recurrentSet (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).phaseMeasure ((twoSquareSystem B hB).recurrentSet α) = 1 :=
  (measure_congr (openSyncCore_ae_eq_recurrentSet B hB hB_ne hα0 hα).symm).trans
    (phaseMeasure_openSyncCore B hB hB_ne hα0 hα)

theorem phaseMeasure_transientSet (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).phaseMeasure ((twoSquareSystem B hB).transientSet α) = 1 :=
  (measure_congr (transientSet_ae_eq_reverseFlowZone B hB hB_ne hα0 hα)).trans
    (phaseMeasure_reverseFlowZone B hB hB_ne hα0 hα)

end FairCyclicSplit

lemma twoSquare_flow_ge_one_backwardHit (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α h : ℝ) (p : (twoSquareSystem B hB).PhaseSpace) (hlt : ¬ (p.2.1 + h < 1)) :
    let P := twoSquareSystem B hB
    let y₁ := Int.fract (p.2.2 + α * (1 - p.2.1))
    let startEdge : twoSquareRegion.squares × ℝ := (P.edgeTarget p.1 y₁, y₁)
    let m := ⌊p.2.1 + h⌋.toNat - 1
    let afterSteps := (edgeMapWith P.origami P.edgeTarget α)^[m] startEdge
    startEdge.2 ∈ Ico 0 1 ∧
    ¬ (startEdge.1 = twoSq1 ∧ startEdge.2 ∈ B) ∧
    afterSteps.2 ∈ Ico 0 1 ∧
    (∀ n : ℕ, ((edgeMapWith P.origami P.edgeTarget α)^[n] startEdge).2 =
      Int.fract (p.2.2 + α * (1 - p.2.1) + (n : ℝ) * α)) ∧
    (∀ j : ℕ, P.backwardHit α j (flowWithHoriz P.origami P.edgeTarget α h p) =
      (origamiEdgeInv P.origami α)^[j] afterSteps) := by
  let P := twoSquareSystem B hB
  let y₁ := Int.fract (p.2.2 + α * (1 - p.2.1))
  let startEdge : twoSquareRegion.squares × ℝ := (P.edgeTarget p.1 y₁, y₁)
  let m := ⌊p.2.1 + h⌋.toNat - 1
  let afterSteps := (edgeMapWith P.origami P.edgeTarget α)^[m] startEdge
  have hstart_Ico : startEdge.2 ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hstart_not : ¬ (startEdge.1 = twoSq1 ∧ startEdge.2 ∈ B) := by
    rintro ⟨hc, hy⟩
    rw [show startEdge.1 = P.edgeTarget p.1 y₁ from rfl,
      twoSquareSystem_edgeTarget_sync B hB p.1 hy] at hc
    exact twoSq0_ne_twoSq1 hc
  have hy_edge (n : ℕ) :
      ((edgeMapWith P.origami P.edgeTarget α)^[n] startEdge).2 =
        Int.fract (p.2.2 + α * (1 - p.2.1) + (n : ℝ) * α) := by
    induction n with
    | zero => simp [startEdge, y₁]
    | succ n ih =>
      rw [Function.iterate_succ_apply', edgeMapWith_def, ih, fract_fract_add', Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, ← add_assoc]
  have hafter_Ico : afterSteps.2 ∈ Ico 0 1 := by
    rw [hy_edge m]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  refine ⟨hstart_Ico, hstart_not, hafter_Ico, hy_edge, fun j ↦ ?_⟩
  rw [P.backwardHit_def, twoSquare_flowWithHoriz_of_not_lt B hB hlt]
  have hσ : (P.origami.σb ^ ⌊afterSteps.2 + α * Int.fract (p.2.1 + h)⌋.toNat) afterSteps.1 =
      afterSteps.1 := twoSquare_σb_pow B hB _ _
  have h1 := DissipativeSystem.origamiBackwardStep_flow_right_of_lt P.origami (α := α)
    (x := Int.fract (p.2.1 + h)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hafter_Ico
    (c := afterSteps.1)
  rw [hσ] at h1
  exact congrArg (fun z ↦ (origamiEdgeInv P.origami α)^[j] z) h1

/-! ### Part 2: Extended Reverse Flow, Strict Invariance, and Equations `(2.5)`–`(2.6)` -/

section ForwardCaptureEquations

lemma twoSquare_backwardHit_snd_Ico (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) (j : ℕ) (q : (twoSquareSystem B hB).PhaseSpace) :
    ((twoSquareSystem B hB).backwardHit α j q).2 ∈ Ico 0 1 := by
  rw [twoSquare_backwardHit_eq']; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Extended reverse-flow zone including the `x = 0` seam points whose backward `(-1, -α)`
geodesic hits `B°` before hitting `closure B` or `closure A`. -/
@[expose] def fullReverseFlowZone (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    Set (twoSquareSystem B hB).SystemDomain :=
  let P := twoSquareSystem B hB
  { p | ∃ k : ℕ,
    (P.backwardHit α k p.1).1 = twoSq1 ∧
    (P.backwardHit α k p.1).2 ∈ P.openBarrierSet ∧
    ∀ j : ℕ, j < k →
      0 < (P.backwardHit α j p.1).2 ∧
      ¬ ((P.backwardHit α j p.1).1 = twoSq1 ∧ (P.backwardHit α j p.1).2 ∈ closure B) ∧
      ¬ ((P.backwardHit α j p.1).1 = twoSq0 ∧ (P.backwardHit α j p.1).2 ∈ closure B) }

lemma fullReverseFlowZone_def (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    fullReverseFlowZone B hB α =
      let P := twoSquareSystem B hB
      { p | ∃ k : ℕ,
        (P.backwardHit α k p.1).1 = twoSq1 ∧
        (P.backwardHit α k p.1).2 ∈ P.openBarrierSet ∧
        ∀ j : ℕ, j < k →
          0 < (P.backwardHit α j p.1).2 ∧
          ¬ ((P.backwardHit α j p.1).1 = twoSq1 ∧ (P.backwardHit α j p.1).2 ∈ closure B) ∧
          ¬ ((P.backwardHit α j p.1).1 = twoSq0 ∧ (P.backwardHit α j p.1).2 ∈ closure B) } :=
  rfl

@[simp]
lemma mem_fullReverseFlowZone_iff (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ)
    {p : (twoSquareSystem B hB).SystemDomain} :
    p ∈ fullReverseFlowZone B hB α ↔
      let P := twoSquareSystem B hB
      ∃ k : ℕ,
        (P.backwardHit α k p.1).1 = twoSq1 ∧
        (P.backwardHit α k p.1).2 ∈ P.openBarrierSet ∧
        ∀ j : ℕ, j < k →
          0 < (P.backwardHit α j p.1).2 ∧
          ¬ ((P.backwardHit α j p.1).1 = twoSq1 ∧ (P.backwardHit α j p.1).2 ∈ closure B) ∧
          ¬ ((P.backwardHit α j p.1).1 = twoSq0 ∧ (P.backwardHit α j p.1).2 ∈ closure B) :=
  Iff.rfl

lemma reverseFlowZone_subset_fullReverseFlowZone (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) :
    (twoSquareSystem B hB).reverseFlowZone α ⊆ fullReverseFlowZone B hB α :=
  fun _ ⟨_, k, hk, hy, hj⟩ ↦ ⟨k, hk, hy, hj⟩

private lemma edgeMapWith_not_barrier_out {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ)
    (z : Sq × ℝ) :
    ¬ ((edgeMapWith P.origami P.edgeTarget α z).1 = P.origami.σa P.barrierSquare ∧
        (edgeMapWith P.origami P.edgeTarget α z).2 ∈ P.barrierSet) := by
  rw [edgeMapWith_def]; rintro ⟨hc_out, hy_out⟩
  by_cases hcb : (P.origami.σb ^ ⌊z.2 + α⌋.toNat) z.1 = P.barrierSquare
  · rw [P.edgeTarget_of_mem hcb hy_out] at hc_out; exact P.distinctVertEdge hc_out
  · rw [P.edgeTarget_of_not_and (fun ⟨hc, _⟩ ↦ hcb hc)] at hc_out
    exact hcb (P.origami.σa.injective hc_out)

lemma twoSquare_iterate_edgeInv_not_rfz (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) :
    ∀ {k m : ℕ}, k ≤ m → ∀ {startEdge : twoSquareRegion.squares × ℝ},
      startEdge.2 ∈ Ico 0 1 → ¬ (startEdge.1 = twoSq1 ∧ startEdge.2 ∈ B) →
      (∀ j : ℕ, j < k →
        let w := (origamiEdgeInv (twoSquareSystem B hB).origami α)^[j]
          ((edgeMapWith (twoSquareSystem B hB).origami
            (twoSquareSystem B hB).edgeTarget α)^[m] startEdge)
        ¬ (w.1 = twoSq1 ∧ w.2 ∈ closure B) ∧ ¬ (w.1 = twoSq0 ∧ w.2 ∈ closure B)) →
      let z := (origamiEdgeInv (twoSquareSystem B hB).origami α)^[k]
        ((edgeMapWith (twoSquareSystem B hB).origami
          (twoSquareSystem B hB).edgeTarget α)^[m] startEdge)
      ¬ (z.1 = twoSq1 ∧ z.2 ∈ interior B) := by
  classical
  let P := twoSquareSystem B hB
  intro k; induction k with
  | zero =>
    intro m _ startEdge _ hstart_not _; dsimp only; rintro ⟨hc, hy⟩
    cases m with
    | zero => exact hstart_not ⟨hc, interior_subset hy⟩
    | succ n =>
      rw [Function.iterate_succ_apply'] at hc hy
      exact edgeMapWith_not_barrier_out P α _ ⟨hc, interior_subset hy⟩
  | succ k ih =>
    intro m hkm startEdge hstart_Ico hstart_not hj_avoid
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    let w := (edgeMapWith P.origami P.edgeTarget α)^[n] startEdge
    have hw_Ico : w.2 ∈ Ico 0 1 := by
      cases n with
      | zero => exact hstart_Ico
      | succ r =>
        rw [show w = (edgeMapWith P.origami P.edgeTarget α)^[r + 1] startEdge from rfl,
          Function.iterate_succ_apply', edgeMapWith_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hz_eq : (edgeMapWith P.origami P.edgeTarget α)^[n + 1] startEdge =
        edgeMapWith P.origami P.edgeTarget α w := Function.iterate_succ_apply' _ n startEdge
    by_cases hyB : Int.fract (w.2 + α) ∈ B
    · have hjump : edgeMapWith P.origami P.edgeTarget α w =
          ((twoSq0 : _), Int.fract (w.2 + α)) :=
        Prod.ext ((twoSquare_edgeMapWith_sync_step' B hB α w.1 w.2).1.trans (ite_eq_left hyB))
          (twoSquare_edgeMapWith_sync_step' B hB α w.1 w.2).2
      have hj0 := (hj_avoid 0 (Nat.zero_lt_succ k)).2
      rw [Function.iterate_zero_apply, hz_eq, hjump] at hj0
      exact False.elim (hj0 ⟨rfl, subset_closure hyB⟩)
    · have horig : edgeMapWith P.origami P.edgeTarget α w = origamiEdgeMap P.origami α w := by
        simp only [edgeMapWith_def, origamiEdgeMap_def]
        exact Prod.ext (twoSquare_edgeTarget_of_notMem' B hB _ hyB) rfl
      have hstep1 : origamiEdgeInv P.origami α
          ((edgeMapWith P.origami P.edgeTarget α)^[n + 1] startEdge) = w := by
        rw [hz_eq, horig]; exact origamiEdgeInv_origamiEdgeMap P.origami α hw_Ico
      have hih := ih (Nat.le_of_succ_le_succ hkm) hstart_Ico hstart_not fun j hjk ↦ by
        have h := hj_avoid (j + 1) (Nat.succ_lt_succ hjk)
        rwa [Function.iterate_succ_apply (origamiEdgeInv P.origami α) j, hstep1] at h
      dsimp only; rwa [Function.iterate_succ_apply (origamiEdgeInv P.origami α) k, hstep1]

lemma twoSquare_edgeInv_edgeMapWith_cancel (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) {m r : ℕ} (hrm : r ≤ m) {startEdge : twoSquareRegion.squares × ℝ}
    (hstart_Ico : startEdge.2 ∈ Ico 0 1)
    (hnotB : ∀ j < r,
      ((edgeMapWith (twoSquareSystem B hB).origami
        (twoSquareSystem B hB).edgeTarget α)^[m - j] startEdge).2 ∉ B) :
    (origamiEdgeInv (twoSquareSystem B hB).origami α)^[r]
      ((edgeMapWith (twoSquareSystem B hB).origami
        (twoSquareSystem B hB).edgeTarget α)^[m] startEdge) =
      (edgeMapWith (twoSquareSystem B hB).origami
        (twoSquareSystem B hB).edgeTarget α)^[m - r] startEdge := by
  let P := twoSquareSystem B hB
  induction r with
  | zero => rw [Function.iterate_zero_apply, Nat.sub_zero]
  | succ r ih =>
    have hr := Nat.le_of_succ_le hrm
    have hidx : m - r = (m - (r + 1)) + 1 := by omega
    let w := (edgeMapWith P.origami P.edgeTarget α)^[m - (r + 1)] startEdge
    have hw_Ico : w.2 ∈ Ico 0 1 := by
      cases hn : m - (r + 1) with
      | zero => dsimp only [w]; rw [hn, Function.iterate_zero_apply]; exact hstart_Ico
      | succ s =>
        dsimp only [w]; rw [hn, Function.iterate_succ_apply', edgeMapWith_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hw_notB : Int.fract (w.2 + α) ∉ B := by
      have hr' := hnotB r (Nat.lt_succ_self r)
      rwa [hidx, Function.iterate_succ_apply', edgeMapWith_def] at hr'
    have horig : edgeMapWith P.origami P.edgeTarget α w = origamiEdgeMap P.origami α w := by
      rw [edgeMapWith_def, origamiEdgeMap_def]
      exact Prod.ext (twoSquare_edgeTarget_of_notMem' B hB _ hw_notB) rfl
    rw [Function.iterate_succ_apply', ih hr fun j hjr ↦ hnotB j (Nat.lt_succ_of_lt hjr),
      hidx, Function.iterate_succ_apply', horig]
    exact origamiEdgeInv_origamiEdgeMap P.origami α hw_Ico

lemma twoSquare_backwardHit_flow_lt (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α h : ℝ} (p : (twoSquareSystem B hB).PhaseSpace) (hlt : p.2.1 + h < 1) (j : ℕ) :
    (twoSquareSystem B hB).backwardHit α j
        (flowWithHoriz (twoSquareSystem B hB).origami (twoSquareSystem B hB).edgeTarget α h p) =
      (twoSquareSystem B hB).backwardHit α j p := by
  let P := twoSquareSystem B hB
  rw [P.backwardHit_def, P.backwardHit_def, twoSquare_flowWithHoriz_of_lt B hB hlt,
    twoSquare_origamiBackwardStep', twoSquare_origamiBackwardStep']
  refine congrArg (fun z ↦ (origamiEdgeInv P.origami α)^[j] z) (Prod.ext rfl ?_)
  rw [show Int.fract (p.2.2 + α * h) - α * (p.2.1 + h) =
      (p.2.2 - α * p.2.1) + ((-⌊p.2.2 + α * h⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
    Int.fract_add_intCast]

lemma twoSquare_backwardHit_flow_ge_shift (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α h : ℝ} (p : (twoSquareSystem B hB).PhaseSpace) (hlt : ¬ p.2.1 + h < 1)
    (hnotB : ∀ r ≤ ⌊p.2.1 + h⌋.toNat - 1,
      ((edgeMapWith (twoSquareSystem B hB).origami
          (twoSquareSystem B hB).edgeTarget α)^[⌊p.2.1 + h⌋.toNat - 1 - r]
        ((twoSquareSystem B hB).edgeTarget p.1 (Int.fract (p.2.2 + α * (1 - p.2.1))),
          Int.fract (p.2.2 + α * (1 - p.2.1)))).2 ∉ B) :
    let P := twoSquareSystem B hB
    let m := ⌊p.2.1 + h⌋.toNat - 1
    let y₁ := Int.fract (p.2.2 + α * (1 - p.2.1))
    let startEdge : twoSquareRegion.squares × ℝ := (P.edgeTarget p.1 y₁, y₁)
    let q := flowWithHoriz P.origami P.edgeTarget α h p
    (∀ j ≤ m, P.backwardHit α j q = (edgeMapWith P.origami P.edgeTarget α)^[m - j] startEdge) ∧
    (∀ r : ℕ, P.backwardHit α (m + 1 + r) q = P.backwardHit α r p) := by
  let P := twoSquareSystem B hB
  let m := ⌊p.2.1 + h⌋.toNat - 1
  let y₁ := Int.fract (p.2.2 + α * (1 - p.2.1))
  let startEdge : twoSquareRegion.squares × ℝ := (P.edgeTarget p.1 y₁, y₁)
  obtain ⟨hstart_Ico, _, _, _, hbh⟩ := twoSquare_flow_ge_one_backwardHit B hB α h p hlt
  have hall (j : ℕ) (hj : j ≤ m) :
      P.backwardHit α j (flowWithHoriz P.origami P.edgeTarget α h p) =
        (edgeMapWith P.origami P.edgeTarget α)^[m - j] startEdge := by
    rw [hbh j]
    exact twoSquare_edgeInv_edgeMapWith_cancel B hB α hj hstart_Ico fun i hi ↦ hnotB i (by omega)
  refine ⟨hall, fun r ↦ ?_⟩
  have hstep_m1 : P.backwardHit α (m + 1) (flowWithHoriz P.origami P.edgeTarget α h p) =
      origamiBackwardStep P.origami α p := by
    rw [hbh (m + 1), Function.iterate_succ_apply', ← hbh m, hall m le_rfl, Nat.sub_self,
      Function.iterate_zero_apply]
    have hy₁B : y₁ ∉ B := by
      have := hnotB m le_rfl; rwa [Nat.sub_self, Function.iterate_zero_apply] at this
    rw [show startEdge = (P.edgeTarget p.1 y₁, y₁) from rfl,
      twoSquare_edgeTarget_of_notMem' B hB p.1 hy₁B, origamiEdgeInv_def,
      twoSquare_origamiBackwardStep', twoSquare_σb_pow_inv B hB _ _]
    dsimp only
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact Prod.ext rfl (by dsimp only [y₁]; rw [fract_fract_sub]; congr 1; ring)
  rw [P.backwardHit_def, add_comm (m + 1) r, Function.iterate_add_apply, ← P.backwardHit_def,
    hstep_m1, P.backwardHit_def]

private lemma fullReverseFlowZone_compl_mapsTo_aux (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α t : ℝ} (ht : 0 ≤ t) {p : (twoSquareSystem B hB).SystemDomain}
    (hp : p ∉ fullReverseFlowZone B hB α) :
    (twoSquareSystem B hB).dissipativeFlowDom α t ht p ∉ fullReverseFlowZone B hB α := by
  classical
  let P := twoSquareSystem B hB
  rintro ⟨k, hck, hyk, hjk⟩
  let q := P.dissipativeFlowDom α t ht p; let h := t / √(1 + α ^ 2)
  have hq_eq : q.1 = flowWithHoriz P.origami P.edgeTarget α h p.1 :=
    P.coe_dissipativeFlowDom α t ht p
  change (P.backwardHit α k q.1).1 = twoSq1 at hck
  change (P.backwardHit α k q.1).2 ∈ P.openBarrierSet at hyk
  by_cases hlt : p.1.2.1 + h < 1
  · have hbh (j : ℕ) := hq_eq ▸ twoSquare_backwardHit_flow_lt B hB p.1 hlt j
    exact hp ⟨k, by rwa [← hbh k], by rwa [← hbh k], fun j hj ↦ by
      have := hjk j hj; rwa [hbh j] at this⟩
  · obtain ⟨hstart_Ico, hstart_not, _, _, hbh⟩ := twoSquare_flow_ge_one_backwardHit B hB α h p.1 hlt
    rw [← hq_eq] at hbh
    let m := ⌊p.1.2.1 + h⌋.toNat - 1
    let y₁ := Int.fract (p.1.2.2 + α * (1 - p.1.2.1))
    let startEdge : twoSquareRegion.squares × ℝ := (P.edgeTarget p.1.1 y₁, y₁)
    by_cases hkm : k ≤ m
    · exact twoSquare_iterate_edgeInv_not_rfz B hB α hkm hstart_Ico hstart_not
        (fun j hjl ↦ by have h1 := hjk j hjl; rw [hbh j] at h1; exact h1.2)
        (by rw [← hbh k]; exact ⟨hck, hyk⟩)
    · have hmk : m < k := Nat.lt_of_not_ge hkm
      by_cases hhit : ∃ r ≤ m, ((edgeMapWith P.origami P.edgeTarget α)^[m - r] startEdge).2 ∈ B
      · let r₀ := Nat.find hhit; have hr₀ := Nat.find_spec hhit
        have hcan := twoSquare_edgeInv_edgeMapWith_cancel B hB α hr₀.1 hstart_Ico fun j hj hm ↦
          Nat.find_min hhit hj ⟨hj.le.trans hr₀.1, hm⟩
        have hsq : ((edgeMapWith P.origami P.edgeTarget α)^[m - r₀] startEdge).1 = twoSq0 := by
          cases hmr : m - r₀ with
          | zero =>
            have h2 := hr₀.2; rw [hmr, Function.iterate_zero_apply] at h2
            exact twoSquareSystem_edgeTarget_sync B hB p.1.1 h2
          | succ s =>
            rw [Function.iterate_succ_apply']
            have hrB' : Int.fract (((edgeMapWith P.origami P.edgeTarget α)^[s] startEdge).2 + α)
                ∈ B := by
              have h2 := hr₀.2; rwa [hmr, Function.iterate_succ_apply', edgeMapWith_def] at h2
            exact (twoSquare_edgeMapWith_sync_step' B hB α _ _).1.trans (ite_eq_left hrB')
        have hj_r := (hjk r₀ (hr₀.1.trans_lt hmk)).2.2
        rw [hbh r₀, hcan] at hj_r
        exact hj_r ⟨hsq, subset_closure hr₀.2⟩
      · push Not at hhit
        obtain ⟨_, hshift⟩ := twoSquare_backwardHit_flow_ge_shift B hB p.1 hlt hhit
        rw [← hq_eq] at hshift
        obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = m + 1 + r := ⟨k - (m + 1), by omega⟩
        rw [hshift r] at hck hyk
        exact hp ⟨r, hck, hyk, fun j hjr ↦ by
          have := hjk (m + 1 + j) (by omega); rwa [hshift j] at this⟩

/-- Strict forward invariance of `(fullReverseFlowZone B hB α)ᶜ` under the dissipative flow
for all `t ≥ 0`. -/
theorem fullReverseFlowZone_compl_mapsTo (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α : ℝ} (_hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t) {p : (twoSquareSystem B hB).SystemDomain}
    (hp : p ∉ fullReverseFlowZone B hB α) :
    (twoSquareSystem B hB).dissipativeFlowDom α t ht p ∉ fullReverseFlowZone B hB α :=
  fullReverseFlowZone_compl_mapsTo_aux B hB ht hp

/-- Equation `(2.5)`–`(2.6)` forward sweep `R(P; A; α)` obtained by flowing `A = {twoSq0} × B`
forward under the dissipative flow of slope `α`. -/
@[expose] def fwdSweepFromA (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    Set (twoSquareSystem B hB).SystemDomain :=
  let P := twoSquareSystem B hB
  { p | ∃ y ∈ B, ∃ t : ℝ, 0 ≤ t ∧ p.1 = P.dissipativeFlow α t (twoSq0, 0, y) }

lemma fwdSweepFromA_def (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    fwdSweepFromA B hB α =
      { p | ∃ y ∈ B, ∃ t : ℝ, 0 ≤ t ∧
        p.1 = (twoSquareSystem B hB).dissipativeFlow α t (twoSq0, 0, y) } := rfl

@[simp]
lemma mem_fwdSweepFromA_iff (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ)
    {p : (twoSquareSystem B hB).SystemDomain} :
    p ∈ fwdSweepFromA B hB α ↔
      ∃ y ∈ B, ∃ t : ℝ, 0 ≤ t ∧
        p.1 = (twoSquareSystem B hB).dissipativeFlow α t (twoSq0, 0, y) := Iff.rfl

/-- `openSyncCore B hB α ⊆ fwdSweepFromA B hB α` for `α ≥ 0`. -/
theorem openSyncCore_subset_fwdSweepFromA (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α : ℝ} (_hα0 : 0 ≤ α) :
    openSyncCore B hB α ⊆ fwdSweepFromA B hB α := by
  let P := twoSquareSystem B hB
  intro p ⟨_, k, hc_k, hy_k, hj_all⟩
  have hp_dom := DissipativeSystem.mem_systemDomain_iff.mp p.2
  let y₀ : ℝ := (P.backwardHit α k p.1).2
  have hy₀_B : y₀ ∈ B := by
    change (P.backwardHit α k p.1).2 ∈ B
    rw [P.openBarrierSet_def] at hy_k; exact interior_subset hy_k
  have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨y₀, hy₀_B, (p.1.2.1 + (k : ℝ)) * √(1 + α ^ 2), by positivity, ?_⟩
  rw [P.dissipativeFlow_def, flowWithTime_def, mul_div_cancel_right₀ _ hden.ne']
  cases k with
  | zero =>
    rw [Nat.cast_zero, add_zero, twoSquare_flowWithHoriz_of_lt B hB
      (by simpa using hp_dom.2.1), zero_add]
    rw [twoSquare_backwardHit_eq', pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, zero_mul,
      sub_zero] at hc_k
    have hy₀_eq : y₀ = Int.fract (p.1.2.2 - α * p.1.2.1) := by
      dsimp only [y₀]; rw [twoSquare_backwardHit_eq', Nat.cast_zero, zero_mul, sub_zero]
    rw [show P.jumpTargetSquare = (twoSq0 : twoSquareRegion.squares) from rfl] at hc_k
    rw [← hc_k, hy₀_eq, fract_fract_add', sub_add_cancel,
      Int.fract_eq_self.mpr ⟨hp_dom.2.2.1, hp_dom.2.2.2⟩]
  | succ k =>
    have hnot_lt : ¬ ((0 : ℝ) + (p.1.2.1 + ((k + 1 : ℕ) : ℝ)) < 1) := by
      push_cast; linarith [hp_dom.1]
    rw [twoSquare_flowWithHoriz_of_not_lt B hB hnot_lt]; dsimp only
    have hfl : ⌊(0 : ℝ) + (p.1.2.1 + ((k + 1 : ℕ) : ℝ))⌋.toNat = k + 1 := by
      rw [zero_add, Int.floor_add_natCast, Int.floor_eq_zero_iff.mpr ⟨hp_dom.1, hp_dom.2.1⟩,
        zero_add, Int.toNat_natCast]
    have hfr : Int.fract ((0 : ℝ) + (p.1.2.1 + ((k + 1 : ℕ) : ℝ))) = p.1.2.1 := by
      rw [zero_add, show p.1.2.1 + ((k + 1 : ℕ) : ℝ) = p.1.2.1 + ((k + 1 : ℤ) : ℝ) by norm_cast,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hp_dom.1, hp_dom.2.1⟩]
    rw [hfl, hfr, Nat.add_sub_cancel]
    let c₀ : twoSquareRegion.squares := twoSq0
    have hstart : (P.edgeTarget c₀ (Int.fract (y₀ + α * (1 - 0))),
        Int.fract (y₀ + α * (1 - 0))) = edgeMapWith P.origami P.edgeTarget α (c₀, y₀) := by
      rw [edgeMapWith_def, twoSquare_σb_pow B hB _ c₀, sub_zero, mul_one]
    have hiter_inv : ∀ m (z : twoSquareRegion.squares × ℝ), z.2 ∈ Ico 0 1 →
        (origamiEdgeMap P.origami α)^[m] ((origamiEdgeInv P.origami α)^[m] z) = z := by
      intro m z hz; induction m generalizing z with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
          ihm _ (origamiEdgeInv_snd_mem_Ico _ _ _), origamiEdgeMap_origamiEdgeInv P.origami α hz]
    have hback_pair : (c₀, y₀) = P.backwardHit α (k + 1) p.1 := Prod.ext hc_k.symm rfl
    have hid_orig : ∀ r ≤ k + 1,
        (edgeMapWith P.origami P.edgeTarget α)^[r] (c₀, y₀) =
          (origamiEdgeMap P.origami α)^[r] (c₀, y₀) := by
      intro r hr; induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hr)]
        have hstep_inv : (origamiEdgeMap P.origami α)^[r + 1] (c₀, y₀) =
            P.backwardHit α (k - r) p.1 := by
          rw [hback_pair, P.backwardHit_def, show k + 1 = (r + 1) + (k - r) by omega,
            Function.iterate_add_apply (origamiEdgeInv P.origami α), ← P.backwardHit_def]
          exact hiter_inv (r + 1) (P.backwardHit α (k - r) p.1)
            (twoSquare_backwardHit_snd_Ico B hB α (k - r) p.1)
        have hnotB : Int.fract (((origamiEdgeMap P.origami α)^[r] (c₀, y₀)).2 + α) ∉ B := by
          have h2 : Int.fract (((origamiEdgeMap P.origami α)^[r] (c₀, y₀)).2 + α) =
              ((origamiEdgeMap P.origami α)^[r + 1] (c₀, y₀)).2 := by
            rw [Function.iterate_succ_apply', origamiEdgeMap_def]
          rw [h2, hstep_inv]
          exact fun hm ↦ (hj_all (k - r) (by omega)).2 (subset_closure hm)
        rw [edgeMapWith_def, origamiEdgeMap_def]
        exact Prod.ext (twoSquare_edgeTarget_of_notMem' B hB _ hnotB) rfl
    have hback_step :
        (edgeMapWith P.origami P.edgeTarget α)^[k]
          (edgeMapWith P.origami P.edgeTarget α (c₀, y₀)) =
        origamiBackwardStep P.origami α p.1 := by
      rw [← Function.iterate_succ_apply (edgeMapWith P.origami P.edgeTarget α) k,
        hid_orig (k + 1) le_rfl, hback_pair, P.backwardHit_def]
      exact hiter_inv (k + 1) (origamiBackwardStep P.origami α p.1) (by
        rw [origamiBackwardStep_def]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    rw [hstart, hback_step, twoSquare_origamiBackwardStep']
    simp only [fract_fract_add', sub_add_cancel,
      Int.fract_eq_self.mpr ⟨hp_dom.2.2.1, hp_dom.2.2.2⟩]

/-- **Equation (2.5)**: `fwdSweepFromA B hB α` is disjoint from `reverseFlowZone`, hence
`fwdSweepFromA B hB α ⊆ P.reverseFlowComplement α`. -/
theorem fwdSweepFromA_disjoint_reverseFlowZone (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) :
    Disjoint (fwdSweepFromA B hB α) ((twoSquareSystem B hB).reverseFlowZone α) := by
  let P := twoSquareSystem B hB
  refine disjoint_left.mpr fun p ⟨y, hyB, t, ht, hp_eq⟩ hp_rfz ↦ ?_
  have hy_Ico := hB.subset_Ico hyB
  let p₀ : P.SystemDomain := ⟨(twoSq0, 0, y),
    DissipativeSystem.mem_systemDomain_iff.mpr ⟨le_rfl, one_pos, hy_Ico.1, hy_Ico.2⟩⟩
  have hp₀_not : p₀ ∉ fullReverseFlowZone B hB α := by
    rintro ⟨k, hck, _, hjk⟩
    have hb0 : P.backwardHit α 0 p₀.1 = (twoSq0, y) := by
      rw [twoSquare_backwardHit_eq']
      exact Prod.ext rfl (by simp [p₀, Int.fract_eq_self.mpr hy_Ico])
    cases k with
    | zero => rw [hb0] at hck; exact twoSq0_ne_twoSq1 hck
    | succ m =>
      have h0 := (hjk 0 (Nat.zero_lt_succ m)).2.2
      rw [hb0] at h0; exact h0 ⟨rfl, subset_closure hyB⟩
  have hp_eq_dom : p = P.dissipativeFlowDom α t ht p₀ := Subtype.ext hp_eq
  rw [hp_eq_dom] at hp_rfz
  exact fullReverseFlowZone_compl_mapsTo_aux B hB ht hp₀_not
    (reverseFlowZone_subset_fullReverseFlowZone B hB α hp_rfz)

theorem eq2_5_fwdSweepFromA_subset_reverseFlowComplement (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) :
    fwdSweepFromA B hB α ⊆ (twoSquareSystem B hB).reverseFlowComplement α := by
  rw [(twoSquareSystem B hB).reverseFlowComplement_def, subset_compl_iff_disjoint_right]
  exact fwdSweepFromA_disjoint_reverseFlowZone B hB α

/-- **Equation (2.6)**: `fwdSweepFromA B hB α` equals `P.reverseFlowComplement α` and
`P.recurrentSet α` almost everywhere, and has `phaseMeasure = 1`. -/
theorem eq2_6_fwdSweepFromA (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).phaseMeasure (fwdSweepFromA B hB α) = 1 ∧
    fwdSweepFromA B hB α =ᵐ[(twoSquareSystem B hB).phaseMeasure]
      (twoSquareSystem B hB).reverseFlowComplement α ∧
    fwdSweepFromA B hB α =ᵐ[(twoSquareSystem B hB).phaseMeasure]
      (twoSquareSystem B hB).recurrentSet α := by
  let P := twoSquareSystem B hB
  have h1 := openSyncCore_subset_fwdSweepFromA B hB hα0.le
  have h2 := eq2_5_fwdSweepFromA_subset_reverseFlowComplement B hB α
  have hae1 : fwdSweepFromA B hB α =ᵐ[P.phaseMeasure] P.reverseFlowComplement α := by
    filter_upwards [openSyncCore_ae_eq_reverseFlowComplement B hB hB_ne hα0 hα] with p hp
    exact ⟨fun hf ↦ h2 hf, fun hr ↦ h1 (hp.mpr hr)⟩
  exact ⟨le_antisymm ((phaseMeasure_reverseFlowComplement B hB hB_ne hα0 hα) ▸ measure_mono h2)
      ((phaseMeasure_openSyncCore B hB hB_ne hα0 hα) ▸ measure_mono h1),
    hae1, hae1.trans (recurrentSet_ae_eq_reverseFlowComplement B hB hB_ne hα0 hα).symm⟩

end ForwardCaptureEquations

end Papers.arxiv_2404_00078
