module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.InitBounds

import all Papers.arxiv_2411_09086.ConservationLaw
import all Papers.arxiv_2411_09086.DiscretizedRiemann
import all Papers.arxiv_2411_09086.Initialization
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Total-Variation Equivalence and Sharp $L^1$ Initialization Error Bounds

Total-variation equivalence and sharp $L^1$ ($M$-norm) approximation error estimates for the
front-tracking initial discretization from Manas Bhatnagar and Robin Young, *Weak\* solutions III:
A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on `EuclideanSpace ℝ (Fin N)`
under standard Lean axioms.

## Main declarations

* Variation equivalence: `eVariationOn_initPiecewiseConst_le`,
  `eVariationOn_initPiecewiseConst_eq`, `norm_sub_le_of_isGRPSolution`,
  `initWaveSeq_variation_equiv`.
* Sharp $L^1$ error repair: `boundedVariationOn_grpInitial`, `integrableOn_initPiecewiseCont`,
  `norm_grpInitial_sub_le`, `initPiecewiseCont_L1_sub_le`, `initPiecewiseConst_L1_sub_le`,
  `initPiecewiseConst_total_L1_sub_le`.

## Source correspondence

* Total-variation equivalence and sharp $L^1$ approximation bounds (`\eqref{u0h}`,
  `\eqref{BV0}`): `eVariationOn_initPiecewiseConst_le`, `eVariationOn_initPiecewiseConst_eq`,
  `norm_sub_le_of_isGRPSolution`, `initWaveSeq_variation_equiv`, `boundedVariationOn_grpInitial`,
  `integrableOn_initPiecewiseCont`, `norm_grpInitial_sub_le`, `initPiecewiseCont_L1_sub_le`,
  `initPiecewiseConst_L1_sub_le`, `initPiecewiseConst_total_L1_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 0. Shared Curve-Chord and Partition Helpers -/

private lemma initWaveSeq_eq_local {N m : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) (x : Fin (m + 1) → ℝ)
    (w : Fin m → Fin N → ℝ) (shift : Fin m → ℝ) (ζ : Fin m → Fin N → ℝ)
    (MInt : Fin m → Fin N → ℕ) (subInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ)
    (sInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ)
    (ζPt : Fin (m + 1) → Fin N → ℝ) (MPt : Fin (m + 1) → Fin N → ℕ)
    (subPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ)
    (sPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ) :
    let ptL : Fin (m + 1) → EuclideanSpace ℝ (Fin N) := fun i ↦
      if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i)
    let ptR : Fin (m + 1) → EuclideanSpace ℝ (Fin N) := fun i ↦
      if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)
    let rp0 := (List.ofFn (initFamilyFronts W (ptL 0) (x 0) 0 (ζPt 0) (MPt 0) (subPt 0)
      (sPt 0))).flatten
    let mid := (List.ofFn fun j : Fin m ↦
      (List.ofFn (initFamilyFronts W (ptR j.castSucc) (shift j) (w j) (ζ j)
        (MInt j) (subInt j) (sInt j))).flatten ++
      (List.ofFn (initFamilyFronts W (ptL j.succ) (x j.succ) 0 (ζPt j.succ)
        (MPt j.succ) (subPt j.succ) (sPt j.succ))).flatten).flatten
    initWaveSeq W u₀ x w shift ζ MInt subInt sInt ζPt MPt subPt sPt =
      ⟨(rp0 ++ mid).length, fun r ↦ (rp0 ++ mid)[r]⟩ := rfl

private lemma norm_simpleCurve_sub_simpleCurve_le {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) {k : Fin N} {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {ζR : ℝ} (hζR : ζR ∈ W.simpleDomain k uL) {Mr : ℝ}
    (hMr : ∀ s ∈ uIcc 0 ζR, ‖L.eigenvec k (W.simpleCurve k uL s)‖ ≤ Mr)
    {a b : ℝ} (ha : a ∈ uIcc 0 ζR) (hb : b ∈ uIcc 0 ζR) :
    ‖W.simpleCurve k uL b - W.simpleCurve k uL a‖ ≤ Mr * |b - a| := by
  have hsubD : uIcc 0 ζR ⊆ W.simpleDomain k uL :=
    (W.ordConnected_simpleDomain k uL huL).uIcc_subset (W.zero_mem_simpleDomain k uL huL) hζR
  have hab_sub := ordConnected_uIcc.uIcc_subset ha hb
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (W.simpleCurve k uL) (L.eigenvec k (W.simpleCurve k uL s)) s :=
    fun s hs ↦ W.hasDerivAt_simpleCurve k uL huL s (hsubD (hab_sub hs))
  have hcont : ContinuousOn (fun s ↦ L.eigenvec k (W.simpleCurve k uL s)) (uIcc a b) :=
    (L.contDiffOn_eigenvec k).continuousOn.comp
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      fun s hs ↦ W.simpleCurve_mem_domain k uL huL s (hsubD (hab_sub hs))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    fun s hs ↦ hMr s (hab_sub (uIoc_subset_uIcc hs))

private lemma abs_heavisideMidpoint_le_one (x : ℝ) : |heavisideMidpoint x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [heavisideMidpoint_of_neg h]
  · rw [heavisideMidpoint_zero]; norm_num
  · simp [heavisideMidpoint_of_pos h]

private lemma grpCumWidth_add_eq {N : ℕ} (w : Fin N → ℝ) (k : Fin N) :
    grpCumWidth w k + w k = ∑ j : Fin N, if j ≤ k then w j else 0 := by
  have hwk : w k = ∑ j : Fin N, if j = k then w j else 0 := by simp
  rw [grpCumWidth_def, hwk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · simp [hlt, hlt.le, hlt.ne]
  · simp
  · simp [not_lt.mpr hgt.le, not_le.mpr hgt, hgt.ne']

private lemma grpCumWidth_step_le {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j)
    {a b : Fin N} (hab : a < b) : grpCumWidth w a + w a ≤ grpCumWidth w b := by
  rw [grpCumWidth_add_eq, grpCumWidth_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hja : j ≤ a
  · simp [hja, hja.trans_lt hab]
  · simp only [hja, ↓reduceIte]; split_ifs <;> [exact hw j; exact le_rfl]

private lemma grpCumWidth_add_le_sum {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (k : Fin N) :
    grpCumWidth w k + w k ≤ ∑ j : Fin N, w j := by
  rw [grpCumWidth_add_eq]
  exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact hw j]

private lemma grpCumWidth_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (k : Fin N) :
    0 ≤ grpCumWidth w k :=
  grpCumWidth_def w k ▸ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hw j; exact le_rfl]

private lemma fin_sum_sub_lt {E : Type*} [AddCommGroup E] {m : ℕ} (v : Fin (m + 1) → E) :
    ∀ k : ℕ, (hk : k ≤ m) →
      (∑ j : Fin m, if j.val < k then v j.succ - v j.castSucc else 0) =
        v ⟨k, Nat.lt_succ_of_le hk⟩ - v 0
  | 0, _ => by simp
  | k + 1, hk => by
    let jk : Fin m := ⟨k, hk⟩
    have hsp : (∑ j : Fin m, if j.val < k + 1 then v j.succ - v j.castSucc else 0) =
        (∑ j : Fin m, if j.val < k then v j.succ - v j.castSucc else 0) +
        (v jk.succ - v jk.castSucc) := by
      rw [show v jk.succ - v jk.castSucc =
          ∑ j : Fin m, if j = jk then v j.succ - v j.castSucc else 0 by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy j.val k with h1 | h2 | h3
      · simp [h1, Nat.lt_succ_of_lt h1, show j ≠ jk from fun h ↦ h1.ne (congrArg Fin.val h)]
      · obtain rfl : j = jk := Fin.ext h2; simp [jk]
      · simp [show ¬j.val < k + 1 by omega, show ¬j.val < k by omega,
          show j ≠ jk from fun h ↦ h3.ne' (congrArg Fin.val h)]
    rw [hsp, fin_sum_sub_lt v k (Nat.le_of_succ_le hk)]
    change (v jk.castSucc - v 0) + (v jk.succ - v jk.castSucc) = v jk.succ - v 0; abel

private lemma fin_sum_sub_all {E : Type*} [AddCommGroup E] {m : ℕ} (v : Fin (m + 1) → E) :
    (∑ j : Fin m, (v j.succ - v j.castSucc)) = v (Fin.last m) - v 0 := by
  have h := fin_sum_sub_lt v m le_rfl
  simpa [Fin.is_lt, Fin.last] using h

private lemma partition_Ioo_mem_of_notMem_range {m : ℕ} {x : Fin (m + 1) → ℝ}
    {a b y : ℝ} (hxa : x 0 = a) (hxb : x (Fin.last m) = b)
    (hy_Icc : y ∈ Icc a b) (hy_notP : y ∉ Set.range x) :
    ∃ j : Fin m, y ∈ Ioo (x j.castSucc) (x j.succ) := by
  have hy_gt0 : x 0 < y := lt_of_le_of_ne (hxa ▸ hy_Icc.1) fun h ↦ hy_notP ⟨0, h⟩
  have hind : ∀ k : ℕ, (hk : k ≤ m) → y ≤ x ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ j : Fin m, y ∈ Ioo (x j.castSucc) (x j.succ) := by
    intro k; induction k with
    | zero => intro _ hy0; change y ≤ x 0 at hy0; linarith
    | succ k ih =>
      intro hk hy_le
      have hy_lt : y < x ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
        lt_of_le_of_ne hy_le fun h ↦ hy_notP ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, h.symm⟩
      by_cases hle_k : y ≤ x ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      · exact ih (Nat.le_of_succ_le hk) hle_k
      · exact ⟨⟨k, hk⟩, not_le.mp hle_k, hy_lt⟩
  exact hind m le_rfl (hxb ▸ hy_Icc.2)

/-! ### 1. Total-Variation Equivalence for `initPiecewiseConst` and `initWaveSeq` -/

section VariationEquivalence

/-- Upper total-variation bound for `initPiecewiseConst` in terms of jump norms and wave
strengths. -/
theorem eVariationOn_initPiecewiseConst_le {N : ℕ} (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) {C : ℝ} (hC0 : 0 ≤ C)
    (hjump : ∀ r : Fin Γ.count, ‖(Γ.waves r).rightLevel - (Γ.waves r).leftLevel‖ ≤
      C * |(Γ.waves r).strength|) :
    eVariationOn (initPiecewiseConst uLeft Γ) Set.univ ≤
      ∑ r : Fin Γ.count, ‖(Γ.waves r).rightLevel - (Γ.waves r).leftLevel‖ₑ ∧
    eVariationOn (initPiecewiseConst uLeft Γ) Set.univ ≤ ENNReal.ofReal (C * Γ.variation) := by
  have h1 : eVariationOn (initPiecewiseConst uLeft Γ) Set.univ ≤
      ∑ r : Fin Γ.count, ‖(Γ.waves r).rightLevel - (Γ.waves r).leftLevel‖ₑ := by
    rw [funext (initPiecewiseConst_def uLeft Γ)]
    exact eVariationOn_piecewiseStepSum_le uLeft (fun r ↦ (Γ.waves r).pos 0)
      (fun r ↦ (Γ.waves r).rightLevel - (Γ.waves r).leftLevel)
  refine ⟨h1, h1.trans ?_⟩
  rw [WaveSequence.variation_def, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact Finset.sum_le_sum fun r _ ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hjump r)

/-- Exact total-variation identity `‖û̂⁰‖_{BV} = V(Γ)` when `Γ` has strictly ordered initial
positions, matching intermediate states starting at `uLeft`, and arclength/norm strength
calibration `‖uR - uL‖ = |ζ|`. -/
theorem eVariationOn_initPiecewiseConst_eq {N : ℕ} (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) (hpos : StrictMono fun r : Fin Γ.count ↦ (Γ.waves r).pos 0)
    (hhead : ∀ h : 0 < Γ.count, (Γ.waves ⟨0, h⟩).leftLevel = uLeft)
    (hadj : ∀ j : Fin Γ.count, ∀ hj : j.val + 1 < Γ.count,
      (Γ.waves j).rightLevel = (Γ.waves ⟨j.val + 1, hj⟩).leftLevel)
    (harc : ∀ r : Fin Γ.count, ‖(Γ.waves r).rightLevel - (Γ.waves r).leftLevel‖ =
      |(Γ.waves r).strength|) :
    eVariationOn (initPiecewiseConst uLeft Γ) Set.univ = ENNReal.ofReal Γ.variation := by
  rcases Nat.eq_zero_or_pos Γ.count with hc0 | hcpos
  · have heq : initPiecewiseConst uLeft Γ = fun _ ↦ uLeft := funext fun y ↦ by
      rw [initPiecewiseConst_def, piecewiseStepSum_def]
      simp [Finset.univ_eq_empty_iff.mpr ⟨fun i ↦ Fin.elim0 (hc0 ▸ i)⟩]
    rw [heq, eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl),
      WaveSequence.variation_def]
    simp [Finset.univ_eq_empty_iff.mpr ⟨fun i ↦ Fin.elim0 (hc0 ▸ i)⟩]
  · let uLevel : Fin (Γ.count + 1) → EuclideanSpace ℝ (Fin N) := fun i ↦
      if hi : i.val = 0 then uLeft else (Γ.waves ⟨i.val - 1, by omega⟩).rightLevel
    have hstep : ∀ j : Fin Γ.count,
        uLevel j.succ - uLevel j.castSucc = (Γ.waves j).rightLevel - (Γ.waves j).leftLevel := by
      intro j
      have hR : uLevel j.succ = (Γ.waves j).rightLevel := by simp [uLevel]
      have hL : uLevel j.castSucc = (Γ.waves j).leftLevel := by
        by_cases hj0 : j.val = 0
        · simp only [uLevel, Fin.val_castSucc, hj0, ↓reduceDIte]
          obtain rfl : j = ⟨0, hcpos⟩ := Fin.ext hj0; exact (hhead hcpos).symm
        · simp only [uLevel, Fin.val_castSucc, hj0, ↓reduceDIte]
          have hj_lt : j.val - 1 < Γ.count := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
          have hj_succ : (j.val - 1) + 1 < Γ.count := by have := j.isLt; omega
          have h1 := hadj ⟨j.val - 1, hj_lt⟩ hj_succ
          rwa [show (⟨(j.val - 1) + 1, hj_succ⟩ : Fin Γ.count) = j from
            Fin.ext (by dsimp; omega)] at h1
      rw [hR, hL]
    have hpc : initPiecewiseConst uLeft Γ =
        piecewiseFromLevels uLevel (fun r ↦ (Γ.waves r).pos 0) := funext fun y ↦ by
      rw [initPiecewiseConst_def, piecewiseStepSum_def, piecewiseFromLevels_def]
      rw [show uLevel 0 = uLeft by simp [uLevel]]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hstep j]
    rw [hpc, eVariationOn_piecewiseFromLevels uLevel hpos, WaveSequence.variation_def,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hstep j, ← ofReal_norm, harc j]

/-- Upper state-jump bound `‖uR - uL‖ ≤ C * ∑ k, |ζ k|` derived from `IsGRPSolution` via
`grpChain` telescoping, simple-wave eigenvector bounds, and zero-width elementary curve bounds. -/
theorem norm_sub_le_of_isGRPSolution {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    {uL uR : EuclideanSpace ℝ (Fin N)} {w ζ : Fin N → ℝ}
    (hw_nonneg : ∀ k : Fin N, 0 ≤ w k) (hsol : IsGRPSolution W uL uR w ζ) {C : ℝ}
    (hMr : ∀ k : Fin N, 0 < w k → ∀ s ∈ uIcc 0 (ζ k),
      ‖L.eigenvec k (W.simpleCurve k (grpChain W w uL ζ k.castSucc) s)‖ ≤ C)
    (helem : ∀ k : Fin N, w k = 0 →
      ‖W.elemCurve k (grpChain W w uL ζ k.castSucc) (ζ k) -
        grpChain W w uL ζ k.castSucc‖ ≤ C * |ζ k|) :
    ‖uR - uL‖ ≤ C * ∑ k : Fin N, |ζ k| := by
  have htel : uR - uL =
      ∑ k : Fin N, (grpChain W w uL ζ k.succ - grpChain W w uL ζ k.castSucc) := by
    rw [← hsol.2.2, grpChain_last_eq_add_sum, add_sub_cancel_left]
  rw [htel, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [grpChain_succ, grpBranch_def]
  split_ifs with hwk
  · exact helem k hwk
  · have hwk_pos : 0 < w k := lt_of_le_of_ne (hw_nonneg k) (Ne.symm hwk)
    have hu_k := grpChain_mem_domain W w hsol.1 hsol.2.1 k.castSucc
    have hζ_k : ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc) := by
      simpa [grpBranchMem_def, grpBranchDomain_def, hwk] using hsol.2.1 k
    simpa [W.simpleCurve_zero k _ hu_k, sub_zero] using
      norm_simpleCurve_sub_simpleCurve_le W hu_k hζ_k (hMr k hwk_pos)
        left_mem_uIcc right_mem_uIcc

private lemma initFamilyFronts_variation_eq {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hpure : L.HasPureFieldTypes) (uL : EuclideanSpace ℝ (Fin N)) (x₀ : ℝ) {w ζ : Fin N → ℝ}
    (hw_adm : IsAdmissibleGRPWidths L w) (M : Fin N → ℕ)
    (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (s : ∀ k : Fin N, Fin (M k) → ℝ)
    (hsplit : ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ k →
      (∑ r : Fin (M k), subStrength k r = ζ k) ∧ ∀ r : Fin (M k), 0 < subStrength k r)
    (k : Fin N) :
    ((initFamilyFronts W uL x₀ w ζ M subStrength s k).map fun γ ↦ |γ.strength|).sum = |ζ k| := by
  classical
  dsimp only [initFamilyFronts]
  by_cases hζ0 : ζ k = 0
  · simp [hζ0]
  · simp only [hζ0, ↓reduceIte]
    by_cases hwk : w k = 0
    · simp only [hwk, ↓reduceIte]
      by_cases hrar : L.IsGenuinelyNonlinear k ∧ 0 < ζ k
      · simp only [hrar, and_self, ↓reduceIte, List.map_ofFn, List.sum_ofFn, Function.comp_def]
        obtain ⟨hsum, hpos⟩ := hsplit k hrar.1 hrar.2
        rw [Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hpos i), hsum, abs_of_pos hrar.2]
      · simp [hrar]
    · simp only [hwk, ↓reduceIte]
      have hgnl : L.IsGenuinelyNonlinear k :=
        (hpure k).resolve_right fun hld ↦ hwk (hw_adm.2 k hld)
      by_cases hpos : 0 < ζ k
      · simp only [hpos, ↓reduceIte, List.map_ofFn, List.sum_ofFn, Function.comp_def]
        obtain ⟨hsum, hsub_pos⟩ := hsplit k hgnl hpos
        rw [Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hsub_pos i), hsum, abs_of_pos hpos]
      · simp [hpos]

private lemma initWaveSeq_variation_eq {N m : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hpure : L.HasPureFieldTypes) (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) (x : Fin (m + 1) → ℝ)
    {w : Fin m → Fin N → ℝ} (hw_adm : ∀ j : Fin m, IsAdmissibleGRPWidths L (w j))
    (shift : Fin m → ℝ) {ζ : Fin m → Fin N → ℝ}
    {MInt : Fin m → Fin N → ℕ} {subInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ}
    (sInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ)
    {ζPt : Fin (m + 1) → Fin N → ℝ}
    {MPt : Fin (m + 1) → Fin N → ℕ} {subPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ}
    (sPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ)
    (hsplitInt : ∀ j : Fin m, ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ j k →
      (∑ r : Fin (MInt j k), subInt j k r = ζ j k) ∧ ∀ r : Fin (MInt j k), 0 < subInt j k r)
    (hsplitPt : ∀ i : Fin (m + 1), ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζPt i k →
      (∑ r : Fin (MPt i k), subPt i k r = ζPt i k) ∧ ∀ r : Fin (MPt i k), 0 < subPt i k r) :
    (initWaveSeq W u₀ x w shift ζ MInt subInt sInt ζPt MPt subPt sPt).variation =
      (∑ j : Fin m, ∑ k : Fin N, |ζ j k|) + ∑ i : Fin (m + 1), ∑ k : Fin N, |ζPt i k| := by
  have hlist_sum : ∀ l : List (WaveFront N),
      (∑ i : Fin l.length, |l[i].strength|) = (l.map fun γ ↦ |γ.strength|).sum := by
    intro l; induction l with
    | nil => simp
    | cons γ tl ih =>
      change (∑ i : Fin (tl.length + 1), |(γ :: tl)[i].strength|) = _
      rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]; rfl
  rw [WaveSequence.variation_def, initWaveSeq_eq_local, hlist_sum, List.map_append,
    List.sum_append]
  simp only [List.map_flatten, List.sum_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    List.map_append, List.sum_append]
  rw [Finset.sum_congr rfl fun k _ ↦ initFamilyFronts_variation_eq W hpure _ _
    (isAdmissibleGRPWidths_zero L) _ _ _ (hsplitPt 0) k]
  have hmid : ∀ j : Fin m,
      (∑ k : Fin N, ((initFamilyFronts W (if j.castSucc.val = m then u₀ (x (Fin.last m))
          else Function.rightLim u₀ (x j.castSucc))
        (shift j) (w j) (ζ j) (MInt j) (subInt j) (sInt j) k).map fun γ ↦ |γ.strength|).sum) +
      (∑ k : Fin N, ((initFamilyFronts W (if j.succ.val = 0 then u₀ (x 0)
          else Function.leftLim u₀ (x j.succ))
        (x j.succ) 0 (ζPt j.succ) (MPt j.succ) (subPt j.succ) (sPt j.succ) k).map
          fun γ ↦ |γ.strength|).sum) =
      (∑ k : Fin N, |ζ j k|) + ∑ k : Fin N, |ζPt j.succ k| := fun j ↦
    congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ ↦ initFamilyFronts_variation_eq W hpure _ _ (hw_adm j) _ _ _
        (hsplitInt j) k)
      (Finset.sum_congr rfl fun k _ ↦ initFamilyFronts_variation_eq W hpure _ _
        (isAdmissibleGRPWidths_zero L) _ _ _ (hsplitPt j.succ) k)
  rw [Finset.sum_congr rfl fun j _ ↦ hmid j, Finset.sum_add_distrib,
    Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ ∑ k : Fin N, |ζPt i k|)]; ring

private lemma bv_partition_sum_le_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u₀ : ℝ → E} {a b : ℝ} (hbv : BoundedVariationOn u₀ (Icc a b))
    {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ} (hx : StrictMono x) (hxa : x 0 = a)
    (hxb : x (Fin.last m) = b) (hmid : ∀ z ∈ Ioo a b, u₀ z = bvMidpoint u₀ z) :
    (∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖) +
      ∑ j : Fin (m - 1),
        ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
          Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖ ≤
      (eVariationOn u₀ (Ioo a b)).toReal := by
  have hsum_enorm :
      (∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖ₑ) +
      ∑ j : Fin (m - 1),
        ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
          Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖ₑ ≤ eVariationOn u₀ (Ioo a b) := by
    rw [eVariationOn_Ioo_partition_sum hbv hm x hx hxa hxb hmid]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
    exact norm_leftLim_sub_rightLim_le_eVariationOn_Ioo hbv
      (hxa ▸ hx.monotone (Fin.zero_le _)) (hx j.castSucc_lt_succ)
      (hxb ▸ hx.monotone (Fin.le_last _))
  have hreal := ENNReal.toReal_mono (hbv.mono Ioo_subset_Icc_self) hsum_enorm
  rw [ENNReal.toReal_add (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne,
    ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top),
    ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top)] at hreal
  simpa only [toReal_eNorm] using hreal

/-- Two-sided total-variation equivalence between midpoint-normalized BV initial data $u_0$ and
`initWaveSeq`, deriving the lower partition variation bound, wave-sequence variation identity, and
upper gRP chord bounds directly from `IsGRPSolution` and `eVariationOn_Ioo_partition_sum`, and
absorbing the partition remainder $\eta$ into the exact bound
$\|u_0\|_{BV([a,b])} \le 2 C\,\mathcal{V}(\Gamma^{0+})$ whenever
$\eta \le \frac{1}{2}\|u_0\|_{BV([a,b])}$. -/
theorem initWaveSeq_variation_equiv {N m : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (hpure : L.HasPureFieldTypes)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) {a b η : ℝ} (hab : a < b)
    (hbv : BoundedVariationOn u₀ (Icc a b)) (hmid : ∀ z ∈ Ioo a b, u₀ z = bvMidpoint u₀ z)
    {x : Fin (m + 1) → ℝ} (hm : 1 ≤ m) (hx : StrictMono x) (hxa : x 0 = a)
    (hxb : x (Fin.last m) = b)
    (hBV0_hi : (eVariationOn u₀ (Icc a b)).toReal -
      (‖Function.rightLim u₀ a - u₀ a‖ + ‖u₀ b - Function.leftLim u₀ b‖ +
        (∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖) +
        ∑ j : Fin (m - 1),
          ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
            Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖) ≤ η)
    {w : Fin m → Fin N → ℝ} (hw_adm : ∀ j : Fin m, IsAdmissibleGRPWidths L (w j))
    (shift : Fin m → ℝ) {ζ : Fin m → Fin N → ℝ}
    {MInt : Fin m → Fin N → ℕ} {subInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ}
    (sInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ)
    {ζPt : Fin (m + 1) → Fin N → ℝ}
    {MPt : Fin (m + 1) → Fin N → ℕ} {subPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ}
    (sPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ)
    (hsolInt : ∀ j : Fin m, IsGRPSolution W (Function.rightLim u₀ (x j.castSucc))
      (Function.leftLim u₀ (x j.succ)) (w j) (ζ j))
    (hsolPt : ∀ i : Fin (m + 1), IsGRPSolution W
      (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))
      (if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)) 0 (ζPt i))
    (hsplitInt : ∀ j : Fin m, ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ j k →
      (∑ r : Fin (MInt j k), subInt j k r = ζ j k) ∧ ∀ r : Fin (MInt j k), 0 < subInt j k r)
    (hsplitPt : ∀ i : Fin (m + 1), ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζPt i k →
      (∑ r : Fin (MPt i k), subPt i k r = ζPt i k) ∧ ∀ r : Fin (MPt i k), 0 < subPt i k r)
    {C : ℝ}
    (hMr_int : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → ∀ s ∈ uIcc 0 (ζ j k),
      ‖L.eigenvec k (W.simpleCurve k (grpChain W (w j)
        (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc) s)‖ ≤ C)
    (helem_int : ∀ j : Fin m, ∀ k : Fin N, w j k = 0 →
      ‖W.elemCurve k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc)
          (ζ j k) -
        grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc‖ ≤ C * |ζ j k|)
    (helem_pt : ∀ i : Fin (m + 1), ∀ k : Fin N,
      ‖W.elemCurve k (grpChain W 0
          (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i)) (ζPt i) k.castSucc)
          (ζPt i k) -
        grpChain W 0 (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))
          (ζPt i) k.castSucc‖ ≤ C * |ζPt i k|)
    (hcoerc_int : ∀ j : Fin m, C⁻¹ * ∑ k : Fin N, |ζ j k| ≤
      ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖)
    (hcoerc_pt : ∀ i : Fin (m + 1), C⁻¹ * ∑ k : Fin N, |ζPt i k| ≤
      ‖(if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)) -
        (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))‖) :
    let Γ := initWaveSeq W u₀ x w shift ζ MInt subInt sInt ζPt MPt subPt sPt
    C⁻¹ * Γ.variation ≤ (eVariationOn u₀ (Icc a b)).toReal ∧
    (eVariationOn u₀ (Icc a b)).toReal ≤ C * Γ.variation + η ∧
    (η ≤ (eVariationOn u₀ (Icc a b)).toReal / 2 →
      (eVariationOn u₀ (Icc a b)).toReal ≤ 2 * C * Γ.variation) := by
  intro Γ
  have hbv_Ioo : BoundedVariationOn u₀ (Ioo a b) := hbv.mono Ioo_subset_Icc_self
  have hIcc_eq : (eVariationOn u₀ (Icc a b)).toReal =
      ‖Function.rightLim u₀ a - u₀ a‖ + ‖u₀ b - Function.leftLim u₀ b‖ +
        (eVariationOn u₀ (Ioo a b)).toReal := by
    have heq := congrArg ENNReal.toReal (eVariationOn_Icc_eq_Ioo_add_endpoints hab hbv)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, hbv_Ioo⟩) eNorm_ne_top,
      ENNReal.toReal_add eNorm_ne_top hbv_Ioo, toReal_eNorm, toReal_eNorm] at heq; linarith
  have hBV0_lo := bv_partition_sum_le_Ioo hbv hm hx hxa hxb hmid
  have hm_ne : m ≠ 0 := by omega
  have hPt_sum : (∑ i : Fin (m + 1),
      ‖(if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)) -
        (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))‖) =
      ‖Function.rightLim u₀ a - u₀ a‖ + ‖u₀ b - Function.leftLim u₀ b‖ +
        ∑ j : Fin (m - 1),
          ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
            Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖ := by
    let g : Fin (m + 1) → ℝ := fun i ↦
      ‖(if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)) -
        (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))‖
    have hsplitL : ∑ j : Fin m, g j.succ =
        (∑ j : Fin (m - 1), g ⟨j.val + 1, by omega⟩) + g (Fin.last m) := by
      obtain ⟨m1, rfl⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by omega⟩
      rw [Fin.sum_univ_castSucc]; rfl
    rw [Fin.sum_univ_succ g, hsplitL, show g 0 = ‖Function.rightLim u₀ a - u₀ a‖ by
        simp [g, hm_ne.symm, hxa],
      show g (Fin.last m) = ‖u₀ b - Function.leftLim u₀ b‖ by simp [g, hm_ne, hxb]]
    simp_rw [show ∀ j : Fin (m - 1), g ⟨j.val + 1, by omega⟩ =
      ‖Function.rightLim u₀ (x ⟨j.val + 1, by omega⟩) -
        Function.leftLim u₀ (x ⟨j.val + 1, by omega⟩)‖ from
      fun j ↦ by simp [g, show j.val + 1 ≠ m by omega]]; ring
  have hΓ_var := initWaveSeq_variation_eq W hpure u₀ x hw_adm shift sInt sPt hsplitInt hsplitPt
  have hlo : C⁻¹ * Γ.variation ≤
      (∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖) +
      (∑ i : Fin (m + 1),
        ‖(if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)) -
          (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))‖) := by
    rw [hΓ_var, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun j _ ↦ hcoerc_int j)
      (Finset.sum_le_sum fun i _ ↦ hcoerc_pt i)
  have hhi : (∑ j : Fin m, ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖) +
      (∑ i : Fin (m + 1),
        ‖(if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)) -
          (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))‖) ≤ C * Γ.variation := by
    rw [hΓ_var, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add
      (Finset.sum_le_sum fun j _ ↦
        norm_sub_le_of_isGRPSolution W (hw_adm j).1 (hsolInt j) (hMr_int j) (helem_int j))
      (Finset.sum_le_sum fun i _ ↦ norm_sub_le_of_isGRPSolution W (fun _ ↦ le_rfl) (hsolPt i)
        (fun _ h ↦ absurd h (lt_irrefl 0)) (fun k _ ↦ helem_pt i k))
  rw [hPt_sum] at hlo hhi
  exact ⟨hlo.trans (by linarith), by linarith, fun hη ↦ by linarith⟩

end VariationEquivalence

/-! ### 2. Sharp $L^1$ Approximation Bounds -/

section SharpL1Bounds

private lemma boundedVariationOn_const_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) : BoundedVariationOn (fun _ : ℝ ↦ c) Set.univ := by
  have h := boundedVariationOn_piecewiseStepSum c (fun _ : Fin 0 ↦ 0) (fun _ : Fin 0 ↦ 0)
  rwa [show piecewiseStepSum c (fun _ : Fin 0 ↦ 0) (fun _ : Fin 0 ↦ 0) = fun _ : ℝ ↦ c from
    funext fun x ↦ by simp [piecewiseStepSum_def]] at h

private lemma boundedVariationOn_shift_univ {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : BoundedVariationOn f Set.univ) (c : ℝ) :
    BoundedVariationOn (fun x : ℝ ↦ f (x - c)) Set.univ := by
  have himg : (fun x : ℝ ↦ x - c) '' Set.univ = Set.univ := by
    ext y; exact ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨y + c, mem_univ _, by ring⟩⟩
  have h := eVariationOn.comp_eq_of_monotoneOn (t := Set.univ) f (fun x : ℝ ↦ x - c)
    (fun _ _ _ _ hle ↦ sub_le_sub_right hle _)
  rw [himg] at h
  rw [BoundedVariationOn, show (fun x : ℝ ↦ f (x - c)) = f ∘ (fun x : ℝ ↦ x - c) from rfl, h]
  exact hf

/-- Bounded variation of `grpInitial` on `ℝ` when widths are admissible (`0 ≤ w k` and `w k = 0` on
linearly degenerate fields) and GNL simple waves lie in a region where right eigenvectors are
uniformly bounded. -/
theorem boundedVariationOn_grpInitial {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hpure : L.HasPureFieldTypes) {w : Fin N → ℝ} (hw_adm : IsAdmissibleGRPWidths L w)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζ : Fin N → ℝ}
    (hζ : ∀ k : Fin N, grpBranchMem W w k (grpChain W w uL ζ k.castSucc) (ζ k))
    {Mr : ℝ} (hMr0 : 0 ≤ Mr)
    (hMr : ∀ k : Fin N, 0 < w k → ∀ z ∈ uIcc 0 (ζ k),
      ‖L.eigenvec k (W.simpleCurve k (grpChain W w uL ζ k.castSucc) z)‖ ≤ Mr) :
    BoundedVariationOn (grpInitial W w uL ζ) Set.univ := by
  let uChain := grpChain W w uL ζ
  let term : Fin N → ℝ → EuclideanSpace ℝ (Fin N) := fun k x ↦
    if w k = 0 then heavisideMidpoint (x - grpCumWidth w k) • (uChain k.succ - uChain k.castSucc)
    else centeredWaveInitial W k (uChain k.castSucc) (ζ k) (w k) (x - grpCumWidth w k) -
      uChain k.castSucc
  have hterm_bv : ∀ k : Fin N, BoundedVariationOn (term k) Set.univ := fun k ↦ by
    dsimp only [term]; split_ifs with hwk
    · have hbv := boundedVariationOn_piecewiseStepSum (0 : EuclideanSpace ℝ (Fin N))
        (fun _ : Fin 1 ↦ grpCumWidth w k) (fun _ : Fin 1 ↦ uChain k.succ - uChain k.castSucc)
      rwa [show (fun x ↦ heavisideMidpoint (x - grpCumWidth w k) •
          (uChain k.succ - uChain k.castSucc)) =
          piecewiseStepSum (0 : EuclideanSpace ℝ (Fin N)) (fun _ : Fin 1 ↦ grpCumWidth w k)
            (fun _ : Fin 1 ↦ uChain k.succ - uChain k.castSucc) from
        funext fun x ↦ by simp [piecewiseStepSum_def]]
    · have hwk_pos : 0 < w k := lt_of_le_of_ne (hw_adm.1 k) (Ne.symm hwk)
      have hgnl := (hpure k).resolve_right fun hld ↦ hwk (hw_adm.2 k hld)
      have hu_k := grpChain_mem_domain W w huL hζ k.castSucc
      have hζ_k : ζ k ∈ W.simpleDomain k (uChain k.castSucc) := by
        simpa [grpBranchMem_def, grpBranchDomain_def, hwk] using hζ k
      have hbv_cw : BoundedVariationOn
          (centeredWaveInitial W k (uChain k.castSucc) (ζ k) (w k)) Set.univ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (eVariationOn_centeredWaveInitial_le W hgnl hu_k hζ_k hwk_pos hMr0 (hMr k hwk_pos))
      exact (boundedVariationOn_shift_univ hbv_cw (grpCumWidth w k)).sub
        (boundedVariationOn_const_univ (uChain k.castSucc))
  have hsum_bv : ∀ s : Finset (Fin N),
      BoundedVariationOn (fun x ↦ ∑ k ∈ s, term k x) Set.univ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact boundedVariationOn_const_univ 0
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm_bv a).add ih
  rw [show grpInitial W w uL ζ = fun x ↦ uL + ∑ k : Fin N, term k x from
    funext fun x ↦ grpInitial_def W w uL ζ x]
  exact (boundedVariationOn_const_univ uL).add (hsum_bv Finset.univ)

/-- Integrability of `initPiecewiseCont` on `[a, b]`, derived directly from
`boundedVariationOn_grpInitial` on each open partition subinterval `(x_j, x_{j+1})`. -/
theorem integrableOn_initPiecewiseCont {N m : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hpure : L.HasPureFieldTypes) (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) {a b : ℝ}
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x) (hxa : x 0 = a) (hxb : x (Fin.last m) = b)
    {w : Fin m → Fin N → ℝ} (hw_adm : ∀ j : Fin m, IsAdmissibleGRPWidths L (w j))
    (shift : Fin m → ℝ) {ζ : Fin m → Fin N → ℝ}
    (hsol : ∀ j : Fin m, IsGRPSolution W (Function.rightLim u₀ (x j.castSucc))
      (Function.leftLim u₀ (x j.succ)) (w j) (ζ j))
    {Mr : ℝ} (hMr0 : 0 ≤ Mr)
    (hMr : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → ∀ z ∈ uIcc 0 (ζ j k),
      ‖L.eigenvec k (W.simpleCurve k (grpChain W (w j)
        (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc) z)‖ ≤ Mr) :
    IntegrableOn (initPiecewiseCont W u₀ x w shift ζ) (Icc a b) := by
  have hint_sub : ∀ j : Fin m,
      IntegrableOn (initPiecewiseCont W u₀ x w shift ζ) (Ioo (x j.castSucc) (x j.succ)) := by
    intro j
    have hbv_shift : BoundedVariationOn
        (fun y ↦ grpInitial W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) (y - shift j))
        (Icc (x j.castSucc) (x j.succ)) :=
      (boundedVariationOn_shift_univ
        (boundedVariationOn_grpInitial W hpure (hw_adm j) (hsol j).1 (hsol j).2.1 hMr0 (hMr j))
        (shift j)).mono (subset_univ _)
    exact ((integrableOn_Icc_of_boundedVariationOn (hx j.castSucc_lt_succ).le
      hbv_shift).mono_set Ioo_subset_Icc_self).congr_fun
        (fun y hy ↦ (initPiecewiseCont_on_Ioo W u₀ hx w shift ζ hy).symm) measurableSet_Ioo
  have hint_union : IntegrableOn (initPiecewiseCont W u₀ x w shift ζ)
      (⋃ j ∈ (Finset.univ : Finset (Fin m)), Ioo (x j.castSucc) (x j.succ)) :=
    integrableOn_finset_iUnion.mpr fun j _ ↦ hint_sub j
  refine hint_union.congr_set_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr ((Set.finite_range x).measure_zero _)] with y hy_notP
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
  exact ⟨fun hy_Icc ↦ partition_Ioo_mem_of_notMem_range hxa hxb hy_Icc hy_notP,
    fun ⟨j, hj⟩ ↦ ⟨(hxa ▸ hx.monotone (Fin.zero_le j.castSucc)).trans hj.1.le,
      hj.2.le.trans (hxb ▸ hx.monotone (Fin.le_last j.succ))⟩⟩

private lemma centeredWaveInitial_eq_simpleCurve_exists {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζR : ℝ}
    (hζR : ζR ∈ W.simpleDomain k uL) {w : ℝ} (hw : 0 < w) (y : ℝ) :
    ∃ τ ∈ uIcc 0 ζR, centeredWaveInitial W k uL ζR w y = W.simpleCurve k uL τ := by
  by_cases hζ0 : ζR = 0
  · subst hζ0
    exact ⟨0, left_mem_uIcc, by rw [centeredWaveInitial_def, W.simpleCurve_zero k uL huL]; simp⟩
  · by_cases hy0 : y ≤ 0
    · exact ⟨0, left_mem_uIcc,
        by rw [centeredWaveInitial_def, W.simpleCurve_zero k uL huL]; simp [hζ0, hy0]⟩
    · by_cases hyw : w ≤ y
      · exact ⟨ζR, right_mem_uIcc, by rw [centeredWaveInitial_def]; simp [hζ0, hy0, hyw]⟩
      · obtain ⟨τ, hτ_mem, hτ_eq⟩ := (bijOn_charFocusMap W hgnl huL hζR hζ0 hw).surjOn
          ⟨(not_le.mp hy0).le, (not_le.mp hyw).le⟩
        exact ⟨τ, hτ_mem, hτ_eq ▸ centeredWaveInitial_charFocusMap W hgnl huL hζR hζ0 hw hτ_mem⟩

/-- Pointwise state-deviation bound `‖grpInitial W w uL ζ y - uL‖ ≤ Mr * ∑ k, |ζ k|` derived
from `IsGRPSolution`, simple-wave eigenvector bounds, and zero-width elementary curve bounds. -/
theorem norm_grpInitial_sub_le {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hpure : L.HasPureFieldTypes) {w : Fin N → ℝ} (hw_adm : IsAdmissibleGRPWidths L w)
    {uL uR : EuclideanSpace ℝ (Fin N)} {ζ : Fin N → ℝ} (hsol : IsGRPSolution W uL uR w ζ)
    {Mr : ℝ} (hMr0 : 0 ≤ Mr)
    (hMr : ∀ k : Fin N, 0 < w k → ∀ z ∈ uIcc 0 (ζ k),
      ‖L.eigenvec k (W.simpleCurve k (grpChain W w uL ζ k.castSucc) z)‖ ≤ Mr)
    (helem : ∀ k : Fin N, w k = 0 →
      ‖W.elemCurve k (grpChain W w uL ζ k.castSucc) (ζ k) -
        grpChain W w uL ζ k.castSucc‖ ≤ Mr * |ζ k|) (y : ℝ) :
    ‖grpInitial W w uL ζ y - uL‖ ≤ Mr * ∑ k : Fin N, |ζ k| := by
  rw [grpInitial_def, add_sub_cancel_left, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  split_ifs with hwk
  · rw [norm_smul, Real.norm_eq_abs, grpChain_succ, grpBranch_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hwk h]
    exact ((mul_le_mul_of_nonneg_right (abs_heavisideMidpoint_le_one _) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (helem k hwk)
  · have hwk_pos : 0 < w k := lt_of_le_of_ne (hw_adm.1 k) (Ne.symm hwk)
    have hgnl := (hpure k).resolve_right fun hld ↦ hwk (hw_adm.2 k hld)
    have hu_k := grpChain_mem_domain W w hsol.1 hsol.2.1 k.castSucc
    have hζ_k : ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc) := by
      simpa [grpBranchMem_def, grpBranchDomain_def, hwk] using hsol.2.1 k
    obtain ⟨τ, hτ_mem, hcw⟩ := centeredWaveInitial_eq_simpleCurve_exists W hgnl hu_k hζ_k hwk_pos
      (y - grpCumWidth w k)
    rw [hcw]
    have hlip := norm_simpleCurve_sub_simpleCurve_le W hu_k hζ_k (hMr k hwk_pos)
      left_mem_uIcc hτ_mem
    rw [W.simpleCurve_zero k _ hu_k, sub_zero] at hlip
    have hτ_abs : |τ| ≤ |ζ k| := by
      rcases le_total 0 (ζ k) with h0 | h0
      · rw [uIcc_of_le h0] at hτ_mem; rw [abs_of_nonneg hτ_mem.1, abs_of_nonneg h0]; exact hτ_mem.2
      · rw [uIcc_of_ge h0] at hτ_mem; rw [abs_of_nonpos hτ_mem.2,
        abs_of_nonpos h0]; linarith [hτ_mem.1]
    exact hlip.trans (mul_le_mul_of_nonneg_left hτ_abs hMr0)

/-- Pointwise oscillation and sharp $L^1$ approximation bound
`∫_{Icc a b} ‖u₀ - û⁰‖ ≤ (1 + Mr / c_lo) (b - a) η` for the piecewise-continuous gRP interpolant
`initPiecewiseCont` on a small-oscillation BV partition, deriving both integrability of `û⁰` and
the pointwise gRP deviation bound directly from `IsGRPSolution`. -/
theorem initPiecewiseCont_L1_sub_le {N m : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hpure : L.HasPureFieldTypes) (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) {a b η : ℝ} (hab : a < b)
    (hbv : BoundedVariationOn u₀ (Icc a b))
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x) (hxa : x 0 = a) (hxb : x (Fin.last m) = b)
    (hosc : ∀ j : Fin m, eVariationOn u₀ (Ioo (x j.castSucc) (x j.succ)) ≤ ENNReal.ofReal η)
    (hη : 0 ≤ η)
    {w : Fin m → Fin N → ℝ} (hw_adm : ∀ j : Fin m, IsAdmissibleGRPWidths L (w j))
    (shift : Fin m → ℝ) {ζ : Fin m → Fin N → ℝ}
    (hsol : ∀ j : Fin m, IsGRPSolution W (Function.rightLim u₀ (x j.castSucc))
      (Function.leftLim u₀ (x j.succ)) (w j) (ζ j))
    {Mr c_lo : ℝ} (hMr0 : 0 ≤ Mr) (hc_lo : 0 < c_lo)
    (hMr : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → ∀ z ∈ uIcc 0 (ζ j k),
      ‖L.eigenvec k (W.simpleCurve k (grpChain W (w j)
        (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc) z)‖ ≤ Mr)
    (helem : ∀ j : Fin m, ∀ k : Fin N, w j k = 0 →
      ‖W.elemCurve k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc)
          (ζ j k) -
        grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc‖ ≤ Mr * |ζ j k|)
    (hcoerc : ∀ j : Fin m, c_lo * ∑ k : Fin N, |ζ j k| ≤
      ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖) :
    IntegrableOn (initPiecewiseCont W u₀ x w shift ζ) (Icc a b) ∧
    (∀ j : Fin m, ∀ y ∈ Ioo (x j.castSucc) (x j.succ),
      ‖u₀ y - initPiecewiseCont W u₀ x w shift ζ y‖ ≤ (1 + Mr / c_lo) * η) ∧
    ∫ y in Icc a b, ‖u₀ y - initPiecewiseCont W u₀ x w shift ζ y‖ ≤
      (1 + Mr / c_lo) * (b - a) * η := by
  have hint_uHat := integrableOn_initPiecewiseCont W hpure u₀ hx hxa hxb hw_adm shift hsol hMr0 hMr
  have hpt : ∀ j : Fin m, ∀ y ∈ Ioo (x j.castSucc) (x j.succ),
      ‖u₀ y - initPiecewiseCont W u₀ x w shift ζ y‖ ≤ (1 + Mr / c_lo) * η := by
    intro j y hy
    rw [initPiecewiseCont_on_Ioo W u₀ hx w shift ζ hy]
    have hx_lo : a ≤ x j.castSucc := hxa ▸ hx.monotone (Fin.zero_le _)
    have hx_hi : x j.succ ≤ b := hxb ▸ hx.monotone (Fin.le_last _)
    have hy_bd : ‖u₀ y - Function.rightLim u₀ (x j.castSucc)‖ ≤ η := by
      have hfin := (norm_sub_rightLim_le_eVariationOn_Ioo hbv hx_lo hx_hi hy).trans (hosc j)
      rw [← ofReal_norm] at hfin; exact (ENNReal.ofReal_le_ofReal_iff hη).mp hfin
    have hjump_bd :
        ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖ ≤ η := by
      have hfin := (norm_leftLim_sub_rightLim_le_eVariationOn_Ioo hbv hx_lo
        (hx j.castSucc_lt_succ) hx_hi).trans (hosc j)
      rw [← ofReal_norm] at hfin; exact (ENNReal.ofReal_le_ofReal_iff hη).mp hfin
    have hgrp_bd : ‖grpInitial W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) (y - shift j) -
          Function.rightLim u₀ (x j.castSucc)‖ ≤ (Mr / c_lo) * η := by
      have h1 := norm_grpInitial_sub_le W hpure (hw_adm j) (hsol j) hMr0 (hMr j) (helem j)
        (y - shift j)
      have h2 : ∑ k : Fin N, |ζ j k| ≤ η / c_lo := (le_div_iff₀ hc_lo).mpr (by linarith [hcoerc j])
      calc _ ≤ Mr * ∑ k : Fin N, |ζ j k| := h1
        _ ≤ Mr * (η / c_lo) := mul_le_mul_of_nonneg_left h2 hMr0
        _ = (Mr / c_lo) * η := by ring
    have h1 := norm_sub_le (u₀ y - Function.rightLim u₀ (x j.castSucc))
      (grpInitial W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) (y - shift j) -
        Function.rightLim u₀ (x j.castSucc))
    have hsub_eq : (u₀ y - Function.rightLim u₀ (x j.castSucc)) -
        (grpInitial W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) (y - shift j) -
          Function.rightLim u₀ (x j.castSucc)) =
        u₀ y - grpInitial W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) (y - shift j) := by
      module
    rw [hsub_eq] at h1; linarith
  have hint_diff : IntegrableOn (fun y ↦ ‖u₀ y - initPiecewiseCont W u₀ x w shift ζ y‖) (Icc a b) :=
    ((integrableOn_Icc_of_boundedVariationOn hab.le hbv).sub hint_uHat).norm
  have hae : ∀ᵐ y ∂(volume.restrict (Icc a b)),
      ‖u₀ y - initPiecewiseCont W u₀ x w shift ζ y‖ ≤ (1 + Mr / c_lo) * η := by
    filter_upwards [(ae_restrict_mem measurableSet_Icc).and
      (ae_restrict_of_ae (compl_mem_ae_iff.mpr ((Set.finite_range x).measure_zero _)))] with
      y ⟨hy_Icc, hy_notP⟩
    obtain ⟨j, hj⟩ := partition_Ioo_mem_of_notMem_range hxa hxb hy_Icc hy_notP
    exact hpt j y hj
  refine ⟨hint_uHat, hpt, ?_⟩
  calc ∫ y in Icc a b, ‖u₀ y - initPiecewiseCont W u₀ x w shift ζ y‖
      ≤ ∫ _ in Icc a b, (1 + Mr / c_lo) * η :=
        setIntegral_mono_ae_restrict hint_diff (integrableOn_const (hs :=
          measure_Icc_lt_top.ne)) hae
    _ = (volume.real (Icc a b)) • ((1 + Mr / c_lo) * η) := setIntegral_const _
    _ = (1 + Mr / c_lo) * (b - a) * η := by
        rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
          smul_eq_mul]; ring

/-! ### 3. Discretization Error Between `initPiecewiseCont` and `initPiecewiseConst` -/

private noncomputable def listStepSum {N : ℕ} (l : List (WaveFront N)) (y : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  (l.map fun γ ↦ heavisideMidpoint (y - γ.pos 0) • (γ.rightLevel - γ.leftLevel)).sum

private lemma listStepSum_append {N : ℕ} (l₁ l₂ : List (WaveFront N)) (y : ℝ) :
    listStepSum (l₁ ++ l₂) y = listStepSum l₁ y + listStepSum l₂ y := by
  simp [listStepSum, List.map_append, List.sum_append]

private lemma listStepSum_flatten_ofFn {N n : ℕ} (f : Fin n → List (WaveFront N)) (y : ℝ) :
    listStepSum (List.ofFn f).flatten y = ∑ i : Fin n, listStepSum (f i) y := by
  simp [listStepSum, List.map_flatten, List.sum_flatten, List.map_ofFn, Function.comp_def,
    List.sum_ofFn]

private lemma initPiecewiseConst_eq_add_listStepSum {N : ℕ} (uLeft : EuclideanSpace ℝ (Fin N))
    (l : List (WaveFront N)) (y : ℝ) :
    initPiecewiseConst uLeft ⟨l.length, fun r ↦ l[r]⟩ y = uLeft + listStepSum l y := by
  rw [initPiecewiseConst_def, piecewiseStepSum_def]; congr 1
  dsimp only [listStepSum]
  induction l with
  | nil => simp
  | cons γ tl ih =>
    change (∑ i : Fin (tl.length + 1),
      heavisideMidpoint (y - (γ :: tl)[i].pos 0) •
        ((γ :: tl)[i].rightLevel - (γ :: tl)[i].leftLevel)) = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]; rfl

private lemma listStepSum_of_pos_lt {N : ℕ} {uL uR : EuclideanSpace ℝ (Fin N)}
    {l : List (WaveFront N)} (hsum : (l.map fun γ ↦ γ.rightLevel - γ.leftLevel).sum = uR - uL)
    {y : ℝ} (hy : ∀ γ ∈ l, γ.pos 0 < y) : listStepSum l y = uR - uL := by
  rw [listStepSum, List.map_congr_left fun γ hγ ↦ by
    rw [heavisideMidpoint_of_pos (sub_pos.mpr (hy γ hγ)), one_smul], hsum]

private lemma listStepSum_of_lt_pos {N : ℕ} {l : List (WaveFront N)} {y : ℝ}
    (hy : ∀ γ ∈ l, y < γ.pos 0) : listStepSum l y = 0 := by
  rw [listStepSum, List.map_congr_left (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)))
    fun γ hγ ↦ by rw [heavisideMidpoint_of_neg (sub_neg.mpr (hy γ hγ)), zero_smul]]
  induction l with
  | nil => simp
  | cons _ tl _ => simp

private lemma dgRSSubLevel_eq_simpleCurve_of_pos_width {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) {w : Fin N → ℝ} {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζ : Fin N → ℝ}
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ} {k : Fin N}
    (hwk : w k ≠ 0) (hsum : ∑ r : Fin (M k), subStrength k r = ζ k) (i : Fin (M k + 1)) :
    dgRSSubLevel W w uL ζ M subStrength k i =
      W.simpleCurve k (grpChain W w uL ζ k.castSucc)
        (∑ r : Fin (M k), if r.val < i.val then subStrength k r else 0) := by
  have hu_k := grpChain_mem_domain W w huL hζ k.castSucc
  change (if i.val = 0 then grpChain W w uL ζ k.castSucc
    else if i.val = M k then grpChain W w uL ζ k.succ
    else W.simpleCurve k (grpChain W w uL ζ k.castSucc)
      (∑ r : Fin (M k), if r.val < i.val then subStrength k r else 0)) = _
  split_ifs with hi0 hiM
  · simp [hi0, W.simpleCurve_zero k _ hu_k]
  · have hall : (∑ r : Fin (M k), if r.val < i.val then subStrength k r else 0) = ζ k := by
      rw [← hsum]; exact Finset.sum_congr rfl fun r _ ↦ by simp [hiM, r.isLt]
    rw [hall, grpChain_succ, grpBranch_def, ite_eq_right_iff.mpr fun h ↦ absurd h hwk]
  · rfl

private lemma initFamilyFronts_sum_and_pos {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (hpure : L.HasPureFieldTypes) (uL : EuclideanSpace ℝ (Fin N))
    (huL : uL ∈ L.domain) (x₀ : ℝ) {w ζ : Fin N → ℝ} (hw_adm : IsAdmissibleGRPWidths L w)
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (s : ∀ k : Fin N, Fin (M k) → ℝ)
    (hM_pos : ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ k → 0 < M k)
    (hs_rar : ∀ k : Fin N, 0 < w k → 0 < ζ k →
      (∑ r : Fin (M k), subStrength k r = ζ k) ∧ (∀ r : Fin (M k), 0 < subStrength k r) ∧
      ∀ r : Fin (M k), s k r ∈ Icc
        (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k r.castSucc))
        (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k r.succ)))
    (hs_comp : ∀ k : Fin N, 0 < w k → ζ k < 0 →
      (if h0 : 0 < M k then s k ⟨0, h0⟩ else 0) ∈
        Icc (L.eigenval k (grpChain W w uL ζ k.succ))
          (L.eigenval k (grpChain W w uL ζ k.castSucc)))
    (k : Fin N) :
    let l := initFamilyFronts W uL x₀ w ζ M subStrength s k
    let Xk := x₀ + grpCumWidth w k
    (l.map fun γ ↦ γ.rightLevel - γ.leftLevel).sum =
      grpChain W w uL ζ k.succ - grpChain W w uL ζ k.castSucc ∧
    ∀ γ ∈ l, γ.pos 0 ∈ Icc Xk (Xk + w k) := by
  classical
  let u₁ := grpChain W w uL ζ k.castSucc
  let u₂ := grpChain W w uL ζ k.succ
  have hu₁ : u₁ ∈ L.domain := grpChain_mem_domain W w huL hζ k.castSucc
  have hsub_sum : ∀ hMk : 0 < M k,
      (∑ r : Fin (M k), (dgRSSubLevel W w uL ζ M subStrength k r.succ -
        dgRSSubLevel W w uL ζ M subStrength k r.castSucc)) = u₂ - u₁ := fun hMk ↦ by
    rw [fin_sum_sub_all, dgRSSubLevel_zero]
    have hlast : dgRSSubLevel W w uL ζ M subStrength k (Fin.last (M k)) = u₂ := by
      change (if (Fin.last (M k)).val = 0 then _ else if (Fin.last (M k)).val = M k then _
        else _) = u₂
      simp [hMk.ne', u₂]
    rw [hlast]
  dsimp only [initFamilyFronts]
  by_cases hζ0 : ζ k = 0
  · simp only [hζ0, ↓reduceIte, List.map_nil, List.sum_nil]
    exact ⟨by simp [u₁, grpChain_succ, hζ0, grpBranch_zero W w k hu₁], fun _ h ↦ by simp at h⟩
  · simp only [hζ0, ↓reduceIte]
    by_cases hwk : w k = 0
    · simp only [hwk, ↓reduceIte]
      by_cases hrar : L.IsGenuinelyNonlinear k ∧ 0 < ζ k
      · simp only [hrar, and_self, ↓reduceIte, List.map_ofFn, List.sum_ofFn, Function.comp_def]
        refine ⟨hsub_sum (hM_pos k hrar.1 hrar.2), fun γ hγ ↦ ?_⟩
        rcases List.mem_ofFn.mp hγ with ⟨_, rfl⟩; simp [WaveFront.pos_apply]
      · simp only [hrar, ↓reduceIte]
        refine ⟨by simp, fun γ hγ ↦ ?_⟩
        rw [List.mem_singleton] at hγ; subst hγ; simp [WaveFront.pos_apply]
    · simp only [hwk, ↓reduceIte]
      have hwk_pos : 0 < w k := lt_of_le_of_ne (hw_adm.1 k) (Ne.symm hwk)
      have hgnl := (hpure k).resolve_right fun hld ↦ hwk (hw_adm.2 k hld)
      have hdom_s : ζ k ∈ W.simpleDomain k u₁ := by
        simpa [grpBranchMem_def, grpBranchDomain_def, hwk] using hζ k
      have hu₂_s : u₂ = W.simpleCurve k u₁ (ζ k) := by
        simp [u₂, grpChain_succ, grpBranch_def, hwk, u₁]
      let tc := simpleWaveCenterTime L k u₁ u₂ (w k)
      let xc := x₀ + grpCumWidth w k + simpleWaveCenterPos L k u₁ u₂ (w k)
      have hxc_L : xc + L.eigenval k u₁ * (-tc) = x₀ + grpCumWidth w k := by
        dsimp only [xc, tc]; rw [simpleWaveCenterPos_def]; ring
      have hxc_R : xc + L.eigenval k u₂ * (-tc) = x₀ + grpCumWidth w k + w k := by
        dsimp only [xc, tc]
        have hne : L.eigenval k u₁ ≠ L.eigenval k u₂ := by
          rw [hu₂_s]; exact fun h ↦ hζ0 ((W.eq_zero_iff_eigenval_simpleCurve_eq_eigenval
            hgnl hu₁ hdom_s).mpr h.symm)
        rw [simpleWaveCenterPos_eq_add_mul hne (w k)]; ring
      by_cases hpos : 0 < ζ k
      · simp only [hpos, ↓reduceIte, List.map_ofFn, List.sum_ofFn, Function.comp_def]
        obtain ⟨hsum, hsub_pos, hsr⟩ := hs_rar k hwk_pos hpos
        have hm_tc : 0 < -tc := neg_pos.mpr (by
          dsimp only [tc]; rw [hu₂_s]
          have hiff := rarefaction_iff_centerTime_neg W hgnl hu₁ hdom_s hwk_pos
          exact hiff.2.mp (hiff.1.mp hpos))
        have hcum_sub : ∀ i : Fin (M k + 1),
            (∑ r : Fin (M k), if r.val < i.val then subStrength k r else 0) ∈ Icc 0 (ζ k) :=
          fun i ↦ ⟨Finset.sum_nonneg fun r _ ↦ by
              split_ifs <;> [exact (hsub_pos r).le; exact le_rfl],
            (Finset.sum_le_sum fun r _ ↦ by
              split_ifs <;> [exact le_rfl; exact (hsub_pos r).le]).trans_eq hsum⟩
        have hsubD : Icc 0 (ζ k) ⊆ W.simpleDomain k u₁ := by
          rw [← uIcc_of_le hpos.le]
          exact (W.ordConnected_simpleDomain k u₁ hu₁).uIcc_subset
            (W.zero_mem_simpleDomain k u₁ hu₁) hdom_s
        refine ⟨hsub_sum (hM_pos k hgnl hpos), fun γ hγ ↦ ?_⟩
        rcases List.mem_ofFn.mp hγ with ⟨r, rfl⟩
        simp only [WaveFront.pos_apply, zero_sub]
        have he1 : L.eigenval k u₁ ≤
            L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k r.castSucc) := by
          rw [dgRSSubLevel_eq_simpleCurve_of_pos_width W huL hζ hwk hsum r.castSucc]
          simpa [W.simpleCurve_zero k u₁ hu₁] using
            (W.strictMonoOn_eigenval_simpleCurve hgnl hu₁).monotoneOn
              (hsubD ⟨le_rfl, hpos.le⟩) (hsubD (hcum_sub r.castSucc)) (hcum_sub r.castSucc).1
        have he2 : L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k r.succ) ≤
            L.eigenval k u₂ := by
          rw [dgRSSubLevel_eq_simpleCurve_of_pos_width W huL hζ hwk hsum r.succ, hu₂_s]
          exact (W.strictMonoOn_eigenval_simpleCurve hgnl hu₁).monotoneOn
            (hsubD (hcum_sub r.succ)) (hsubD ⟨hpos.le, le_rfl⟩) (hcum_sub r.succ).2
        have h1 := mul_le_mul_of_nonneg_right (he1.trans (hsr r).1) hm_tc.le
        have h2 := mul_le_mul_of_nonneg_right ((hsr r).2.trans he2) hm_tc.le
        exact ⟨by linarith, by linarith⟩
      · simp only [hpos, ↓reduceIte]
        have hζ_neg : ζ k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hζ0
        have htc_pos : 0 < tc := by
          dsimp only [tc]; rw [hu₂_s]
          have hiff := compression_iff_centerTime_pos W hgnl hu₁ hdom_s hwk_pos
          exact hiff.2.mp (hiff.1.mp hζ_neg)
        have hsr := hs_comp k hwk_pos hζ_neg
        refine ⟨by simp, fun γ hγ ↦ ?_⟩
        rw [List.mem_singleton] at hγ; subst hγ; simp only [WaveFront.pos_apply, zero_sub]
        have hm1 := mul_le_mul_of_nonpos_right hsr.2 (by linarith : -tc ≤ 0)
        have hm2 := mul_le_mul_of_nonpos_right hsr.1 (by linarith : -tc ≤ 0)
        exact ⟨by linarith, by linarith⟩

private lemma fin_monotone_stepSum_telescope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {M : ℕ} (v : Fin (M + 1) → E) {p : Fin M → ℝ}, Monotone p → ∀ {y : ℝ},
      (∀ r : Fin M, p r ≠ y) →
      ∃ r₀ : Fin (M + 1),
        (∑ r : Fin M, heavisideMidpoint (y - p r) • (v r.succ - v r.castSucc)) = v r₀ - v 0 ∧
        (∀ (h : 0 < r₀.val), p ⟨r₀.val - 1, by omega⟩ < y) ∧
        (∀ (h : r₀.val < M), y < p ⟨r₀.val, h⟩)
  | 0, v, _, _, _, _ => ⟨0, by simp, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  | M + 1, v, p, hp, y, hne => by
    rcases lt_or_gt_of_ne (hne 0) with hlt0 | hgt0
    · obtain ⟨r₀', hsum', hlo', hhi'⟩ := fin_monotone_stepSum_telescope (fun i ↦ v i.succ)
        (fun a b hab ↦ hp (Fin.succ_le_succ_iff.mpr hab)) (fun r ↦ hne r.succ)
      refine ⟨r₀'.succ, ?_, fun h0 ↦ ?_, fun hM ↦ ?_⟩
      · rw [Fin.sum_univ_succ, heavisideMidpoint_of_pos (sub_pos.mpr hlt0), one_smul]
        have hcast : ∀ i : Fin M, v i.succ.castSucc = v i.castSucc.succ := fun _ ↦ rfl
        simp_rw [hcast]; rw [hsum']
        change (v 1 - v 0) + (v r₀'.succ - v 1) = v r₀'.succ - v 0; abel
      · rcases Nat.eq_zero_or_pos r₀'.val with hz | hp'
        · rwa [show (⟨r₀'.succ.val - 1, by omega⟩ : Fin (M + 1)) = 0 from Fin.ext (by simp [hz])]
        · rw [show (⟨r₀'.succ.val - 1, by omega⟩ : Fin (M + 1)) =
            (⟨r₀'.val - 1, by omega⟩ : Fin M).succ from Fin.ext (by simp; omega)]
          exact hlo' hp'
      · have hltM : r₀'.val < M := by simp at hM; omega
        rw [show (⟨r₀'.succ.val, hM⟩ : Fin (M + 1)) = (⟨r₀'.val, hltM⟩ : Fin M).succ from
          Fin.ext (by simp)]
        exact hhi' hltM
    · refine ⟨0, ?_, fun h ↦ by simp at h, fun _ ↦ hgt0⟩
      rw [sub_self]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [heavisideMidpoint_of_neg (sub_neg.mpr (hgt0.trans_le (hp (Fin.zero_le r)))), zero_smul]

private lemma rarefaction_family_error_le {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) (x₀ : ℝ) {w ζ : Fin N → ℝ}
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ}
    {s : ∀ k : Fin N, Fin (M k) → ℝ} {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k)
    (hwk_pos : 0 < w k) (hpos : 0 < ζ k) {εd Mr : ℝ} (hεd : 0 ≤ εd) (hMr0 : 0 ≤ Mr)
    (hsum : ∑ r : Fin (M k), subStrength k r = ζ k)
    (hsub_pos : ∀ r : Fin (M k), 0 < subStrength k r ∧ subStrength k r ≤ εd)
    (hs_rar : ∀ r : Fin (M k), s k r ∈ Icc
      (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k r.castSucc))
      (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k r.succ)))
    (hMr : ∀ z ∈ uIcc 0 (ζ k),
      ‖L.eigenvec k (W.simpleCurve k (grpChain W w uL ζ k.castSucc) z)‖ ≤ Mr)
    {y : ℝ} (hyL : x₀ + grpCumWidth w k < y) (hyR : y < x₀ + grpCumWidth w k + w k)
    (hy_ne : ∀ γ ∈ initFamilyFronts W uL x₀ w ζ M subStrength s k, γ.pos 0 ≠ y) :
    ‖(centeredWaveInitial W k (grpChain W w uL ζ k.castSucc) (ζ k) (w k)
        (y - (x₀ + grpCumWidth w k)) - grpChain W w uL ζ k.castSucc) -
      listStepSum (initFamilyFronts W uL x₀ w ζ M subStrength s k) y‖ ≤ Mr * εd := by
  classical
  let u₁ := grpChain W w uL ζ k.castSucc
  let u₂ := grpChain W w uL ζ k.succ
  have hu₁ : u₁ ∈ L.domain := grpChain_mem_domain W w huL hζ k.castSucc
  have hdom_s : ζ k ∈ W.simpleDomain k u₁ := by
    simpa [grpBranchMem_def, grpBranchDomain_def, hwk_pos.ne'] using hζ k
  have hu₂_s : u₂ = W.simpleCurve k u₁ (ζ k) := by
    simp [u₂, grpChain_succ, grpBranch_def, hwk_pos.ne', u₁]
  let tc := simpleWaveCenterTime L k u₁ u₂ (w k)
  let xc := x₀ + grpCumWidth w k + simpleWaveCenterPos L k u₁ u₂ (w k)
  have hm_tc : 0 < -tc := neg_pos.mpr (by
    dsimp only [tc]; rw [hu₂_s]
    have hiff := rarefaction_iff_centerTime_neg W hgnl hu₁ hdom_s hwk_pos
    exact hiff.2.mp (hiff.1.mp hpos))
  let cum : Fin (M k + 1) → ℝ := fun i ↦
    ∑ r : Fin (M k), if r.val < i.val then subStrength k r else 0
  have hcum_mem : ∀ i : Fin (M k + 1), cum i ∈ uIcc 0 (ζ k) := fun i ↦ by
    rw [uIcc_of_le hpos.le]
    exact ⟨Finset.sum_nonneg fun r _ ↦ by split_ifs <;> [exact (hsub_pos r).1.le; exact le_rfl],
      (Finset.sum_le_sum fun r _ ↦ by
        split_ifs <;> [exact le_rfl; exact (hsub_pos r).1.le]).trans_eq hsum⟩
  have hsubD : uIcc 0 (ζ k) ⊆ W.simpleDomain k u₁ :=
    (W.ordConnected_simpleDomain k u₁ hu₁).uIcc_subset (W.zero_mem_simpleDomain k u₁ hu₁) hdom_s
  have hcum_step : ∀ r : Fin (M k), cum r.succ = cum r.castSucc + subStrength k r := fun r ↦ by
    dsimp only [cum]
    rw [show subStrength k r = ∑ t : Fin (M k), if t = r then subStrength k t else 0 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases lt_trichotomy t.val r.val with h1 | h2 | h3
    · simp [h1, Nat.lt_succ_of_lt h1, show t ≠ r from fun h ↦ h1.ne (congrArg Fin.val h)]
    · obtain rfl : t = r := Fin.ext h2; simp
    · simp [show ¬t.val < r.val + 1 by omega, show ¬t.val < r.val by omega,
        show t ≠ r from fun h ↦ h3.ne' (congrArg Fin.val h)]
  have hsubL_eq : ∀ i : Fin (M k + 1),
      dgRSSubLevel W w uL ζ M subStrength k i = W.simpleCurve k u₁ (cum i) :=
    fun i ↦ dgRSSubLevel_eq_simpleCurve_of_pos_width W huL hζ hwk_pos.ne' hsum i
  have heig_mono : Monotone fun i : Fin (M k + 1) ↦
      L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i) := fun a b hab ↦ by
    dsimp only; rw [hsubL_eq a, hsubL_eq b]
    refine (W.strictMonoOn_eigenval_simpleCurve hgnl hu₁).monotoneOn
      (hsubD (hcum_mem a)) (hsubD (hcum_mem b)) (Finset.sum_le_sum fun r _ ↦ ?_)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hab) h2
    · exact (hsub_pos r).1.le
    · exact le_rfl
  let p : Fin (M k) → ℝ := fun r ↦ xc + s k r * (-tc)
  have hp_mono : Monotone p := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact add_le_add_right (mul_le_mul_of_nonneg_right
        (((hs_rar a).2.trans (heig_mono (Fin.le_def.mpr hlt : a.succ ≤ b.castSucc))).trans
          (hs_rar b).1) hm_tc.le) xc
  have hlist_eq : initFamilyFronts W uL x₀ w ζ M subStrength s k =
      List.ofFn fun i : Fin (M k) ↦
        let a₁ := dgRSSubLevel W w uL ζ M subStrength k i.castSucc
        let a₂ := dgRSSubLevel W w uL ζ M subStrength k i.succ
        { strength := subStrength k i, family := k, leftLevel := a₁, rightLevel := a₂,
          speed := s k i, width := (L.eigenval k a₂ - L.eigenval k a₁) * (-tc),
          widthRefTime := 0, centerPos := xc, centerTime := tc,
          widthRate := L.eigenval k a₂ - L.eigenval k a₁,
          nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ } := by
    dsimp only [initFamilyFronts]; simp [hpos.ne', hwk_pos.ne', hpos, u₁, u₂, tc, xc]
  have hp_ne : ∀ r : Fin (M k), p r ≠ y := fun r ↦ by
    have hmem : (List.ofFn fun i : Fin (M k) ↦
        let a₁ := dgRSSubLevel W w uL ζ M subStrength k i.castSucc
        let a₂ := dgRSSubLevel W w uL ζ M subStrength k i.succ
        ({ strength := subStrength k i, family := k, leftLevel := a₁, rightLevel := a₂,
           speed := s k i, width := (L.eigenval k a₂ - L.eigenval k a₁) * (-tc),
           widthRefTime := 0, centerPos := xc, centerTime := tc,
           widthRate := L.eigenval k a₂ - L.eigenval k a₁,
           nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ } : WaveFront N))[r] ∈
        initFamilyFronts W uL x₀ w ζ M subStrength s k := by
      rw [hlist_eq]; exact List.getElem_mem (by simp)
    simpa [p, WaveFront.pos_apply, zero_sub] using hy_ne _ hmem
  have hdisc_sum : listStepSum (initFamilyFronts W uL x₀ w ζ M subStrength s k) y =
      ∑ r : Fin (M k), heavisideMidpoint (y - p r) •
        (dgRSSubLevel W w uL ζ M subStrength k r.succ -
          dgRSSubLevel W w uL ζ M subStrength k r.castSucc) := by
    rw [hlist_eq, listStepSum, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [p, WaveFront.pos_apply, zero_sub]
  obtain ⟨r₀, hr₀_sum, hr₀_lo, hr₀_hi⟩ :=
    fin_monotone_stepSum_telescope (dgRSSubLevel W w uL ζ M subStrength k) hp_mono hp_ne
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := (bijOn_charFocusMap W hgnl hu₁ hdom_s hpos.ne' hwk_pos).surjOn
    (show y - (x₀ + grpCumWidth w k) ∈ Icc 0 (w k) from ⟨by linarith, by linarith⟩)
  have hcw : centeredWaveInitial W k u₁ (ζ k) (w k) (y - (x₀ + grpCumWidth w k)) =
      W.simpleCurve k u₁ τ := by
    rw [← hτ_eq]; exact centeredWaveInitial_charFocusMap W hgnl hu₁ hdom_s hpos.ne' hwk_pos hτ_mem
  have hcf_eq : ∀ z : ℝ,
      x₀ + grpCumWidth w k + charFocusMap W k u₁ (ζ k) (w k) z =
        xc + L.eigenval k (W.simpleCurve k u₁ z) * (-tc) := fun z ↦ by
    rw [charFocusMap_def]; dsimp only [xc, tc]; rw [hu₂_s]; ring
  have hcf_strict : StrictMonoOn (charFocusMap W k u₁ (ζ k) (w k)) (uIcc 0 (ζ k)) :=
    fun a ha b hb hab ↦ by
      have heig := W.strictMonoOn_eigenval_simpleCurve hgnl hu₁ (hsubD ha) (hsubD hb) hab
      have h1 := hcf_eq a; have h2 := hcf_eq b; nlinarith [mul_lt_mul_of_pos_right heig hm_tc]
  have hy_cf : x₀ + grpCumWidth w k + charFocusMap W k u₁ (ζ k) (w k) τ = y := by linarith
  have hlo_diff : cum r₀ - τ ≤ εd := by
    rcases Nat.eq_zero_or_pos r₀.val with h0 | h0
    · have hc0 : cum r₀ = 0 := by simp [cum, h0]
      rw [uIcc_of_le hpos.le] at hτ_mem; linarith [hτ_mem.1]
    · let rPrev : Fin (M k) := ⟨r₀.val - 1, by have := r₀.isLt; omega⟩
      have hlt_y : p rPrev < y := hr₀_lo h0
      have hle_p : x₀ + grpCumWidth w k + charFocusMap W k u₁ (ζ k) (w k) (cum rPrev.castSucc) ≤
          p rPrev := by
        rw [hcf_eq, ← hsubL_eq rPrev.castSucc]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (hs_rar rPrev).1 hm_tc.le) xc
      have hlt_τ : cum rPrev.castSucc < τ :=
        (hcf_strict.lt_iff_lt (hcum_mem rPrev.castSucc) hτ_mem).mp (by linarith)
      rw [show r₀ = rPrev.succ from Fin.ext (by dsimp [rPrev]; omega), hcum_step rPrev]
      linarith [(hsub_pos rPrev).2]
  have hhi_diff : τ - cum r₀ ≤ εd := by
    by_cases hltM : r₀.val < M k
    · let rNext : Fin (M k) := ⟨r₀.val, hltM⟩
      have hgt_y : y < p rNext := hr₀_hi hltM
      have hle_p : p rNext ≤
          x₀ + grpCumWidth w k + charFocusMap W k u₁ (ζ k) (w k) (cum rNext.succ) := by
        rw [hcf_eq, ← hsubL_eq rNext.succ]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (hs_rar rNext).2 hm_tc.le) xc
      have hlt_τ : τ < cum rNext.succ :=
        (hcf_strict.lt_iff_lt hτ_mem (hcum_mem rNext.succ)).mp (by linarith)
      rw [show r₀ = rNext.castSucc from Fin.ext rfl]; linarith [hcum_step rNext, (hsub_pos rNext).2]
    · have hEqM : r₀.val = M k := by have := r₀.isLt; omega
      have hcM : cum r₀ = ζ k := by
        dsimp only [cum]; rw [← hsum]; exact Finset.sum_congr rfl fun r _ ↦ by simp [hEqM, r.isLt]
      rw [uIcc_of_le hpos.le] at hτ_mem; linarith [hτ_mem.2]
  rw [show (centeredWaveInitial W k u₁ (ζ k) (w k) (y - (x₀ + grpCumWidth w k)) - u₁) -
      listStepSum (initFamilyFronts W uL x₀ w ζ M subStrength s k) y =
      W.simpleCurve k u₁ τ - W.simpleCurve k u₁ (cum r₀) by
    rw [hcw, hdisc_sum, hr₀_sum, dgRSSubLevel_zero, hsubL_eq r₀]; abel]
  exact (norm_simpleCurve_sub_simpleCurve_le W hu₁ hdom_s hMr (hcum_mem r₀) hτ_mem).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hMr0)

private lemma compression_family_error_le {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) (x₀ : ℝ) {w ζ : Fin N → ℝ}
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ}
    {s : ∀ k : Fin N, Fin (M k) → ℝ} {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k)
    (hwk_pos : 0 < w k) (hneg : ζ k < 0) {εd Mr : ℝ} (hMr0 : 0 ≤ Mr)
    (hcomp_small : |ζ k| ≤ εd)
    (hMr : ∀ z ∈ uIcc 0 (ζ k),
      ‖L.eigenvec k (W.simpleCurve k (grpChain W w uL ζ k.castSucc) z)‖ ≤ Mr)
    {y : ℝ}
    (hy_ne : ∀ γ ∈ initFamilyFronts W uL x₀ w ζ M subStrength s k, γ.pos 0 ≠ y) :
    ‖(centeredWaveInitial W k (grpChain W w uL ζ k.castSucc) (ζ k) (w k)
        (y - (x₀ + grpCumWidth w k)) - grpChain W w uL ζ k.castSucc) -
      listStepSum (initFamilyFronts W uL x₀ w ζ M subStrength s k) y‖ ≤ Mr * εd := by
  classical
  let u₁ := grpChain W w uL ζ k.castSucc
  let u₂ := grpChain W w uL ζ k.succ
  have hu₁ : u₁ ∈ L.domain := grpChain_mem_domain W w huL hζ k.castSucc
  have hdom_s : ζ k ∈ W.simpleDomain k u₁ := by
    simpa [grpBranchMem_def, grpBranchDomain_def, hwk_pos.ne'] using hζ k
  have hu₂_s : u₂ = W.simpleCurve k u₁ (ζ k) := by
    simp [u₂, grpChain_succ, grpBranch_def, hwk_pos.ne', u₁]
  obtain ⟨τ, hτ_mem, hcw⟩ := centeredWaveInitial_eq_simpleCurve_exists W hgnl hu₁ hdom_s hwk_pos
    (y - (x₀ + grpCumWidth w k))
  let γ0 : WaveFront N :=
    { strength := ζ k, family := k, leftLevel := u₁, rightLevel := u₂,
      speed := if h0 : 0 < M k then s k ⟨0, h0⟩ else 0, width := w k, widthRefTime := 0,
      centerPos := x₀ + grpCumWidth w k + simpleWaveCenterPos L k u₁ u₂ (w k),
      centerTime := simpleWaveCenterTime L k u₁ u₂ (w k),
      widthRate := L.eigenval k u₂ - L.eigenval k u₁,
      nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }
  have hlist_eq : initFamilyFronts W uL x₀ w ζ M subStrength s k = [γ0] := by
    dsimp only [initFamilyFronts]; simp [hneg.ne, hwk_pos.ne', not_lt.mpr hneg.le, γ0, u₁, u₂]
  rw [hlist_eq, listStepSum, List.map_singleton, List.sum_singleton, hcw]
  rw [uIcc_of_ge hneg.le] at hτ_mem
  rw [abs_of_nonpos hneg.le] at hcomp_small
  rcases lt_or_gt_of_ne (hy_ne γ0 (by simp [hlist_eq])) with hlt | hgt
  · rw [heavisideMidpoint_of_pos (sub_pos.mpr hlt), one_smul,
      show (W.simpleCurve k u₁ τ - u₁) - (γ0.rightLevel - γ0.leftLevel) =
        W.simpleCurve k u₁ τ - W.simpleCurve k u₁ (ζ k) by dsimp only [γ0]; rw [hu₂_s]; abel]
    exact (norm_simpleCurve_sub_simpleCurve_le W hu₁ hdom_s hMr right_mem_uIcc
      (uIcc_of_ge hneg.le ▸ hτ_mem)).trans (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (sub_nonneg.mpr hτ_mem.1)]; linarith [hτ_mem.2]) hMr0)
  · rw [heavisideMidpoint_of_neg (sub_neg.mpr hgt), zero_smul, sub_zero]
    have hlip := norm_simpleCurve_sub_simpleCurve_le W hu₁ hdom_s hMr left_mem_uIcc
      (uIcc_of_ge hneg.le ▸ hτ_mem)
    rw [W.simpleCurve_zero k u₁ hu₁, sub_zero] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonpos hτ_mem.2]; linarith [hτ_mem.1]) hMr0)

/-- Sharp $L^1$ ($M$-norm) discretization bound `‖û⁰ - û̂⁰‖_{L^1([a,b])} ≤ Mr (b - a) εd` directly
connecting `initPiecewiseCont` and `initPiecewiseConst (u₀ a) (initWaveSeq ...)`, proving the
a.e. pointwise error bound `≤ Mr * εd` from the wave-front decomposition of `initWaveSeq`. -/
theorem initPiecewiseConst_L1_sub_le {N m : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hpure : L.HasPureFieldTypes) (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) {a b εd Mr : ℝ}
    (hεd : 0 ≤ εd) (hMr0 : 0 ≤ Mr)
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x) (hxa : x 0 = a) (hxb : x (Fin.last m) = b)
    {w : Fin m → Fin N → ℝ} (hw_adm : ∀ j : Fin m, IsAdmissibleGRPWidths L (w j))
    {shift : Fin m → ℝ}
    (hshift : ∀ j : Fin m, shift j ∈ Icc (x j.castSucc) (x j.succ - ∑ k : Fin N, w j k))
    {ζ : Fin m → Fin N → ℝ}
    {MInt : Fin m → Fin N → ℕ} {subInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ}
    {sInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ}
    {ζPt : Fin (m + 1) → Fin N → ℝ}
    {MPt : Fin (m + 1) → Fin N → ℕ} {subPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ}
    (sPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ)
    (hsolInt : ∀ j : Fin m, IsGRPSolution W (Function.rightLim u₀ (x j.castSucc))
      (Function.leftLim u₀ (x j.succ)) (w j) (ζ j))
    (hsolPt : ∀ i : Fin (m + 1), IsGRPSolution W
      (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))
      (if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)) 0 (ζPt i))
    (hsplitInt : ∀ j : Fin m, ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ j k →
      0 < MInt j k ∧ (∑ r : Fin (MInt j k), subInt j k r = ζ j k) ∧
      ∀ r : Fin (MInt j k), 0 < subInt j k r ∧ subInt j k r ≤ εd)
    (hsplitPt : ∀ i : Fin (m + 1), ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζPt i k →
      0 < MPt i k)
    (hcomp_small : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → ζ j k < 0 → |ζ j k| ≤ εd)
    (hsInt_rar : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → 0 < ζ j k → ∀ r : Fin (MInt j k),
      sInt j k r ∈ Icc
        (L.eigenval k (dgRSSubLevel W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j)
          (MInt j) (subInt j) k r.castSucc))
        (L.eigenval k (dgRSSubLevel W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j)
          (MInt j) (subInt j) k r.succ)))
    (hsInt_comp : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → ζ j k < 0 →
      (if h0 : 0 < MInt j k then sInt j k ⟨0, h0⟩ else 0) ∈ Icc
        (L.eigenval k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.succ))
        (L.eigenval k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc)))
    (hMr : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → ∀ z ∈ uIcc 0 (ζ j k),
      ‖L.eigenvec k (W.simpleCurve k (grpChain W (w j)
        (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc) z)‖ ≤ Mr) :
    let Γ := initWaveSeq W u₀ x w shift ζ MInt subInt sInt ζPt MPt subPt sPt
    IntegrableOn (initPiecewiseConst (u₀ a) Γ) (Icc a b) ∧
    (∀ᵐ y ∂(volume.restrict (Icc a b)),
      ‖initPiecewiseCont W u₀ x w shift ζ y - initPiecewiseConst (u₀ a) Γ y‖ ≤ Mr * εd) ∧
    ∫ y in Icc a b, ‖initPiecewiseCont W u₀ x w shift ζ y - initPiecewiseConst (u₀ a) Γ y‖ ≤
      Mr * (b - a) * εd := by
  intro Γ
  have hab : a ≤ b := hxa ▸ hxb ▸ hx.monotone (Fin.zero_le (Fin.last m))
  have hint_const : IntegrableOn (initPiecewiseConst (u₀ a) Γ) (Icc a b) :=
    integrableOn_Icc_of_boundedVariationOn hab <| by
      rw [funext (initPiecewiseConst_def (u₀ a) Γ)]
      exact (boundedVariationOn_piecewiseStepSum (u₀ a) (fun r ↦ (Γ.waves r).pos 0)
        (fun r ↦ (Γ.waves r).rightLevel - (Γ.waves r).leftLevel)).mono (subset_univ _)
  have hint_cont := integrableOn_initPiecewiseCont W hpure u₀ hx hxa hxb hw_adm shift hsolInt
    hMr0 hMr
  let ptL : Fin (m + 1) → EuclideanSpace ℝ (Fin N) := fun i ↦
    if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i)
  let ptR : Fin (m + 1) → EuclideanSpace ℝ (Fin N) := fun i ↦
    if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)
  let rp0 := (List.ofFn (initFamilyFronts W (ptL 0) (x 0) 0 (ζPt 0) (MPt 0) (subPt 0)
    (sPt 0))).flatten
  let blockInt : Fin m → List (WaveFront N) := fun j ↦
    (List.ofFn (initFamilyFronts W (ptR j.castSucc) (shift j) (w j) (ζ j)
      (MInt j) (subInt j) (sInt j))).flatten
  let blockPt : Fin m → List (WaveFront N) := fun j ↦
    (List.ofFn (initFamilyFronts W (ptL j.succ) (x j.succ) 0 (ζPt j.succ)
      (MPt j.succ) (subPt j.succ) (sPt j.succ))).flatten
  have hblock_pt : ∀ i : Fin (m + 1),
      ((List.ofFn (initFamilyFronts W (ptL i) (x i) 0 (ζPt i) (MPt i) (subPt i)
          (sPt i))).flatten.map fun γ ↦ γ.rightLevel - γ.leftLevel).sum = ptR i - ptL i ∧
      ∀ γ ∈ (List.ofFn (initFamilyFronts W (ptL i) (x i) 0 (ζPt i) (MPt i) (subPt i)
          (sPt i))).flatten, γ.pos 0 = x i := fun i ↦ by
    have hf := fun k : Fin N ↦
      initFamilyFronts_sum_and_pos W hpure (ptL i) (hsolPt i).1 (x i)
        (isAdmissibleGRPWidths_zero L) (hsolPt i).2.1 (MPt i) (subPt i) (sPt i)
        (hsplitPt i) (fun _ h ↦ absurd h (lt_irrefl 0)) (fun _ h ↦ absurd h (lt_irrefl 0)) k
    refine ⟨?_, fun γ hγ ↦ ?_⟩
    · simp only [List.map_flatten, List.sum_flatten, List.map_ofFn, Function.comp_def,
        List.sum_ofFn]
      rw [Finset.sum_congr rfl fun k _ ↦ (hf k).1, fin_sum_sub_all, grpChain_zero, (hsolPt i).2.2]
    · obtain ⟨l, hl, hγl⟩ := List.mem_flatten.mp hγ; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
      have hp := (hf k).2 γ hγl
      simp only [show grpCumWidth (0 : Fin N → ℝ) k = 0 by simp [grpCumWidth_def], add_zero,
        Pi.zero_apply, mem_Icc] at hp
      exact le_antisymm hp.2 hp.1
  have hfam_int : ∀ (j : Fin m) (k : Fin N),
      let uL_j := Function.rightLim u₀ (x j.castSucc)
      ((initFamilyFronts W uL_j (shift j) (w j) (ζ j) (MInt j) (subInt j) (sInt j) k).map
        fun γ ↦ γ.rightLevel - γ.leftLevel).sum =
        grpChain W (w j) uL_j (ζ j) k.succ - grpChain W (w j) uL_j (ζ j) k.castSucc ∧
      ∀ γ ∈ initFamilyFronts W uL_j (shift j) (w j) (ζ j) (MInt j) (subInt j) (sInt j) k,
        γ.pos 0 ∈ Icc (shift j + grpCumWidth (w j) k)
          (shift j + grpCumWidth (w j) k + w j k) := fun j k ↦
    initFamilyFronts_sum_and_pos W hpure (Function.rightLim u₀ (x j.castSucc)) (hsolInt j).1
      (shift j) (hw_adm j) (hsolInt j).2.1 (MInt j) (subInt j) (sInt j)
      (fun k' hgnl hpos ↦ (hsplitInt j k' hgnl hpos).1)
      (fun k' hwk hpos ↦ by
        obtain ⟨_, hsum, hsub⟩ :=
          hsplitInt j k' ((hpure k').resolve_right fun hld ↦ hwk.ne' ((hw_adm j).2 k' hld)) hpos
        exact ⟨hsum, fun r ↦ (hsub r).1, hsInt_rar j k' hwk hpos⟩)
      (hsInt_comp j) k
  have hblock_int : ∀ j : Fin m,
      ((blockInt j).map fun γ ↦ γ.rightLevel - γ.leftLevel).sum = ptL j.succ - ptR j.castSucc ∧
      ∀ γ ∈ blockInt j, γ.pos 0 ∈ Icc (x j.castSucc) (x j.succ) := fun j ↦ by
    have hptR_j : ptR j.castSucc = Function.rightLim u₀ (x j.castSucc) := by simp [ptR, j.isLt.ne]
    have hptL_j : ptL j.succ = Function.leftLim u₀ (x j.succ) := by simp [ptL]
    refine ⟨?_, fun γ hγ ↦ ?_⟩
    · dsimp only [blockInt]
      simp only [hptR_j, hptL_j, List.map_flatten, List.sum_flatten, List.map_ofFn,
        Function.comp_def, List.sum_ofFn]
      rw [Finset.sum_congr rfl fun k _ ↦ (hfam_int j k).1, fin_sum_sub_all, grpChain_zero,
        (hsolInt j).2.2]
    · obtain ⟨l, hl, hγl⟩ := List.mem_flatten.mp hγ; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
      have hp := (hfam_int j k).2 γ (by simpa [hptR_j] using hγl)
      exact ⟨((hshift j).1.trans (le_add_of_nonneg_right
          (grpCumWidth_nonneg (hw_adm j).1 k))).trans hp.1,
        hp.2.trans (by linarith [grpCumWidth_add_le_sum (hw_adm j).1 k, (hshift j).2])⟩
  let Bad : Set ℝ :=
    Set.range x ∪ (⋃ r : Fin Γ.count, {(Γ.waves r).pos 0}) ∪
      ⋃ j : Fin m, ⋃ k : Fin N,
        {shift j + grpCumWidth (w j) k, shift j + grpCumWidth (w j) k + w j k}
  have hBad_fin : Bad.Finite :=
    ((Set.finite_range x).union (Set.finite_iUnion fun _ ↦ Set.finite_singleton _)).union
      (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
        (Set.finite_singleton _).union (Set.finite_singleton _))
  have hae : ∀ᵐ y ∂(volume.restrict (Icc a b)),
      ‖initPiecewiseCont W u₀ x w shift ζ y - initPiecewiseConst (u₀ a) Γ y‖ ≤ Mr * εd := by
    filter_upwards [(ae_restrict_mem measurableSet_Icc).and
      (ae_restrict_of_ae (compl_mem_ae_iff.mpr (hBad_fin.measure_zero _)))] with
      y ⟨hy_Icc, hy_notBad⟩
    have hy_notX : y ∉ Set.range x := fun h ↦ hy_notBad (Or.inl (Or.inl h))
    have hy_notPos : ∀ r : Fin Γ.count, (Γ.waves r).pos 0 ≠ y := fun r h ↦
      hy_notBad (Or.inl (Or.inr (mem_iUnion.mpr ⟨r, h.symm⟩)))
    have hy_notEdge : ∀ (j : Fin m) (k : Fin N),
        y ≠ shift j + grpCumWidth (w j) k ∧ y ≠ shift j + grpCumWidth (w j) k + w j k :=
      fun j k ↦ ⟨fun h ↦ hy_notBad (Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, by simp [h]⟩⟩)),
        fun h ↦ hy_notBad (Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, by simp [h]⟩⟩))⟩
    obtain ⟨j, hj⟩ := partition_Ioo_mem_of_notMem_range hxa hxb hy_Icc hy_notX
    have hptR_j : ptR j.castSucc = Function.rightLim u₀ (x j.castSucc) := by simp [ptR, j.isLt.ne]
    let uL_j := Function.rightLim u₀ (x j.castSucc)
    let uCh := grpChain W (w j) uL_j (ζ j)
    let Fk := initFamilyFronts W uL_j (shift j) (w j) (ζ j) (MInt j) (subInt j) (sInt j)
    let contTerm : Fin N → EuclideanSpace ℝ (Fin N) := fun k ↦
      if w j k = 0 then
        heavisideMidpoint (y - (shift j + grpCumWidth (w j) k)) • (uCh k.succ - uCh k.castSucc)
      else
        centeredWaveInitial W k (uCh k.castSucc) (ζ j k) (w j k)
          (y - (shift j + grpCumWidth (w j) k)) - uCh k.castSucc
    have hconst_eq : initPiecewiseConst (u₀ a) Γ y = uL_j + ∑ k : Fin N, listStepSum (Fk k) y := by
      have hstep0 : initPiecewiseConst (u₀ a) Γ y =
          u₀ a + listStepSum rp0 y +
            ∑ j' : Fin m, (listStepSum (blockInt j') y + listStepSum (blockPt j') y) := by
        dsimp only [Γ]
        rw [initWaveSeq_eq_local, initPiecewiseConst_eq_add_listStepSum, listStepSum_append,
          ← add_assoc]
        congr 1; rw [listStepSum_flatten_ofFn]
        exact Finset.sum_congr rfl fun j' _ ↦ listStepSum_append _ _ y
      have hrp0_val : listStepSum rp0 y = ptR 0 - u₀ a :=
        (listStepSum_of_pos_lt (hblock_pt 0).1 fun γ hγ ↦ by
          rw [(hblock_pt 0).2 γ hγ]
          exact (hx.monotone (Fin.zero_le j.castSucc)).trans_lt hj.1).trans (by simp [ptL, hxa])
      have hmid_term : ∀ j' : Fin m,
          listStepSum (blockInt j') y + listStepSum (blockPt j') y =
            if j' < j then ptR j'.succ - ptR j'.castSucc
            else if j' = j then listStepSum (blockInt j) y else 0 := fun j' ↦ by
        rcases lt_trichotomy j' j with hlt | rfl | hgt
        · simp only [hlt, ↓reduceIte]
          have hxj : x j'.succ < y :=
            (hx.monotone (Fin.le_def.mpr hlt : j'.succ ≤ j.castSucc)).trans_lt hj.1
          rw [listStepSum_of_pos_lt (hblock_int j').1
              fun γ hγ ↦ ((hblock_int j').2 γ hγ).2.trans_lt hxj,
            listStepSum_of_pos_lt (hblock_pt j'.succ).1
              fun γ hγ ↦ by rw [(hblock_pt j'.succ).2 γ hγ]; exact hxj]; abel
        · simp only [lt_irrefl, ↓reduceIte]
          rw [listStepSum_of_lt_pos (l := blockPt j') fun γ hγ ↦ by
            rw [(hblock_pt j'.succ).2 γ hγ]; exact hj.2, add_zero]
        · simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
          have hxj : y < x j'.castSucc :=
            hj.2.trans_le (hx.monotone (Fin.le_def.mpr hgt : j.succ ≤ j'.castSucc))
          rw [listStepSum_of_lt_pos (l := blockInt j')
              fun γ hγ ↦ hxj.trans_le ((hblock_int j').2 γ hγ).1,
            listStepSum_of_lt_pos (l := blockPt j') fun γ hγ ↦ by
              rw [(hblock_pt j'.succ).2 γ hγ]; exact hxj.trans (hx j'.castSucc_lt_succ), add_zero]
      have hsum_mid : (∑ j' : Fin m, (listStepSum (blockInt j') y + listStepSum (blockPt j') y)) =
          (ptR j.castSucc - ptR 0) + listStepSum (blockInt j) y := by
        rw [Finset.sum_congr rfl fun j' _ ↦ hmid_term j']
        have hsplit : (∑ j' : Fin m, if j' < j then ptR j'.succ - ptR j'.castSucc
            else if j' = j then listStepSum (blockInt j) y else 0) =
            (∑ j' : Fin m, if j'.val < j.val then ptR j'.succ - ptR j'.castSucc else 0) +
            (∑ j' : Fin m, if j' = j then listStepSum (blockInt j) y else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rcases lt_trichotomy j' j with h1 | rfl | h3
          · simp [h1, Fin.lt_def.mp h1, h1.ne]
          · simp
          · simp [not_lt.mpr h3.le, not_lt.mpr (Fin.le_def.mp h3.le), h3.ne']
        rw [hsplit, fin_sum_sub_lt ptR j.val j.isLt.le, Finset.sum_ite_eq']; simp; rfl
      have hbi : listStepSum (blockInt j) y = ∑ k : Fin N, listStepSum (Fk k) y := by
        dsimp only [blockInt, Fk, uL_j]; rw [hptR_j, listStepSum_flatten_ofFn]
      rw [hstep0, hrp0_val, hsum_mid, hbi, hptR_j]; abel
    have hcont_eq : initPiecewiseCont W u₀ x w shift ζ y = uL_j + ∑ k : Fin N, contTerm k := by
      rw [initPiecewiseCont_on_Ioo W u₀ hx w shift ζ hj, grpInitial_def]; dsimp only
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [contTerm, uCh, uL_j]; split_ifs <;> rw [sub_add_eq_sub_sub]
    rw [hcont_eq, hconst_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hterm_zero : ∀ k : Fin N,
        ¬(shift j + grpCumWidth (w j) k < y ∧ y < shift j + grpCumWidth (w j) k + w j k) →
        contTerm k - listStepSum (Fk k) y = 0 := by
      intro k hnot
      have hne := hy_notEdge j k
      rcases lt_or_gt_of_ne hne.1 with hlt | hgt
      · rw [listStepSum_of_lt_pos fun γ hγ ↦ hlt.trans_le ((hfam_int j k).2 γ hγ).1, sub_zero]
        dsimp only [contTerm]; split_ifs
        · rw [heavisideMidpoint_of_neg (sub_neg.mpr hlt), zero_smul]
        · rw [centeredWaveInitial_of_lt_zero _ _ _ _ _ (sub_neg.mpr hlt), sub_self]
      · have hgtR := (lt_or_gt_of_ne hne.2).resolve_left fun h1 ↦ hnot ⟨hgt, h1⟩
        rw [listStepSum_of_pos_lt (hfam_int j k).1
          fun γ hγ ↦ ((hfam_int j k).2 γ hγ).2.trans_lt hgtR]
        dsimp only [contTerm, uCh]; split_ifs with hwk
        · rw [heavisideMidpoint_of_pos (sub_pos.mpr hgt), one_smul, sub_self]
        · have hwk_pos : 0 < w j k := lt_of_le_of_ne ((hw_adm j).1 k) (Ne.symm hwk)
          have hu_k := grpChain_mem_domain W (w j) (hsolInt j).1 (hsolInt j).2.1 k.castSucc
          rw [centeredWaveInitial_of_gt_width W k hu_k (ζ j k) hwk_pos (by linarith),
            grpChain_succ, grpBranch_def, ite_eq_right_iff.mpr fun h ↦ absurd h hwk, sub_self]
    by_cases hex : ∃ k : Fin N,
        shift j + grpCumWidth (w j) k < y ∧ y < shift j + grpCumWidth (w j) k + w j k
    · obtain ⟨k, hkL, hkR⟩ := hex
      have huniq : ∀ k' : Fin N, k' ≠ k →
          ¬(shift j + grpCumWidth (w j) k' < y ∧ y < shift j + grpCumWidth (w j) k' + w j k') := by
        rintro k' hne ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith [grpCumWidth_step_le (hw_adm j).1 ‹_›]
      rw [Finset.sum_eq_single k (fun k' _ hne ↦ hterm_zero k' (huniq k' hne))
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      have hwk_pos : 0 < w j k := by linarith
      have hgnl := (hpure k).resolve_right fun hld ↦ hwk_pos.ne' ((hw_adm j).2 k hld)
      dsimp only [contTerm, uCh, Fk, uL_j]; simp only [hwk_pos.ne', ↓reduceIte]
      have hy_ne_k : ∀ γ ∈ initFamilyFronts W (Function.rightLim u₀ (x j.castSucc)) (shift j)
          (w j) (ζ j) (MInt j) (subInt j) (sInt j) k, γ.pos 0 ≠ y := fun γ hγ ↦ by
        have hmem_all : γ ∈ rp0 ++ (List.ofFn fun j' : Fin m ↦ blockInt j' ++ blockPt j').flatten :=
          List.mem_append_right _ (List.mem_flatten.mpr
            ⟨blockInt j ++ blockPt j, List.mem_ofFn.mpr ⟨j, rfl⟩,
              List.mem_append_left _ (List.mem_flatten.mpr
                ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, by simpa [hptR_j] using hγ⟩)⟩)
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hmem_all
        exact hy_notPos ⟨idx, hidx_lt⟩
      rcases lt_trichotomy (ζ j k) 0 with hneg | hzero | hpos
      · exact compression_family_error_le W (hsolInt j).1 (shift j) (hsolInt j).2.1 hgnl hwk_pos
          hneg hMr0 (hcomp_small j k hwk_pos hneg) (hMr j k hwk_pos) hy_ne_k
      · have hnil : initFamilyFronts W (Function.rightLim u₀ (x j.castSucc)) (shift j) (w j) (ζ j)
            (MInt j) (subInt j) (sInt j) k = [] := by dsimp only [initFamilyFronts]; simp [hzero]
        rw [hnil, hzero, centeredWaveInitial_def]; simp [listStepSum, mul_nonneg hMr0 hεd]
      · obtain ⟨_, hsum, hsub⟩ := hsplitInt j k hgnl hpos
        exact rarefaction_family_error_le W (hsolInt j).1 (shift j) (hsolInt j).2.1 hgnl hwk_pos
          hpos hεd hMr0 hsum hsub (hsInt_rar j k hwk_pos hpos) (hMr j k hwk_pos) hkL hkR hy_ne_k
    · rw [Finset.sum_eq_zero fun k _ ↦ hterm_zero k fun h ↦ hex ⟨k, h⟩, norm_zero]
      exact mul_nonneg hMr0 hεd
  refine ⟨hint_const, hae, ?_⟩
  calc ∫ y in Icc a b, ‖initPiecewiseCont W u₀ x w shift ζ y - initPiecewiseConst (u₀ a) Γ y‖
      ≤ ∫ _ in Icc a b, Mr * εd := setIntegral_mono_ae_restrict
        ((hint_cont.sub hint_const).norm) (integrableOn_const (hs := measure_Icc_lt_top.ne)) hae
    _ = (volume.real (Icc a b)) • (Mr * εd) := setIntegral_const _
    _ = Mr * (b - a) * εd := by
        rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
          smul_eq_mul]; ring

/-- Combined sharp $L^1$ ($M$-norm) initialization error estimate
`‖u₀ - û̂⁰‖_{L^1([a,b])} ≤ (1 + Mr / c_lo) (b - a) η + Mr (b - a) εd` and
`‖u₀ - û̂⁰‖_{L^1([a,b])} ≤ (1 + Mr / c_lo + Mr) (b - a) max η εd` directly linking BV initial data
`u₀` to `initPiecewiseConst (u₀ a) (initWaveSeq ...)`. -/
theorem initPiecewiseConst_total_L1_sub_le {N m : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (hpure : L.HasPureFieldTypes)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) {a b η εd Mr c_lo : ℝ} (hab : a < b)
    (hbv : BoundedVariationOn u₀ (Icc a b)) (hη : 0 ≤ η) (hεd : 0 ≤ εd)
    (hMr0 : 0 ≤ Mr) (hc_lo : 0 < c_lo)
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x) (hxa : x 0 = a) (hxb : x (Fin.last m) = b)
    (hosc : ∀ j : Fin m, eVariationOn u₀ (Ioo (x j.castSucc) (x j.succ)) ≤ ENNReal.ofReal η)
    {w : Fin m → Fin N → ℝ} (hw_adm : ∀ j : Fin m, IsAdmissibleGRPWidths L (w j))
    {shift : Fin m → ℝ}
    (hshift : ∀ j : Fin m, shift j ∈ Icc (x j.castSucc) (x j.succ - ∑ k : Fin N, w j k))
    {ζ : Fin m → Fin N → ℝ}
    {MInt : Fin m → Fin N → ℕ} {subInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ}
    {sInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ}
    {ζPt : Fin (m + 1) → Fin N → ℝ}
    {MPt : Fin (m + 1) → Fin N → ℕ} {subPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ}
    (sPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ)
    (hsolInt : ∀ j : Fin m, IsGRPSolution W (Function.rightLim u₀ (x j.castSucc))
      (Function.leftLim u₀ (x j.succ)) (w j) (ζ j))
    (hsolPt : ∀ i : Fin (m + 1), IsGRPSolution W
      (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))
      (if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)) 0 (ζPt i))
    (hsplitInt : ∀ j : Fin m, ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ j k →
      0 < MInt j k ∧ (∑ r : Fin (MInt j k), subInt j k r = ζ j k) ∧
      ∀ r : Fin (MInt j k), 0 < subInt j k r ∧ subInt j k r ≤ εd)
    (hsplitPt : ∀ i : Fin (m + 1), ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζPt i k →
      0 < MPt i k)
    (hcomp_small : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → ζ j k < 0 → |ζ j k| ≤ εd)
    (hsInt_rar : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → 0 < ζ j k → ∀ r : Fin (MInt j k),
      sInt j k r ∈ Icc
        (L.eigenval k (dgRSSubLevel W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j)
          (MInt j) (subInt j) k r.castSucc))
        (L.eigenval k (dgRSSubLevel W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j)
          (MInt j) (subInt j) k r.succ)))
    (hsInt_comp : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → ζ j k < 0 →
      (if h0 : 0 < MInt j k then sInt j k ⟨0, h0⟩ else 0) ∈ Icc
        (L.eigenval k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.succ))
        (L.eigenval k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc)))
    (hMr : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → ∀ z ∈ uIcc 0 (ζ j k),
      ‖L.eigenvec k (W.simpleCurve k (grpChain W (w j)
        (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc) z)‖ ≤ Mr)
    (helem : ∀ j : Fin m, ∀ k : Fin N, w j k = 0 →
      ‖W.elemCurve k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc)
          (ζ j k) -
        grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc‖ ≤ Mr * |ζ j k|)
    (hcoerc : ∀ j : Fin m, c_lo * ∑ k : Fin N, |ζ j k| ≤
      ‖Function.leftLim u₀ (x j.succ) - Function.rightLim u₀ (x j.castSucc)‖) :
    let Γ := initWaveSeq W u₀ x w shift ζ MInt subInt sInt ζPt MPt subPt sPt
    ∫ y in Icc a b, ‖u₀ y - initPiecewiseConst (u₀ a) Γ y‖ ≤
      (1 + Mr / c_lo) * (b - a) * η + Mr * (b - a) * εd ∧
    ∫ y in Icc a b, ‖u₀ y - initPiecewiseConst (u₀ a) Γ y‖ ≤
      (1 + Mr / c_lo + Mr) * (b - a) * max η εd := by
  intro Γ
  let uHat := initPiecewiseCont W u₀ x w shift ζ
  let uHatHat := initPiecewiseConst (u₀ a) Γ
  obtain ⟨h2, _, hb1⟩ := initPiecewiseCont_L1_sub_le W hpure u₀ hab hbv hx hxa hxb hosc hη
    hw_adm shift hsolInt hMr0 hc_lo hMr helem hcoerc
  obtain ⟨h3, _, hb2⟩ := initPiecewiseConst_L1_sub_le W hpure u₀ hεd hMr0 hx hxa hxb hw_adm hshift
    sPt hsolInt hsolPt hsplitInt hsplitPt hcomp_small hsInt_rar hsInt_comp hMr
  have h1 : IntegrableOn u₀ (Icc a b) := integrableOn_Icc_of_boundedVariationOn hab.le hbv
  have hi1 : IntegrableOn (fun y ↦ ‖u₀ y - uHat y‖) (Icc a b) := (h1.sub h2).norm
  have hi2 : IntegrableOn (fun y ↦ ‖uHat y - uHatHat y‖) (Icc a b) := (h2.sub h3).norm
  have hi3 : IntegrableOn (fun y ↦ ‖u₀ y - uHatHat y‖) (Icc a b) := (h1.sub h3).norm
  have hle : ∫ y in Icc a b, ‖u₀ y - uHatHat y‖ ≤
      ∫ y in Icc a b, (‖u₀ y - uHat y‖ + ‖uHat y - uHatHat y‖) := by
    refine setIntegral_mono hi3 (hi1.add hi2) fun y ↦ ?_
    calc ‖u₀ y - uHatHat y‖ = ‖(u₀ y - uHat y) + (uHat y - uHatHat y)‖ := by congr 1; module
      _ ≤ ‖u₀ y - uHat y‖ + ‖uHat y - uHatHat y‖ := norm_add_le _ _
  have hadd := integral_add hi1 hi2
  have hsum_bd : ∫ y in Icc a b, ‖u₀ y - uHatHat y‖ ≤
      (1 + Mr / c_lo) * (b - a) * η + Mr * (b - a) * εd := by linarith
  refine ⟨hsum_bd, hsum_bd.trans ?_⟩
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have h1pos : 0 ≤ 1 + Mr / c_lo := add_nonneg zero_le_one (div_nonneg hMr0 hc_lo.le)
  have hm1 := mul_le_mul_of_nonneg_left (le_max_left η εd) (mul_nonneg h1pos hba)
  have hm2 := mul_le_mul_of_nonneg_left (le_max_right η εd) (mul_nonneg hMr0 hba)
  linarith

end SharpL1Bounds

end Papers.arxiv_2411_09086
