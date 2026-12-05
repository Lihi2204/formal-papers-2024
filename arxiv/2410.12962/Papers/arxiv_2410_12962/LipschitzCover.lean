module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Gustavo Moreira, Jinghua Xi and
   Yiwei Zhang, "Graphs of continuous but non-affine functions are never self-similar",
   arXiv:2410.12962 (v1), https://arxiv.org/abs/2410.12962v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12962.RotationRigidity

/-!
# Vitali Covering and Lipschitz Continuity for Self-Similar Function Graphs

Formalization of Section 3.3 (`prop:Vitalicovering`, `claim:lip`, `equ:lip`,
`equ:fromintervaltooscillation`, `equ:lengthofeachinterval`, `equ:totallength`) of
C. G. Moreira, J. Xi, and Y. Zhang,
*Graphs of continuous but non-affine functions are never self-similar* (`arXiv:2410.12962`),
together with the general `O(2)` Lipschitz theorem and affine interval rescaling helpers:

1. **Word rectangles and exact framing (`IsSelfSimilarRot`)**:
   Every word orthogonal part `wordOrtho (fun i ↦ planarClockRot (θ i)) α` is `.refl ℝ _` or
   `.neg ℝ`; for each word `α`, `wordMap S α` maps `framingRect f 0 1` onto `framingRect f a b'`
   with first-coordinate projection `[a, b'] ⊆ [0, 1]` of width `b' - a = wordRatio r α`, maps
   the graph onto `functionGraphOn f (Set.Icc a b')`, and scales oscillation by
   `oscillationOn f (Set.Icc a b') = wordRatio r α * oscillationOn f (Set.Icc 0 1)`.
2. **Vitali-style minimal-cover Lipschitz estimate (`claim_lip`, `prop_Vitalicovering_rot`)**:
   If `f` is continuous on `[0, 1]` and its graph satisfies `IsSelfSimilarRot`, then
   `|f x - f y| ≤ 4 * oscillationOn f (Set.Icc 0 1) * |x - y|` for all `x, y ∈ [0, 1]`, yielding
   `LipschitzOnWith` with constant `4 * oscillationOn f (Set.Icc 0 1)`.
3. **General `O(2)` Lipschitz continuity (`prop_Vitalicovering`)**:
   If `f` is continuous on `[0, 1]` and its graph satisfies `IsSelfSimilar` (allowing arbitrary
   orthogonal maps in `O(2)`), then `f` is Lipschitz on `[0, 1]`
   (`∃ C : ℝ≥0, LipschitzOnWith C f (Set.Icc 0 1)`), proved via
   `exists_pair_ortho_covering_wordOrtho` and `exists_firstCoord_ne_of_not_isAffineOn`.
4. **Affine rescaling to `[0, 1]` (`rescaledGraphFun`)**:
   Preservation of continuity, affineness, `IsSelfSimilar`, and `IsSelfSimilarRot` under affine
   rescaling from `[a₀, b₀]` (`a₀ < b₀`) to `[0, 1]`, yielding
   `lipschitzOnWith_of_isSelfSimilar_Icc`.

## Main declarations

* `Papers.arxiv_2410_12962.planarClockRot_eq_refl_or_neg_of_subset`
* `Papers.arxiv_2410_12962.wordOrtho_planarClockRot_eq_refl_or_neg`
* `Papers.arxiv_2410_12962.wordMap_framingRect_spec`
* `Papers.arxiv_2410_12962.claim_lip`
* `Papers.arxiv_2410_12962.prop_Vitalicovering_rot`
* `Papers.arxiv_2410_12962.exists_firstCoord_ne_of_not_isAffineOn`
* `Papers.arxiv_2410_12962.prop_Vitalicovering`
* `Papers.arxiv_2410_12962.rescaledGraphFun`
* `Papers.arxiv_2410_12962.rescaledGraphFun_def`
* `Papers.arxiv_2410_12962.rescaledGraphFun_apply`
* `Papers.arxiv_2410_12962.continuousOn_rescaledGraphFun`
* `Papers.arxiv_2410_12962.isAffineOn_rescaledGraphFun_iff`
* `Papers.arxiv_2410_12962.isSelfSimilar_rescaledGraphFun_iff`
* `Papers.arxiv_2410_12962.isSelfSimilar_rescaledGraphFun`
* `Papers.arxiv_2410_12962.isSelfSimilarRot_rescaledGraphFun_iff`
* `Papers.arxiv_2410_12962.isSelfSimilarRot_rescaledGraphFun`
* `Papers.arxiv_2410_12962.lipschitzOnWith_of_isSelfSimilar_Icc`

## Source correspondence

* `main.tex`:
  - `\label{equ:fromintervaltooscillation}`:
    `Papers.arxiv_2410_12962.wordMap_framingRect_spec`.
  - `\label{equ:lengthofeachinterval}`, `\label{equ:totallength}`, `\label{claim:lip}`,
    `\label{equ:lip}`: `Papers.arxiv_2410_12962.claim_lip`.
  - `\label{prop:Vitalicovering}`: `Papers.arxiv_2410_12962.prop_Vitalicovering_rot`,
    `Papers.arxiv_2410_12962.prop_Vitalicovering`,
    `Papers.arxiv_2410_12962.lipschitzOnWith_of_isSelfSimilar_Icc`.
-/

public section

open Filter Set
open scoped NNReal Real

namespace Papers.arxiv_2410_12962

private lemma fin2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma csInf_pos_mul_add_image {S : Set ℝ} (hSne : S.Nonempty) (hSlo : BddBelow S)
    {r : ℝ} (hr : 0 < r) (c : ℝ) :
    sInf ((fun y ↦ r * y + c) '' S) = r * sInf S + c := by
  have himg_ne : ((fun y ↦ r * y + c) '' S).Nonempty := hSne.image _
  have himg_lo : BddBelow ((fun y ↦ r * y + c) '' S) := by
    refine ⟨r * sInf S + c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (csInf_le hSlo hy) hr.le]
  apply le_antisymm
  · have hsub : (sInf ((fun y ↦ r * y + c) '' S) - c) / r ≤ sInf S := by
      refine le_csInf hSne fun y hy ↦ ?_
      rw [div_le_iff₀ hr]
      have h1 := csInf_le himg_lo ⟨y, hy, rfl⟩
      linarith
    have hmul := (div_le_iff₀ hr).mp hsub
    linarith
  · refine le_csInf himg_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (csInf_le hSlo hy) hr.le]

private lemma csSup_pos_mul_add_image {S : Set ℝ} (hSne : S.Nonempty) (hShi : BddAbove S)
    {r : ℝ} (hr : 0 < r) (c : ℝ) :
    sSup ((fun y ↦ r * y + c) '' S) = r * sSup S + c := by
  have himg_ne : ((fun y ↦ r * y + c) '' S).Nonempty := hSne.image _
  have himg_hi : BddAbove ((fun y ↦ r * y + c) '' S) := by
    refine ⟨r * sSup S + c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (le_csSup hShi hy) hr.le]
  apply le_antisymm
  · refine csSup_le himg_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (le_csSup hShi hy) hr.le]
  · have hsub : sSup S ≤ (sSup ((fun y ↦ r * y + c) '' S) - c) / r := by
      refine csSup_le hSne fun y hy ↦ ?_
      rw [le_div_iff₀ hr]
      have h1 := le_csSup himg_hi ⟨y, hy, rfl⟩
      linarith
    have hmul := (le_div_iff₀ hr).mp hsub
    linarith

private lemma csInf_neg_mul_add_image {S : Set ℝ} (hSne : S.Nonempty) (hShi : BddAbove S)
    {r : ℝ} (hr : 0 < r) (c : ℝ) :
    sInf ((fun y ↦ -r * y + c) '' S) = -r * sSup S + c := by
  have himg_ne : ((fun y ↦ -r * y + c) '' S).Nonempty := hSne.image _
  have himg_lo : BddBelow ((fun y ↦ -r * y + c) '' S) := by
    refine ⟨-r * sSup S + c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [le_csSup hShi hy]
  apply le_antisymm
  · have hsub : sSup S ≤ (c - sInf ((fun y ↦ -r * y + c) '' S)) / r := by
      refine csSup_le hSne fun y hy ↦ ?_
      rw [le_div_iff₀ hr]
      have := csInf_le himg_lo ⟨y, hy, rfl⟩
      linarith
    have hmul := (le_div_iff₀ hr).mp hsub
    linarith
  · refine le_csInf himg_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [le_csSup hShi hy]

private lemma csSup_neg_mul_add_image {S : Set ℝ} (hSne : S.Nonempty) (hSlo : BddBelow S)
    {r : ℝ} (hr : 0 < r) (c : ℝ) :
    sSup ((fun y ↦ -r * y + c) '' S) = -r * sInf S + c := by
  have himg_ne : ((fun y ↦ -r * y + c) '' S).Nonempty := hSne.image _
  have himg_hi : BddAbove ((fun y ↦ -r * y + c) '' S) := by
    refine ⟨-r * sInf S + c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [csInf_le hSlo hy]
  apply le_antisymm
  · refine csSup_le himg_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [csInf_le hSlo hy]
  · have hsub : (c - sSup ((fun y ↦ -r * y + c) '' S)) / r ≤ sInf S := by
      refine le_csInf hSne fun y hy ↦ ?_
      rw [div_le_iff₀ hr]
      have := le_csSup himg_hi ⟨y, hy, rfl⟩
      linarith
    have hmul := (div_le_iff₀ hr).mp hsub
    linarith

/-! ### Section 1: Word Rectangles and Exact Framing (`IsSelfSimilarRot`) -/

section WordRectangles

/-- For a collection of contracting rotation similitudes mapping the continuous graph
`functionGraphOn f (Set.Icc 0 1)` into itself, every generator rotation is `.refl ℝ _` or
`.neg ℝ`. -/
theorem planarClockRot_eq_refl_or_neg_of_subset {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {k : ℕ} {r θ : Fin k → ℝ} {b : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hSG : ∀ i, contractingSimilitude (r i) (planarClockRot (θ i)) (b i) ''
        functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1)) (i : Fin k) :
    planarClockRot (θ i) = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨
      planarClockRot (θ i) = .neg ℝ :=
  prop_rigidrotation hf (hr0 i) (hr1 i) rfl (hSG i)

/-- Every word orthogonal part `wordOrtho (fun i ↦ planarClockRot (θ i)) α` along an IFS of
contracting rotation similitudes preserving `functionGraphOn f (Set.Icc 0 1)` is `.refl ℝ _` or
`.neg ℝ`. -/
theorem wordOrtho_planarClockRot_eq_refl_or_neg {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {k : ℕ} {r θ : Fin k → ℝ} {b : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hSG : ∀ i, contractingSimilitude (r i) (planarClockRot (θ i)) (b i) ''
        functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1))
    (α : List (Fin k)) :
    wordOrtho (fun i ↦ planarClockRot (θ i)) α = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨
      wordOrtho (fun i ↦ planarClockRot (θ i)) α = .neg ℝ := by
  induction α with
  | nil =>
    left
    exact wordOrtho_nil _
  | cons i β ih =>
    rw [wordOrtho_cons]
    rcases planarClockRot_eq_refl_or_neg_of_subset hf hr0 hr1 hSG i with hi | hi <;>
      rcases ih with hβ | hβ
    · left; rw [hi, hβ]; ext v j; simp
    · right; rw [hi, hβ]; ext v j; simp
    · right; rw [hi, hβ]; ext v j; simp
    · left; rw [hi, hβ]; ext v j; simp

private lemma framingRect_spec_of_refl_or_neg {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {rT : ℝ} (hrT : 0 < rT)
    {OT : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hOT : OT = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨ OT = .neg ℝ)
    (cT : EuclideanSpace ℝ (Fin 2))
    (hTG : contractingSimilitude rT OT cT '' functionGraphOn f (Set.Icc 0 1) ⊆
      functionGraphOn f (Set.Icc 0 1)) :
    ∃ a b' : ℝ,
      a < b' ∧ b' - a = rT ∧ Set.Icc a b' ⊆ Set.Icc 0 1 ∧
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ''
        (contractingSimilitude rT OT cT '' framingRect f 0 1) = Set.Icc a b' ∧
      contractingSimilitude rT OT cT '' functionGraphOn f (Set.Icc 0 1) =
        functionGraphOn f (Set.Icc a b') ∧
      contractingSimilitude rT OT cT '' framingRect f 0 1 = framingRect f a b' ∧
      oscillationOn f (Set.Icc a b') = rT * oscillationOn f (Set.Icc 0 1) := by
  let T := contractingSimilitude rT OT cT
  let m₀ := sInf (f '' Set.Icc 0 1)
  let M₀ := sSup (f '' Set.Icc 0 1)
  have hmM : m₀ ≤ M₀ := sInf_le_sSup_on_Icc zero_le_one hf
  have hne_f : (f '' Set.Icc 0 1).Nonempty := (nonempty_Icc.mpr zero_le_one).image f
  have hlo_f : BddBelow (f '' Set.Icc 0 1) := isCompact_Icc.bddBelow_image hf
  have hhi_f : BddAbove (f '' Set.Icc 0 1) := isCompact_Icc.bddAbove_image hf
  have hosc0 : oscillationOn f (Set.Icc 0 1) = M₀ - m₀ :=
    oscillationOn_eq_sSup_sub_sInf zero_le_one hf
  rcases hOT with rfl | rfl
  · have hfn : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        rT * x + cT 0 ∈ Set.Icc (0 : ℝ) 1 ∧ f (rT * x + cT 0) = rT * f x + cT 1 := by
      intro x hx
      have hp : (!₂[x, f x] : EuclideanSpace ℝ (Fin 2)) ∈ functionGraphOn f (Set.Icc 0 1) :=
        mem_functionGraphOn_iff.mpr ⟨hx, by simp⟩
      have hTp := mem_functionGraphOn_iff.mp (hTG (mem_image_of_mem _ hp))
      simp only [contractingSimilitude_apply, LinearIsometryEquiv.coe_refl, id_eq,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hTp
      exact ⟨hTp.1, hTp.2.symm⟩
    have hsub : Set.Icc (cT 0) (cT 0 + rT) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc
      (by simpa using (hfn 0 ⟨le_rfl, zero_le_one⟩).1.1)
      (by simpa [add_comm] using (hfn 1 ⟨zero_le_one, le_rfl⟩).1.2)
    have himg : f '' Set.Icc (cT 0) (cT 0 + rT) =
        (fun y ↦ rT * y + cT 1) '' (f '' Set.Icc 0 1) := by
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        let x : ℝ := (u - cT 0) / rT
        have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hu.1) hrT.le, (div_le_one hrT).mpr (by linarith [hu.2])⟩
        have hux : rT * x + cT 0 = u := by
          dsimp only [x]
          field_simp [hrT.ne']
          ring
        refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
        rw [(hfn x hx).2.symm, hux]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨rT * x + cT 0, ⟨?_, ?_⟩, (hfn x hx).2⟩
        · linarith [mul_nonneg hrT.le hx.1]
        · linarith [mul_le_mul_of_nonneg_left hx.2 hrT.le]
    refine ⟨cT 0, cT 0 + rT, by linarith, by ring, hsub, ?_, ?_, ?_, ?_⟩
    · rw [framingRect_def, contractingSimilitude_refl_image_rectBox hrT cT 0 1 m₀ M₀,
        image_firstCoord_rectBox (by nlinarith [hrT, hmM])]
      simp [mul_zero, zero_add, mul_one, add_comm]
    · ext q
      simp only [mem_image, mem_functionGraphOn_iff]
      constructor
      · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
        have hTp := mem_functionGraphOn_iff.mp
          (hTG (mem_image_of_mem _ (mem_functionGraphOn_iff.mpr ⟨hp0, hp1⟩)))
        refine ⟨⟨?_, ?_⟩, hTp.2⟩
        · simpa [T, contractingSimilitude_apply] using mul_nonneg hrT.le hp0.1
        · have hle : rT * p 0 ≤ rT := by nlinarith [hp0.2, hrT]
          simpa [T, contractingSimilitude_apply] using by linarith
      · rintro ⟨hq0, hq1⟩
        let x : ℝ := (q 0 - cT 0) / rT
        have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hq0.1) hrT.le,
            (div_le_one hrT).mpr (by linarith [hq0.2])⟩
        let p : EuclideanSpace ℝ (Fin 2) := !₂[x, f x]
        have hp : p ∈ functionGraphOn f (Set.Icc 0 1) :=
          mem_functionGraphOn_iff.mpr ⟨hx, by simp [p]⟩
        have hTp_mem : T p ∈ functionGraphOn f (Set.Icc 0 1) := hTG (mem_image_of_mem _ hp)
        have hq_mem : q ∈ functionGraphOn f (Set.Icc 0 1) :=
          mem_functionGraphOn_iff.mpr ⟨hsub hq0, hq1⟩
        have hTp0 : (T p) 0 = q 0 := by
          simp only [T, contractingSimilitude_apply, LinearIsometryEquiv.coe_refl, id_eq,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p, Matrix.cons_val_zero, x]
          field_simp [hrT.ne']
          ring
        exact ⟨p, mem_functionGraphOn_iff.mp hp, eq_of_mem_functionGraphOn hTp_mem hq_mem hTp0⟩
    · rw [framingRect_def, framingRect_def,
        contractingSimilitude_refl_image_rectBox hrT cT 0 1 m₀ M₀, himg,
        csInf_pos_mul_add_image hne_f hlo_f hrT (cT 1),
        csSup_pos_mul_add_image hne_f hhi_f hrT (cT 1)]
      dsimp only [m₀, M₀]
      simp [mul_zero, zero_add, mul_one, add_comm]
    · rw [oscillationOn_eq_sSup_sub_sInf (by linarith) (hf.mono hsub), himg,
        csSup_pos_mul_add_image hne_f hhi_f hrT (cT 1),
        csInf_pos_mul_add_image hne_f hlo_f hrT (cT 1), hosc0]
      ring
  · have hfn : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        -rT * x + cT 0 ∈ Set.Icc (0 : ℝ) 1 ∧ f (-rT * x + cT 0) = -rT * f x + cT 1 := by
      intro x hx
      have hp : (!₂[x, f x] : EuclideanSpace ℝ (Fin 2)) ∈ functionGraphOn f (Set.Icc 0 1) :=
        mem_functionGraphOn_iff.mpr ⟨hx, by simp⟩
      have hTp := mem_functionGraphOn_iff.mp (hTG (mem_image_of_mem _ hp))
      simp only [contractingSimilitude_apply, LinearIsometryEquiv.coe_neg, PiLp.add_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg] at hTp
      rw [← neg_mul, ← neg_mul] at hTp
      exact ⟨hTp.1, hTp.2.symm⟩
    have hsub : Set.Icc (cT 0 - rT) (cT 0) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc
      (by linarith [(hfn 1 ⟨zero_le_one, le_rfl⟩).1.1])
      (by linarith [(hfn 0 ⟨le_rfl, zero_le_one⟩).1.2])
    have himg : f '' Set.Icc (cT 0 - rT) (cT 0) =
        (fun y ↦ -rT * y + cT 1) '' (f '' Set.Icc 0 1) := by
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        let x : ℝ := (cT 0 - u) / rT
        have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hu.2) hrT.le, (div_le_one hrT).mpr (by linarith [hu.1])⟩
        have hux : -rT * x + cT 0 = u := by
          dsimp only [x]
          field_simp [hrT.ne']
          ring
        refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
        rw [(hfn x hx).2.symm, hux]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨-rT * x + cT 0, ⟨?_, ?_⟩, (hfn x hx).2⟩
        · linarith [mul_le_mul_of_nonneg_left hx.2 hrT.le]
        · linarith [mul_nonneg hrT.le hx.1]
    refine ⟨cT 0 - rT, cT 0, by linarith, by ring, hsub, ?_, ?_, ?_, ?_⟩
    · rw [framingRect_def, contractingSimilitude_neg_image_rectBox hrT cT 0 1 m₀ M₀,
        image_firstCoord_rectBox (by nlinarith [hrT, hmM])]
      simp [sub_eq_add_neg, add_comm]
    · ext q
      simp only [mem_image, mem_functionGraphOn_iff]
      constructor
      · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
        have hTp := mem_functionGraphOn_iff.mp
          (hTG (mem_image_of_mem _ (mem_functionGraphOn_iff.mpr ⟨hp0, hp1⟩)))
        refine ⟨⟨?_, ?_⟩, hTp.2⟩
        · have hle : rT * p 0 ≤ rT := by nlinarith [hp0.2, hrT]
          simpa [T, contractingSimilitude_apply] using by linarith
        · have hge : 0 ≤ rT * p 0 := mul_nonneg hrT.le hp0.1
          simpa [T, contractingSimilitude_apply] using by linarith
      · rintro ⟨hq0, hq1⟩
        let x : ℝ := (cT 0 - q 0) / rT
        have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hq0.2) hrT.le,
            (div_le_one hrT).mpr (by linarith [hq0.1])⟩
        let p : EuclideanSpace ℝ (Fin 2) := !₂[x, f x]
        have hp : p ∈ functionGraphOn f (Set.Icc 0 1) :=
          mem_functionGraphOn_iff.mpr ⟨hx, by simp [p]⟩
        have hTp_mem : T p ∈ functionGraphOn f (Set.Icc 0 1) := hTG (mem_image_of_mem _ hp)
        have hq_mem : q ∈ functionGraphOn f (Set.Icc 0 1) :=
          mem_functionGraphOn_iff.mpr ⟨hsub hq0, hq1⟩
        have hTp0 : (T p) 0 = q 0 := by
          simp only [T, contractingSimilitude_apply, LinearIsometryEquiv.coe_neg, PiLp.add_apply,
            PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, p, Matrix.cons_val_zero, x]
          field_simp [hrT.ne']
          ring
        exact ⟨p, mem_functionGraphOn_iff.mp hp, eq_of_mem_functionGraphOn hTp_mem hq_mem hTp0⟩
    · rw [framingRect_def, framingRect_def,
        contractingSimilitude_neg_image_rectBox hrT cT 0 1 m₀ M₀, himg,
        csInf_neg_mul_add_image hne_f hhi_f hrT (cT 1),
        csSup_neg_mul_add_image hne_f hlo_f hrT (cT 1)]
      dsimp only [m₀, M₀]
      simp [sub_eq_add_neg, add_comm]
    · rw [oscillationOn_eq_sSup_sub_sInf (by linarith) (hf.mono hsub), himg,
        csSup_neg_mul_add_image hne_f hlo_f hrT (cT 1),
        csInf_neg_mul_add_image hne_f hhi_f hrT (cT 1), hosc0]
      ring

/-- Exact word-rectangle and oscillation identities (`\label{equ:fromintervaltooscillation}`) for
any word `α : List (Fin k)` in a rotation-similitude IFS preserving
`functionGraphOn f (Set.Icc 0 1)`: `wordMap S α` sends `framingRect f 0 1` to `framingRect f a b'`
with first-coordinate projection `[a, b'] ⊆ [0, 1]` of width `wordRatio r α`, sends the graph
onto `functionGraphOn f (Set.Icc a b')`, and scales oscillation by `wordRatio r α`. -/
theorem wordMap_framingRect_spec {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {k : ℕ} {r θ : Fin k → ℝ} {b : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hSG : ∀ i, contractingSimilitude (r i) (planarClockRot (θ i)) (b i) ''
        functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1))
    (α : List (Fin k)) :
    ∃ a b' : ℝ,
      a < b' ∧ b' - a = wordRatio r α ∧ Set.Icc a b' ⊆ Set.Icc 0 1 ∧
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ''
        (wordMap (fun i ↦ contractingSimilitude (r i) (planarClockRot (θ i)) (b i)) α ''
          framingRect f 0 1) = Set.Icc a b' ∧
      wordMap (fun i ↦ contractingSimilitude (r i) (planarClockRot (θ i)) (b i)) α ''
        functionGraphOn f (Set.Icc 0 1) = functionGraphOn f (Set.Icc a b') ∧
      wordMap (fun i ↦ contractingSimilitude (r i) (planarClockRot (θ i)) (b i)) α ''
        framingRect f 0 1 = framingRect f a b' ∧
      oscillationOn f (Set.Icc a b') = wordRatio r α * oscillationOn f (Set.Icc 0 1) := by
  let S := fun i ↦ contractingSimilitude (r i) (planarClockRot (θ i)) (b i)
  obtain ⟨cα, hcα⟩ := wordMap_contractingSimilitude r (fun i ↦ planarClockRot (θ i)) b α
  have hSα_sub : contractingSimilitude (wordRatio r α)
      (wordOrtho (fun i ↦ planarClockRot (θ i)) α) cα '' functionGraphOn f (Set.Icc 0 1) ⊆
      functionGraphOn f (Set.Icc 0 1) := by
    rw [← hcα]
    exact wordMap_image_subset_of_mapsTo S (fun i ↦ Set.mapsTo_iff_image_subset.mpr (hSG i)) α
  have hOα := wordOrtho_planarClockRot_eq_refl_or_neg hf hr0 hr1 hSG α
  simpa only [← hcα] using
    framingRect_spec_of_refl_or_neg hf (wordRatio_pos hr0 α) hOα cα hSα_sub

end WordRectangles

/-! ### Section 2: Rotation-Similitude Lipschitz Continuity (`claim:lip`, `prop:Vitalicovering`) -/

section RotLipschitz

private lemma claim_lip_lt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hself : IsSelfSimilarRot (functionGraphOn f (Set.Icc 0 1)))
    {δ : ℝ} (hδ : 0 < δ) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hxy_lt : x < y) (hxy : y - x = δ) :
    |f x - f y| ≤ 4 * oscillationOn f (Set.Icc 0 1) * (y - x) := by
  rw [isSelfSimilarRot_iff] at hself
  obtain ⟨_, k, S, hk_pos, hS_rot, hG_eq⟩ := hself
  choose r θ b hr0 hr1 hS_eq using fun i ↦ isRotSimilitude_iff.mp (hS_rot i)
  have hSG : ∀ i, contractingSimilitude (r i) (planarClockRot (θ i)) (b i) ''
      functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1) := by
    intro i
    rw [← hS_eq i]
    calc S i '' functionGraphOn f (Set.Icc 0 1)
        ⊆ ⋃ j, S j '' functionGraphOn f (Set.Icc 0 1) :=
          Set.subset_iUnion (fun j ↦ S j '' functionGraphOn f (Set.Icc 0 1)) i
      _ = functionGraphOn f (Set.Icc 0 1) := hG_eq.symm
  have hS_fun : S = fun i ↦ contractingSimilitude (r i) (planarClockRot (θ i)) (b i) :=
    funext hS_eq
  let i₀ : Fin k := ⟨0, hk_pos⟩
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let r_max : ℝ := Finset.sup' Finset.univ hk_ne r
  have hr_max_lt : r_max < 1 := (Finset.sup'_lt_iff hk_ne).mpr fun i _ ↦ hr1 i
  have hr_le : ∀ i, r i ≤ r_max := fun i ↦ Finset.le_sup' r (Finset.mem_univ i)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hδ hr_max_lt
  have hspec : ∀ α : Fin n₀ → Fin k,
      ∃ a b' : ℝ,
        a < b' ∧ b' - a = wordRatio r (List.ofFn α) ∧ Set.Icc a b' ⊆ Set.Icc 0 1 ∧
        wordMap S (List.ofFn α) '' functionGraphOn f (Set.Icc 0 1) =
          functionGraphOn f (Set.Icc a b') ∧
        oscillationOn f (Set.Icc a b') =
          wordRatio r (List.ofFn α) * oscillationOn f (Set.Icc 0 1) := fun α ↦ by
    obtain ⟨a, b', ha_lt, hlen, hsub, _, hgr, _, hosc⟩ :=
      wordMap_framingRect_spec hf hr0 hr1 hSG (List.ofFn α)
    rw [← hS_fun] at hgr
    exact ⟨a, b', ha_lt, hlen, hsub, hgr, hosc⟩
  choose a b' ha_lt hlen hsub hgr hosc using hspec
  have hnonempty : ∀ α ∈ (Finset.univ : Finset (Fin n₀ → Fin k)), a α ≤ b' α :=
    fun α _ ↦ (ha_lt α).le
  have hle_δ : ∀ α ∈ (Finset.univ : Finset (Fin n₀ → Fin k)), b' α - a α ≤ δ := by
    intro α _
    rw [hlen α]
    have hpow := wordRatio_le_pow (fun i ↦ (hr0 i).le) hr_le (List.ofFn α)
    rw [List.length_ofFn] at hpow
    exact hpow.trans hn₀.le
  have hcov : Set.Icc x y ⊆
      ⋃ α ∈ (Finset.univ : Finset (Fin n₀ → Fin k)), Set.Icc (a α) (b' α) := by
    intro z hz
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    have hp_mem : (!₂[z, f z] : EuclideanSpace ℝ (Fin 2)) ∈ functionGraphOn f (Set.Icc 0 1) :=
      mem_functionGraphOn_iff.mpr ⟨hz01, by simp⟩
    rw [iUnion_wordMap_image_eq S hG_eq n₀, Set.mem_iUnion] at hp_mem
    obtain ⟨α, hα⟩ := hp_mem
    rw [hgr α, mem_functionGraphOn_iff] at hα
    exact Set.mem_iUnion₂.mpr ⟨α, Finset.mem_univ α, by simpa using hα.1⟩
  obtain ⟨m, g, hm_pos, _, hnonempty_g, ha_mono, _, hx_cov, hy_cov, hadj, _, _, hsum⟩ :=
    exists_minimal_subcover_Icc hxy_lt hnonempty hle_δ hcov
  have hsum4 : ∑ j : Fin m, (b' (g j) - a (g j)) ≤ 4 * δ :=
    sum_sub_le_four_mul_of_le hsum hxy.le
  have hosc_bound : ∀ j : Fin m, ∀ u ∈ Set.Icc (a (g j)) (b' (g j)),
      ∀ v ∈ Set.Icc (a (g j)) (b' (g j)),
      |f u - f v| ≤ (b' (g j) - a (g j)) * oscillationOn f (Set.Icc 0 1) := by
    intro j u hu v hv
    have hcont_j : ContinuousOn f (Set.Icc (a (g j)) (b' (g j))) := hf.mono (hsub (g j))
    have h1 := abs_sub_le_oscillationOn hcont_j hu hv
    rwa [hosc (g j), ← hlen (g j)] at h1
  have hchain_bound := abs_sub_le_sum_osc_of_chain hm_pos (hx_cov ⟨0, hm_pos⟩ hm_pos rfl)
    (hy_cov hm_pos) ha_mono hadj hnonempty_g hosc_bound
  calc |f x - f y|
      ≤ ∑ j : Fin m, (b' (g j) - a (g j)) * oscillationOn f (Set.Icc 0 1) := hchain_bound
    _ = (∑ j : Fin m, (b' (g j) - a (g j))) * oscillationOn f (Set.Icc 0 1) := by
        rw [Finset.sum_mul]
    _ ≤ (4 * δ) * oscillationOn f (Set.Icc 0 1) :=
        mul_le_mul_of_nonneg_right hsum4 (oscillationOn_nonneg f (Set.Icc 0 1))
    _ = 4 * oscillationOn f (Set.Icc 0 1) * (y - x) := by rw [hxy]; ring

/-- Minimal-cover Lipschitz bound (`\label{claim:lip}`, `\label{equ:lip}`): for a continuous
function `f` on `[0, 1]` whose graph satisfies `IsSelfSimilarRot`, any `x, y ∈ [0, 1]` with
`|x - y| = δ > 0` satisfy `|f x - f y| ≤ 4 * oscillationOn f (Set.Icc 0 1) * |x - y|`. -/
theorem claim_lip {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hself : IsSelfSimilarRot (functionGraphOn f (Set.Icc 0 1)))
    {δ : ℝ} (hδ : 0 < δ) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hxy : |x - y| = δ) :
    |f x - f y| ≤ 4 * oscillationOn f (Set.Icc 0 1) * |x - y| := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt)] at hxy ⊢
    exact claim_lip_lt hf hself hδ hx hy hlt hxy
  · simp only [sub_self, abs_zero] at hxy
    exact absurd hxy.symm hδ.ne'
  · rw [abs_of_pos (sub_pos.mpr hgt)] at hxy ⊢
    rw [abs_sub_comm (f x) (f y)]
    exact claim_lip_lt hf hself hδ hy hx hgt hxy

/-- Rotation-similitude Vitali covering proposition (`\label{prop:Vitalicovering}` for
`IsSelfSimilarRot`): `f` is `4 * oscillationOn f (Set.Icc 0 1)`-Lipschitz on `[0, 1]`. -/
theorem prop_Vitalicovering_rot {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hself : IsSelfSimilarRot (functionGraphOn f (Set.Icc 0 1))) :
    LipschitzOnWith ⟨4 * oscillationOn f (Set.Icc 0 1),
      mul_nonneg (by norm_num) (oscillationOn_nonneg f (Set.Icc 0 1))⟩
      f (Set.Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  by_cases hxy : x = y
  · subst hxy; simp
  · exact claim_lip hf hself (abs_pos.mpr (sub_ne_zero.mpr hxy)) hx hy rfl

end RotLipschitz

/-! ### Section 3: General `O(2)` Lipschitz Continuity (`prop:Vitalicovering`) -/

section GeneralLipschitz

private lemma fin2_norm_le_abs_sum (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (v 0), ← sq_abs (v 1)]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]

private lemma fin2_norm_sub_le_of_mem_graph {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ functionGraphOn f (Set.Icc 0 1)) (hq : q ∈ functionGraphOn f (Set.Icc 0 1)) :
    ‖p - q‖ ≤ 1 + oscillationOn f (Set.Icc 0 1) := by
  rw [mem_functionGraphOn_iff] at hp hq
  have h0 : |p 0 - q 0| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have h1 : |p 1 - q 1| ≤ oscillationOn f (Set.Icc 0 1) := by
    rw [hp.2, hq.2]
    exact abs_sub_le_oscillationOn hf hp.1 hq.1
  calc ‖p - q‖ ≤ |(p - q) 0| + |(p - q) 1| := fin2_norm_le_abs_sum (p - q)
    _ = |p 0 - q 0| + |p 1 - q 1| := by simp
    _ ≤ 1 + oscillationOn f (Set.Icc 0 1) := add_le_add h0 h1

/-- If `f` is non-affine on `[a₀, b₀]`, then no orthogonal transformation
`L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` can collapse the first coordinate
of its graph `functionGraphOn f (Set.Icc a₀ b₀)` to a single value. -/
theorem exists_firstCoord_ne_of_not_isAffineOn {f : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hnaff : ¬ IsAffineOn f (Set.Icc a₀ b₀))
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ p ∈ functionGraphOn f (Set.Icc a₀ b₀),
      ∃ q ∈ functionGraphOn f (Set.Icc a₀ b₀), (L p) 0 ≠ (L q) 0 := by
  by_contra hcon
  push Not at hcon
  apply hnaff
  refine isAffineOn_of_collinear fun p hp q hq r hr ↦ ?_
  have hLu0 : (L (q - p)) 0 = 0 := by
    rw [map_sub, PiLp.sub_apply, hcon q hq p hp, sub_self]
  have hLv0 : (L (r - p)) 0 = 0 := by
    rw [map_sub, PiLp.sub_apply, hcon r hr p hp, sub_self]
  have hcross_L : EuclideanGeometry.planarCross (L (q - p)) (L (r - p)) = 0 := by
    rw [EuclideanGeometry.planarCross_def, hLu0, hLv0]
    ring
  have hlag1 := EuclideanGeometry.planarCross_sq_add_inner_sq (q - p) (r - p)
  have hlag2 := EuclideanGeometry.planarCross_sq_add_inner_sq (L (q - p)) (L (r - p))
  rw [L.inner_map_map, L.norm_map, L.norm_map, hcross_L, zero_pow two_ne_zero, zero_add] at hlag2
  have hsq : EuclideanGeometry.planarCross (q - p) (r - p) ^ 2 = 0 := by linarith
  exact sq_eq_zero_iff.mp hsq

private lemma prop_Vitalicovering_le {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {k : ℕ} (hk_pos : 0 < k) {S : Fin k → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hG_eq : functionGraphOn f (Set.Icc 0 1) = ⋃ i, S i '' functionGraphOn f (Set.Icc 0 1))
    (r : Fin k → ℝ) (O : Fin k → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (b : Fin k → EuclideanSpace ℝ (Fin 2))
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hS_fun : S = fun i ↦ contractingSimilitude (r i) (O i) (b i))
    (hSG : ∀ i, contractingSimilitude (r i) (O i) (b i) ''
      functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1))
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hR : ∀ α : List (Fin k),
      wordOrtho O α = .refl ℝ (EuclideanSpace ℝ (Fin 2)) ∨
        wordOrtho O α = .neg ℝ ∨
        wordOrtho O α = R ∨
        wordOrtho O α = R.trans (.neg ℝ))
    {pR qR : EuclideanSpace ℝ (Fin 2)}
    (hpR : pR ∈ functionGraphOn f (Set.Icc 0 1))
    (hqR : qR ∈ functionGraphOn f (Set.Icc 0 1))
    (hc₀_pos : 0 < min 1 |(R pR) 0 - (R qR) 0|)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hxy_le : x ≤ y) :
    |f x - f y| ≤
      4 * ((1 + oscillationOn f (Set.Icc 0 1)) / min 1 |(R pR) 0 - (R qR) 0|) * |x - y| := by
  rcases eq_or_lt_of_le hxy_le with rfl | hxy_lt
  · simp
  let wR : ℝ := |(R pR) 0 - (R qR) 0|
  let c₀ : ℝ := min 1 wR
  let ωf : ℝ := oscillationOn f (Set.Icc 0 1)
  have hωf_nonneg : 0 ≤ ωf := oscillationOn_nonneg f (Set.Icc 0 1)
  have h1ω_pos : 0 < 1 + ωf := by linarith
  let δ : ℝ := y - x
  have hδ_pos : 0 < δ := sub_pos.mpr hxy_lt
  let i₀ : Fin k := ⟨0, hk_pos⟩
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let r_max : ℝ := Finset.sup' Finset.univ hk_ne r
  have hr_max_lt : r_max < 1 := (Finset.sup'_lt_iff hk_ne).mpr fun i _ ↦ hr1 i
  have hr_le : ∀ i, r i ≤ r_max := fun i ↦ Finset.le_sup' r (Finset.mem_univ i)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos h1ω_pos) hr_max_lt
  have hn₀_mul : (1 + ωf) * r_max ^ n₀ ≤ δ :=
    (le_div_iff₀' h1ω_pos).mp hn₀.le
  let S_word : (Fin n₀ → Fin k) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun α ↦ wordMap S (List.ofFn α)
  let J_word : (Fin n₀ → Fin k) → Set ℝ := fun α ↦
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ''
      (S_word α '' functionGraphOn f (Set.Icc 0 1))
  let a_word : (Fin n₀ → Fin k) → ℝ := fun α ↦ sInf (J_word α)
  let b_word : (Fin n₀ → Fin k) → ℝ := fun α ↦ sSup (J_word α)
  have hword_props : ∀ α : Fin n₀ → Fin k,
      a_word α ≤ b_word α ∧
      J_word α = Set.Icc (a_word α) (b_word α) ∧
      Set.Icc (a_word α) (b_word α) ⊆ Set.Icc 0 1 ∧
      b_word α - a_word α ≤ δ ∧
      (∀ u ∈ Set.Icc (a_word α) (b_word α), ∀ v ∈ Set.Icc (a_word α) (b_word α),
        |f u - f v| ≤ ((1 + ωf) / c₀) * (b_word α - a_word α)) := by
    intro α
    let w : List (Fin k) := List.ofFn α
    obtain ⟨bα, hbα⟩ := wordMap_contractingSimilitude r O b w
    have hSα_eq : S_word α = contractingSimilitude (wordRatio r w) (wordOrtho O w) bα := by
      dsimp only [S_word]
      rw [hS_fun, hbα]
    have hrα_pos : 0 < wordRatio r w := wordRatio_pos hr0 w
    have hSα_sub : S_word α '' functionGraphOn f (Set.Icc 0 1) ⊆
        functionGraphOn f (Set.Icc 0 1) := by
      dsimp only [S_word]
      rw [hS_fun]
      exact wordMap_image_subset_of_mapsTo _ (fun i ↦ Set.mapsTo_iff_image_subset.mpr (hSG i)) w
    have hSα_cont : Continuous (S_word α) := by
      rw [hSα_eq]
      exact (lipschitzWith_contractingSimilitude hrα_pos.le (wordOrtho O w) bα).continuous
    have hG_comp := isCompact_functionGraphOn isCompact_Icc hf
    have hG_conn := isConnected_functionGraphOn (isConnected_Icc zero_le_one) hf
    have hJ_comp : IsCompact (J_word α) :=
      (hG_comp.image hSα_cont).image (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    have hJ_conn : IsConnected (J_word α) :=
      (hG_conn.image _ hSα_cont.continuousOn).image _
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn
    have hJ_eq : J_word α = Set.Icc (a_word α) (b_word α) :=
      eq_Icc_of_connected_compact hJ_conn hJ_comp
    have hab : a_word α ≤ b_word α := Set.nonempty_Icc.mp (hJ_eq ▸ hJ_conn.nonempty)
    have hsub01 : Set.Icc (a_word α) (b_word α) ⊆ Set.Icc 0 1 := by
      intro u hu
      rw [← hJ_eq] at hu
      obtain ⟨q, hq_img, rfl⟩ := hu
      exact (mem_functionGraphOn_iff.mp (hSα_sub hq_img)).1
    have hosc_raw : ∀ u ∈ Set.Icc (a_word α) (b_word α),
        ∀ v ∈ Set.Icc (a_word α) (b_word α),
        |u - v| ≤ (1 + ωf) * wordRatio r w ∧ |f u - f v| ≤ (1 + ωf) * wordRatio r w := by
      intro u hu v hv
      rw [← hJ_eq] at hu hv
      obtain ⟨_, ⟨p, hpG, rfl⟩, rfl⟩ := hu
      obtain ⟨_, ⟨q, hqG, rfl⟩, rfl⟩ := hv
      have hSpG : S_word α p ∈ functionGraphOn f (Set.Icc 0 1) :=
        hSα_sub (mem_image_of_mem _ hpG)
      have hSqG : S_word α q ∈ functionGraphOn f (Set.Icc 0 1) :=
        hSα_sub (mem_image_of_mem _ hqG)
      have hdist : ‖S_word α p - S_word α q‖ ≤ (1 + ωf) * wordRatio r w := by
        rw [← dist_eq_norm, hSα_eq, dist_contractingSimilitude, abs_of_pos hrα_pos, dist_eq_norm,
          mul_comm]
        exact mul_le_mul_of_nonneg_right (fin2_norm_sub_le_of_mem_graph hf hpG hqG) hrα_pos.le
      have h0_le : |(S_word α p) 0 - (S_word α q) 0| ≤ ‖S_word α p - S_word α q‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (S_word α p - S_word α q) 0
      have h1_le : |(S_word α p) 1 - (S_word α q) 1| ≤ ‖S_word α p - S_word α q‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (S_word α p - S_word α q) 1
      refine ⟨h0_le.trans hdist, ?_⟩
      rw [(mem_functionGraphOn_iff.mp hSpG).2, (mem_functionGraphOn_iff.mp hSqG).2] at h1_le
      exact h1_le.trans hdist
    have hwidth_hi : b_word α - a_word α ≤ δ := by
      have hba := (hosc_raw (b_word α) ⟨hab, le_rfl⟩ (a_word α) ⟨le_rfl, hab⟩).1
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hba
      have hpow := wordRatio_le_pow (fun i ↦ (hr0 i).le) hr_le w
      have hw_len : w.length = n₀ := List.length_ofFn
      rw [hw_len] at hpow
      exact hba.trans ((mul_le_mul_of_nonneg_left hpow h1ω_pos.le).trans hn₀_mul)
    have hwidth_lo : c₀ * wordRatio r w ≤ b_word α - a_word α := by
      have hdiff_le : ∀ p ∈ functionGraphOn f (Set.Icc 0 1),
          ∀ q ∈ functionGraphOn f (Set.Icc 0 1),
          wordRatio r w * |(wordOrtho O w p) 0 - (wordOrtho O w q) 0| ≤ b_word α - a_word α := by
        intro p hp q hq
        have hpJ : (S_word α p) 0 ∈ Set.Icc (a_word α) (b_word α) :=
          hJ_eq ▸ ⟨S_word α p, mem_image_of_mem _ hp, rfl⟩
        have hqJ : (S_word α q) 0 ∈ Set.Icc (a_word α) (b_word α) :=
          hJ_eq ▸ ⟨S_word α q, mem_image_of_mem _ hq, rfl⟩
        have habs : |(S_word α p) 0 - (S_word α q) 0| ≤ b_word α - a_word α := by
          rw [abs_sub_le_iff]
          constructor <;> linarith [hpJ.1, hpJ.2, hqJ.1, hqJ.2]
        have heq : (S_word α p) 0 - (S_word α q) 0 =
            wordRatio r w * ((wordOrtho O w p) 0 - (wordOrtho O w q) 0) := by
          simp only [hSα_eq, contractingSimilitude_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          ring
        rwa [heq, abs_mul, abs_of_pos hrα_pos] at habs
      let e0 : EuclideanSpace ℝ (Fin 2) := !₂[0, f 0]
      let e1 : EuclideanSpace ℝ (Fin 2) := !₂[1, f 1]
      have he0 : e0 ∈ functionGraphOn f (Set.Icc 0 1) :=
        mem_functionGraphOn_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, by simp [e0]⟩
      have he1 : e1 ∈ functionGraphOn f (Set.Icc 0 1) :=
        mem_functionGraphOn_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, by simp [e1]⟩
      rcases hR w with hO | hO | hO | hO
      · have hstep := hdiff_le e1 he1 e0 he0
        rw [hO] at hstep
        simp only [LinearIsometryEquiv.coe_refl, id_eq, e1, e0, Matrix.cons_val_zero, sub_zero,
          abs_one, mul_one] at hstep
        exact (mul_le_mul_of_nonneg_right (min_le_left 1 wR) hrα_pos.le).trans
          (by linarith)
      · have hstep := hdiff_le e1 he1 e0 he0
        rw [hO] at hstep
        simp only [LinearIsometryEquiv.coe_neg, PiLp.neg_apply, e1, e0, Matrix.cons_val_zero,
          neg_zero, sub_zero, abs_neg, abs_one, mul_one] at hstep
        exact (mul_le_mul_of_nonneg_right (min_le_left 1 wR) hrα_pos.le).trans
          (by linarith)
      · have hstep := hdiff_le pR hpR qR hqR
        rw [hO] at hstep
        exact (mul_le_mul_of_nonneg_right (min_le_right 1 wR) hrα_pos.le).trans
          (by simpa [wR, mul_comm] using hstep)
      · have hstep := hdiff_le pR hpR qR hqR
        rw [hO] at hstep
        simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg,
          PiLp.neg_apply] at hstep
        have habs_neg : |-(R pR) 0 - -(R qR) 0| = |(R pR) 0 - (R qR) 0| := by
          rw [show -(R pR) 0 - -(R qR) 0 = -((R pR) 0 - (R qR) 0) by ring, abs_neg]
        rw [habs_neg] at hstep
        exact (mul_le_mul_of_nonneg_right (min_le_right 1 wR) hrα_pos.le).trans
          (by simpa [wR, mul_comm] using hstep)
    refine ⟨hab, hJ_eq, hsub01, hwidth_hi, fun u hu v hv ↦ ?_⟩
    have hfu := (hosc_raw u hu v hv).2
    have hr_le_div : wordRatio r w ≤ (b_word α - a_word α) / c₀ :=
      (le_div_iff₀ hc₀_pos).mpr (by linarith)
    calc |f u - f v| ≤ (1 + ωf) * wordRatio r w := hfu
      _ ≤ (1 + ωf) * ((b_word α - a_word α) / c₀) :=
          mul_le_mul_of_nonneg_left hr_le_div h1ω_pos.le
      _ = ((1 + ωf) / c₀) * (b_word α - a_word α) := by ring
  have hcov : Set.Icc x y ⊆
      ⋃ α ∈ (Finset.univ : Finset (Fin n₀ → Fin k)), Set.Icc (a_word α) (b_word α) := by
    intro z hz
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    have hp_mem : (!₂[z, f z] : EuclideanSpace ℝ (Fin 2)) ∈ functionGraphOn f (Set.Icc 0 1) :=
      mem_functionGraphOn_iff.mpr ⟨hz01, by simp⟩
    rw [iUnion_wordMap_image_eq S hG_eq n₀, Set.mem_iUnion] at hp_mem
    obtain ⟨α, hα⟩ := hp_mem
    have hzJ : z ∈ J_word α := ⟨!₂[z, f z], hα, rfl⟩
    rw [(hword_props α).2.1] at hzJ
    exact Set.mem_iUnion₂.mpr ⟨α, Finset.mem_univ α, hzJ⟩
  obtain ⟨m, g, hm_pos, _, hnonempty_g, ha_mono, _, hx_cov, hy_cov, hadj, _, _, hsum⟩ :=
    exists_minimal_subcover_Icc hxy_lt (fun α _ ↦ (hword_props α).1)
      (fun α _ ↦ (hword_props α).2.2.2.1) hcov
  have hsum4 : ∑ j : Fin m, (b_word (g j) - a_word (g j)) ≤ 4 * δ :=
    sum_sub_le_four_mul_of_le hsum le_rfl
  have hchain_bound := abs_sub_le_sum_osc_of_chain hm_pos (hx_cov ⟨0, hm_pos⟩ hm_pos rfl)
    (hy_cov hm_pos) ha_mono hadj hnonempty_g fun j u hu v hv ↦
    (hword_props (g j)).2.2.2.2 u hu v hv
  rw [abs_sub_comm x y, abs_of_pos hδ_pos]
  calc |f x - f y|
      ≤ ∑ j : Fin m, ((1 + ωf) / c₀) * (b_word (g j) - a_word (g j)) := hchain_bound
    _ = ((1 + ωf) / c₀) * ∑ j : Fin m, (b_word (g j) - a_word (g j)) := by
        rw [Finset.mul_sum]
    _ ≤ ((1 + ωf) / c₀) * (4 * δ) :=
        mul_le_mul_of_nonneg_left hsum4 (by positivity)
    _ = 4 * ((1 + ωf) / c₀) * δ := by ring

/-- General `O(2)` Vitali covering proposition (`\label{prop:Vitalicovering}`): if `f` is
continuous on `[0, 1]` and its graph satisfies `IsSelfSimilar`, then `f` is Lipschitz on
`[0, 1]`. -/
theorem prop_Vitalicovering {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hself : IsSelfSimilar (functionGraphOn f (Set.Icc 0 1))) :
    ∃ C : ℝ≥0, LipschitzOnWith C f (Set.Icc 0 1) := by
  by_cases haff : IsAffineOn f (Set.Icc 0 1)
  · rw [isAffineOn_iff] at haff
    obtain ⟨a, c, hac⟩ := haff
    refine ⟨⟨|a|, abs_nonneg a⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq, hac x hx, hac y hy]
    change |(a * x + c) - (a * y + c)| ≤ |a| * |x - y|
    rw [show (a * x + c) - (a * y + c) = a * (x - y) by ring, abs_mul]
  · rw [isSelfSimilar_iff] at hself
    obtain ⟨_, k, S, hk_pos, hS_con, hG_eq⟩ := hself
    choose r O b hr0 hr1 hS_eq using fun i ↦ isContractingSimilitude_iff.mp (hS_con i)
    have hSG : ∀ i, contractingSimilitude (r i) (O i) (b i) ''
        functionGraphOn f (Set.Icc 0 1) ⊆ functionGraphOn f (Set.Icc 0 1) := by
      intro i
      rw [← hS_eq i]
      calc S i '' functionGraphOn f (Set.Icc 0 1)
          ⊆ ⋃ j, S j '' functionGraphOn f (Set.Icc 0 1) :=
            Set.subset_iUnion (fun j ↦ S j '' functionGraphOn f (Set.Icc 0 1)) i
        _ = functionGraphOn f (Set.Icc 0 1) := hG_eq.symm
    have hS_fun : S = fun i ↦ contractingSimilitude (r i) (O i) (b i) := funext hS_eq
    obtain ⟨R, hR⟩ := exists_pair_ortho_covering_wordOrtho hf hr0 hr1 hSG
    obtain ⟨pR, hpR, qR, hqR, hRne⟩ := exists_firstCoord_ne_of_not_isAffineOn haff R
    let wR : ℝ := |(R pR) 0 - (R qR) 0|
    have hwR_pos : 0 < wR := abs_pos.mpr (sub_ne_zero.mpr hRne)
    let c₀ : ℝ := min 1 wR
    have hc₀_pos : 0 < c₀ := lt_min one_pos hwR_pos
    let ωf : ℝ := oscillationOn f (Set.Icc 0 1)
    have hωf_nonneg : 0 ≤ ωf := oscillationOn_nonneg f (Set.Icc 0 1)
    let K : ℝ≥0 := ⟨4 * ((1 + ωf) / c₀), by positivity⟩
    refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    change |f x - f y| ≤ 4 * ((1 + ωf) / c₀) * |x - y|
    rcases le_total x y with hxy | hyx
    · exact prop_Vitalicovering_le hf hk_pos hG_eq r O b hr0 hr1 hS_fun hSG R hR hpR hqR
        hc₀_pos hx hy hxy
    · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y]
      exact prop_Vitalicovering_le hf hk_pos hG_eq r O b hr0 hr1 hS_fun hSG R hR hpR hqR
        hc₀_pos hy hx hyx

end GeneralLipschitz

/-! ### Section 4: Affine Rescaling Helper on Arbitrary Compact Intervals -/

section AffineRescaling

/-- Affine rescaling of `f : ℝ → ℝ` from `[a₀, b₀]` to `[0, 1]`, given by
`t ↦ (b₀ - a₀)⁻¹ * f (a₀ + (b₀ - a₀) * t)`. -/
noncomputable def rescaledGraphFun (f : ℝ → ℝ) (a₀ b₀ t : ℝ) : ℝ :=
  (b₀ - a₀)⁻¹ * f (a₀ + (b₀ - a₀) * t)

/-- Definitional unfolding of `Papers.arxiv_2410_12962.rescaledGraphFun`. -/
theorem rescaledGraphFun_def (f : ℝ → ℝ) (a₀ b₀ : ℝ) :
    rescaledGraphFun f a₀ b₀ = fun t ↦ (b₀ - a₀)⁻¹ * f (a₀ + (b₀ - a₀) * t) := by rfl

@[simp, grind =]
theorem rescaledGraphFun_apply (f : ℝ → ℝ) (a₀ b₀ t : ℝ) :
    rescaledGraphFun f a₀ b₀ t = (b₀ - a₀)⁻¹ * f (a₀ + (b₀ - a₀) * t) := by rfl

/-- Rescaling a continuous function on `[a₀, b₀]` (`a₀ < b₀`) yields a continuous function on
`[0, 1]`. -/
theorem continuousOn_rescaledGraphFun {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (hf : ContinuousOn f (Set.Icc a₀ b₀)) :
    ContinuousOn (rescaledGraphFun f a₀ b₀) (Set.Icc 0 1) := by
  have hL : 0 < b₀ - a₀ := sub_pos.mpr hab
  have haff : Continuous (fun t : ℝ ↦ a₀ + (b₀ - a₀) * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hmaps : Set.MapsTo (fun t : ℝ ↦ a₀ + (b₀ - a₀) * t) (Set.Icc 0 1) (Set.Icc a₀ b₀) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · linarith [mul_nonneg hL.le ht.1]
    · linarith [mul_le_mul_of_nonneg_left ht.2 hL.le]
  rw [rescaledGraphFun_def]
  exact continuousOn_const.mul (hf.comp haff.continuousOn hmaps)

/-- Affineness is invariant under `rescaledGraphFun` on `[a₀, b₀]` when `a₀ < b₀`. -/
theorem isAffineOn_rescaledGraphFun_iff {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    IsAffineOn (rescaledGraphFun f a₀ b₀) (Set.Icc 0 1) ↔ IsAffineOn f (Set.Icc a₀ b₀) := by
  have hL : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hL_pos : 0 < b₀ - a₀ := sub_pos.mpr hab
  rw [isAffineOn_iff, isAffineOn_iff]
  constructor
  · rintro ⟨a, c, haff⟩
    refine ⟨a, (b₀ - a₀) * c - a * a₀, fun x hx ↦ ?_⟩
    let t : ℝ := (x - a₀) / (b₀ - a₀)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hL_pos.le, (div_le_one hL_pos).mpr (by linarith [hx.2])⟩
    have hxt : a₀ + (b₀ - a₀) * t = x := by
      dsimp only [t]
      field_simp [hL]
      ring
    have hres := haff t ht
    rw [rescaledGraphFun_apply, hxt] at hres
    have hmul : f x = (b₀ - a₀) * (a * t + c) := by
      calc f x = (b₀ - a₀) * ((b₀ - a₀)⁻¹ * f x) := by field_simp [hL]
        _ = (b₀ - a₀) * (a * t + c) := by rw [hres]
    rw [hmul]
    dsimp only [t]
    field_simp [hL]
    ring
  · rintro ⟨a, c, haff⟩
    refine ⟨a, (b₀ - a₀)⁻¹ * (a * a₀ + c), fun t ht ↦ ?_⟩
    have hxt : a₀ + (b₀ - a₀) * t ∈ Set.Icc a₀ b₀ :=
      ⟨by linarith [mul_nonneg hL_pos.le ht.1],
       by linarith [mul_le_mul_of_nonneg_left ht.2 hL_pos.le]⟩
    rw [rescaledGraphFun_apply, haff _ hxt]
    field_simp [hL]
    ring

private noncomputable def rescaleDown (a₀ b₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (b₀ - a₀)⁻¹ • (p - !₂[a₀, 0])

private noncomputable def rescaleUp (a₀ b₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (b₀ - a₀) • q + !₂[a₀, 0]

private lemma rescaleDown_continuous (a₀ b₀ : ℝ) : Continuous (rescaleDown a₀ b₀) := by
  change Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ (b₀ - a₀)⁻¹ • (p - !₂[a₀, 0]))
  fun_prop

private lemma rescaleUp_continuous (a₀ b₀ : ℝ) : Continuous (rescaleUp a₀ b₀) := by
  change Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ (b₀ - a₀) • q + !₂[a₀, 0])
  fun_prop

private lemma rescaleDown_rescaleUp {a₀ b₀ : ℝ} (hab : a₀ < b₀) (q : EuclideanSpace ℝ (Fin 2)) :
    rescaleDown a₀ b₀ (rescaleUp a₀ b₀ q) = q := by
  have hL : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
  dsimp only [rescaleDown, rescaleUp]
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hL, one_smul]

private lemma rescaleUp_rescaleDown {a₀ b₀ : ℝ} (hab : a₀ < b₀) (p : EuclideanSpace ℝ (Fin 2)) :
    rescaleUp a₀ b₀ (rescaleDown a₀ b₀ p) = p := by
  have hL : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
  dsimp only [rescaleDown, rescaleUp]
  rw [smul_smul, mul_inv_cancel₀ hL, one_smul, sub_add_cancel]

private lemma rescaleDown_image_functionGraphOn {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    rescaleDown a₀ b₀ '' functionGraphOn f (Set.Icc a₀ b₀) =
      functionGraphOn (rescaledGraphFun f a₀ b₀) (Set.Icc 0 1) := by
  have hL_pos : 0 < b₀ - a₀ := sub_pos.mpr hab
  have hL : b₀ - a₀ ≠ 0 := hL_pos.ne'
  ext q
  simp only [mem_image, mem_functionGraphOn_iff, rescaledGraphFun_apply]
  constructor
  · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
    have hq0_eq : (rescaleDown a₀ b₀ p) 0 = (b₀ - a₀)⁻¹ * (p 0 - a₀) := by
      simp [rescaleDown]
    have hq1_eq : (rescaleDown a₀ b₀ p) 1 = (b₀ - a₀)⁻¹ * p 1 := by
      simp [rescaleDown]
    have hxt : a₀ + (b₀ - a₀) * ((b₀ - a₀)⁻¹ * (p 0 - a₀)) = p 0 := by
      field_simp [hL]
      ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hq0_eq]
      exact mul_nonneg (inv_nonneg.mpr hL_pos.le) (sub_nonneg.mpr hp0.1)
    · rw [hq0_eq, ← div_eq_inv_mul]
      exact (div_le_one hL_pos).mpr (by linarith [hp0.2])
    · rw [hq1_eq, hq0_eq, hxt, hp1]
  · rintro ⟨hq0, hq1⟩
    refine ⟨rescaleUp a₀ b₀ q, ⟨⟨?_, ?_⟩, ?_⟩, rescaleDown_rescaleUp hab q⟩
    · have hp0 : (rescaleUp a₀ b₀ q) 0 = (b₀ - a₀) * q 0 + a₀ := by simp [rescaleUp]
      rw [hp0]
      linarith [mul_nonneg hL_pos.le hq0.1]
    · have hp0 : (rescaleUp a₀ b₀ q) 0 = (b₀ - a₀) * q 0 + a₀ := by simp [rescaleUp]
      rw [hp0]
      linarith [mul_le_mul_of_nonneg_left hq0.2 hL_pos.le]
    · have hp0 : (rescaleUp a₀ b₀ q) 0 = a₀ + (b₀ - a₀) * q 0 := by
        simp [rescaleUp, add_comm]
      have hp1 : (rescaleUp a₀ b₀ q) 1 = (b₀ - a₀) * q 1 := by simp [rescaleUp]
      rw [hp0, hp1, hq1]
      field_simp [hL]

private lemma rescaleUp_image_functionGraphOn {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    rescaleUp a₀ b₀ '' functionGraphOn (rescaledGraphFun f a₀ b₀) (Set.Icc 0 1) =
      functionGraphOn f (Set.Icc a₀ b₀) := by
  rw [← rescaleDown_image_functionGraphOn hab, ← image_comp]
  ext p
  simp [rescaleUp_rescaleDown hab]

private lemma rescaleDown_comp_contractingSimilitude_comp_rescaleUp {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (r : ℝ) (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin 2)) :
    rescaleDown a₀ b₀ ∘ contractingSimilitude r O b ∘ rescaleUp a₀ b₀ =
      contractingSimilitude r O
        ((b₀ - a₀)⁻¹ • (r • O !₂[a₀, 0] + b - !₂[a₀, 0])) := by
  have hL : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
  ext q i
  simp only [Function.comp_apply, rescaleDown, rescaleUp, contractingSimilitude_apply, map_add,
    map_smul, smul_add, smul_sub, smul_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hcancel : (b₀ - a₀)⁻¹ * (r * (b₀ - a₀)) = r := by
    field_simp [hL]
  rw [hcancel]
  ring

private lemma rescaleUp_comp_contractingSimilitude_comp_rescaleDown {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (r : ℝ) (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin 2)) :
    rescaleUp a₀ b₀ ∘ contractingSimilitude r O b ∘ rescaleDown a₀ b₀ =
      contractingSimilitude r O
        ((b₀ - a₀) • b + !₂[a₀, 0] - r • O !₂[a₀, 0]) := by
  have hL : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
  ext p i
  simp only [Function.comp_apply, rescaleDown, rescaleUp, contractingSimilitude_apply, map_sub,
    map_smul, smul_add, smul_sub, smul_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hcancel : (b₀ - a₀) * (r * (b₀ - a₀)⁻¹) = r := by
    field_simp [hL]
  rw [hcancel]
  ring

private lemma image_iUnion_conj {X : Type*} {k : ℕ} (φ ψ : X → X)
    (hcomp : ψ ∘ φ = id) {G₁ G₂ : Set X} (hG12 : φ '' G₁ = G₂)
    (S : Fin k → X → X) (hG : G₁ = ⋃ i, S i '' G₁) :
    G₂ = ⋃ i, (φ ∘ S i ∘ ψ) '' G₂ := by
  rw [← hG12]
  conv_lhs => rw [hG]
  rw [image_iUnion]
  refine iUnion_congr fun i ↦ ?_
  rw [image_comp, image_comp, ← image_comp ψ φ, hcomp, image_id]

/-- Self-similarity is preserved when rescaling a function graph from `[a₀, b₀]` (`a₀ < b₀`) to
`[0, 1]`. -/
theorem isSelfSimilar_rescaledGraphFun_iff {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    IsSelfSimilar (functionGraphOn (rescaledGraphFun f a₀ b₀) (Set.Icc 0 1)) ↔
      IsSelfSimilar (functionGraphOn f (Set.Icc a₀ b₀)) := by
  constructor
  · intro hself
    rw [isSelfSimilar_iff] at hself ⊢
    obtain ⟨hcomp, k, S, hk_pos, hS_con, hG_eq⟩ := hself
    refine ⟨?_, k, fun i ↦ rescaleUp a₀ b₀ ∘ S i ∘ rescaleDown a₀ b₀, hk_pos, ?_, ?_⟩
    · rw [← rescaleUp_image_functionGraphOn hab]
      exact hcomp.image (rescaleUp_continuous a₀ b₀)
    · intro i
      dsimp only
      obtain ⟨r, O, b, hr0, hr1, hSi⟩ := isContractingSimilitude_iff.mp (hS_con i)
      rw [hSi, rescaleUp_comp_contractingSimilitude_comp_rescaleDown hab]
      exact isContractingSimilitude_contractingSimilitude hr0 hr1 O _
    · exact image_iUnion_conj (rescaleUp a₀ b₀) (rescaleDown a₀ b₀)
        (funext (rescaleDown_rescaleUp hab)) (rescaleUp_image_functionGraphOn hab) S hG_eq
  · intro hself
    rw [isSelfSimilar_iff] at hself ⊢
    obtain ⟨hcomp, k, S, hk_pos, hS_con, hG_eq⟩ := hself
    refine ⟨?_, k, fun i ↦ rescaleDown a₀ b₀ ∘ S i ∘ rescaleUp a₀ b₀, hk_pos, ?_, ?_⟩
    · rw [← rescaleDown_image_functionGraphOn hab]
      exact hcomp.image (rescaleDown_continuous a₀ b₀)
    · intro i
      dsimp only
      obtain ⟨r, O, b, hr0, hr1, hSi⟩ := isContractingSimilitude_iff.mp (hS_con i)
      rw [hSi, rescaleDown_comp_contractingSimilitude_comp_rescaleUp hab]
      exact isContractingSimilitude_contractingSimilitude hr0 hr1 O _
    · exact image_iUnion_conj (rescaleDown a₀ b₀) (rescaleUp a₀ b₀)
        (funext (rescaleUp_rescaleDown hab)) (rescaleDown_image_functionGraphOn hab) S hG_eq

/-- Self-similarity of a graph on `[a₀, b₀]` (`a₀ < b₀`) implies self-similarity of its affine
rescaling `rescaledGraphFun f a₀ b₀` on `[0, 1]`. -/
theorem isSelfSimilar_rescaledGraphFun {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (hself : IsSelfSimilar (functionGraphOn f (Set.Icc a₀ b₀))) :
    IsSelfSimilar (functionGraphOn (rescaledGraphFun f a₀ b₀) (Set.Icc 0 1)) :=
  (isSelfSimilar_rescaledGraphFun_iff hab).mpr hself

/-- Rotation-similitude self-similarity is preserved when rescaling a function graph from `[a₀, b₀]`
(`a₀ < b₀`) to `[0, 1]`. -/
theorem isSelfSimilarRot_rescaledGraphFun_iff {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    IsSelfSimilarRot (functionGraphOn (rescaledGraphFun f a₀ b₀) (Set.Icc 0 1)) ↔
      IsSelfSimilarRot (functionGraphOn f (Set.Icc a₀ b₀)) := by
  constructor
  · intro hself
    rw [isSelfSimilarRot_iff] at hself ⊢
    obtain ⟨hcomp, k, S, hk_pos, hS_rot, hG_eq⟩ := hself
    refine ⟨?_, k, fun i ↦ rescaleUp a₀ b₀ ∘ S i ∘ rescaleDown a₀ b₀, hk_pos, ?_, ?_⟩
    · rw [← rescaleUp_image_functionGraphOn hab]
      exact hcomp.image (rescaleUp_continuous a₀ b₀)
    · intro i
      dsimp only
      obtain ⟨r, θ, b, hr0, hr1, hSi⟩ := isRotSimilitude_iff.mp (hS_rot i)
      rw [hSi, rescaleUp_comp_contractingSimilitude_comp_rescaleDown hab]
      exact isRotSimilitude_iff.mpr ⟨r, θ, _, hr0, hr1, rfl⟩
    · exact image_iUnion_conj (rescaleUp a₀ b₀) (rescaleDown a₀ b₀)
        (funext (rescaleDown_rescaleUp hab)) (rescaleUp_image_functionGraphOn hab) S hG_eq
  · intro hself
    rw [isSelfSimilarRot_iff] at hself ⊢
    obtain ⟨hcomp, k, S, hk_pos, hS_rot, hG_eq⟩ := hself
    refine ⟨?_, k, fun i ↦ rescaleDown a₀ b₀ ∘ S i ∘ rescaleUp a₀ b₀, hk_pos, ?_, ?_⟩
    · rw [← rescaleDown_image_functionGraphOn hab]
      exact hcomp.image (rescaleDown_continuous a₀ b₀)
    · intro i
      dsimp only
      obtain ⟨r, θ, b, hr0, hr1, hSi⟩ := isRotSimilitude_iff.mp (hS_rot i)
      rw [hSi, rescaleDown_comp_contractingSimilitude_comp_rescaleUp hab]
      exact isRotSimilitude_iff.mpr ⟨r, θ, _, hr0, hr1, rfl⟩
    · exact image_iUnion_conj (rescaleDown a₀ b₀) (rescaleUp a₀ b₀)
        (funext (rescaleUp_rescaleDown hab)) (rescaleDown_image_functionGraphOn hab) S hG_eq

/-- Rotation-similitude self-similarity of a graph on `[a₀, b₀]` (`a₀ < b₀`) implies
rotation-similitude self-similarity of `rescaledGraphFun f a₀ b₀` on `[0, 1]`. -/
theorem isSelfSimilarRot_rescaledGraphFun {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (hself : IsSelfSimilarRot (functionGraphOn f (Set.Icc a₀ b₀))) :
    IsSelfSimilarRot (functionGraphOn (rescaledGraphFun f a₀ b₀) (Set.Icc 0 1)) :=
  (isSelfSimilarRot_rescaledGraphFun_iff hab).mpr hself

/-- Lipschitz continuity on an arbitrary compact interval `[a₀, b₀]` (`a₀ ≤ b₀`) for any
continuous function whose graph on `[a₀, b₀]` is self-similar. -/
theorem lipschitzOnWith_of_isSelfSimilar_Icc {f : ℝ → ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hf : ContinuousOn f (Set.Icc a₀ b₀))
    (hself : IsSelfSimilar (functionGraphOn f (Set.Icc a₀ b₀))) :
    ∃ C : ℝ≥0, LipschitzOnWith C f (Set.Icc a₀ b₀) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [Set.Icc_self, Set.mem_singleton_iff] at hx hy
    subst hx hy
    simp
  · obtain ⟨C, hC⟩ := prop_Vitalicovering (continuousOn_rescaledGraphFun hlt hf)
      (isSelfSimilar_rescaledGraphFun hlt hself)
    refine ⟨C, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hL : 0 < b₀ - a₀ := sub_pos.mpr hlt
    let tx : ℝ := (x - a₀) / (b₀ - a₀)
    let ty : ℝ := (y - a₀) / (b₀ - a₀)
    have htx : tx ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hL.le, (div_le_one hL).mpr (by linarith [hx.2])⟩
    have hty : ty ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hy.1) hL.le, (div_le_one hL).mpr (by linarith [hy.2])⟩
    have hdist := hC.dist_le_mul tx htx ty hty
    rw [Real.dist_eq, Real.dist_eq, rescaledGraphFun_apply, rescaledGraphFun_apply] at hdist
    have hxt : a₀ + (b₀ - a₀) * tx = x := by
      dsimp only [tx]
      field_simp [hL.ne']
      ring
    have hyt : a₀ + (b₀ - a₀) * ty = y := by
      dsimp only [ty]
      field_simp [hL.ne']
      ring
    rw [hxt, hyt, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL)] at hdist
    have htxy : |tx - ty| = (b₀ - a₀)⁻¹ * |x - y| := by
      rw [show tx - ty = (b₀ - a₀)⁻¹ * (x - y) by
        dsimp only [tx, ty]
        field_simp [hL.ne']
        ring, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    rw [htxy, mul_left_comm] at hdist
    rw [Real.dist_eq, Real.dist_eq]
    exact le_of_mul_le_mul_left hdist (inv_pos.mpr hL)

end AffineRescaling

end Papers.arxiv_2410_12962
