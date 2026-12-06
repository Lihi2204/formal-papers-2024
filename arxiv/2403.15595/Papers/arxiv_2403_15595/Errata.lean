module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.SubspaceDegrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Statement and Proof Discrepancies in `arXiv:2403.15595v1`

Formalizes concrete, non-vacuous counterexamples on canonical carriers (`Bool`, `ℝ × ℝ`, and
`unitInterval`) documenting the statement and proof discrepancies in the compiled source of
`arXiv:2403.15595v1` (with the `CantorCircleBouquet` witness placed in `SectionFiveExamples.lean`):

1. **Continuum definition omits connectedness (Section 2, `main.tex:86`)**:
   `main.tex` defines a continuum merely as a compact space with more than one point. The discrete
   two-point space `Bool` satisfies `CompactSpace Bool` and `Nontrivial Bool`, yet fails
   `ConnectedSpace Bool`, `(⊤ : NonemptyCompacts Bool) ∉ subcontinuaHyperspace Bool`, and
   `({true} : NonemptyCompacts Bool) ∉ meagerCompacts Bool`, while
   `({true} : NonemptyCompacts Bool) ∈ ccHyperspace Bool 1`.
2. **Coordinate typo `(-1, 0)` for `(0, -1)` (`main.tex:509`, referencing Example 3.9)**:
   In the two-sided topologist's sine curve `dosenosSet : Set (ℝ × ℝ)`, the point `(-1, 0)` does
   not belong to `dosenosSet` since `Real.sin (-1) = -Real.sin 1 < 0`, whereas the intended
   limit-bar endpoint `(0, -1)` lies in `dosenosSet`.
3. **Proof discrepancy in Lemma 3.19 reverse implication (`main.tex:606`)**:
   Taking `n = 2` on `unitInterval`, `A = {0, 1}`, `B = {1 / 2}`, `y = 1 / 3`,
   `V_y = Icc (1 / 4) (5 / 12)`, `U = (V_y ∪ B)ᶜ`, and `V = U`, the open neighborhood `V`
   satisfies `A ⊆ V ⊆ U` and `ENat.card (ConnectedComponents ↥(Vᶜ : Set unitInterval)) ≤ 2`,
   yet `connectedComponentIn (Vᶜ : Set unitInterval) y = V_y` is disjoint from `B`.
4. **Ambient-interior boundary discrepancy in `CC_n^k` (`main.tex:657`)**:
   Under the literal predicate `IsLiteralCCk` using the ambient interior `interior D` in `X`,
   `({(0 : unitInterval)} : NonemptyCompacts unitInterval) ∈ ccHyperspace unitInterval 1` holds,
   yet `¬ IsLiteralCCk unitInterval 1 r {(0 : unitInterval)}` for every `r ≤ 1 / 2`.
5. **Aposyndesis wording in Example 5.16 (`main.tex:973–975`)**:
   `main.tex:974` states that `(C × S^1) / (C × {q})` is "not aposyndetic at `[C × {q}]`", whereas
   `isAposyndeticAt_cantorCircleBase` (`SectionFiveExamples.lean`) proves it *is* aposyndetic at
   `cantorCircleBase` and instead fails aposyndesis *with respect to* `{cantorCircleBase}` (and
   global aposyndesis), as stated in `cantorCircleBouquet_singletons_eq`.

## Main declarations

- **Connectedness omission on `Bool`**: `bool_compact_nontrivial_not_connected`,
  `bool_not_isContinuum_univ`, `top_notMem_subcontinuaHyperspace_bool`,
  `bool_not_isDegQ7_one`, `true_notMem_meagerCompacts_bool`, `true_mem_ccHyperspace_one_bool`.
- **Two-sided topologist's sine curve**: `dosenosSet`, `dosenosSet_def`, `mem_dosenosSet_iff`,
  `neg_one_zero_notMem_dosenosSet`, `zero_neg_one_mem_dosenosSet`,
  `neg_one_sin_neg_one_mem_dosenosSet`.
- **Reverse step discrepancy in Lemma 3.19**: `lemacc_reverse_A_satisfies_open_shrink`,
  `lemacc_reverse_step_counterexample`.
- **Ambient-interior discrepancy in `CC_n^k`**: `IsLiteralCCk`, `isLiteralCCk_def`,
  `isLiteralCCk_iff`, `exists_mem_not_mem_interior_subset_of_isClosed`,
  `not_isLiteralCCk_zero_unitInterval_of_le`, `not_isLiteralCCk_zero_unitInterval`,
  `not_isLiteralCCk_zero_unitInterval_inv`, `zero_mem_ccHyperspace_one_and_not_isLiteralCCk`.

## Formalization Notes

Documents the compiled-source discrepancies above under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace

/-! ### Section 1: Continuum Definition Omitting Connectedness (`Bool` Witness) -/

section ContinuumConnectednessDiscrepancy

/-- The discrete two-point space `Bool` is compact and nontrivial yet not connected, showing
that connectedness is an essential standing hypothesis in the definition of a continuum. -/
theorem bool_compact_nontrivial_not_connected :
    CompactSpace Bool ∧ Nontrivial Bool ∧ ¬ ConnectedSpace Bool := by
  refine ⟨inferInstance, inferInstance, fun h ↦ ?_⟩
  have huniv : ({true} : Set Bool) = univ :=
    (isClopen_discrete ({true} : Set Bool)).eq_univ ⟨true, rfl⟩
  exact Bool.false_ne_true (mem_singleton_iff.mp (huniv ▸ mem_univ false))

/-- `Set.univ` in `Bool` is not a continuum under `IsContinuum`, even though `Bool` is compact
and has more than one point. -/
theorem bool_not_isContinuum_univ : ¬ IsContinuum (univ : Set Bool) := fun h ↦
  bool_compact_nontrivial_not_connected.2.2 (connectedSpace_iff_univ.mpr h.isConnected)

/-- The top compact set `⊤` of `Bool` fails to lie in `subcontinuaHyperspace Bool`, contrasting
with connectedness of $C_1(X)$ spaces. -/
theorem top_notMem_subcontinuaHyperspace_bool :
    (⊤ : NonemptyCompacts Bool) ∉ subcontinuaHyperspace Bool := by
  rw [mem_subcontinuaHyperspace_iff, NonemptyCompacts.coe_top]
  exact fun h ↦ bool_not_isContinuum_univ ⟨univ_nonempty, isCompact_univ, h⟩

/-- The disconnected compact nontrivial space `Bool` fails degree `1$-$Q7$`. -/
theorem bool_not_isDegQ7_one : ¬ IsDegQ7 Bool 1 := by
  rw [isDegQ7_iff, Nat.cast_one, ENat.card_le_one_iff_subsingleton]
  rintro ⟨-, hsub⟩
  have hpre : PreconnectedSpace Bool := preconnectedSpace_iff_connectedComponent.mpr fun x ↦
    eq_univ_iff_forall.mpr fun y ↦ ConnectedComponents.coe_eq_coe'.mp (Subsingleton.elim _ _)
  exact bool_compact_nontrivial_not_connected.2.2
    (ConnectedSpace.mk (toPreconnectedSpace := hpre) (toNonempty := ⟨true⟩))

/-- Without connectedness, singletons need not lie in `meagerCompacts`: `{true}` has nonempty
interior in `Bool` (contrasting with `zero_mem_meagerCompacts_unitInterval`). -/
theorem true_notMem_meagerCompacts_bool :
    ({true} : NonemptyCompacts Bool) ∉ meagerCompacts Bool := by
  rw [mem_meagerCompacts_iff, NonemptyCompacts.coe_singleton,
    (isOpen_discrete ({true} : Set Bool)).interior_eq]
  exact singleton_ne_empty true

/-- In `Bool`, `{true}` belongs to `ccHyperspace Bool 1` even though `Bool` is disconnected
(while in `unitInterval`, `{0} ∈ ccHyperspace unitInterval 1` holds alongside connectedness). -/
theorem true_mem_ccHyperspace_one_bool :
    ({true} : NonemptyCompacts Bool) ∈ ccHyperspace Bool 1 := by
  refine mem_ccHyperspace_iff.mpr
    (Or.inr ((isDegQ1_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl).mpr ?_))
  refine ⟨{false}, singleton_nonempty false, finite_singleton false,
    singleton_subset_iff.mpr Bool.false_ne_true, (ncard_singleton false).le, fun x hx ↦ ?_⟩
  have hxf : x = false := Bool.eq_false_of_ne_true hx
  refine ⟨{false}, ⟨singleton_nonempty false, isCompact_singleton, isConnected_singleton⟩,
    singleton_subset_iff.mpr Bool.false_ne_true, ?_, ⟨false, rfl, rfl⟩⟩
  rw [(isOpen_discrete ({false} : Set Bool)).interior_eq]
  exact hxf

end ContinuumConnectednessDiscrepancy

/-! ### Section 2: Coordinate Typo `(-1, 0)` vs `(0, -1)` (`dosenosSet`) -/

section DosenosCoordinateDiscrepancy

/-- The two-sided topologist's sine curve in `ℝ × ℝ` from Example 3.9. -/
def dosenosSet : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-1 : ℝ) 1 \ {0} ∧ p.2 = Real.sin (1 / p.1)} ∪
    {p | p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1}

lemma dosenosSet_def : dosenosSet =
    {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1 \ {0} ∧ p.2 = Real.sin (1 / p.1)} ∪
      {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1} := by
  rfl

@[simp, grind =] lemma mem_dosenosSet_iff {p : ℝ × ℝ} :
    p ∈ dosenosSet ↔
      (p.1 ∈ Icc (-1 : ℝ) 1 \ {0} ∧ p.2 = Real.sin (1 / p.1)) ∨
        (p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1) := by
  rw [dosenosSet_def]
  rfl

/-- The coordinate pair `(-1, 0)` does not belong to `dosenosSet` because
`Real.sin (-1) = -Real.sin 1 < 0`. -/
theorem neg_one_zero_notMem_dosenosSet : ((-1 : ℝ), (0 : ℝ)) ∉ dosenosSet := by
  rw [mem_dosenosSet_iff]
  rintro (⟨-, hsin⟩ | ⟨h0, -⟩)
  · have hsin1_pos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
    have hsin_neg1 : Real.sin (1 / (-1 : ℝ)) = -Real.sin 1 := by
      rw [div_neg, div_one, Real.sin_neg]
    linarith
  · norm_num at h0

/-- The intended boundary endpoint `(0, -1)` of the limit segment belongs to `dosenosSet`. -/
theorem zero_neg_one_mem_dosenosSet : ((0 : ℝ), (-1 : ℝ)) ∈ dosenosSet :=
  mem_dosenosSet_iff.mpr (Or.inr ⟨rfl, by norm_num⟩)

/-- The actual point of `dosenosSet` with first coordinate `-1` is `(-1, Real.sin (-1))`. -/
theorem neg_one_sin_neg_one_mem_dosenosSet : ((-1 : ℝ), Real.sin (-1)) ∈ dosenosSet :=
  mem_dosenosSet_iff.mpr (Or.inl ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩)

end DosenosCoordinateDiscrepancy

/-! ### Section 3: Proof Discrepancy in Lemma 3.19 Reverse Step (`n = 2`) -/

section LemaccReverseStepDiscrepancy

/-- The two-point closed set `A = {0, 1}` in `unitInterval` satisfies the open-shrinking
hypothesis of Lemma 3.19 for `n = 2`: every open `U ⊇ A` contains an open `V` with
`A ⊆ V ⊆ U` whose complement has at most two connected components. -/
theorem lemacc_reverse_A_satisfies_open_shrink :
    let A_nc : NonemptyCompacts unitInterval :=
      ⟨⟨{(0 : unitInterval), 1}, isCompact_singleton.insert 0⟩, ⟨0, mem_insert 0 _⟩⟩
    ∀ U : Set unitInterval, IsOpen U → (A_nc : Set unitInterval) ⊆ U →
      ∃ V : Set unitInterval, IsOpen V ∧ (A_nc : Set unitInterval) ⊆ V ∧ V ⊆ U ∧
        ENat.card (ConnectedComponents ↥(Vᶜ : Set unitInterval)) ≤ (2 : ℕ) := by
  intro A_nc U hUo hAU
  obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hUo 0 (hAU (mem_insert 0 _))
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hUo 1 (hAU (Or.inr rfl))
  let δ : ℝ := min (min δ₀ δ₁) (1 / 3)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos hδ₁_pos) (by norm_num)
  have hδ_le : δ ≤ 1 / 3 := min_le_right _ _
  let a : unitInterval := ⟨δ / 2, by linarith, by linarith⟩
  let b : unitInterval := ⟨1 - δ / 2, by linarith, by linarith⟩
  have hab : a ≤ b := show δ / 2 ≤ 1 - δ / 2 by linarith
  refine ⟨Iio a ∪ Ioi b, isOpen_Iio.union isOpen_Ioi, ?_, ?_, ?_⟩
  · rintro t (rfl | rfl)
    · exact Or.inl (show (0 : ℝ) < δ / 2 by linarith)
    · exact Or.inr (show 1 - δ / 2 < (1 : ℝ) by linarith)
  · rintro t (ht | ht)
    · refine hball₀ ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(t : ℝ) - 0| < δ₀
      rw [sub_zero, abs_of_nonneg t.2.1]
      have ht' : (t : ℝ) < δ / 2 := ht
      exact lt_of_lt_of_le (by linarith) ((min_le_left _ _).trans (min_le_left _ _))
    · refine hball₁ ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(t : ℝ) - 1| < δ₁
      rw [abs_of_nonpos (sub_nonpos.mpr t.2.2), neg_sub]
      have ht' : 1 - δ / 2 < (t : ℝ) := ht
      exact lt_of_lt_of_le (by linarith) ((min_le_left _ _).trans (min_le_right _ _))
  · have hVc : (Iio a ∪ Ioi b)ᶜ = Icc a b := by
      ext t
      simp [mem_Icc]
    rw [hVc, enatCard_connectedComponents_eq_one_iff_isConnected.mpr (isConnected_Icc hab)]
    norm_num

/-- Counterexample on `unitInterval` for `n = 2` refuting the deduction step in Lemma 3.19:
with `A = {0, 1}`, `B = {1 / 2}`, `y = 1 / 3`, `V_y = Icc (1 / 4) (5 / 12)`, `U = (V_y ∪ B)ᶜ`,
and `V = U`, `V` is an open set with `A ⊆ V ⊆ U` and at most `2` components in `Vᶜ`, yet the
connected component `connectedComponentIn Vᶜ y = V_y` is disjoint from `B`. -/
theorem lemacc_reverse_step_counterexample :
    let A_nc : NonemptyCompacts unitInterval :=
      ⟨⟨{(0 : unitInterval), 1}, isCompact_singleton.insert 0⟩, ⟨0, mem_insert 0 _⟩⟩
    let p4 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let p3 : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let p512 : unitInterval := ⟨5 / 12, by norm_num, by norm_num⟩
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let B : Set unitInterval := {pHalf}
    let V_y : Set unitInterval := Icc p4 p512
    let U : Set unitInterval := (V_y ∪ B)ᶜ
    let V : Set unitInterval := U
    (A_nc : Set unitInterval) ≠ univ ∧
      pHalf ∈ (A_nc : Set unitInterval)ᶜ ∧
      p3 ∈ (A_nc : Set unitInterval)ᶜ ∧
      IsClosed V_y ∧
      V_y ∈ nhds p3 ∧
      V_y ⊆ (A_nc : Set unitInterval)ᶜ ∧
      B.Nonempty ∧ B.Finite ∧ B.ncard ≤ 2 ∧
      B ⊆ (A_nc : Set unitInterval)ᶜ ∧
      IsConnected ((A_nc : Set unitInterval)ᶜ) ∧
      (A_nc : Set unitInterval) ⊆ V ∧ V ⊆ U ∧ IsOpen V ∧
      ENat.card (ConnectedComponents ↥(Vᶜ : Set unitInterval)) ≤ (2 : ℕ) ∧
      connectedComponentIn (Vᶜ : Set unitInterval) p3 = V_y ∧
      Disjoint B (connectedComponentIn (Vᶜ : Set unitInterval) p3) := by
  intro A_nc p4 p3 p512 pHalf B V_y U V
  have hpHalf_notA : pHalf ∉ (A_nc : Set unitInterval) := by
    rintro (h | h) <;> have h' := congrArg Subtype.val h <;> norm_num [pHalf] at h'
  have hp3_notA : p3 ∉ (A_nc : Set unitInterval) := by
    rintro (h | h) <;> have h' := congrArg Subtype.val h <;> norm_num [p3] at h'
  have hVy_sub_Ac : V_y ⊆ (A_nc : Set unitInterval)ᶜ := by
    intro t ⟨ht1, ht2⟩ htA
    have ht1' : (1 / 4 : ℝ) ≤ t.1 := ht1
    have ht2' : (t : ℝ) ≤ 5 / 12 := ht2
    rcases htA with rfl | rfl
    · norm_num at ht1'
    · norm_num at ht2'
  have hAc_eq : (A_nc : Set unitInterval)ᶜ = Ioo (0 : unitInterval) 1 := by
    ext t
    change t ∉ ({(0 : unitInterval), 1} : Set unitInterval) ↔ t ∈ Ioo (0 : unitInterval) 1
    rw [mem_insert_iff, mem_singleton_iff, not_or, mem_Ioo]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0),
        lt_of_le_of_ne unitInterval.le_one' h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨ne_of_gt h0, ne_of_lt h1⟩
  have hA_sub_V : (A_nc : Set unitInterval) ⊆ V := by
    intro t htA htUV
    rcases htUV with htVy | htB
    · exact hVy_sub_Ac htVy htA
    · rw [mem_singleton_iff.mp htB] at htA
      exact hpHalf_notA htA
  have hV_open : IsOpen V := (isClosed_Icc.union isClosed_singleton).isOpen_compl
  have hVc_eq : (Vᶜ : Set unitInterval) = V_y ∪ B := compl_compl _
  have hcard_le : ENat.card (ConnectedComponents ↥(Vᶜ : Set unitInterval)) ≤ (2 : ℕ) := by
    rw [hVc_eq]
    let D : Bool → Set unitInterval := fun b ↦ if b then V_y else B
    have hD_union : V_y ∪ B = ⋃ b ∈ (univ : Set Bool), D b := by
      ext t
      simp [D, Bool.exists_bool, or_comm]
    rw [hD_union]
    refine enatCard_connectedComponents_biUnion_le_of_finite finite_univ
      (by rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]) fun b _ ↦ ?_
    cases b
    · exact isConnected_singleton
    · exact isConnected_Icc (show p4 ≤ p512 by norm_num [p4, p512])
  have hcomp_eq : connectedComponentIn (Vᶜ : Set unitInterval) p3 = V_y := by
    have hp3_Vy : p3 ∈ V_y := ⟨by norm_num [p4, p3], by norm_num [p3, p512]⟩
    have hVy_sub_Vc : V_y ⊆ (Vᶜ : Set unitInterval) := by
      rw [hVc_eq]
      exact subset_union_left
    have hVy_pre : IsPreconnected V_y :=
      (isConnected_Icc (show p4 ≤ p512 by norm_num [p4, p512])).isPreconnected
    refine Subset.antisymm ?_ (hVy_pre.subset_connectedComponentIn hp3_Vy hVy_sub_Vc)
    let pMid : unitInterval := ⟨11 / 24, by norm_num, by norm_num⟩
    have hdisj : Disjoint (Iio pMid) (Ioi pMid) :=
      disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
    have hcomp_sub : connectedComponentIn (Vᶜ : Set unitInterval) p3 ⊆ Iio pMid ∪ Ioi pMid := by
      refine (connectedComponentIn_subset (Vᶜ : Set unitInterval) p3).trans ?_
      rw [hVc_eq]
      rintro t (⟨-, ht2⟩ | htB)
      · exact Or.inl (lt_of_le_of_lt ht2 (show (5 / 12 : ℝ) < 11 / 24 by norm_num))
      · rw [mem_singleton_iff.mp htB]
        exact Or.inr (show (11 / 24 : ℝ) < 1 / 2 by norm_num)
    have hcomp_left : connectedComponentIn (Vᶜ : Set unitInterval) p3 ⊆ Iio pMid :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_Iio isOpen_Ioi hdisj
        hcomp_sub ⟨p3, mem_connectedComponentIn (hVy_sub_Vc hp3_Vy),
          show (1 / 3 : ℝ) < 11 / 24 by norm_num⟩
    intro t ht
    have ht_Vc : t ∈ V_y ∪ B :=
      hVc_eq ▸ connectedComponentIn_subset (Vᶜ : Set unitInterval) p3 ht
    rcases ht_Vc with htVy | htB
    · exact htVy
    · exfalso
      have ht_lt : (t : ℝ) < 11 / 24 := hcomp_left ht
      have ht_eq : (t : ℝ) = 1 / 2 := congrArg Subtype.val (mem_singleton_iff.mp htB)
      linarith
  refine ⟨fun h ↦ hpHalf_notA (h ▸ mem_univ pHalf), hpHalf_notA, hp3_notA, isClosed_Icc,
    Icc_mem_nhds (show (1 / 4 : ℝ) < 1 / 3 by norm_num) (show (1 / 3 : ℝ) < 5 / 12 by norm_num),
    hVy_sub_Ac, singleton_nonempty pHalf, finite_singleton pHalf,
    (ncard_singleton pHalf).trans_le (by norm_num),
    singleton_subset_iff.mpr hpHalf_notA, hAc_eq ▸ isConnected_Ioo (zero_lt_one' unitInterval),
    hA_sub_V, Subset.rfl, hV_open, hcard_le, hcomp_eq, ?_⟩
  rw [hcomp_eq, disjoint_singleton_left]
  rintro ⟨-, hle⟩
  have hle' : (1 / 2 : ℝ) ≤ 5 / 12 := hle
  norm_num at hle'

end LemaccReverseStepDiscrepancy

/-! ### Section 4: Ambient-Interior Boundary Discrepancy in `CC_n^k` -/

section LiteralCCkBoundaryDiscrepancy

/-- Literal formalization of membership in $CC_n^k$ parameterized by radius `r`, where
`interior D` denotes the ambient interior in `X`. -/
def IsLiteralCCk (X : Type*) [PseudoMetricSpace X] (n : ℕ) (r : ℝ)
    (A : NonemptyCompacts X) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∃ U : Fin m → Set X,
    (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Metric.diam (U i) < r) ∧
    (A : Set X) ⊆ ⋃ i, U i ∧ (∀ i, ((A : Set X) ∩ U i).Nonempty) ∧
    ∃ B : Set X, B ⊆ (⋃ i, U i)ᶜ ∧ B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
      ∀ z ∈ (⋃ i, U i)ᶜ, ∃ D : Set X,
        IsContinuum D ∧ D ⊆ (⋃ i, U i)ᶜ ∧ z ∈ interior D ∧ (B ∩ D).Nonempty

lemma isLiteralCCk_def (X : Type*) [PseudoMetricSpace X] (n : ℕ) (r : ℝ)
    (A : NonemptyCompacts X) :
    IsLiteralCCk X n r A =
      (∃ m : ℕ, 1 ≤ m ∧ ∃ U : Fin m → Set X,
        (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Metric.diam (U i) < r) ∧
        (A : Set X) ⊆ ⋃ i, U i ∧ (∀ i, ((A : Set X) ∩ U i).Nonempty) ∧
        ∃ B : Set X, B ⊆ (⋃ i, U i)ᶜ ∧ B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
          ∀ z ∈ (⋃ i, U i)ᶜ, ∃ D : Set X,
            IsContinuum D ∧ D ⊆ (⋃ i, U i)ᶜ ∧ z ∈ interior D ∧ (B ∩ D).Nonempty) := by
  rfl

@[simp, grind =] lemma isLiteralCCk_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ} {r : ℝ}
    {A : NonemptyCompacts X} :
    IsLiteralCCk X n r A ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ U : Fin m → Set X,
        (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Metric.diam (U i) < r) ∧
        (A : Set X) ⊆ ⋃ i, U i ∧ (∀ i, ((A : Set X) ∩ U i).Nonempty) ∧
        ∃ B : Set X, B ⊆ (⋃ i, U i)ᶜ ∧ B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
          ∀ z ∈ (⋃ i, U i)ᶜ, ∃ D : Set X,
            IsContinuum D ∧ D ⊆ (⋃ i, U i)ᶜ ∧ z ∈ interior D ∧ (B ∩ D).Nonempty := by
  rw [isLiteralCCk_def]

/-- In a preconnected space, any proper nonempty closed subset `E` has a frontier point `z ∈ E`
that cannot belong to the ambient interior of any subset `D ⊆ E`. -/
theorem exists_mem_not_mem_interior_subset_of_isClosed {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {E : Set X} (hE_closed : IsClosed E) (hE_ne : E.Nonempty)
    (hE_univ : E ≠ univ) : ∃ z ∈ E, ∀ D : Set X, D ⊆ E → z ∉ interior D := by
  have hfr_ne : (frontier E).Nonempty := by
    rw [nonempty_iff_ne_empty, ne_eq, frontier_eq_empty_iff]
    rintro (rfl | h)
    · exact hE_ne.ne_empty rfl
    · exact hE_univ h
  obtain ⟨z, hz_fr⟩ := hfr_ne
  exact ⟨z, (hE_closed.frontier_eq ▸ hz_fr).1, fun D hDE hz_int ↦
    hz_fr.2 (interior_mono hDE hz_int)⟩

/-- For every `n : ℕ` and `r ≤ 1 / 2`, `{0}` fails `IsLiteralCCk unitInterval n r` because
`(⋃ i, U i)ᶜ` is a proper nonempty closed subset of `unitInterval`, so its frontier points cannot
lie in the ambient interior of any `D ⊆ (⋃ i, U i)ᶜ`. -/
theorem not_isLiteralCCk_zero_unitInterval_of_le {n : ℕ} {r : ℝ} (hr : r ≤ 1 / 2) :
    ¬ IsLiteralCCk unitInterval n r {(0 : unitInterval)} := by
  rw [isLiteralCCk_iff]
  rintro ⟨m, hm, U, hU, -, hA_hit, _, -, -, -, -, hD⟩
  have h0U : ∀ i : Fin m, (0 : unitInterval) ∈ U i := fun i ↦ by
    obtain ⟨x, hxA, hxU⟩ := hA_hit i
    rw [NonemptyCompacts.coe_singleton] at hxA
    exact (mem_singleton_iff.mp hxA) ▸ hxU
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hsub_half : (⋃ i, U i) ⊆ Iio half := by
    intro x hx
    obtain ⟨i, hxU⟩ := mem_iUnion.mp hx
    have hUi_bdd : Bornology.IsBounded (U i) := isCompact_univ.isBounded.subset (subset_univ _)
    have hdist : dist x 0 ≤ Metric.diam (U i) := Metric.dist_le_diam_of_mem hUi_bdd hxU (h0U i)
    rw [Subtype.dist_eq, Real.dist_eq] at hdist
    change |(x : ℝ) - 0| ≤ Metric.diam (U i) at hdist
    rw [sub_zero, abs_of_nonneg x.2.1] at hdist
    exact lt_of_le_of_lt hdist ((hU i).2.2.trans_le hr)
  let E : Set unitInterval := (⋃ i, U i)ᶜ
  have hE_closed : IsClosed E := (isOpen_iUnion fun i ↦ (hU i).1).isClosed_compl
  have hE_ne : E.Nonempty := ⟨1, fun h1 ↦ by
    have hlt : (1 : ℝ) < 1 / 2 := hsub_half h1
    norm_num at hlt⟩
  have hE_univ : E ≠ univ := fun hEu ↦
    (hEu ▸ mem_univ (0 : unitInterval)) (mem_iUnion.mpr ⟨⟨0, hm⟩, h0U ⟨0, hm⟩⟩)
  obtain ⟨z, hzE, hz_no_int⟩ :=
    exists_mem_not_mem_interior_subset_of_isClosed hE_closed hE_ne hE_univ
  obtain ⟨D, -, hDE, hz_int, -⟩ := hD z hzE
  exact hz_no_int D hDE hz_int

/-- Specialization of `not_isLiteralCCk_zero_unitInterval_of_le` to degree `n = 1`. -/
theorem not_isLiteralCCk_zero_unitInterval {r : ℝ} (hr : r ≤ 1 / 2) :
    ¬ IsLiteralCCk unitInterval 1 r {(0 : unitInterval)} :=
  not_isLiteralCCk_zero_unitInterval_of_le hr

/-- Under `r = 1 / k` with `k ≥ 2`, `{0}` fails `IsLiteralCCk unitInterval n (1 / k)`. -/
theorem not_isLiteralCCk_zero_unitInterval_inv {n k : ℕ} (hk : 2 ≤ k) :
    ¬ IsLiteralCCk unitInterval n (1 / (k : ℝ)) {(0 : unitInterval)} :=
  not_isLiteralCCk_zero_unitInterval_of_le (by
    have hk' : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hk')

/-- Direct contrast on `unitInterval`: `{0} ∈ ccHyperspace unitInterval 1`, yet for every
`r ≤ 1 / 2` (in particular every positive `r = 1 / k` with `k ≥ 2`), `IsLiteralCCk` fails at
`{0}`. -/
theorem zero_mem_ccHyperspace_one_and_not_isLiteralCCk {r : ℝ} (hr : r ≤ 1 / 2) :
    ({(0 : unitInterval)} : NonemptyCompacts unitInterval) ∈ ccHyperspace unitInterval 1 ∧
      ¬ IsLiteralCCk unitInterval 1 r {(0 : unitInterval)} :=
  ⟨zero_mem_ccHyperspace_one_unitInterval, not_isLiteralCCk_zero_unitInterval hr⟩

end LiteralCCkBoundaryDiscrepancy

end Papers.arxiv_2403_15595
