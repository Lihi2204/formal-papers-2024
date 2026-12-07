module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkursun-Ozcan,
   Svetlana Gorokhova, "Collective order boundedness of sets of operators between ordered vector
   spaces", arXiv:2410.17030 (v4), https://arxiv.org/abs/2410.17030v4. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17030.Defs
public import Mathlib.Algebra.Order.Module.Synonym
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Collective Order Boundedness and Continuity Between Ordered Vector Spaces

This module formalizes the first half of the main results of `arXiv:2410.17030v4`: the collective
Abramovich--Sirotkin theorem (`L_oc ⊆ L_ob`), the coincidence of collectively `ru`-continuous and
collectively order bounded operator families (`L_ruc = L_ob`), the normality criterion
(`L_aob ⊆ L_onb`), and the two sharpness counterexamples (`ℝ ×ₗ ℝ → ℝ × ℝ` and `C¹[0, 1]`). All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isCollOrderBounded_of_isCollOrderContinuous`: collectively order continuous operator sets from
  an Archimedean ordered real vector space with a generating cone are collectively order bounded.
- `isOrderBoundedOp_of_isOrderContinuousOp`: single-operator order continuity implies order
  boundedness under the same domain hypotheses.
- `lexIdToProd`, `isGeneratingCone_lex`, `not_isArchimedeanOrderedSpace_lex`,
  `not_isOrderBoundedOp_lexIdToProd`, `isOrderContinuousOp_lexIdToProd`: the identity operator
  from the lexicographic plane `ℝ ×ₗ ℝ` to coordinatewise `ℝ × ℝ`, showing Archimedeanness is
  essential.
- `isCollOrderBounded_of_isCollRuContinuous`, `isCollRuContinuous_of_isCollOrderBounded`,
  `isOrderBoundedOp_iff_isRuContinuousOp`: equivalence between collective (and single-operator)
  `ru`-continuity and order boundedness.
- `isCollOrderToNormBounded_of_isCollAlmostOrderBounded`: collectively almost order bounded sets
  into an ordered seminormed space with a normal cone are collectively order to norm bounded.
- `C1UnitInterval`, `C1UnitInterval.hasDerivWithinAt`, `isClosed_nonneg_c1UnitInterval`,
  `isGeneratingCone_c1UnitInterval`, `c1Const`, `c1One`, `c1Monomial`,
  `not_isNormalCone_c1UnitInterval`, `isOrderBoundedOp_id_c1UnitInterval`,
  `isCollAlmostOrderBounded_id_c1UnitInterval`, `not_isOrderToNormBoundedOp_id_c1UnitInterval`,
  `not_isCollOrderToNormBounded_id_c1UnitInterval`, `continuous_id_c1UnitInterval`: the ordered
  Banach space `C¹[0, 1]` with its closed generating non-normal positive cone, showing normality
  is essential.

## Source correspondence

- `Theorem 2.1` (`arXiv:2410.17030v4`, lines 192–217):
  `isCollOrderBounded_of_isCollOrderContinuous`.
- `Corollary 2.2` (`arXiv:2410.17030v4`, lines 222–224):
  `isOrderBoundedOp_of_isOrderContinuousOp`.
- `Example 2.3` (`arXiv:2410.17030v4`, lines 230–243):
  `lexIdToProd`, `isGeneratingCone_lex`, `not_isArchimedeanOrderedSpace_lex`,
  `not_isOrderBoundedOp_lexIdToProd`, `isOrderContinuousOp_lexIdToProd`.
- `Theorem 2.4` (`arXiv:2410.17030v4`, lines 253–288):
  `isCollOrderBounded_of_isCollRuContinuous` (part i),
  `isCollRuContinuous_of_isCollOrderBounded` (part ii).
- `Corollary 2.5` (`arXiv:2410.17030v4`, lines 290–292):
  `isOrderBoundedOp_iff_isRuContinuousOp`.
- `Proposition 2.6` (`arXiv:2410.17030v4`, lines 298–309):
  `isCollOrderToNormBounded_of_isCollAlmostOrderBounded`.
- `Example 2.7` (`arXiv:2410.17030v4`, lines 314–318):
  `C1UnitInterval`, `C1UnitInterval.hasDerivWithinAt`, `isClosed_nonneg_c1UnitInterval`,
  `isGeneratingCone_c1UnitInterval`, `c1Monomial`, `not_isNormalCone_c1UnitInterval`,
  `isOrderBoundedOp_id_c1UnitInterval`, `isCollAlmostOrderBounded_id_c1UnitInterval`,
  `not_isOrderToNormBoundedOp_id_c1UnitInterval`,
  `not_isCollOrderToNormBounded_id_c1UnitInterval`, `continuous_id_c1UnitInterval`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

universe u v

namespace Papers.arxiv_2410_17030

/-! ### Collective Order Continuity Implies Collective Order Boundedness -/

section OrderContinuousImpliesOrderBounded

/-- Auxiliary nonemptiness of the lexicographically ordered index set `ℕ ×ₗ [0, b]`. -/
private theorem nonempty_lex_nat_Icc {X : Type u} [PartialOrder X] [Zero X]
    {b : X} (hb : 0 ≤ b) : Nonempty (Lex (ℕ × Set.Icc (0 : X) b)) :=
  ⟨toLex (0, ⟨b, hb, le_rfl⟩)⟩

/-- Auxiliary directedness of the lexicographically ordered index set `ℕ ×ₗ [0, b]`. -/
private theorem isDirectedOrder_lex_nat_Icc {X : Type u} [PartialOrder X] [Zero X]
    {b : X} (hb : 0 ≤ b) : IsDirectedOrder (Lex (ℕ × Set.Icc (0 : X) b)) where
  directed p q := by
    refine ⟨toLex (max (ofLex p).1 (ofLex q).1 + 1, ⟨b, hb, le_rfl⟩), ?_, ?_⟩
    · exact Prod.Lex.le_iff.mpr (Or.inl (Nat.lt_succ_of_le (le_max_left _ _)))
    · exact Prod.Lex.le_iff.mpr (Or.inl (Nat.lt_succ_of_le (le_max_right _ _)))

/-- For `0 ≤ b` and `0 ≤ z ≤ b`, `(k + 1)⁻¹ • z ≤ (n + 1)⁻¹ • b` whenever `n ≤ k`. -/
private theorem inv_succ_smul_le_of_le {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {b z : X} (hb : 0 ≤ b)
    (hz : z ≤ b) {n k : ℕ} (hnk : n ≤ k) :
    ((k + 1 : ℕ) : ℝ)⁻¹ • z ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • b := by
  have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hnk)
  have hsmul_b : ((k + 1 : ℕ) : ℝ)⁻¹ • b ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • b := by
    have hdiff : 0 ≤ (((n + 1 : ℕ) : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) • b :=
      smul_nonneg (sub_nonneg.mpr hinv) hb
    rw [sub_smul] at hdiff
    exact sub_nonneg.mp hdiff
  exact (smul_le_smul_of_nonneg_left hz (by positivity)).trans hsmul_b

/-- Every collectively order continuous set of linear operators from an Archimedean ordered real
vector space with a generating cone to an ordered real vector space is collectively order
bounded. -/
theorem isCollOrderBounded_of_isCollOrderContinuous {X : Type u} {Y : Type v}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    (harch : IsArchimedeanOrderedSpace X) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollOrderContinuous 𝒯) :
    IsCollOrderBounded 𝒯 := by
  rw [isCollOrderBounded_iff_forall_nonneg hgen]
  intro b hb
  let I : Type u := Lex (ℕ × Set.Icc (0 : X) b)
  have hneI : Nonempty I := nonempty_lex_nat_Icc hb
  have hdirI : IsDirectedOrder I := isDirectedOrder_lex_nat_Icc hb
  let x : I → X := fun p ↦ (((ofLex p).1 + 1 : ℕ) : ℝ)⁻¹ • (ofLex p).2.1
  have hg_nat : IsDownwardNetToZero (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • b) :=
    (isArchimedeanOrderedSpace_iff_isDownwardNetToZero X).mp harch b hb
  have hx_conv : OrderConverges x 0 := by
    let B : Type u := ULift.{u} ℕ
    let preB : Preorder B := Preorder.lift ULift.down
    have neB : Nonempty B := ⟨ULift.up 0⟩
    have dirB : @IsDirectedOrder B preB.toLE :=
      { directed := fun m n ↦ ⟨ULift.up (max m.down n.down),
          le_max_left m.down n.down, le_max_right m.down n.down⟩ }
    let g : B → X := fun n ↦ ((n.down + 1 : ℕ) : ℝ)⁻¹ • b
    have hg : @IsDownwardNetToZero B X preB _ _ g := by
      refine ⟨fun m n hmn ↦ hg_nat.antitone hmn, ?_⟩
      have hrange : Set.range g = Set.range (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • b) := by
        ext y
        simp only [Set.mem_range, g]
        exact ⟨fun ⟨n, hn⟩ ↦ ⟨n.down, hn⟩, fun ⟨n, hn⟩ ↦ ⟨ULift.up n, hn⟩⟩
      rw [hrange]
      exact hg_nat.isGLB
    refine ⟨B, preB, neB, dirB, g, hg, fun n ↦ ?_⟩
    refine ⟨toLex (n.down, ⟨b, hb, le_rfl⟩), fun p hp ↦ ?_⟩
    have hnk : n.down ≤ (ofLex p).1 := Prod.Lex.monotone_fst_ofLex hp
    have hx_nonneg : 0 ≤ x p := smul_nonneg (by positivity) (ofLex p).2.2.1
    rw [sub_zero]
    refine ⟨(neg_nonpos.mpr (hg.nonneg n)).trans hx_nonneg, ?_⟩
    exact inv_succ_smul_le_of_le hb (ofLex p).2.2.2 hnk
  obtain ⟨B, _, hneB, _, g, _, hconv⟩ := @h𝒯 I _ hneI hdirI x hx_conv
  obtain ⟨β₀⟩ := hneB
  obtain ⟨α₀, hα₀⟩ := hconv β₀
  let m₀ : ℕ := (ofLex α₀).1
  let c : ℝ := ((m₀ + 1 + 1 : ℕ) : ℝ)
  have hc_pos : (0 : ℝ) < c := by positivity
  refine ⟨-(c • g β₀), c • g β₀, fun T hT y hy ↦ ?_⟩
  let p : I := toLex (m₀ + 1, ⟨y, hy⟩)
  have hp : α₀ ≤ p := Prod.Lex.le_iff.mpr (Or.inl (Nat.lt_succ_self m₀))
  have hTp := hα₀ p hp ⟨T, hT⟩
  have hTx : T (x p) = c⁻¹ • T y := by
    change T (c⁻¹ • y) = c⁻¹ • T y
    exact map_smul T c⁻¹ y
  dsimp only at hTp
  rw [hTx] at hTp
  refine ⟨?_, ?_⟩
  · calc -(c • g β₀) = c • (-g β₀) := (smul_neg c (g β₀)).symm
      _ ≤ c • (c⁻¹ • T y) := smul_le_smul_of_nonneg_left hTp.1 hc_pos.le
      _ = T y := smul_inv_smul₀ hc_pos.ne' (T y)
  · calc T y = c • (c⁻¹ • T y) := (smul_inv_smul₀ hc_pos.ne' (T y)).symm
      _ ≤ c • g β₀ := smul_le_smul_of_nonneg_left hTp.2 hc_pos.le

/-- Every order continuous linear operator from an Archimedean ordered real vector space with a
generating cone to an ordered real vector space is order bounded. -/
theorem isOrderBoundedOp_of_isOrderContinuousOp {X : Type u} {Y : Type v}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    (harch : IsArchimedeanOrderedSpace X) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] Y} (hT : IsOrderContinuousOp T) :
    IsOrderBoundedOp T :=
  (isOrderBoundedOp_iff_isCollOrderBounded_singleton T).mpr
    (isCollOrderBounded_of_isCollOrderContinuous harch hgen
      ((isOrderContinuousOp_iff_isCollOrderContinuous_singleton T).mp hT))

end OrderContinuousImpliesOrderBounded

/-! ### Sharpness Counterexample: Lexicographic Plane to Coordinatewise Plane -/

section LexExample

/-- The lexicographically ordered real plane `ℝ ×ₗ ℝ` has a generating cone. -/
theorem isGeneratingCone_lex : IsGeneratingCone (Lex (ℝ × ℝ)) :=
  IsGeneratingCone.of_lattice (Lex (ℝ × ℝ))

/-- The lexicographically ordered real plane `ℝ ×ₗ ℝ` is not Archimedean. -/
theorem not_isArchimedeanOrderedSpace_lex : ¬ IsArchimedeanOrderedSpace (Lex (ℝ × ℝ)) := by
  intro harch
  have hy : (0 : Lex (ℝ × ℝ)) ≤ toLex ((1 : ℝ), (0 : ℝ)) :=
    Prod.Lex.le_iff.mpr (Or.inl zero_lt_one)
  have hn : ∀ n : ℕ, (n : ℝ) • toLex ((0 : ℝ), (1 : ℝ)) ≤ toLex ((1 : ℝ), (0 : ℝ)) := fun n ↦ by
    refine Prod.Lex.le_iff.mpr (Or.inl ?_)
    change (n : ℝ) * 0 < 1
    simp
  have hle := harch (toLex ((0 : ℝ), (1 : ℝ))) (toLex ((1 : ℝ), (0 : ℝ))) hy hn
  rcases Prod.Lex.le_iff.mp hle with hlt | ⟨_, hle2⟩
  · exact lt_irrefl (0 : ℝ) hlt
  · exact absurd hle2 (by norm_num)

/-- The identity map from the lexicographically ordered plane `ℝ ×ₗ ℝ` to the coordinatewise
ordered plane `ℝ × ℝ`, as an `ℝ`-linear operator. -/
@[expose, nolint defsWithUnderscore]
def lexIdToProd : Lex (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun := ofLex
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lexIdToProd_def :
    lexIdToProd =
      { toFun := ofLex, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem lexIdToProd_apply (p : Lex (ℝ × ℝ)) : lexIdToProd p = ofLex p := rfl

/-- The identity operator `ℝ ×ₗ ℝ → ℝ × ℝ` is not order bounded: the order interval
`[(0, 0), (2, 0)]` in `ℝ ×ₗ ℝ` contains the vertical line `{1} × ℝ`. -/
theorem not_isOrderBoundedOp_lexIdToProd : ¬ IsOrderBoundedOp lexIdToProd := by
  intro h
  obtain ⟨u, v, huv⟩ := h (toLex ((0 : ℝ), (0 : ℝ))) (toLex ((2 : ℝ), (0 : ℝ)))
  have hmem : toLex ((1 : ℝ), v.2 + 1) ∈
      Set.Icc (toLex ((0 : ℝ), (0 : ℝ))) (toLex ((2 : ℝ), (0 : ℝ))) :=
    ⟨Prod.Lex.le_iff.mpr (Or.inl zero_lt_one), Prod.Lex.le_iff.mpr (Or.inl one_lt_two)⟩
  have hle : ((1 : ℝ), v.2 + 1) ≤ v := (huv _ hmem).2
  linarith [hle.2]

/-- The identity operator `ℝ ×ₗ ℝ → ℝ × ℝ` is order continuous. -/
theorem isOrderContinuousOp_lexIdToProd : IsOrderContinuousOp lexIdToProd := by
  intro A _ _ _ x hx
  obtain ⟨B, hpreB, hneB, hdirB, g, hg, hconv⟩ := hx
  let _ : Preorder B := hpreB
  have _ : Nonempty B := hneB
  have _ : IsDirectedOrder B := hdirB
  have hfst_nonneg : ∀ β : B, (0 : ℝ) ≤ (ofLex (g β)).1 := fun β ↦
    Prod.Lex.monotone_fst_ofLex (hg.nonneg β)
  have hfst_zero : ∃ β₀ : B, ∀ β ≥ β₀, (ofLex (g β)).1 = 0 := by
    rcases Classical.em (∃ β₀ : B, (ofLex (g β₀)).1 = 0) with ⟨β₀, hβ₀⟩ | hne
    · refine ⟨β₀, fun β hβ ↦ le_antisymm ?_ (hfst_nonneg β)⟩
      calc (ofLex (g β)).1 ≤ (ofLex (g β₀)).1 := Prod.Lex.monotone_fst_ofLex (hg.antitone hβ)
        _ = 0 := hβ₀
    · exfalso
      have hall_pos : ∀ β : B, (0 : ℝ) < (ofLex (g β)).1 := fun β ↦
        lt_of_le_of_ne (hfst_nonneg β) (fun h0 ↦ hne ⟨β, h0.symm⟩)
      have hlb : ∀ β : B, toLex ((0 : ℝ), (1 : ℝ)) ≤ g β := fun β ↦
        Prod.Lex.le_iff.mpr (Or.inl (hall_pos β))
      have hle0 := hg.le_zero_of_forall_le hlb
      rcases Prod.Lex.le_iff.mp hle0 with hlt | ⟨_, hle2⟩
      · exact lt_irrefl (0 : ℝ) hlt
      · exact absurd hle2 (by norm_num)
  obtain ⟨β₀, hβ₀⟩ := hfst_zero
  let h : ℕ → ℝ × ℝ := fun n ↦ (0, ((n + 1 : ℕ) : ℝ)⁻¹)
  have hh : IsDownwardNetToZero h := by
    refine ⟨fun m n hmn ↦ ⟨le_rfl, inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hmn)⟩, ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨le_rfl, by positivity⟩
    · intro z hz
      have hz0 : z ≤ h 0 := hz ⟨0, rfl⟩
      refine ⟨hz0.1, ?_⟩
      by_contra hpos
      push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hzn : z.2 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := (hz ⟨n, rfl⟩).2
      push_cast at hzn
      rw [one_div] at hn
      linarith
  refine ⟨ℕ, inferInstance, inferInstance, inferInstance, h, hh, fun n ↦ ?_⟩
  let ε : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hβ₁_ex : ∃ β₁ : B, β₀ ≤ β₁ ∧ (ofLex (g β₁)).2 ≤ ε := by
    by_contra hall
    push Not at hall
    have hlb : ∀ β : B, toLex ((0 : ℝ), ε) ≤ g β := fun β ↦ by
      obtain ⟨γ, hβ₀γ, hβγ⟩ := exists_ge_ge β₀ β
      have hγ1 : (ofLex (g γ)).1 = 0 := hβ₀ γ hβ₀γ
      have hγ2 : ε < (ofLex (g γ)).2 := hall γ hβ₀γ
      have hle_γ : toLex ((0 : ℝ), ε) ≤ g γ :=
        Prod.Lex.le_iff.mpr (Or.inr ⟨hγ1.symm, hγ2.le⟩)
      exact hle_γ.trans (hg.antitone hβγ)
    have hle0 := hg.le_zero_of_forall_le hlb
    rcases Prod.Lex.le_iff.mp hle0 with hlt | ⟨_, hle2⟩
    · exact lt_irrefl (0 : ℝ) hlt
    · change ε ≤ 0 at hle2
      linarith
  obtain ⟨β₁, hβ₀₁, hβ₁_le⟩ := hβ₁_ex
  have hβ₁_fst : (ofLex (g β₁)).1 = 0 := hβ₀ β₁ hβ₀₁
  obtain ⟨α₀, hα₀⟩ := hconv β₁
  refine ⟨α₀, fun α hα ↦ ?_⟩
  have hxα : -g β₁ ≤ x α ∧ x α ≤ g β₁ := by simpa only [sub_zero] using hα₀ α hα
  have hneg_fst : (ofLex (-g β₁)).1 = 0 := by
    change -(ofLex (g β₁)).1 = 0
    rw [hβ₁_fst, neg_zero]
  have hxfst : (ofLex (x α)).1 = 0 := by
    apply le_antisymm
    · calc (ofLex (x α)).1 ≤ (ofLex (g β₁)).1 := Prod.Lex.monotone_fst_ofLex hxα.2
        _ = 0 := hβ₁_fst
    · calc (0 : ℝ) = (ofLex (-g β₁)).1 := hneg_fst.symm
        _ ≤ (ofLex (x α)).1 := Prod.Lex.monotone_fst_ofLex hxα.1
  have hxsnd_lo : -(ofLex (g β₁)).2 ≤ (ofLex (x α)).2 := by
    rcases Prod.Lex.le_iff.mp hxα.1 with hlt | ⟨_, hle2⟩
    · rw [hneg_fst, hxfst] at hlt
      exact absurd hlt (lt_irrefl 0)
    · exact hle2
  have hxsnd_hi : (ofLex (x α)).2 ≤ (ofLex (g β₁)).2 := by
    rcases Prod.Lex.le_iff.mp hxα.2 with hlt | ⟨_, hle2⟩
    · rw [hxfst, hβ₁_fst] at hlt
      exact absurd hlt (lt_irrefl 0)
    · exact hle2
  dsimp only
  rw [sub_zero, lexIdToProd_apply]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change -(0 : ℝ) ≤ (ofLex (x α)).1
    rw [neg_zero, hxfst]
  · change -ε ≤ (ofLex (x α)).2
    linarith
  · change (ofLex (x α)).1 ≤ 0
    rw [hxfst]
  · change (ofLex (x α)).2 ≤ ε
    linarith

end LexExample

/-! ### Collective `ru`-Continuity and Collective Order Boundedness -/

section RuContinuity

/-- Every collectively `ru`-continuous set of linear operators from an ordered real vector space
with a generating cone to an ordered real vector space is collectively order bounded. -/
theorem isCollOrderBounded_of_isCollRuContinuous {X : Type u} {Y : Type*}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    (hgen : IsGeneratingCone X) {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollRuContinuous 𝒯) :
    IsCollOrderBounded 𝒯 := by
  rw [isCollOrderBounded_iff_forall_nonneg hgen]
  intro b hb
  let I : Type u := Lex (ℕ × Set.Icc (0 : X) b)
  have hneI : Nonempty I := nonempty_lex_nat_Icc hb
  have hdirI : IsDirectedOrder I := isDirectedOrder_lex_nat_Icc hb
  let x : I → X := fun p ↦ (((ofLex p).1 + 1 : ℕ) : ℝ)⁻¹ • (ofLex p).2.1
  have hx_ru : RuConverges x 0 := by
    refine ⟨b, hb, fun n ↦ toLex (n, ⟨b, hb, le_rfl⟩), fun m n hmn ↦ ?_, fun n p hp ↦ ?_⟩
    · rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact Prod.Lex.le_iff.mpr (Or.inl hlt)
    · have hnk : n ≤ (ofLex p).1 := Prod.Lex.monotone_fst_ofLex hp
      have hx_nonneg : 0 ≤ x p := smul_nonneg (by positivity) (ofLex p).2.2.1
      have hbu_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • b := smul_nonneg (by positivity) hb
      rw [sub_zero]
      exact ⟨(neg_nonpos.mpr hbu_nonneg).trans hx_nonneg,
        inv_succ_smul_le_of_le hb (ofLex p).2.2.2 hnk⟩
  obtain ⟨u, _, α, _, hconv⟩ := @h𝒯 I _ hneI hdirI x hx_ru
  let k₀ : ℕ := (ofLex (α 0)).1
  let c : ℝ := ((k₀ + 1 + 1 : ℕ) : ℝ)
  have hc_pos : (0 : ℝ) < c := by positivity
  refine ⟨-(c • u), c • u, fun T hT z hz ↦ ?_⟩
  let p : I := toLex (k₀ + 1, ⟨z, hz⟩)
  have hp : α 0 ≤ p := Prod.Lex.le_iff.mpr (Or.inl (Nat.lt_succ_self k₀))
  have hTp := hconv 0 p hp ⟨T, hT⟩
  have h1 : (((0 + 1 : ℕ) : ℝ)⁻¹) • u = u := by norm_num
  have hTx : T (x p) = c⁻¹ • T z := by
    change T (c⁻¹ • z) = c⁻¹ • T z
    exact map_smul T c⁻¹ z
  dsimp only at hTp
  rw [h1, hTx] at hTp
  refine ⟨?_, ?_⟩
  · calc -(c • u) = c • (-u) := (smul_neg c u).symm
      _ ≤ c • (c⁻¹ • T z) := smul_le_smul_of_nonneg_left hTp.1 hc_pos.le
      _ = T z := smul_inv_smul₀ hc_pos.ne' (T z)
  · calc T z = c • (c⁻¹ • T z) := (smul_inv_smul₀ hc_pos.ne' (T z)).symm
      _ ≤ c • u := smul_le_smul_of_nonneg_left hTp.2 hc_pos.le

/-- Every collectively order bounded set of linear operators between ordered real vector spaces
is collectively `ru`-continuous (in particular, this holds whenever the codomain has a generating
cone). -/
theorem isCollRuContinuous_of_isCollOrderBounded {X : Type u} {Y : Type*}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollOrderBounded 𝒯) :
    IsCollRuContinuous 𝒯 := by
  intro A _ _ _ x hx
  obtain ⟨u, hu, α, hα_mono, hconv⟩ := hx
  rcases Set.eq_empty_or_nonempty 𝒯 with rfl | ⟨T₀, hT₀⟩
  · exact ⟨0, le_rfl, α, hα_mono, fun _ _ _ ⟨_, hmem⟩ ↦ False.elim hmem⟩
  · obtain ⟨y₁, y₂, hy⟩ := h𝒯 (-u) u
    have h0_mem : (0 : X) ∈ Set.Icc (-u) u := ⟨neg_nonpos.mpr hu, hu⟩
    have h0_im : (0 : Y) ∈ Set.Icc y₁ y₂ := by
      simpa only [map_zero] using hy T₀ hT₀ 0 h0_mem
    have hy₁ : y₁ ≤ 0 := h0_im.1
    have hy₂ : 0 ≤ y₂ := h0_im.2
    let w : Y := y₂ - y₁
    have hw : 0 ≤ w := sub_nonneg.mpr (hy₁.trans hy₂)
    refine ⟨w, hw, α, hα_mono, fun n a ha ⟨T, hT⟩ ↦ ?_⟩
    let c : ℝ := ((n + 1 : ℕ) : ℝ)
    have hc_pos : (0 : ℝ) < c := by positivity
    have hxa : -(c⁻¹ • u) ≤ x a ∧ x a ≤ c⁻¹ • u := by
      simpa only [sub_zero] using hconv n a ha
    have hcxa : c • x a ∈ Set.Icc (-u) u := by
      refine ⟨?_, ?_⟩
      · calc -u = -(c • (c⁻¹ • u)) := by rw [smul_inv_smul₀ hc_pos.ne']
          _ = c • (-(c⁻¹ • u)) := (smul_neg c (c⁻¹ • u)).symm
          _ ≤ c • x a := smul_le_smul_of_nonneg_left hxa.1 hc_pos.le
      · calc c • x a ≤ c • (c⁻¹ • u) := smul_le_smul_of_nonneg_left hxa.2 hc_pos.le
          _ = u := smul_inv_smul₀ hc_pos.ne' u
    have hTcx : T (c • x a) ∈ Set.Icc y₁ y₂ := hy T hT (c • x a) hcxa
    have hlo : -w ≤ c • T (x a) := by
      calc -w = y₁ - y₂ := neg_sub y₂ y₁
        _ ≤ y₁ := sub_le_self y₁ hy₂
        _ ≤ T (c • x a) := hTcx.1
        _ = c • T (x a) := map_smul T c (x a)
    have hhi : c • T (x a) ≤ w := by
      calc c • T (x a) = T (c • x a) := (map_smul T c (x a)).symm
        _ ≤ y₂ := hTcx.2
        _ ≤ y₂ - y₁ := by
          rw [sub_eq_add_neg]
          exact le_add_of_nonneg_right (neg_nonneg.mpr hy₁)
    refine ⟨?_, ?_⟩
    · calc -(c⁻¹ • w) = c⁻¹ • (-w) := (smul_neg c⁻¹ w).symm
        _ ≤ c⁻¹ • (c • T (x a)) := smul_le_smul_of_nonneg_left hlo (by positivity)
        _ = T (x a) := inv_smul_smul₀ hc_pos.ne' (T (x a))
    · calc T (x a) = c⁻¹ • (c • T (x a)) := (inv_smul_smul₀ hc_pos.ne' (T (x a))).symm
        _ ≤ c⁻¹ • w := smul_le_smul_of_nonneg_left hhi (by positivity)

/-- A linear operator from an ordered real vector space with a generating cone to an ordered real
vector space is order bounded if and only if it is `ru`-continuous (in particular, this holds
whenever both spaces have generating cones). -/
theorem isOrderBoundedOp_iff_isRuContinuousOp {X : Type u} {Y : Type*}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    (hgen : IsGeneratingCone X) (T : X →ₗ[ℝ] Y) :
    IsOrderBoundedOp T ↔ IsRuContinuousOp T := by
  rw [isOrderBoundedOp_iff_isCollOrderBounded_singleton,
    isRuContinuousOp_iff_isCollRuContinuous_singleton]
  exact ⟨isCollRuContinuous_of_isCollOrderBounded,
    isCollOrderBounded_of_isCollRuContinuous hgen⟩

end RuContinuity

/-! ### Collective Almost Order Boundedness Under a Normal Cone -/

section NormalCone

/-- Every collectively almost order bounded set of linear operators from an ordered real vector
space into an ordered seminormed space with a normal positive cone is collectively order to norm
bounded (in particular, this holds for ordered Banach spaces with a closed generating normal
cone). -/
theorem isCollOrderToNormBounded_of_isCollAlmostOrderBounded {X Y : Type*}
    [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    (hnorm : IsNormalCone Y) {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollAlmostOrderBounded 𝒯) :
    IsCollOrderToNormBounded 𝒯 := by
  intro a b
  obtain ⟨u, v, huv⟩ := h𝒯 a b 1 zero_lt_one
  obtain ⟨M, _, hM⟩ := hnorm.norm_le_of_le_of_le
  refine isBounded_iff_forall_norm_le.mpr ⟨M * (‖u‖ + ‖v‖) + 1, fun w hw ↦ ?_⟩
  simp only [Set.mem_iUnion, Set.mem_image] at hw
  obtain ⟨T, hT, x, hx, rfl⟩ := hw
  obtain ⟨y, hy, z, hz, hTx⟩ := huv T hT x hx
  have hy_norm : ‖y‖ ≤ M * (‖u‖ + ‖v‖) := hM u y v hy.1 hy.2
  have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  rw [hTx, one_smul]
  calc ‖y + z‖ ≤ ‖y‖ + ‖z‖ := norm_add_le y z
    _ ≤ M * (‖u‖ + ‖v‖) + 1 := add_le_add hy_norm hz_norm

end NormalCone

/-! ### Sharpness Counterexample: The Ordered Banach Space `C¹[0, 1]` -/

section C1Example

/-- The ordered Banach space `C¹[0, 1]` of continuously differentiable real-valued functions on
`[0, 1]`, represented as pairs `(f, f') ∈ C([0, 1], ℝ) × C([0, 1], ℝ)` satisfying the Fundamental
Theorem of Calculus identity `f(t) - f(0) = ∫_0^t f'(s) ds`. -/
@[nolint defsWithUnderscore]
structure C1UnitInterval where
  /-- The underlying pair `(f, f')` of a continuous function on `[0, 1]` and its derivative. -/
  val : C(unitInterval, ℝ) × C(unitInterval, ℝ)
  /-- Fundamental Theorem of Calculus identity linking `val.1` and `val.2`. -/
  ftc : ∀ t : unitInterval,
    val.1 t - val.1 0 = ∫ s in (0 : ℝ)..(t : ℝ), val.2 (Set.projIcc 0 1 zero_le_one s)

attribute [nolint defsWithUnderscore] C1UnitInterval.val

namespace C1UnitInterval

@[ext]
theorem ext {p q : C1UnitInterval} (h : p.val = q.val) : p = q := by
  cases p
  cases q
  simp only [mk.injEq]
  exact h

theorem val_injective : Function.Injective C1UnitInterval.val :=
  fun _ _ h ↦ ext h

/-- Every element `(f, f')` of `C1UnitInterval` is genuinely differentiable within `[0, 1]` with
derivative `f'(t)` at every `t ∈ [0, 1]`. -/
theorem hasDerivWithinAt (p : C1UnitInterval) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ ↦ p.val.1 (Set.projIcc 0 1 zero_le_one x))
      (p.val.2 ⟨t, ht⟩) (Set.Icc 0 1) t := by
  let g : ℝ → ℝ := fun s ↦ p.val.2 (Set.projIcc 0 1 zero_le_one s)
  have hg : Continuous g := p.val.2.continuous.comp continuous_projIcc
  have h1 : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  have h2 : HasDerivWithinAt (fun x : ℝ ↦ p.val.1 0 + ∫ s in (0 : ℝ)..x, g s)
      (g t) (Set.Icc 0 1) t := (h1.const_add (p.val.1 0)).hasDerivWithinAt
  have hgt : g t = p.val.2 ⟨t, ht⟩ := by
    simp only [g, Set.projIcc_of_mem zero_le_one ht]
  rw [hgt] at h2
  refine h2.congr (fun x hx ↦ ?_) ?_
  · rw [Set.projIcc_of_mem zero_le_one hx]
    have hftc := p.ftc ⟨x, hx⟩
    linarith
  · rw [Set.projIcc_of_mem zero_le_one ht]
    have hftc := p.ftc ⟨t, ht⟩
    linarith

/-- Two elements of `C1UnitInterval` with the same underlying function are equal. -/
theorem ext_toFun {p q : C1UnitInterval} (h : p.val.1 = q.val.1) : p = q := by
  apply ext
  apply Prod.ext h
  ext t
  have hp := p.hasDerivWithinAt t.2
  have hq := q.hasDerivWithinAt t.2
  rw [← h] at hq
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t.1 :=
    uniqueDiffOn_Icc_zero_one t.1 t.2
  exact (hp.derivWithin huniq).symm.trans (hq.derivWithin huniq)

@[nolint defsWithUnderscore]
instance instZero : Zero C1UnitInterval where
  zero := ⟨0, fun t ↦ by simp⟩

@[simp]
theorem val_zero : (0 : C1UnitInterval).val = 0 := rfl

@[nolint defsWithUnderscore]
instance instAdd : Add C1UnitInterval where
  add p q := ⟨p.val + q.val, fun t ↦ by
    have hp := p.ftc t
    have hq := q.ftc t
    rw [← ContinuousMap.unitIntervalIntegral_apply] at hp hq ⊢
    change (p.val.1 t + q.val.1 t) - (p.val.1 0 + q.val.1 0) =
      ContinuousMap.unitIntervalIntegral (p.val.2 + q.val.2) t
    rw [map_add, ContinuousMap.add_apply]
    linarith⟩

@[simp]
theorem val_add (p q : C1UnitInterval) : (p + q).val = p.val + q.val := rfl

@[nolint defsWithUnderscore]
instance instNeg : Neg C1UnitInterval where
  neg p := ⟨-p.val, fun t ↦ by
    have hp := p.ftc t
    rw [← ContinuousMap.unitIntervalIntegral_apply] at hp ⊢
    change (-p.val.1 t) - (-p.val.1 0) = ContinuousMap.unitIntervalIntegral (-p.val.2) t
    rw [map_neg, ContinuousMap.neg_apply]
    linarith⟩

@[simp]
theorem val_neg (p : C1UnitInterval) : (-p).val = -p.val := rfl

@[nolint defsWithUnderscore]
instance instSub : Sub C1UnitInterval where
  sub p q := ⟨p.val - q.val, fun t ↦ by
    have hp := p.ftc t
    have hq := q.ftc t
    rw [← ContinuousMap.unitIntervalIntegral_apply] at hp hq ⊢
    change (p.val.1 t - q.val.1 t) - (p.val.1 0 - q.val.1 0) =
      ContinuousMap.unitIntervalIntegral (p.val.2 - q.val.2) t
    rw [map_sub, ContinuousMap.sub_apply]
    linarith⟩

@[simp]
theorem val_sub (p q : C1UnitInterval) : (p - q).val = p.val - q.val := rfl

@[nolint defsWithUnderscore]
instance instSMulReal : SMul ℝ C1UnitInterval where
  smul c p := ⟨c • p.val, fun t ↦ by
    have hp := p.ftc t
    rw [← ContinuousMap.unitIntervalIntegral_apply] at hp ⊢
    change (c * p.val.1 t) - (c * p.val.1 0) = ContinuousMap.unitIntervalIntegral (c • p.val.2) t
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, hp]⟩

@[simp]
theorem val_smul (c : ℝ) (p : C1UnitInterval) : (c • p).val = c • p.val := rfl

@[nolint defsWithUnderscore]
instance instSMulNat : SMul ℕ C1UnitInterval where
  smul n p := (n : ℝ) • p

@[nolint defsWithUnderscore]
instance instSMulInt : SMul ℤ C1UnitInterval where
  smul z p := (z : ℝ) • p

@[nolint defsWithUnderscore]
instance instAddCommGroup : AddCommGroup C1UnitInterval :=
  val_injective.addCommGroup C1UnitInterval.val val_zero val_add val_neg val_sub
    (fun p n ↦ by
      change ((n : ℝ) • p).val = n • p.val
      rw [val_smul, ← Nat.cast_smul_eq_nsmul ℝ n p.val])
    (fun p z ↦ by
      change ((z : ℝ) • p).val = z • p.val
      rw [val_smul, ← Int.cast_smul_eq_zsmul ℝ z p.val])

/-- The additive group embedding `C1UnitInterval →+ C(unitInterval, ℝ) × C(unitInterval, ℝ)`. -/
@[expose, nolint defsWithUnderscore]
def valAddMonoidHom : C1UnitInterval →+ C(unitInterval, ℝ) × C(unitInterval, ℝ) where
  toFun := C1UnitInterval.val
  map_zero' := val_zero
  map_add' := val_add

@[nolint defsWithUnderscore]
instance instModuleReal : Module ℝ C1UnitInterval :=
  val_injective.module ℝ valAddMonoidHom fun _ _ ↦ rfl

@[nolint defsWithUnderscore]
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup C1UnitInterval :=
  NormedAddCommGroup.induced C1UnitInterval
    (C(unitInterval, ℝ) × C(unitInterval, ℝ)) valAddMonoidHom val_injective

@[simp]
theorem norm_def (p : C1UnitInterval) : ‖p‖ = ‖p.val‖ := rfl

@[nolint defsWithUnderscore]
instance instNormedSpaceReal : NormedSpace ℝ C1UnitInterval where
  norm_smul_le c p := by
    rw [norm_def, val_smul, norm_def]
    exact norm_smul_le c p.val

theorem isometry_val : Isometry C1UnitInterval.val :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

theorem isClosed_range_val : IsClosed (Set.range C1UnitInterval.val) := by
  let evalZero : C(unitInterval, ℝ) × C(unitInterval, ℝ) → C(unitInterval, ℝ) :=
    fun p ↦ ContinuousMap.const unitInterval (p.1 0)
  have hevalZero_cont : Continuous evalZero := by
    have h0 : Continuous (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦ p.1 0) :=
      (continuous_eval_const (0 : unitInterval)).comp continuous_fst
    exact ContinuousMap.continuous_const'.comp h0
  have hcont_lhs : Continuous (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
      p.1 - evalZero p) := continuous_fst.sub hevalZero_cont
  have hcont_rhs : Continuous (fun p : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
      ContinuousMap.unitIntervalIntegral p.2) :=
    ContinuousMap.unitIntervalIntegral.continuous.comp continuous_snd
  have heq : Set.range C1UnitInterval.val =
      {p : C(unitInterval, ℝ) × C(unitInterval, ℝ) |
        p.1 - evalZero p = ContinuousMap.unitIntervalIntegral p.2} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      ext t
      change q.val.1 t - q.val.1 0 = ContinuousMap.unitIntervalIntegral q.val.2 t
      rw [ContinuousMap.unitIntervalIntegral_apply]
      exact q.ftc t
    · intro hp
      refine ⟨⟨p, fun t ↦ ?_⟩, rfl⟩
      have hpt := DFunLike.congr_fun hp t
      rw [ContinuousMap.unitIntervalIntegral_apply] at hpt
      exact hpt
  rw [heq]
  exact isClosed_eq hcont_lhs hcont_rhs

instance instCompleteSpace : CompleteSpace C1UnitInterval :=
  isometry_val.isUniformInducing.completeSpace isClosed_range_val.isComplete

@[nolint defsWithUnderscore]
instance instPartialOrder : PartialOrder C1UnitInterval where
  le p q := ∀ t : unitInterval, p.val.1 t ≤ q.val.1 t
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 t := (h1 t).trans (h2 t)
  le_antisymm _ _ h1 h2 := ext_toFun (ContinuousMap.ext fun t ↦ le_antisymm (h1 t) (h2 t))

@[simp, grind =]
theorem le_iff (p q : C1UnitInterval) :
    p ≤ q ↔ ∀ t : unitInterval, p.val.1 t ≤ q.val.1 t := Iff.rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid C1UnitInterval where
  add_le_add_left _ _ h c t := add_le_add_left (h t) (c.val.1 t)

instance instPosSMulMonoReal : PosSMulMono ℝ C1UnitInterval where
  smul_le_smul_of_nonneg_left _ hc _ _ h t := mul_le_mul_of_nonneg_left (h t) hc

end C1UnitInterval

/-- Constant functions in `C¹[0, 1]`. -/
@[expose, nolint defsWithUnderscore]
def c1Const (c : ℝ) : C1UnitInterval where
  val := (ContinuousMap.const unitInterval c, 0)
  ftc t := by simp

@[simp]
theorem c1Const_val_fst (c : ℝ) (t : unitInterval) : (c1Const c).val.1 t = c := rfl

@[simp]
theorem c1Const_val_snd (c : ℝ) (t : unitInterval) : (c1Const c).val.2 t = 0 := rfl

/-- The constant function `1` in `C¹[0, 1]`. -/
@[expose, nolint defsWithUnderscore]
def c1One : C1UnitInterval := c1Const 1

/-- The monomial `t ↦ t ^ n` in `C¹[0, 1]`, with derivative `t ↦ n * t ^ (n - 1)`. -/
@[expose, nolint defsWithUnderscore]
def c1Monomial (n : ℕ) : C1UnitInterval where
  val :=
    (⟨fun t : unitInterval ↦ (t : ℝ) ^ n, continuous_subtype_val.pow n⟩,
     ⟨fun t : unitInterval ↦ (n : ℝ) * (t : ℝ) ^ (n - 1),
       continuous_const.mul (continuous_subtype_val.pow (n - 1))⟩)
  ftc t := by
    cases n with
    | zero =>
      simp
    | succ k =>
      change (t : ℝ) ^ (k + 1) - (0 : ℝ) ^ (k + 1) =
        ∫ s in (0 : ℝ)..(t : ℝ), ((k + 1 : ℕ) : ℝ) * (Set.projIcc 0 1 zero_le_one s : ℝ) ^ k
      have hcongr : Set.EqOn
          (fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (Set.projIcc 0 1 zero_le_one s : ℝ) ^ k)
          (fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) * s ^ k)
          (Set.uIcc (0 : ℝ) (t : ℝ)) := by
        intro s hs
        rw [Set.uIcc_of_le t.2.1] at hs
        have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans t.2.2⟩
        dsimp only
        rw [Set.projIcc_of_mem zero_le_one hs_mem]
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * s ^ k) s := fun s _ ↦ by
        simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) s
      have hint : IntervalIntegrable (fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) * s ^ k)
          volume (0 : ℝ) (t : ℝ) :=
        (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 (t : ℝ)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

@[simp]
theorem c1Monomial_val_fst (n : ℕ) (t : unitInterval) :
    (c1Monomial n).val.1 t = (t : ℝ) ^ n := rfl

@[simp]
theorem c1Monomial_val_snd (n : ℕ) (t : unitInterval) :
    (c1Monomial n).val.2 t = (n : ℝ) * (t : ℝ) ^ (n - 1) := rfl

/-- The positive cone of `C¹[0, 1]` is closed. -/
theorem isClosed_nonneg_c1UnitInterval : IsClosed {p : C1UnitInterval | 0 ≤ p} := by
  have heq : {p : C1UnitInterval | 0 ≤ p} =
      ⋂ t : unitInterval, {p : C1UnitInterval | (0 : ℝ) ≤ p.val.1 t} := by
    ext p
    simp [C1UnitInterval.le_iff]
  rw [heq]
  refine isClosed_iInter fun t ↦ isClosed_le continuous_const ?_
  exact ((continuous_eval_const t).comp continuous_fst).comp
    C1UnitInterval.isometry_val.continuous

/-- The positive cone of `C¹[0, 1]` is generating. -/
theorem isGeneratingCone_c1UnitInterval : IsGeneratingCone C1UnitInterval := by
  intro p
  refine ⟨p + c1Const ‖p.val.1‖, c1Const ‖p.val.1‖, fun t ↦ ?_,
    fun _ ↦ show (0 : ℝ) ≤ ‖p.val.1‖ from norm_nonneg _, (add_sub_cancel_right p _).symm⟩
  change (0 : ℝ) ≤ p.val.1 t + ‖p.val.1‖
  have hle : |p.val.1 t| ≤ ‖p.val.1‖ := ContinuousMap.norm_coe_le_norm p.val.1 t
  linarith [(abs_le.mp hle).1]

/-- Every monomial `t ↦ t ^ n` is nonnegative in `C¹[0, 1]`. -/
theorem c1Monomial_nonneg (n : ℕ) : (0 : C1UnitInterval) ≤ c1Monomial n := fun t ↦ by
  show (0 : C1UnitInterval).val.1 t ≤ (c1Monomial n).val.1 t
  simpa using pow_nonneg t.2.1 n

/-- Every monomial `t ↦ t ^ n` is bounded above by `1` in `C¹[0, 1]`. -/
theorem c1Monomial_le_c1One (n : ℕ) : c1Monomial n ≤ c1One := fun t ↦
  pow_le_one₀ t.2.1 t.2.2

/-- The `C¹`-norm of `t ↦ t ^ n` is at least `n`. -/
theorem natCast_le_norm_c1Monomial (n : ℕ) : (n : ℝ) ≤ ‖c1Monomial n‖ := by
  let oneI : unitInterval := ⟨1, zero_le_one, le_rfl⟩
  have h1 : (n : ℝ) = ‖(c1Monomial n).val.2 oneI‖ := by
    rw [c1Monomial_val_snd]
    simp [oneI]
  calc (n : ℝ) = ‖(c1Monomial n).val.2 oneI‖ := h1
    _ ≤ ‖(c1Monomial n).val.2‖ := ContinuousMap.norm_coe_le_norm _ oneI
    _ ≤ ‖(c1Monomial n).val‖ := le_max_right _ _
    _ = ‖c1Monomial n‖ := rfl

/-- The positive cone of `C¹[0, 1]` is not normal. -/
theorem not_isNormalCone_c1UnitInterval : ¬ IsNormalCone C1UnitInterval := by
  intro hnorm
  obtain ⟨C, _, hC⟩ := (isNormalCone_iff C1UnitInterval).mp hnorm
  obtain ⟨n, hn⟩ := exists_nat_gt (C * ‖c1One‖)
  have hle := hC (c1Monomial n) c1One (c1Monomial_nonneg n) (c1Monomial_le_c1One n)
  linarith [natCast_le_norm_c1Monomial n]

/-- The identity operator on `C¹[0, 1]` is order bounded. -/
theorem isOrderBoundedOp_id_c1UnitInterval :
    IsOrderBoundedOp (LinearMap.id : C1UnitInterval →ₗ[ℝ] C1UnitInterval) :=
  fun a b ↦ ⟨a, b, fun _ hx ↦ hx⟩

/-- The singleton `{I}` of the identity operator on `C¹[0, 1]` is collectively almost order
bounded. -/
theorem isCollAlmostOrderBounded_id_c1UnitInterval :
    IsCollAlmostOrderBounded ({LinearMap.id} : Set (C1UnitInterval →ₗ[ℝ] C1UnitInterval)) :=
  ((isOrderBoundedOp_iff_isCollOrderBounded_singleton _).mp
    isOrderBoundedOp_id_c1UnitInterval).isCollAlmostOrderBounded

/-- The identity operator on `C¹[0, 1]` is not order to norm bounded. -/
theorem not_isOrderToNormBoundedOp_id_c1UnitInterval :
    ¬ IsOrderToNormBoundedOp (LinearMap.id : C1UnitInterval →ₗ[ℝ] C1UnitInterval) := by
  intro h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (h 0 c1One)
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hmem : c1Monomial n ∈ (LinearMap.id : C1UnitInterval →ₗ[ℝ] C1UnitInterval) ''
      Set.Icc (0 : C1UnitInterval) c1One :=
    ⟨c1Monomial n, ⟨c1Monomial_nonneg n, c1Monomial_le_c1One n⟩, rfl⟩
  linarith [natCast_le_norm_c1Monomial n, hC _ hmem]

/-- The singleton `{I}` of the identity operator on `C¹[0, 1]` is not collectively order to norm
bounded. -/
theorem not_isCollOrderToNormBounded_id_c1UnitInterval :
    ¬ IsCollOrderToNormBounded ({LinearMap.id} : Set (C1UnitInterval →ₗ[ℝ] C1UnitInterval)) := by
  rw [← isOrderToNormBoundedOp_iff_isCollOrderToNormBounded_singleton]
  exact not_isOrderToNormBoundedOp_id_c1UnitInterval

/-- The identity operator on `C¹[0, 1]` is continuous (norm bounded). -/
theorem continuous_id_c1UnitInterval :
    Continuous (LinearMap.id : C1UnitInterval →ₗ[ℝ] C1UnitInterval) :=
  continuous_id

end C1Example

end Papers.arxiv_2410_17030

end
