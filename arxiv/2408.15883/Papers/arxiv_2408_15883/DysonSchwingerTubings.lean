module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.PlaneBinaryTubing
public import Papers.arxiv_2408_15883.CompatibleLabelings
public import Papers.arxiv_2408_15883.RGEEquivalence
public import Papers.arxiv_2408_15883.SeriesSystem

import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary-Tubing Dyson--Schwinger Series, Yukawa Rescaling, and Combinatorial Proof of Theorem 3.5

Formalizes the all-orders binary-tubing Dyson--Schwinger identities (Eqs. (2)--(3)), the Yukawa
Example 3.1 / Remark 3.12 rescaling, the combinatorial grafting proof of Theorem 3.5, the
Section 3.2 signed-root bridge, and the Remark 3.8 (`anc/gamma.py`)
coefficient check from `arXiv:2408.15883v1` (`resurgent_tubings.tex`), under standard Lean axioms:

1. **Binary-tubing Mellin tower & Eqs. (2)--(3)**: `mellinMonomialTower`,
   `anomalousDimTubingSeries`, `mellinMonomialTower_succ`,
   `rgeNegSeries_anomalousDimTubingSeries_eq_dseSolution_neg`, `tubingBivariateSeries`,
   `one_sub_tubingBivariateSeries_eq_dseSolution_neg`,
   `one_sub_rescale_neg_tubingBivariateSeries_eq_dseSolution_pos`, and
   `neg_coeff_one_dseSolution_neg`.
2. **Example 3.1 & Remark 3.12 (Yukawa)**: `coeff_yukawa_anomalousDimTubingSeries`,
   `binaryTubingSeries_map_eq_yukawaAnomalousDim`, `anomalousDimTubingSeries_yukawa_eq`,
   `coeff_one_dseSolution_yukawa_neg`, and `coeff_one_dseSolution_yukawa_pos`.
3. **Combinatorial proof of Theorem 3.5, Sec. 3.2 signed bridge & Remark 3.8**:
   `outerTubeRootZero`, `outerTubeSub`, `combGammaSeries`, `combOuterSeries`,
   `compatibleLabelingGraftEquiv`, `isCombDESolution_combGammaSeries`,
   `combGammaSeries_eq_anomalousDimODE`, `combOuterSeries_eq_outerLabelODE`,
   `anomalousDimODE_eq_anomalousDimTubingSeries`,
   `rgeNegSeries_anomalousDimODE_eq_dseSolution_neg`, `signedCombGammaSeries`,
   `signedCombGammaSeries_eq_anomalousDimTubingSeries`,
   `rgeNegSeries_signedCombGammaSeries_eq_dseSolution_neg`, and `gammaPy_coeffs_match`.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v1`):
  - Section 2, Eqs. (2)--(3):
    `mellinMonomialTower`, `anomalousDimTubingSeries`, `tubingBivariateSeries`,
    `one_sub_tubingBivariateSeries_eq_dseSolution_neg`, `neg_coeff_one_dseSolution_neg`.
  - Section 3, Example 3.1 & Remark 3.12:
    `coeff_yukawa_anomalousDimTubingSeries`, `anomalousDimTubingSeries_yukawa_eq`,
    `coeff_one_dseSolution_yukawa_neg`, `coeff_one_dseSolution_yukawa_pos`.
  - Section 3, Theorem 3.5: `outerTubeRootZero`, `combGammaSeries`,
    `combOuterSeries`, `compatibleLabelingGraftEquiv`, `isCombDESolution_combGammaSeries`,
    `combGammaSeries_eq_anomalousDimODE`, `rgeNegSeries_anomalousDimODE_eq_dseSolution_neg`.
  - Section 3.2 (signed-root Mellin transforms): `signedCombGammaSeries`,
    `signedCombGammaSeries_eq_anomalousDimTubingSeries`,
    `rgeNegSeries_signedCombGammaSeries_eq_dseSolution_neg`.
  - Remark 3.8 (`\label{remark gamma program}`, `anc/gamma.py`): `gammaPy_coeffs_match`.
-/

public section

namespace Papers.arxiv_2408_15883

open Finset PowerSeries
open scoped BigOperators

section TubingTowerAndDSE

variable {R : Type*} [CommRing R]

private theorem nodeCount_eq_size {n : ℕ} (x : OrderedTree.PlaneBinaryTubing n) :
    x.tree.indexPreOrder.nodeCount = n := by
  rw [OrderedTree.nodeCount_indexPreOrder]
  exact OrderedTree.mem_planeTreesOfSize_iff.mp x.mem_planeTreesOfSize

private theorem zero_mem_vertexFinset {n : ℕ} (x : OrderedTree.PlaneBinaryTubing n) :
    0 ∈ x.tree.indexPreOrder.vertexFinset := by
  rw [← OrderedTree.label_indexPreOrder x.tree]
  exact x.tree.indexPreOrder.label_mem_vertexFinset

private theorem one_le_rootMultiplicity_zero {n : ℕ} (x : OrderedTree.PlaneBinaryTubing n) :
    1 ≤ x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 :=
  OrderedTree.one_le_rootMultiplicity x.tree.isDistinctLabels_indexPreOrder
    x.tubing.isBinaryTubing (zero_mem_vertexFinset x)

private theorem rootMultiplicity_zero_le {n : ℕ} (x : OrderedTree.PlaneBinaryTubing n) :
    x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 ≤ n := by
  have hd := x.tree.isDistinctLabels_indexPreOrder
  have hbt := x.tubing.isBinaryTubing
  have h0 := zero_mem_vertexFinset x
  have hcard_rf := (OrderedTree.card_upperTubes_rootFiber hd hbt h0).2
  have hsub : (x.tree.indexPreOrder.rootFiber x.tubing.tubes 0 ∩
      x.tree.indexPreOrder.upperTubes x.tubing.tubes).card ≤
      (x.tree.indexPreOrder.upperTubes x.tubing.tubes).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hup := (OrderedTree.upperTubes_and_lowerTubes_partition hd hbt).2.2.1
  have hnc := nodeCount_eq_size x
  have hn1 : 1 ≤ n := by
    rw [← hnc, ← OrderedTree.card_vertexFinset_of_isDistinctLabels hd]
    exact x.tree.indexPreOrder.vertexFinset_nonempty.card_pos
  omega

/-- Binary-tubing Mellin monomial tower
$T_b(x) = \sum_{n \ge 1} x^n \sum_{\tau \in \mathcal{T}_n,\, b(0,\tau) = b} c(\tau)$. -/
noncomputable def mellinMonomialTower (c : ℕ → R) (b : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    ∑ x : OrderedTree.PlaneBinaryTubing n,
      if x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 = b then
        mellinMonomial c x.tree.indexPreOrder x.tubing.tubes
      else 0

/-- Definitional characterization of `mellinMonomialTower`. -/
theorem mellinMonomialTower_def (c : ℕ → R) (b : ℕ) :
    mellinMonomialTower c b =
      PowerSeries.mk fun n ↦
        ∑ x : OrderedTree.PlaneBinaryTubing n,
          if x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 = b then
            mellinMonomial c x.tree.indexPreOrder x.tubing.tubes
          else 0 := by rfl

/-- Coefficient `[x^n] (mellinMonomialTower c b)`. -/
@[simp]
theorem coeff_mellinMonomialTower (c : ℕ → R) (b n : ℕ) :
    coeff n (mellinMonomialTower c b) =
      ∑ x : OrderedTree.PlaneBinaryTubing n,
        if x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 = b then
          mellinMonomial c x.tree.indexPreOrder x.tubing.tubes
        else 0 := coeff_mk n _

/-- Binary-tubing anomalous-dimension series
$\gamma_{\mathrm{tube}}(x) = \sum_{n \ge 1} x^n \sum_{\tau \in \mathcal{T}_n}
\prod_{v \in V(\tau)} c_{b(v,\tau)-1}$. -/
noncomputable def anomalousDimTubingSeries (c : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    ∑ x : OrderedTree.PlaneBinaryTubing n,
      anomalousDimMellinWeight c x.tree.indexPreOrder x.tubing.tubes

/-- Definitional characterization of `anomalousDimTubingSeries`. -/
theorem anomalousDimTubingSeries_def (c : ℕ → R) :
    anomalousDimTubingSeries c =
      PowerSeries.mk fun n ↦
        ∑ x : OrderedTree.PlaneBinaryTubing n,
          anomalousDimMellinWeight c x.tree.indexPreOrder x.tubing.tubes := by rfl

/-- Coefficient `[x^n] (anomalousDimTubingSeries c)`. -/
@[simp]
theorem coeff_anomalousDimTubingSeries (c : ℕ → R) (n : ℕ) :
    coeff n (anomalousDimTubingSeries c) =
      ∑ x : OrderedTree.PlaneBinaryTubing n,
        anomalousDimMellinWeight c x.tree.indexPreOrder x.tubing.tubes := coeff_mk n _

/-- Constant coefficient `[x^0] (anomalousDimTubingSeries c) = 0`. -/
@[simp]
theorem constantCoeff_anomalousDimTubingSeries (c : ℕ → R) :
    constantCoeff (anomalousDimTubingSeries c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_anomalousDimTubingSeries]
  exact Fintype.sum_empty _

/-- Base level `mellinMonomialTower c 0 = 0` since `b(0, τ) ≥ 1`. -/
@[simp]
theorem mellinMonomialTower_zero (c : ℕ → R) : mellinMonomialTower c 0 = 0 := by
  ext n
  rw [coeff_mellinMonomialTower, map_zero]
  refine sum_eq_zero fun x _ ↦ ?_
  have h1 := one_le_rootMultiplicity_zero x
  exact ite_eq_right_iff.mpr (by omega)

/-- First level `mellinMonomialTower c 1 = X`: only the unique 1-vertex tubing has `b(0, τ) = 1`.
-/
@[simp]
theorem mellinMonomialTower_one (c : ℕ → R) : mellinMonomialTower c 1 = X := by
  ext n
  rw [coeff_mellinMonomialTower, coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp only [↓reduceIte]
    change (∑ x : OrderedTree.PlaneBinaryTubing 1,
      if x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 = 1 then
        mellinMonomial c x.tree.indexPreOrder x.tubing.tubes else 0) = 1
    rw [Fintype.sum_unique]
    let x : OrderedTree.PlaneBinaryTubing 1 := default
    have h1 := one_le_rootMultiplicity_zero x
    have hle := rootMultiplicity_zero_le x
    have hbeq : x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 = 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbeq h), mellinMonomial_def]
    have hcard : x.tree.indexPreOrder.vertexFinset.card = 1 := by
      rw [OrderedTree.card_vertexFinset_of_isDistinctLabels x.tree.isDistinctLabels_indexPreOrder,
        nodeCount_eq_size x]
    have herase : x.tree.indexPreOrder.vertexFinset.erase x.tree.indexPreOrder.label = ∅ := by
      rw [← card_eq_zero, card_erase_of_mem x.tree.indexPreOrder.label_mem_vertexFinset, hcard]
    rw [herase, prod_empty]
  · rw [ite_eq_right_iff.mpr (by omega)]
    refine sum_eq_zero fun x _ ↦ ?_
    obtain ⟨p, rfl⟩ := (OrderedTree.planeBinaryTubingGraftEquiv (n + 2) (by omega)).surjective x
    have hrm := OrderedTree.planeBinaryTubingGraftEquiv_rootMultiplicity_right (n + 2) (by omega)
      p (zero_mem_vertexFinset p.2.2.1)
    rw [OrderedTree.planeBinaryTubingGraftRightMap_zero] at hrm
    simp only [↓reduceIte] at hrm
    have h1 := one_le_rootMultiplicity_zero p.2.2.1
    exact ite_eq_right_iff.mpr (by omega)

private theorem mellinMonomial_graftEquiv (c : ℕ → R) {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    mellinMonomial c (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder
        (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tubing.tubes =
      anomalousDimMellinWeight c p.2.1.tree.indexPreOrder p.2.1.tubing.tubes *
        mellinMonomial c p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes := by
  let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
  let ι₁ := OrderedTree.planeBinaryTubingGraftLeftMap p
  let ι₂ := OrderedTree.planeBinaryTubingGraftRightMap p
  obtain ⟨hdisj, hpart⟩ := OrderedTree.planeBinaryTubingGraftEquiv_vertexFinset_partition n hn p
  have hinj₁ := OrderedTree.planeBinaryTubingGraft_injOn_left p
  have hinj₂ := OrderedTree.planeBinaryTubingGraft_injOn_right p
  have h0_in_R : (0 : ℕ) ∈ p.2.2.1.tree.indexPreOrder.vertexFinset.image ι₂ := by
    rw [← OrderedTree.planeBinaryTubingGraftRightMap_zero p]
    exact mem_image_of_mem ι₂ (zero_mem_vertexFinset p.2.2.1)
  have h0_not_L : (0 : ℕ) ∉ p.2.1.tree.indexPreOrder.vertexFinset.image ι₁ :=
    Finset.disjoint_right.mp hdisj h0_in_R
  have herase_eq : x.tree.indexPreOrder.vertexFinset.erase 0 =
      p.2.1.tree.indexPreOrder.vertexFinset.image ι₁ ∪
        (p.2.2.1.tree.indexPreOrder.vertexFinset.erase 0).image ι₂ := by
    ext v
    simp only [x, mem_erase, hpart, mem_union, mem_image]
    constructor
    · rintro ⟨hv0, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · refine Or.inr ⟨u, ⟨fun h0 ↦ hv0 ?_, hu⟩, rfl⟩
        rw [h0, OrderedTree.planeBinaryTubingGraftRightMap_zero]
    · rintro (⟨u, hu, rfl⟩ | ⟨u, ⟨hu0, hu⟩, rfl⟩)
      · exact ⟨fun h0 ↦ h0_not_L (h0 ▸ mem_image_of_mem ι₁ hu), Or.inl ⟨u, hu, rfl⟩⟩
      · refine ⟨fun h0 ↦ hu0 (hinj₂ hu (zero_mem_vertexFinset p.2.2.1)
          (h0.trans (OrderedTree.planeBinaryTubingGraftRightMap_zero p).symm)),
          Or.inr ⟨u, hu, rfl⟩⟩
  have hdisj_er : Disjoint (p.2.1.tree.indexPreOrder.vertexFinset.image ι₁)
      ((p.2.2.1.tree.indexPreOrder.vertexFinset.erase 0).image ι₂) :=
    hdisj.mono_right (image_subset_image (erase_subset 0 _))
  rw [mellinMonomial_def, OrderedTree.label_indexPreOrder, herase_eq, prod_union hdisj_er,
    prod_image (fun a ha b hb h ↦ hinj₁ ha hb h),
    prod_image (fun a ha b hb h ↦ hinj₂ (mem_of_mem_erase ha) (mem_of_mem_erase hb) h),
    anomalousDimMellinWeight_def, mellinMonomial_def, OrderedTree.label_indexPreOrder]
  congr 1
  · refine prod_congr rfl fun v hv ↦ ?_
    rw [OrderedTree.planeBinaryTubingGraftEquiv_rootMultiplicity_left n hn p hv]
  · refine prod_congr rfl fun v hv ↦ ?_
    rw [OrderedTree.planeBinaryTubingGraftEquiv_rootMultiplicity_right n hn p (mem_of_mem_erase hv),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (mem_erase.mp hv).1), add_zero]

/-- Tower recurrence $T_{b+1}(x) = \gamma_{\mathrm{tube}}(x) (2x\partial_x - 1) T_b(x)$ for
$b \ge 1$, proved via the plane binary-tubing grafting bijection. -/
theorem mellinMonomialTower_succ (c : ℕ → R) {b : ℕ} (hb : 1 ≤ b) :
    mellinMonomialTower c (b + 1) =
      anomalousDimTubingSeries c * pointingOp (mellinMonomialTower c b) := by
  ext n
  rw [coeff_mellinMonomialTower, coeff_mul]
  rcases n with _ | _ | n
  · rw [Fintype.sum_empty, Finset.Nat.antidiagonal_zero, sum_singleton, coeff_zero_eq_constantCoeff,
      constantCoeff_anomalousDimTubingSeries, zero_mul]
  · have hL : ∑ x : OrderedTree.PlaneBinaryTubing 1,
        (if x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 = b + 1 then
          mellinMonomial c x.tree.indexPreOrder x.tubing.tubes else 0) = 0 := by
      refine sum_eq_zero fun x _ ↦ ?_
      have hle := rootMultiplicity_zero_le x
      exact ite_eq_right_iff.mpr (by omega)
    have hR : ∑ p ∈ antidiagonal 1, coeff p.1 (anomalousDimTubingSeries c) *
        coeff p.2 (pointingOp (mellinMonomialTower c b)) = 0 := by
      rw [show antidiagonal 1 = {(0, 1), (1, 0)} from rfl, sum_insert (by decide), sum_singleton,
        coeff_zero_eq_constantCoeff, constantCoeff_anomalousDimTubingSeries, zero_mul, zero_add,
        constantCoeff_pointingOp, ← coeff_zero_eq_constantCoeff,
        coeff_mellinMonomialTower, Fintype.sum_empty, neg_zero, mul_zero]
    rw [hL, hR]
  · have hn : 2 ≤ n + 2 := by omega
    have hL : ∑ x : OrderedTree.PlaneBinaryTubing (n + 2),
          (if x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 = b + 1 then
            mellinMonomial c x.tree.indexPreOrder x.tubing.tubes else 0) =
        ∑ p : (i : Finset.Ico 1 (n + 2)) × OrderedTree.PlaneBinaryTubing (n + 2 - i.1) ×
            OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1),
          anomalousDimMellinWeight c p.2.1.tree.indexPreOrder p.2.1.tubing.tubes *
            if p.2.2.1.tree.indexPreOrder.rootMultiplicity p.2.2.1.tubing.tubes 0 = b then
              mellinMonomial c p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes else 0 := by
      refine Fintype.sum_equiv (OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn).symm _ _
        fun x ↦ ?_
      set p := (OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn).symm x
      have hx : OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn p = x :=
        (OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn).apply_symm_apply x
      rw [← hx, mellinMonomial_graftEquiv c hn p]
      have hrm := OrderedTree.planeBinaryTubingGraftEquiv_rootMultiplicity_right (n + 2) hn p
        (zero_mem_vertexFinset p.2.2.1)
      rw [OrderedTree.planeBinaryTubingGraftRightMap_zero] at hrm
      simp only [↓reduceIte] at hrm
      simp only [hrm, Nat.add_right_cancel_iff]
      split_ifs <;> ring
    rw [hL, Fintype.sum_sigma]
    have hL2 : ∑ i : Finset.Ico 1 (n + 2),
          ∑ q : OrderedTree.PlaneBinaryTubing (n + 2 - i.1) ×
              OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1),
            anomalousDimMellinWeight c q.1.tree.indexPreOrder q.1.tubing.tubes *
              (if q.2.1.tree.indexPreOrder.rootMultiplicity q.2.1.tubing.tubes 0 = b then
                mellinMonomial c q.2.1.tree.indexPreOrder q.2.1.tubing.tubes else 0) =
        ∑ i ∈ Ico 1 (n + 2),
          coeff (n + 2 - i) (anomalousDimTubingSeries c) *
            ((2 * (i : R) - 1) * coeff i (mellinMonomialTower c b)) := by
      rw [← sum_coe_sort (Ico 1 (n + 2))]
      refine sum_congr rfl fun i _ ↦ ?_
      have hi1 : 1 ≤ i.1 := (mem_Ico.mp i.2).1
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_coe, Nat.card_Icc,
        show 2 * i.1 - 1 + 1 - 1 = 2 * i.1 - 1 by omega, nsmul_eq_mul, ← mul_sum, ← sum_mul,
        ← coeff_anomalousDimTubingSeries, ← coeff_mellinMonomialTower]
      have hcast : ((2 * i.1 - 1 : ℕ) : R) = 2 * (i.1 : R) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]; ring
    rw [hL2]
    have hR : ∑ p ∈ antidiagonal (n + 2),
          coeff p.1 (anomalousDimTubingSeries c) *
            coeff p.2 (pointingOp (mellinMonomialTower c b)) =
        ∑ i ∈ range (n + 3),
          coeff (n + 2 - i) (anomalousDimTubingSeries c) *
            ((2 * (i : R) - 1) * coeff i (mellinMonomialTower c b)) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun j k ↦
        coeff j (anomalousDimTubingSeries c) * coeff k (pointingOp (mellinMonomialTower c b)),
        ← sum_flip]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hi)), coeff_pointingOp]
    rw [hR]
    have hsplit : range (n + 3) = insert 0 (insert (n + 2) (Ico 1 (n + 2))) := by
      ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hsplit, sum_insert (by simp), sum_insert (by simp), coeff_mellinMonomialTower,
      Fintype.sum_empty, mul_zero, mul_zero, zero_add, Nat.sub_self, coeff_zero_eq_constantCoeff,
      constantCoeff_anomalousDimTubingSeries, zero_mul, zero_add]

/-- Grouping binary tubings by root multiplicity `b(0, τ) ∈ {1, ..., n}` expresses
`anomalousDimTubingSeries c` as $\sum_{b=1}^n c_{b-1} T_b(x)$. -/
theorem coeff_anomalousDimTubingSeries_eq_sum_tower (c : ℕ → R) (n : ℕ) :
    coeff n (anomalousDimTubingSeries c) =
      ∑ b ∈ Icc 1 n, c (b - 1) * coeff n (mellinMonomialTower c b) := by
  rw [coeff_anomalousDimTubingSeries]
  simp_rw [coeff_mellinMonomialTower, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  have h1 := one_le_rootMultiplicity_zero x
  have hle := rootMultiplicity_zero_le x
  have hmem : x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 ∈ Icc 1 n :=
    mem_Icc.mpr ⟨h1, hle⟩
  rw [sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
    anomalousDimMellinWeight_eq_mul_mellinMonomial, OrderedTree.label_indexPreOrder, mul_comm]

section AllOrdersDSE

variable [Algebra ℚ R]

/-- All-orders RGE ↔ DSE identity (`s = -1`) for `anomalousDimTubingSeries c`. -/
theorem rgeNegSeries_anomalousDimTubingSeries_eq_dseSolution_neg (c : ℕ → R) :
    rgeNegSeries (-anomalousDimTubingSeries c) = dseSolution c (-1) :=
  dseSolution_neg_eq_rgeNegSeries_of_tower c (anomalousDimTubingSeries c) (mellinMonomialTower c)
    (constantCoeff_anomalousDimTubingSeries c) (mellinMonomialTower_zero c)
    (mellinMonomialTower_one c) (fun _ hb ↦ mellinMonomialTower_succ c hb)
    (coeff_anomalousDimTubingSeries_eq_sum_tower c)

/-- All-orders RGE ↔ DSE identity (`s = 1`, printed Eq. (1)) via $x \mapsto -x$. -/
theorem rescale_neg_rgeNegSeries_anomalousDimTubingSeries_eq_dseSolution_pos (c : ℕ → R) :
    PowerSeries.map (PowerSeries.rescale (-1 : R)) (rgeNegSeries (-anomalousDimTubingSeries c)) =
      dseSolution c 1 :=
  dseSolution_pos_eq_rescale_neg_rgeNegSeries_of_tower c (anomalousDimTubingSeries c)
    (mellinMonomialTower c) (constantCoeff_anomalousDimTubingSeries c)
    (mellinMonomialTower_zero c) (mellinMonomialTower_one c)
    (fun _ hb ↦ mellinMonomialTower_succ c hb) (coeff_anomalousDimTubingSeries_eq_sum_tower c)

/-- Explicit coefficient `[L^k] \phi_L(\tau)` of the tubing contribution polynomial
$\phi_L(\tau) = c(\tau) \sum_{i=1}^{b(\tau)} c_{b(\tau)-i} \frac{L^i}{i!}$. -/
noncomputable def tubeContribPhiLCoeff (c : ℕ → R) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) (k : ℕ) : R :=
  if 1 ≤ k ∧ k ≤ t.rootMultiplicity τ t.label then
    mellinMonomial c t τ * c (t.rootMultiplicity τ t.label - k) *
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹)
  else 0

/-- Definitional characterization of `tubeContribPhiLCoeff`. -/
theorem tubeContribPhiLCoeff_def (c : ℕ → R) (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) (k : ℕ) :
    tubeContribPhiLCoeff c t τ k =
      if 1 ≤ k ∧ k ≤ t.rootMultiplicity τ t.label then
        mellinMonomial c t τ * c (t.rootMultiplicity τ t.label - k) *
          algebraMap ℚ R ((k.factorial : ℚ)⁻¹)
      else 0 := by rfl

/-- At `k = 0`, `tubeContribPhiLCoeff` vanishes, agreeing with `constantCoeff_tubeContribPhiL`. -/
@[simp]
theorem tubeContribPhiLCoeff_zero (c : ℕ → R) (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) :
    tubeContribPhiLCoeff c t τ 0 = 0 := by
  rw [tubeContribPhiLCoeff_def, ite_eq_right_iff.mpr (by omega)]

/-- At `k = 1`, `tubeContribPhiLCoeff` equals `anomalousDimMellinWeight` and agrees with
`coeff 1 (tubeContribPhiL c t τ)`. -/
theorem tubeContribPhiLCoeff_one (c : ℕ → R) {t : OrderedTree ℕ} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset ℕ)} (hτ : t.IsBinaryTubing τ) :
    tubeContribPhiLCoeff c t τ 1 = anomalousDimMellinWeight c t τ ∧
    tubeContribPhiLCoeff c t τ 1 = coeff 1 (tubeContribPhiL c t τ) := by
  have hb1 : 1 ≤ t.rootMultiplicity τ t.label :=
    OrderedTree.one_le_rootMultiplicity ht hτ t.label_mem_vertexFinset
  have h1 : tubeContribPhiLCoeff c t τ 1 = anomalousDimMellinWeight c t τ := by
    rw [tubeContribPhiLCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, hb1⟩ h),
      Nat.factorial_one, Nat.cast_one, inv_one, map_one, mul_one,
      ← anomalousDimMellinWeight_eq_mul_mellinMonomial]
  exact ⟨h1, h1.trans (coeff_one_tubeContribPhiL c ht hτ).symm⟩

/-- Bivariate binary-tubing series
$S_{\mathrm{tube}}(x, L) = \sum_{n \ge 1} x^n \sum_{\tau \in \mathcal{T}_n} \phi_L(\tau)$. -/
noncomputable def tubingBivariateSeries (c : ℕ → R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun k ↦
    PowerSeries.mk fun n ↦
      ∑ x : OrderedTree.PlaneBinaryTubing n,
        tubeContribPhiLCoeff c x.tree.indexPreOrder x.tubing.tubes k

/-- Definitional characterization of `tubingBivariateSeries`. -/
theorem tubingBivariateSeries_def (c : ℕ → R) :
    tubingBivariateSeries c =
      PowerSeries.mk fun k ↦
        PowerSeries.mk fun n ↦
          ∑ x : OrderedTree.PlaneBinaryTubing n,
            tubeContribPhiLCoeff c x.tree.indexPreOrder x.tubing.tubes k := by rfl

/-- Coefficient `[L^k] (tubingBivariateSeries c)`. -/
@[simp]
theorem coeff_tubingBivariateSeries (c : ℕ → R) (k : ℕ) :
    coeff k (tubingBivariateSeries c) =
      PowerSeries.mk fun n ↦
        ∑ x : OrderedTree.PlaneBinaryTubing n,
          tubeContribPhiLCoeff c x.tree.indexPreOrder x.tubing.tubes k := coeff_mk k _

/-- `[L^0] (tubingBivariateSeries c) = 0`. -/
theorem coeff_zero_tubingBivariateSeries (c : ℕ → R) :
    coeff 0 (tubingBivariateSeries c) = 0 := by
  ext n; simp

/-- For every `k ≥ 1`, `[L^k] (tubingBivariateSeries c)` equals
`rgePlusCoeff (anomalousDimTubingSeries c) k`. -/
theorem coeff_tubingBivariateSeries_eq_rgePlusCoeff (c : ℕ → R) {k : ℕ} (hk : 1 ≤ k) :
    coeff k (tubingBivariateSeries c) = rgePlusCoeff (anomalousDimTubingSeries c) k := by
  ext n
  rw [coeff_tubingBivariateSeries, coeff_mk,
    coeff_rgePlusCoeff_of_tower c (anomalousDimTubingSeries c) (mellinMonomialTower c)
      (constantCoeff_anomalousDimTubingSeries c) (mellinMonomialTower_zero c)
      (mellinMonomialTower_one c) (fun _ hb ↦ mellinMonomialTower_succ c hb)
      (coeff_anomalousDimTubingSeries_eq_sum_tower c) k hk n]
  simp_rw [coeff_mellinMonomialTower, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [tubeContribPhiLCoeff_def, OrderedTree.label_indexPreOrder]
  have hle := rootMultiplicity_zero_le x
  by_cases hkb : k ≤ x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0
  · have hmem : x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 ∈ Icc k n :=
      mem_Icc.mpr ⟨hkb, hle⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk, hkb⟩ h), sum_ite_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
    ring
  · have hnot : x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 ∉ Icc k n := fun hm ↦
      hkb (mem_Icc.mp hm).1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hkb), sum_ite_eq,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]

/-- **Eq. (2) (`s = -1`)**: $1 - S_{\mathrm{tube}}(x, L) = G_-(x, L)$ solves the sign-corrected
Dyson--Schwinger equation to all orders. -/
theorem one_sub_tubingBivariateSeries_eq_dseSolution_neg (c : ℕ → R) :
    1 - tubingBivariateSeries c = dseSolution c (-1) := by
  rw [← rgeNegSeries_anomalousDimTubingSeries_eq_dseSolution_neg c]
  refine PowerSeries.ext fun k ↦ ?_
  rw [map_sub, coeff_one, coeff_rgeNegSeries]
  rcases k with _ | k
  · ext n; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), zero_sub,
      coeff_tubingBivariateSeries_eq_rgePlusCoeff c (Nat.succ_pos k),
      rgeNegCoeff_neg_eq_neg_rgePlusCoeff _ (Nat.succ_pos k)]

/-- **Eq. (2) (`s = 1`, printed Eq. (1))**: substituting $x \mapsto -x$ into
$1 - S_{\mathrm{tube}}(x, L)$ yields `dseSolution c 1`. -/
theorem one_sub_rescale_neg_tubingBivariateSeries_eq_dseSolution_pos (c : ℕ → R) :
    1 - PowerSeries.map (PowerSeries.rescale (-1 : R)) (tubingBivariateSeries c) =
      dseSolution c 1 := by
  rw [← rescale_neg_rgeNegSeries_anomalousDimTubingSeries_eq_dseSolution_pos c,
    rgeNegSeries_anomalousDimTubingSeries_eq_dseSolution_neg c,
    ← one_sub_tubingBivariateSeries_eq_dseSolution_neg c, map_sub, map_one]

/-- **Eq. (3)**: `[L^1] S_tube(x, L) = γ_tube(x)`. -/
theorem coeff_one_tubingBivariateSeries (c : ℕ → R) :
    coeff 1 (tubingBivariateSeries c) = anomalousDimTubingSeries c := by
  rw [coeff_tubingBivariateSeries_eq_rgePlusCoeff c le_rfl, rgePlusCoeff_one]

/-- **Eq. (3) (`s = -1`)**: `-[L^1] G_-(x, L) = γ_tube(x)`. -/
theorem neg_coeff_one_dseSolution_neg (c : ℕ → R) :
    -coeff 1 (dseSolution c (-1)) = anomalousDimTubingSeries c := by
  rw [← one_sub_tubingBivariateSeries_eq_dseSolution_neg c, map_sub, coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), zero_sub, neg_neg,
    coeff_one_tubingBivariateSeries]

/-- **Eq. (3) (`s = 1`)**: `[L^1] G(x, L) = -γ_tube(-x)`. -/
theorem coeff_one_dseSolution_pos (c : ℕ → R) :
    coeff 1 (dseSolution c 1) =
      -(PowerSeries.rescale (-1 : R) (anomalousDimTubingSeries c)) := by
  rw [← one_sub_rescale_neg_tubingBivariateSeries_eq_dseSolution_pos c, map_sub, coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), zero_sub, coeff_map,
    coeff_one_tubingBivariateSeries]

end AllOrdersDSE

end TubingTowerAndDSE

section YukawaRescaling

/-- Example 3.1: for the Yukawa Mellin coefficients $c_i = 2^{-(i+1)}$,
$[x^n] \gamma_{\mathrm{tube}}(x) = 2^{1 - 2n} N_n$ where $N_n$ counts plane binary tubings. -/
theorem coeff_yukawa_anomalousDimTubingSeries (n : ℕ) :
    coeff n (anomalousDimTubingSeries yukawaMellinCoeff) =
      (1 / 2 : ℚ) ^ (2 * n - 1) * (OrderedTree.binaryTubingCount n : ℚ) := by
  rw [coeff_anomalousDimTubingSeries]
  have hterm : ∀ x : OrderedTree.PlaneBinaryTubing n,
      anomalousDimMellinWeight yukawaMellinCoeff x.tree.indexPreOrder x.tubing.tubes =
        (1 / 2 : ℚ) ^ (2 * n - 1) := fun x ↦ by
    rw [yukawa_anomalousDimMellinWeight x.tree.isDistinctLabels_indexPreOrder
      x.tubing.isBinaryTubing, nodeCount_eq_size x]
  rw [sum_congr rfl fun x _ ↦ hterm x, sum_const, card_univ, OrderedTree.binaryTubingCount_def,
    nsmul_eq_mul, mul_comm]

/-- The binary-tubing generating series cast to `ℚ` equals `yukawaAnomalousDim`. -/
theorem binaryTubingSeries_map_eq_yukawaAnomalousDim :
    OrderedTree.binaryTubingSeries.map (Int.castRingHom ℚ) = yukawaAnomalousDim := by
  let F : PowerSeries ℚ := OrderedTree.binaryTubingSeries.map (Int.castRingHom ℚ)
  have hF0 : constantCoeff F = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      OrderedTree.constantCoeff_binaryTubingSeries, map_zero]
  have hode : F = X + F * pointingOp F := by
    have hZ := congrArg (PowerSeries.map (Int.castRingHom ℚ)) OrderedTree.binaryTubingSeries_eq_ode
    rw [map_add, map_mul, PowerSeries.map_X] at hZ
    refine hZ.trans ?_
    congr 2
    ext n
    rw [coeff_map, map_sub,
      show (2 : PowerSeries ℤ) * (X * derivative OrderedTree.binaryTubingSeries) =
        C (2 : ℤ) * (X * derivative OrderedTree.binaryTubingSeries) from by rw [← map_ofNat C 2],
      coeff_C_mul, coeff_pointingOp]
    rcases n with _ | m
    · simp [hF0]
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_map, map_sub, map_mul, map_mul, map_add,
        map_one, map_ofNat, map_natCast]
      push_cast; ring
  have hsolF : IsCombDESolution (![(1 : ℚ)] : Fin 1 → ℚ) F (fun _ ↦ F - X) :=
    { constantCoeff_γ := hF0
      constantCoeff_L := fun _ ↦ by rw [map_sub, hF0, constantCoeff_X, sub_zero]
      γ_eq := by simp
      L_eq := fun j ↦ by
        have hj : ({i : Fin 1 | i ≤ j} : Finset (Fin 1)) = univ := by
          ext i; fin_cases i; fin_cases j; simp
        fin_cases j
        rw [hj, Fin.sum_univ_one, add_sub_cancel]
        change F - X = C ((![(1 : ℚ)] : Fin 1 → ℚ) 0) * F * pointingOp F
        rw [show (![(1 : ℚ)] : Fin 1 → ℚ) 0 = 1 from rfl, map_one, one_mul]
        exact sub_eq_of_eq_add' hode }
  have hY0 : constantCoeff yukawaAnomalousDim = 0 := by
    rw [← coeff_zero_eq_constantCoeff]; exact coeff_yukawaAnomalousDim.1
  have hYode : yukawaAnomalousDim - X = yukawaAnomalousDim * pointingOp yukawaAnomalousDim := by
    have h := ode_yukawaAnomalousDim
    rw [odeStepOp_def, map_one, one_mul] at h
    exact sub_eq_of_eq_add' (eq_add_of_sub_eq h)
  have hsolY : IsCombDESolution (![(1 : ℚ)] : Fin 1 → ℚ) yukawaAnomalousDim
      (fun _ ↦ yukawaAnomalousDim - X) :=
    { constantCoeff_γ := hY0
      constantCoeff_L := fun _ ↦ by rw [map_sub, hY0, constantCoeff_X, sub_zero]
      γ_eq := by simp
      L_eq := fun j ↦ by
        have hj : ({i : Fin 1 | i ≤ j} : Finset (Fin 1)) = univ := by
          ext i; fin_cases i; fin_cases j; simp
        fin_cases j
        rw [hj, Fin.sum_univ_one, add_sub_cancel]
        change yukawaAnomalousDim - X =
          C ((![(1 : ℚ)] : Fin 1 → ℚ) 0) * yukawaAnomalousDim * pointingOp yukawaAnomalousDim
        rw [show (![(1 : ℚ)] : Fin 1 → ℚ) 0 = 1 from rfl, map_one, one_mul]
        exact hYode }
  exact (eq_anomalousDimODE_of_isCombDESolution hsolF).1.trans
    (eq_anomalousDimODE_of_isCombDESolution hsolY).1.symm

/-- Example 3.1 / Remark 3.12:
$\gamma_{\mathrm{tube}}^{\mathrm{Yukawa}}(x) = 2 \gamma_{\mathrm{Yukawa}}(x / 4)$. -/
theorem anomalousDimTubingSeries_yukawa_eq :
    anomalousDimTubingSeries yukawaMellinCoeff =
      2 * PowerSeries.rescale (1 / 4 : ℚ) yukawaAnomalousDim := by
  ext n
  rw [coeff_yukawa_anomalousDimTubingSeries,
    show (2 : PowerSeries ℚ) * PowerSeries.rescale (1 / 4 : ℚ) yukawaAnomalousDim =
      C (2 : ℚ) * PowerSeries.rescale (1 / 4 : ℚ) yukawaAnomalousDim from by rw [← map_ofNat C 2],
    coeff_C_mul, coeff_rescale, ← binaryTubingSeries_map_eq_yukawaAnomalousDim, coeff_map,
    OrderedTree.coeff_binaryTubingSeries, map_natCast]
  rcases n with _ | n
  · simp [OrderedTree.binaryTubingCount_zero]
  · have hpow : (1 / 2 : ℚ) ^ (2 * (n + 1) - 1) = 2 * (1 / 4 : ℚ) ^ (n + 1) := by
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ, pow_succ, pow_mul]
      norm_num; ring
    rw [hpow, mul_assoc]

/-- Yukawa DSE anomalous dimension (`s = -1`):
$-[L^1] G_-^{\mathrm{Yukawa}}(x, L) = 2 \gamma_{\mathrm{Yukawa}}(x / 4)$. -/
theorem coeff_one_dseSolution_yukawa_neg :
    -coeff 1 (dseSolution yukawaMellinCoeff (-1)) =
      2 * PowerSeries.rescale (1 / 4 : ℚ) yukawaAnomalousDim := by
  rw [neg_coeff_one_dseSolution_neg, anomalousDimTubingSeries_yukawa_eq]

/-- Yukawa DSE anomalous dimension (`s = 1`, printed Eq. (1) & Remark 3.12):
$[L^1] G^{\mathrm{Yukawa}}(x, L) = -2 \gamma_{\mathrm{Yukawa}}(-x / 4)$. -/
theorem coeff_one_dseSolution_yukawa_pos :
    coeff 1 (dseSolution yukawaMellinCoeff 1) =
      -(2 * PowerSeries.rescale (-1 / 4 : ℚ) yukawaAnomalousDim) := by
  rw [coeff_one_dseSolution_pos, anomalousDimTubingSeries_yukawa_eq, map_mul, map_ofNat]
  congr 2
  ext n
  rw [coeff_rescale, coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow]
  norm_num

end YukawaRescaling

section Theorem35CombinatorialProof

/-- The maximal upper tube rooted at `0`, defined as the upper part of the total vertex tube. -/
noncomputable def outerTubeRootZero {n : ℕ} (x : OrderedTree.PlaneBinaryTubing n) : Finset ℕ :=
  x.tree.indexPreOrder.upperPart x.tubing.tubes x.tree.indexPreOrder.vertexFinset

/-- Definitional characterization of `outerTubeRootZero`. -/
theorem outerTubeRootZero_def {n : ℕ} (x : OrderedTree.PlaneBinaryTubing n) :
    outerTubeRootZero x =
      x.tree.indexPreOrder.upperPart x.tubing.tubes x.tree.indexPreOrder.vertexFinset := by rfl

/-- For `n ≥ 2`, `outerTubeRootZero x` belongs to `x.tree.indexPreOrder.upperTubes x.tubing.tubes`.
-/
theorem outerTubeRootZero_mem_upperTubes {n : ℕ} (hn : 2 ≤ n)
    (x : OrderedTree.PlaneBinaryTubing n) :
    outerTubeRootZero x ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes := by
  rw [outerTubeRootZero_def, OrderedTree.upperTubes_def]
  refine mem_image_of_mem _ (OrderedTree.mem_nonSingletonTubes_iff.mpr
    ⟨x.tubing.isBinaryTubing.vertexFinset_mem, ?_⟩)
  rw [OrderedTree.card_vertexFinset_of_isDistinctLabels x.tree.isDistinctLabels_indexPreOrder,
    nodeCount_eq_size x]
  exact hn

/-- `outerTubeRootZero x` bundled as an element of `upperTubes` for `n ≥ 2`. -/
noncomputable def outerTubeSub {n : ℕ} (hn : 2 ≤ n) (x : OrderedTree.PlaneBinaryTubing n) :
    {U // U ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes} :=
  ⟨outerTubeRootZero x, outerTubeRootZero_mem_upperTubes hn x⟩

/-- `outerTubeRootZero x` has root `0` for `n ≥ 2`. -/
theorem tubeRoot_outerTubeRootZero {n : ℕ} (hn : 2 ≤ n) (x : OrderedTree.PlaneBinaryTubing n) :
    x.tree.indexPreOrder.tubeRoot (outerTubeRootZero x) = 0 := by
  have hns : x.tree.indexPreOrder.vertexFinset ∈ OrderedTree.nonSingletonTubes x.tubing.tubes := by
    rw [OrderedTree.mem_nonSingletonTubes_iff,
      OrderedTree.card_vertexFinset_of_isDistinctLabels x.tree.isDistinctLabels_indexPreOrder,
      nodeCount_eq_size x]
    exact ⟨x.tubing.isBinaryTubing.vertexFinset_mem, hn⟩
  rw [outerTubeRootZero_def,
    OrderedTree.tubeRoot_upperPart x.tree.isDistinctLabels_indexPreOrder
      x.tubing.isBinaryTubing hns,
    OrderedTree.tubeRoot_vertexFinset x.tree.isDistinctLabels_indexPreOrder,
    OrderedTree.label_indexPreOrder]

/-- Under the grafting bijection `planeBinaryTubingGraftEquiv n hn p`, `outerTubeRootZero` is
precisely the embedded vertex set of the right subtree `p.2.2.1`. -/
theorem outerTubeRootZero_graftEquiv {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    outerTubeRootZero (OrderedTree.planeBinaryTubingGraftEquiv n hn p) =
      p.2.2.1.tree.indexPreOrder.vertexFinset.image
        (OrderedTree.planeBinaryTubingGraftRightMap p) := by
  let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
  let B₁ := p.2.2.1.tree.indexPreOrder.vertexFinset.image
    (OrderedTree.planeBinaryTubingGraftRightMap p)
  let B₂ := p.2.1.tree.indexPreOrder.vertexFinset.image
    (OrderedTree.planeBinaryTubingGraftLeftMap p)
  obtain ⟨hdisj, hpart⟩ := OrderedTree.planeBinaryTubingGraftEquiv_vertexFinset_partition n hn p
  have htubes := OrderedTree.planeBinaryTubingGraftEquiv_tubing_tubes n hn p
  have hB₁ : B₁ ∈ x.tubing.tubes := by
    rw [htubes, OrderedTree.mem_graftTubing_iff]
    exact Or.inr (Or.inr (OrderedTree.mem_mapTubing_iff.mpr
      ⟨p.2.2.1.tree.indexPreOrder.vertexFinset, p.2.2.1.tubing.isBinaryTubing.vertexFinset_mem,
        rfl⟩))
  have hB₂ : B₂ ∈ x.tubing.tubes := by
    rw [htubes, OrderedTree.mem_graftTubing_iff]
    exact Or.inr (Or.inl (OrderedTree.mem_mapTubing_iff.mpr
      ⟨p.2.1.tree.indexPreOrder.vertexFinset, p.2.1.tubing.isBinaryTubing.vertexFinset_mem, rfl⟩))
  have hrt : x.tree.indexPreOrder.tubeRoot x.tree.indexPreOrder.vertexFinset ∈ B₁ := by
    rw [OrderedTree.tubeRoot_vertexFinset x.tree.isDistinctLabels_indexPreOrder,
      OrderedTree.label_indexPreOrder, ← OrderedTree.planeBinaryTubingGraftRightMap_zero p]
    exact mem_image_of_mem _ (zero_mem_vertexFinset p.2.2.1)
  exact (OrderedTree.upperPart_and_lowerPart_eq_of_bipartition x.tubing.isBinaryTubing hB₁ hB₂
    hdisj.symm (by rw [hpart, union_comm]) hrt).1

/-- Every upper tube rooted at `0` is contained in `outerTubeRootZero x`. -/
theorem subset_outerTubeRootZero_of_mem_rootFiber_inter_upperTubes {n : ℕ} (hn : 2 ≤ n)
    (x : OrderedTree.PlaneBinaryTubing n) {U : Finset ℕ}
    (hU : U ∈ x.tree.indexPreOrder.rootFiber x.tubing.tubes 0 ∩
      x.tree.indexPreOrder.upperTubes x.tubing.tubes) :
    U ⊆ outerTubeRootZero x := by
  let t := x.tree.indexPreOrder; let τ := x.tubing.tubes
  have hd := x.tree.isDistinctLabels_indexPreOrder; have hbt := x.tubing.isBinaryTubing
  obtain ⟨hUrf, hUup⟩ := mem_inter.mp hU
  obtain ⟨hUτ, hUrt⟩ := OrderedTree.mem_rootFiber_iff.mp hUrf
  have hns : t.vertexFinset ∈ OrderedTree.nonSingletonTubes τ := by
    rw [OrderedTree.mem_nonSingletonTubes_iff,
      OrderedTree.card_vertexFinset_of_isDistinctLabels hd, nodeCount_eq_size x]
    exact ⟨hbt.vertexFinset_mem, hn⟩
  obtain ⟨hB₁τ, hB₂τ, _, _, _, hrt_not⟩ := OrderedTree.upperPart_and_lowerPart_spec hd hbt hns
  have hUne : U ≠ t.vertexFinset := fun heq ↦ by
    have hdisj := (OrderedTree.upperTubes_and_lowerTubes_partition hd hbt).2.1
    exact Finset.disjoint_left.mp hdisj (heq ▸ hUup)
      (OrderedTree.lowerTubes_def t τ ▸ mem_insert_self _ _)
  have hUss : U ⊂ t.vertexFinset :=
    Finset.ssubset_iff_subset_ne.mpr ⟨(hbt.isTube hUτ).subset_vertexFinset, hUne⟩
  rcases OrderedTree.ssubset_subset_bipartition hbt.isLaminar hB₁τ hB₂τ
      (hbt.isTube hB₁τ).nonempty (t.disjoint_upperPart_lowerPart τ t.vertexFinset)
      (t.upperPart_union_lowerPart τ t.vertexFinset) hUτ (hbt.isTube hUτ).nonempty hUss with
    hsub | hsub
  · exact hsub
  · exfalso
    have h0U : (0 : ℕ) ∈ U := hUrt ▸ OrderedTree.tubeRoot_mem hd (hbt.isTube hUτ)
    have hrtV : t.tubeRoot t.vertexFinset = 0 := by
      rw [OrderedTree.tubeRoot_vertexFinset hd, OrderedTree.label_indexPreOrder]
    exact hrt_not (hrtV.symm ▸ hsub h0U)

private theorem tubeRoot_graftEquiv_right {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1))
    {U : Finset ℕ} (hU : U ∈ p.2.2.1.tubing.tubes) :
    (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.tubeRoot
        (U.image (OrderedTree.planeBinaryTubingGraftRightMap p)) =
      OrderedTree.planeBinaryTubingGraftRightMap p (p.2.2.1.tree.indexPreOrder.tubeRoot U) := by
  let v := p.2.2.1.tree.indexPreOrder.tubeRoot U
  have hv : v ∈ p.2.2.1.tree.indexPreOrder.vertexFinset :=
    (p.2.2.1.tubing.isBinaryTubing.isTube hU).subset_vertexFinset
      (OrderedTree.tubeRoot_mem p.2.2.1.tree.isDistinctLabels_indexPreOrder
        (p.2.2.1.tubing.isBinaryTubing.isTube hU))
  have hUrf : U ∈ p.2.2.1.tree.indexPreOrder.rootFiber p.2.2.1.tubing.tubes v :=
    OrderedTree.mem_rootFiber_iff.mpr ⟨hU, rfl⟩
  by_cases hv0 : v = 0
  · have hmem : U.image (OrderedTree.planeBinaryTubingGraftRightMap p) ∈
        (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.rootFiber
          (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tubing.tubes 0 := by
      rw [OrderedTree.planeBinaryTubingGraftEquiv_rootFiber_zero n hn p]
      exact mem_insert_of_mem (OrderedTree.mem_mapTubing_iff.mpr ⟨U, hv0 ▸ hUrf, rfl⟩)
    rw [(OrderedTree.mem_rootFiber_iff.mp hmem).2]
    change 0 = OrderedTree.planeBinaryTubingGraftRightMap p v
    rw [hv0, OrderedTree.planeBinaryTubingGraftRightMap_zero]
  · have hmem : U.image (OrderedTree.planeBinaryTubingGraftRightMap p) ∈
        (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.rootFiber
          (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tubing.tubes
          (OrderedTree.planeBinaryTubingGraftRightMap p v) := by
      rw [OrderedTree.planeBinaryTubingGraftEquiv_rootFiber_right_ne_zero n hn p hv hv0]
      exact OrderedTree.mem_mapTubing_iff.mpr ⟨U, hUrf, rfl⟩
    exact (OrderedTree.mem_rootFiber_iff.mp hmem).2

private theorem mem_upperTubes_imp_mem_tubes {n : ℕ} (x : OrderedTree.PlaneBinaryTubing n)
    {U : Finset ℕ} (hU : U ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes) :
    U ∈ x.tubing.tubes :=
  (Finset.ext_iff.mp (OrderedTree.upperTubes_and_lowerTubes_partition
    x.tree.isDistinctLabels_indexPreOrder x.tubing.isBinaryTubing).1 U).mp (mem_union_left _ hU)

private theorem image_ssubset_image_iff {f : ℕ → ℕ} {S A B : Finset ℕ}
    (hf : Set.InjOn f (S : Set ℕ)) (hA : A ⊆ S) (hB : B ⊆ S) :
    A.image f ⊂ B.image f ↔ A ⊂ B := by
  have hsub : A.image f ⊆ B.image f ↔ A ⊆ B := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ image_subset_image h⟩
    obtain ⟨y, hyB, hyx⟩ := mem_image.mp (h (mem_image_of_mem f hx))
    exact (hf (hB hyB) (hA hx) hyx) ▸ hyB
  simp only [Finset.ssubset_iff_subset_ne, hsub]
  refine ⟨fun ⟨h, hne⟩ ↦ ⟨h, fun heq ↦ hne (heq ▸ rfl)⟩, fun ⟨h, hne⟩ ↦ ⟨h, fun heq ↦ hne ?_⟩⟩
  have hsub' : B ⊆ A := by
    intro x hx
    obtain ⟨y, hyA, hyx⟩ := mem_image.mp (heq.symm ▸ mem_image_of_mem f hx)
    exact (hf (hA hyA) (hB hx) hyx) ▸ hyA
  exact Subset.antisymm h hsub'

private noncomputable def upperTubesGraftEquiv {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    (Unit ⊕
      {U // U ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes} ⊕
      {U // U ∈ p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes}) ≃
    {U // U ∈ (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.upperTubes
      (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tubing.tubes} := by
  classical
  let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
  let ι₁ := OrderedTree.planeBinaryTubingGraftLeftMap p
  let ι₂ := OrderedTree.planeBinaryTubingGraftRightMap p
  let O := p.2.2.1.tree.indexPreOrder.vertexFinset.image ι₂
  have hup := OrderedTree.planeBinaryTubingGraftEquiv_upperTubes n hn p
  have hdisj := (OrderedTree.planeBinaryTubingGraftEquiv_vertexFinset_partition n hn p).1
  have hinj₁ := OrderedTree.planeBinaryTubingGraft_injOn_left p
  have hinj₂ := OrderedTree.planeBinaryTubingGraft_injOn_right p
  let f : (Unit ⊕
      {U // U ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes} ⊕
      {U // U ∈ p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes}) →
      {U // U ∈ x.tree.indexPreOrder.upperTubes x.tubing.tubes} := fun q ↦
    match q with
    | Sum.inl () => ⟨O, hup ▸ mem_insert_self _ _⟩
    | Sum.inr (Sum.inl U) =>
        ⟨U.1.image ι₁, hup ▸ mem_insert_of_mem (mem_union_left _
          (OrderedTree.mem_mapTubing_iff.mpr ⟨U.1, U.2, rfl⟩))⟩
    | Sum.inr (Sum.inr U) =>
        ⟨U.1.image ι₂, hup ▸ mem_insert_of_mem (mem_union_right _
          (OrderedTree.mem_mapTubing_iff.mpr ⟨U.1, U.2, rfl⟩))⟩
  have hsubL : ∀ U : {U // U ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes},
      U.1 ⊆ p.2.1.tree.indexPreOrder.vertexFinset := fun U ↦
    (p.2.1.tubing.isBinaryTubing.isTube
      (mem_upperTubes_imp_mem_tubes p.2.1 U.2)).subset_vertexFinset
  have hsubR : ∀ U : {U // U ∈ p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes},
      U.1 ⊆ p.2.2.1.tree.indexPreOrder.vertexFinset := fun U ↦
    (p.2.2.1.tubing.isBinaryTubing.isTube
      (mem_upperTubes_imp_mem_tubes p.2.2.1 U.2)).subset_vertexFinset
  have hneO_R : ∀ U : {U // U ∈ p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes},
      U.1.image ι₂ ≠ O := fun U heq ↦ by
    have hUne : U.1 ≠ p.2.2.1.tree.indexPreOrder.vertexFinset := fun h ↦
      Finset.disjoint_left.mp (OrderedTree.upperTubes_and_lowerTubes_partition
        p.2.2.1.tree.isDistinctLabels_indexPreOrder p.2.2.1.tubing.isBinaryTubing).2.1
        (h ▸ U.2) (OrderedTree.lowerTubes_def p.2.2.1.tree.indexPreOrder
          p.2.2.1.tubing.tubes ▸ mem_insert_self _ _)
    have hss : U.1 ⊂ p.2.2.1.tree.indexPreOrder.vertexFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsubR U, hUne⟩
    exact ((image_ssubset_image_iff hinj₂ (hsubR U) Subset.rfl).mpr hss).ne heq
  have hneLR : ∀ (U₁ : {U // U ∈ p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes})
      (V : Finset ℕ), V ⊆ p.2.2.1.tree.indexPreOrder.vertexFinset →
      U₁.1.image ι₁ ≠ V.image ι₂ := fun U₁ V hV heq ↦ by
    obtain ⟨v, hv⟩ := (p.2.1.tubing.isBinaryTubing.isTube
      (mem_upperTubes_imp_mem_tubes p.2.1 U₁.2)).nonempty
    exact Finset.disjoint_left.mp hdisj (mem_image_of_mem ι₁ (hsubL U₁ hv))
      (image_subset_image hV (heq ▸ mem_image_of_mem ι₁ hv))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q₁ q₂ hEq
    have hv : (f q₁).1 = (f q₂).1 := congrArg Subtype.val hEq
    rcases q₁ with ⟨⟩ | U₁ | U₁ <;> rcases q₂ with ⟨⟩ | U₂ | U₂
    · rfl
    · exact absurd hv.symm (hneLR U₂ _ Subset.rfl)
    · exact absurd hv.symm (hneO_R U₂)
    · exact absurd hv (hneLR U₁ _ Subset.rfl)
    · dsimp only [f] at hv
      congr 2; exact Subtype.ext (Subset.antisymm
        (fun a ha ↦ by
          obtain ⟨b, hb, hba⟩ := mem_image.mp (hv ▸ mem_image_of_mem ι₁ ha)
          exact (hinj₁ (hsubL U₂ hb) (hsubL U₁ ha) hba) ▸ hb)
        (fun a ha ↦ by
          obtain ⟨b, hb, hba⟩ := mem_image.mp (hv.symm ▸ mem_image_of_mem ι₁ ha)
          exact (hinj₁ (hsubL U₁ hb) (hsubL U₂ ha) hba) ▸ hb))
    · exact absurd hv (hneLR U₁ U₂.1 (hsubR U₂))
    · exact absurd hv (hneO_R U₁)
    · exact absurd hv.symm (hneLR U₂ U₁.1 (hsubR U₁))
    · dsimp only [f] at hv
      congr 2; exact Subtype.ext (Subset.antisymm
        (fun a ha ↦ by
          obtain ⟨b, hb, hba⟩ := mem_image.mp (hv ▸ mem_image_of_mem ι₂ ha)
          exact (hinj₂ (hsubR U₂ hb) (hsubR U₁ ha) hba) ▸ hb)
        (fun a ha ↦ by
          obtain ⟨b, hb, hba⟩ := mem_image.mp (hv.symm ▸ mem_image_of_mem ι₂ ha)
          exact (hinj₂ (hsubR U₁ hb) (hsubR U₂ ha) hba) ▸ hb))
  · intro ⟨U, hU⟩
    rw [hup, mem_insert, mem_union] at hU
    rcases hU with rfl | hL | hR
    · exact ⟨Sum.inl (), rfl⟩
    · obtain ⟨D, hD, rfl⟩ := OrderedTree.mem_mapTubing_iff.mp hL
      exact ⟨Sum.inr (Sum.inl ⟨D, hD⟩), rfl⟩
    · obtain ⟨D, hD, rfl⟩ := OrderedTree.mem_mapTubing_iff.mp hR
      exact ⟨Sum.inr (Sum.inr ⟨D, hD⟩), rfl⟩

/-- Combinatorial anomalous-dimension generating series
$\gamma_{\mathrm{comb}}(x) = \sum_{n \ge 1} x^n \sum_{\tau \in \mathcal{T}_n} L(\tau)$. -/
noncomputable def combGammaSeries {m : ℕ} (a : Fin m → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    ∑ x : OrderedTree.PlaneBinaryTubing n,
      (compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ)

/-- Definitional characterization of `combGammaSeries`. -/
theorem combGammaSeries_def {m : ℕ} (a : Fin m → ℕ) :
    combGammaSeries a =
      PowerSeries.mk fun n ↦
        ∑ x : OrderedTree.PlaneBinaryTubing n,
          (compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ) := by rfl

/-- Coefficient `[x^n] (combGammaSeries a)`. -/
@[simp]
theorem coeff_combGammaSeries {m : ℕ} (a : Fin m → ℕ) (n : ℕ) :
    coeff n (combGammaSeries a) =
      ∑ x : OrderedTree.PlaneBinaryTubing n,
        (compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes : ℚ) := coeff_mk n _

/-- Combinatorial $j$-th outer-label generating series $L_j^{\mathrm{comb}}(x)$ counting
compatible labelings whose outermost root-`0` upper tube carries a letter from $\Omega_j$. -/
noncomputable def combOuterSeries {m : ℕ} (a : Fin m → ℕ) (j : Fin m) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    if hn : 2 ≤ n then
      ∑ x : OrderedTree.PlaneBinaryTubing n,
        ((Finset.univ.filter fun ℓ : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes ↦
          (ℓ.toFun (outerTubeSub hn x)).1 = j).card : ℚ)
    else 0

/-- Definitional characterization of `combOuterSeries`. -/
theorem combOuterSeries_def {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    combOuterSeries a j =
      PowerSeries.mk fun n ↦
        if hn : 2 ≤ n then
          ∑ x : OrderedTree.PlaneBinaryTubing n,
            ((Finset.univ.filter fun ℓ : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes ↦
              (ℓ.toFun (outerTubeSub hn x)).1 = j).card : ℚ)
        else 0 := by rfl

/-- Coefficient `[x^n] (combOuterSeries a j)`. -/
@[simp]
theorem coeff_combOuterSeries {m : ℕ} (a : Fin m → ℕ) (j : Fin m) (n : ℕ) :
    coeff n (combOuterSeries a j) =
      if hn : 2 ≤ n then
        ∑ x : OrderedTree.PlaneBinaryTubing n,
          ((Finset.univ.filter fun ℓ : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes ↦
            (ℓ.toFun (outerTubeSub hn x)).1 = j).card : ℚ)
      else 0 := coeff_mk n _

/-- Grafting bijection on compatible labelings (key combinatorial step of Theorem 3.5):
a compatible labeling of `planeBinaryTubingGraftEquiv n hn p` corresponds bijectively to a choice
of alphabet `j : Fin m`, letter `c : Fin (a j)` on the new outer tube `outerTubeRootZero`, a
compatible labeling `ℓ₁` of the grafted subtree `p.2.1`, and a compatible labeling `ℓ₂` of the
root subtree `p.2.2.1` whose outer tube (when `2 ≤ p.1.1`) has alphabet index `≤ j`. -/
noncomputable def compatibleLabelingGraftEquiv {m : ℕ} (a : Fin m → ℕ) {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) :
    ((j : Fin m) × Fin (a j) ×
      CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes ×
      {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
        ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (outerTubeSub h₂ p.2.2.1)).1 ≤ j}) ≃
    CompatibleLabeling a (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder
      (OrderedTree.planeBinaryTubingGraftEquiv n hn p).tubing.tubes := by
  let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
  let t := x.tree.indexPreOrder; let τ := x.tubing.tubes
  let t₁ := p.2.1.tree.indexPreOrder; let τ₁ := p.2.1.tubing.tubes
  let t₂ := p.2.2.1.tree.indexPreOrder; let τ₂ := p.2.2.1.tubing.tubes
  let ι₁ := OrderedTree.planeBinaryTubingGraftLeftMap p
  let ι₂ := OrderedTree.planeBinaryTubingGraftRightMap p
  let e := upperTubesGraftEquiv hn p
  have hdisj := (OrderedTree.planeBinaryTubingGraftEquiv_vertexFinset_partition n hn p).1
  have hinj₁ := OrderedTree.planeBinaryTubingGraft_injOn_left p
  have hinj₂ := OrderedTree.planeBinaryTubingGraft_injOn_right p
  have hO : e (Sum.inl ()) = outerTubeSub hn x :=
    Subtype.ext (outerTubeRootZero_graftEquiv hn p).symm
  have hrtO : t.tubeRoot (e (Sum.inl ())).1 = 0 := by
    rw [hO]; exact tubeRoot_outerTubeRootZero hn x
  have hrtL : ∀ U : {U // U ∈ t₁.upperTubes τ₁},
      t.tubeRoot (e (Sum.inr (Sum.inl U))).1 = ι₁ (t₁.tubeRoot U.1) := fun U ↦
    OrderedTree.planeBinaryTubingGraftEquiv_tubeRoot_left n hn p
      (p.2.1.tubing.isBinaryTubing.isTube (mem_upperTubes_imp_mem_tubes p.2.1 U.2))
  have hrtR : ∀ U : {U // U ∈ t₂.upperTubes τ₂},
      t.tubeRoot (e (Sum.inr (Sum.inr U))).1 = ι₂ (t₂.tubeRoot U.1) := fun U ↦
    tubeRoot_graftEquiv_right hn p (mem_upperTubes_imp_mem_tubes p.2.2.1 U.2)
  have hsubL : ∀ U : {U // U ∈ t₁.upperTubes τ₁}, U.1 ⊆ t₁.vertexFinset := fun U ↦
    (p.2.1.tubing.isBinaryTubing.isTube
      (mem_upperTubes_imp_mem_tubes p.2.1 U.2)).subset_vertexFinset
  have hsubR : ∀ U : {U // U ∈ t₂.upperTubes τ₂}, U.1 ⊆ t₂.vertexFinset := fun U ↦
    (p.2.2.1.tubing.isBinaryTubing.isTube
      (mem_upperTubes_imp_mem_tubes p.2.2.1 U.2)).subset_vertexFinset
  have hrtL_mem : ∀ U : {U // U ∈ t₁.upperTubes τ₁}, t₁.tubeRoot U.1 ∈ t₁.vertexFinset := fun U ↦
    hsubL U (OrderedTree.tubeRoot_mem p.2.1.tree.isDistinctLabels_indexPreOrder
      (p.2.1.tubing.isBinaryTubing.isTube (mem_upperTubes_imp_mem_tubes p.2.1 U.2)))
  have hrtR_mem : ∀ U : {U // U ∈ t₂.upperTubes τ₂}, t₂.tubeRoot U.1 ∈ t₂.vertexFinset := fun U ↦
    hsubR U (OrderedTree.tubeRoot_mem p.2.2.1.tree.isDistinctLabels_indexPreOrder
      (p.2.2.1.tubing.isBinaryTubing.isTube (mem_upperTubes_imp_mem_tubes p.2.2.1 U.2)))
  have hrt_disj : ∀ (U₁ : {U // U ∈ t₁.upperTubes τ₁}) (v : ℕ),
      v ∈ t₂.vertexFinset → ι₁ (t₁.tubeRoot U₁.1) ≠ ι₂ v := fun U₁ v hv heq ↦
    Finset.disjoint_left.mp hdisj (mem_image_of_mem ι₁ (hrtL_mem U₁))
      (heq ▸ mem_image_of_mem ι₂ hv)
  have hR_ss_O : ∀ U : {U // U ∈ t₂.upperTubes τ₂},
      (e (Sum.inr (Sum.inr U))).1 ⊂ (e (Sum.inl ())).1 := fun U ↦ by
    have hUne : U.1 ≠ t₂.vertexFinset := fun h ↦
      Finset.disjoint_left.mp (OrderedTree.upperTubes_and_lowerTubes_partition
        p.2.2.1.tree.isDistinctLabels_indexPreOrder p.2.2.1.tubing.isBinaryTubing).2.1
        (h ▸ U.2) (OrderedTree.lowerTubes_def t₂ τ₂ ▸ mem_insert_self _ _)
    exact (image_ssubset_image_iff hinj₂ (hsubR U) Subset.rfl).mpr
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsubR U, hUne⟩)
  refine
    { toFun := fun ⟨j, c, ℓ₁, ⟨ℓ₂, hℓ₂⟩⟩ ↦
        let g : {U // U ∈ t.upperTubes τ} → Σ k : Fin m, Fin (a k) := fun U ↦
          match e.symm U with
          | Sum.inl () => ⟨j, c⟩
          | Sum.inr (Sum.inl U₁) => ℓ₁.toFun U₁
          | Sum.inr (Sum.inr U₂) => ℓ₂.toFun U₂
        ⟨g, (isCompatibleLabeling_def a t τ g).mpr fun U₁ U₂ hrt hss ↦ by
          obtain ⟨q₁, rfl⟩ := e.surjective U₁
          obtain ⟨q₂, rfl⟩ := e.surjective U₂
          simp only [g, Equiv.symm_apply_apply]
          rcases q₁ with ⟨⟩ | U₁ | U₁ <;> rcases q₂ with ⟨⟩ | U₂ | U₂
          · exact absurd hss (lt_irrefl _)
          · exfalso; rw [hrtO, hrtL, ← OrderedTree.planeBinaryTubingGraftRightMap_zero p] at hrt
            exact hrt_disj U₂ 0 (zero_mem_vertexFinset p.2.2.1) hrt.symm
          · exact absurd hss (ssubset_asymm (hR_ss_O U₂))
          · exfalso; rw [hrtL, hrtO, ← OrderedTree.planeBinaryTubingGraftRightMap_zero p] at hrt
            exact hrt_disj U₁ 0 (zero_mem_vertexFinset p.2.2.1) hrt
          · rw [hrtL, hrtL] at hrt
            exact (isCompatibleLabeling_def a t₁ τ₁ ℓ₁.toFun).mp ℓ₁.compatible U₁ U₂
              (hinj₁ (hrtL_mem U₁) (hrtL_mem U₂) hrt)
              ((image_ssubset_image_iff hinj₁ (hsubL U₁) (hsubL U₂)).mp hss)
          · exfalso; rw [hrtL, hrtR] at hrt
            exact hrt_disj U₁ _ (hrtR_mem U₂) hrt
          · rw [hrtR, hrtO, ← OrderedTree.planeBinaryTubingGraftRightMap_zero p] at hrt
            have hrt0 : t₂.tubeRoot U₁.1 = 0 :=
              hinj₂ (hrtR_mem U₁) (zero_mem_vertexFinset p.2.2.1) hrt
            have h2 : 2 ≤ p.1.1 := by
              have hc : (t₂.upperTubes τ₂).card = t₂.nodeCount - 1 :=
                (OrderedTree.upperTubes_and_lowerTubes_partition
                  p.2.2.1.tree.isDistinctLabels_indexPreOrder p.2.2.1.tubing.isBinaryTubing).2.2.1
              have hpos : 0 < (t₂.upperTubes τ₂).card := Finset.card_pos.mpr ⟨U₁.1, U₁.2⟩
              have hnc : t₂.nodeCount = p.1.1 := nodeCount_eq_size p.2.2.1
              omega
            have hsub := subset_outerTubeRootZero_of_mem_rootFiber_inter_upperTubes h2 p.2.2.1
              (mem_inter.mpr ⟨OrderedTree.mem_rootFiber_iff.mpr
                ⟨mem_upperTubes_imp_mem_tubes p.2.2.1 U₁.2, hrt0⟩, U₁.2⟩)
            rcases eq_or_ssubset_of_subset hsub with heq | hss2
            · have : U₁ = outerTubeSub h2 p.2.2.1 := Subtype.ext heq
              rw [this]; exact hℓ₂ h2
            · exact ((isCompatibleLabeling_def a t₂ τ₂ ℓ₂.toFun).mp ℓ₂.compatible U₁
                (outerTubeSub h2 p.2.2.1)
                (hrt0.trans (tubeRoot_outerTubeRootZero h2 p.2.2.1).symm) hss2).trans (hℓ₂ h2)
          · exfalso; rw [hrtR, hrtL] at hrt
            exact hrt_disj U₂ _ (hrtR_mem U₁) hrt.symm
          · rw [hrtR, hrtR] at hrt
            exact (isCompatibleLabeling_def a t₂ τ₂ ℓ₂.toFun).mp ℓ₂.compatible U₁ U₂
              (hinj₂ (hrtR_mem U₁) (hrtR_mem U₂) hrt)
              ((image_ssubset_image_iff hinj₂ (hsubR U₁) (hsubR U₂)).mp hss)⟩
      invFun := fun ℓ ↦
        let valO := ℓ.toFun (e (Sum.inl ()))
        let ℓ₁ : CompatibleLabeling a t₁ τ₁ :=
          ⟨fun U ↦ ℓ.toFun (e (Sum.inr (Sum.inl U))),
            (isCompatibleLabeling_def a t₁ τ₁ _).mpr fun U₁ U₂ hrt hss ↦
              (isCompatibleLabeling_def a t τ ℓ.toFun).mp ℓ.compatible _ _
                (by rw [hrtL, hrtL, hrt])
                ((image_ssubset_image_iff hinj₁ (hsubL U₁) (hsubL U₂)).mpr hss)⟩
        let ℓ₂ : CompatibleLabeling a t₂ τ₂ :=
          ⟨fun U ↦ ℓ.toFun (e (Sum.inr (Sum.inr U))),
            (isCompatibleLabeling_def a t₂ τ₂ _).mpr fun U₁ U₂ hrt hss ↦
              (isCompatibleLabeling_def a t τ ℓ.toFun).mp ℓ.compatible _ _
                (by rw [hrtR, hrtR, hrt])
                ((image_ssubset_image_iff hinj₂ (hsubR U₁) (hsubR U₂)).mpr hss)⟩
        ⟨valO.1, valO.2, ℓ₁, ⟨ℓ₂, fun h₂ ↦ by
          have hrt_eq : t.tubeRoot (e (Sum.inr (Sum.inr (outerTubeSub h₂ p.2.2.1)))).1 =
              t.tubeRoot (e (Sum.inl ())).1 := by
            rw [hrtR, hrtO]
            change OrderedTree.planeBinaryTubingGraftRightMap p
              (p.2.2.1.tree.indexPreOrder.tubeRoot (outerTubeRootZero p.2.2.1)) = 0
            rw [tubeRoot_outerTubeRootZero h₂ p.2.2.1,
              OrderedTree.planeBinaryTubingGraftRightMap_zero]
          exact (isCompatibleLabeling_def a t τ ℓ.toFun).mp ℓ.compatible _ _ hrt_eq
            (hR_ss_O (outerTubeSub h₂ p.2.2.1))⟩⟩
      left_inv := fun ⟨j, c, ℓ₁, ⟨ℓ₂, hℓ₂⟩⟩ ↦ by
        have haux :
            ∀ {u : Σ k : Fin m, Fin (a k)} {j₀ : Fin m} {c₀ : Fin (a j₀)} (_ : u = ⟨j₀, c₀⟩)
              {x₁ y₁ : CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes}
              (_ : x₁ = y₁)
              {x₂ y₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes}
              (_ : x₂ = y₂)
              {hx : ∀ h₂ : 2 ≤ p.1.1, (x₂.toFun (outerTubeSub h₂ p.2.2.1)).1 ≤ u.1}
              {hy : ∀ h₂ : 2 ≤ p.1.1, (y₂.toFun (outerTubeSub h₂ p.2.2.1)).1 ≤ j₀},
              (⟨u.1, u.2, x₁, ⟨x₂, hx⟩⟩ : (j : Fin m) × Fin (a j) ×
                CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes ×
                {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
                  ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (outerTubeSub h₂ p.2.2.1)).1 ≤ j}) =
                ⟨j₀, c₀, y₁, ⟨y₂, hy⟩⟩ := by
          rintro _ _ _ rfl _ _ rfl _ _ rfl _ _; rfl
        refine haux ?_ ?_ ?_
        · change (match e.symm (e (Sum.inl ())) with
            | Sum.inl () => (⟨j, c⟩ : Σ k : Fin m, Fin (a k))
            | Sum.inr (Sum.inl U₁) => ℓ₁.toFun U₁
            | Sum.inr (Sum.inr U₂) => ℓ₂.toFun U₂) = ⟨j, c⟩
          rw [e.symm_apply_apply]
        · apply CompatibleLabeling.ext; funext U₁
          change (match e.symm (e (Sum.inr (Sum.inl U₁))) with
            | Sum.inl () => (⟨j, c⟩ : Σ k : Fin m, Fin (a k))
            | Sum.inr (Sum.inl U₁') => ℓ₁.toFun U₁'
            | Sum.inr (Sum.inr U₂') => ℓ₂.toFun U₂') = ℓ₁.toFun U₁
          rw [e.symm_apply_apply]
        · apply CompatibleLabeling.ext; funext U₂
          change (match e.symm (e (Sum.inr (Sum.inr U₂))) with
            | Sum.inl () => (⟨j, c⟩ : Σ k : Fin m, Fin (a k))
            | Sum.inr (Sum.inl U₁') => ℓ₁.toFun U₁'
            | Sum.inr (Sum.inr U₂') => ℓ₂.toFun U₂') = ℓ₂.toFun U₂
          rw [e.symm_apply_apply]
      right_inv := fun ℓ ↦ by
        apply CompatibleLabeling.ext; funext U
        obtain ⟨q, rfl⟩ := e.surjective U
        dsimp only; rw [e.symm_apply_apply]
        rcases q with ⟨⟩ | U₁ | U₂ <;> rfl }

/-- `compatibleLabelingGraftEquiv` maps a tuple with outer alphabet index `j` to a labeling whose
outermost root-`0` upper tube has alphabet index `j`. -/
theorem compatibleLabelingGraftEquiv_outerLabel {m : ℕ} (a : Fin m → ℕ) {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1))
    (q : (j : Fin m) × Fin (a j) ×
      CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes ×
      {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
        ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (outerTubeSub h₂ p.2.2.1)).1 ≤ j}) :
    ((compatibleLabelingGraftEquiv a hn p q).toFun
        (outerTubeSub hn (OrderedTree.planeBinaryTubingGraftEquiv n hn p))).1 = q.1 := by
  rcases q with ⟨j, c, ℓ₁, ⟨ℓ₂, hℓ₂⟩⟩
  have hO : upperTubesGraftEquiv hn p (Sum.inl ()) =
      outerTubeSub hn (OrderedTree.planeBinaryTubingGraftEquiv n hn p) :=
    Subtype.ext (outerTubeRootZero_graftEquiv hn p).symm
  rw [← hO]
  have hmatch :
      (match (upperTubesGraftEquiv hn p).symm
          (upperTubesGraftEquiv hn p (Sum.inl ())) with
      | Sum.inl () => (⟨j, c⟩ : Σ k : Fin m, Fin (a k))
      | Sum.inr (Sum.inl U₁) => ℓ₁.toFun U₁
      | Sum.inr (Sum.inr U₂) => ℓ₂.toFun U₂).1 = j := by
    rw [(upperTubesGraftEquiv hn p).symm_apply_apply]
  exact hmatch

private theorem card_compatibleLabeling_one {m : ℕ} (a : Fin m → ℕ)
    (x : OrderedTree.PlaneBinaryTubing 1) :
    compatibleLabelingCount a x.tree.indexPreOrder x.tubing.tubes = 1 := by
  have hd := x.tree.isDistinctLabels_indexPreOrder
  have hbt := x.tubing.isBinaryTubing
  rw [compatibleLabelingCount_eq_prod a hd hbt]
  refine prod_eq_one fun v hv ↦ ?_
  have hcard : x.tree.indexPreOrder.vertexFinset.card = 1 := by
    rw [OrderedTree.card_vertexFinset_of_isDistinctLabels hd, nodeCount_eq_size x]
  have hv0 : v = 0 := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have h0 := zero_mem_vertexFinset x
    rw [hw, mem_singleton] at hv h0
    exact hv.trans h0.symm
  subst hv0
  have h1 := one_le_rootMultiplicity_zero x
  have hle := rootMultiplicity_zero_le x
  rw [show x.tree.indexPreOrder.rootMultiplicity x.tubing.tubes 0 - 1 = 0 by omega,
    admissibleWordCount_def]
  exact Fintype.card_eq_one_iff.mpr ⟨⟨[], rfl, List.Pairwise.nil⟩, fun w ↦ by
    ext1; exact List.eq_nil_of_length_eq_zero w.length_eq⟩

private theorem card_outer_fixed_graft {m : ℕ} (a : Fin m → ℕ) {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × OrderedTree.PlaneBinaryTubing (n - i.1) ×
      OrderedTree.PlaneBinaryTubing i.1 × Finset.Icc 1 (2 * i.1 - 1)) (j : Fin m) :
    let x := OrderedTree.planeBinaryTubingGraftEquiv n hn p
    (Finset.univ.filter fun ℓ : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes ↦
        (ℓ.toFun (outerTubeSub hn x)).1 = j).card =
      a j * compatibleLabelingCount a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes *
        (Finset.univ.filter fun ℓ₂ :
            CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes ↦
          ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (outerTubeSub h₂ p.2.2.1)).1 ≤ j).card := by
  classical
  intro x
  let e := compatibleLabelingGraftEquiv a hn p
  let A := Fin (a j) ×
    CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes ×
    {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
      ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (outerTubeSub h₂ p.2.2.1)).1 ≤ j}
  let B := {ℓ : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes //
    (ℓ.toFun (outerTubeSub hn x)).1 = j}
  let Q := (k : Fin m) × Fin (a k) ×
    CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes ×
    {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
      ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (outerTubeSub h₂ p.2.2.1)).1 ≤ k}
  have hleft : ∀ (q : Q) (hq : q.1 = j) (c : Fin (a j))
      (ℓ₁ : CompatibleLabeling a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes)
      (ℓ₂ : {ℓ₂ : CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes //
        ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (outerTubeSub h₂ p.2.2.1)).1 ≤ j}),
      q = ⟨j, c, ℓ₁, ℓ₂⟩ →
      ((hq ▸ q.2.1, q.2.2.1, ⟨q.2.2.2.1, fun h₂ ↦ hq ▸ q.2.2.2.2 h₂⟩) : A) = (c, ℓ₁, ℓ₂) := by
    rintro _ hq c ℓ₁ ℓ₂ rfl; rfl
  have hright : ∀ (q : Q) (hq : q.1 = j),
      (⟨j, hq ▸ q.2.1, q.2.2.1, ⟨q.2.2.2.1, fun h₂ ↦ hq ▸ q.2.2.2.2 h₂⟩⟩ : Q) = q := by
    rintro ⟨k, c, ℓ₁, ⟨ℓ₂, hℓ₂⟩⟩ rfl; rfl
  let eJ : A ≃ B :=
    { toFun := fun ⟨c, ℓ₁, ℓ₂⟩ ↦ ⟨e ⟨j, c, ℓ₁, ℓ₂⟩,
        compatibleLabelingGraftEquiv_outerLabel a hn p ⟨j, c, ℓ₁, ℓ₂⟩⟩
      invFun := fun ⟨ℓ, hℓ⟩ ↦
        let q := e.symm ℓ
        have hq : q.1 = j := by
          have h := compatibleLabelingGraftEquiv_outerLabel a hn p q
          rw [show e q = ℓ from e.apply_symm_apply ℓ] at h
          exact h.symm.trans hℓ
        ⟨hq ▸ q.2.1, q.2.2.1, ⟨q.2.2.2.1, fun h₂ ↦ hq ▸ q.2.2.2.2 h₂⟩⟩
      left_inv := fun ⟨c, ℓ₁, ℓ₂⟩ ↦
        hleft (e.symm (e ⟨j, c, ℓ₁, ℓ₂⟩)) _ c ℓ₁ ℓ₂ (e.symm_apply_apply _)
      right_inv := fun ⟨ℓ, _⟩ ↦ Subtype.ext (by
        dsimp only
        rw [hright (e.symm ℓ) _, e.apply_symm_apply]) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr eJ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, ← compatibleLabelingCount_def, Fintype.card_subtype, mul_assoc]

/-- Constant coefficient `[x^0] (combOuterSeries a j) = 0`. -/
@[simp]
theorem constantCoeff_combOuterSeries {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    constantCoeff (combOuterSeries a j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_combOuterSeries]
  simp

/-- **Theorem 3.5, combinatorial proof**:
`(combGammaSeries a, combOuterSeries a)` solves the triangular differential equation system
`IsCombDESolution (fun j ↦ (a j : ℚ))`. -/
theorem isCombDESolution_combGammaSeries {m : ℕ} (a : Fin m → ℕ) :
    IsCombDESolution (fun j ↦ (a j : ℚ)) (combGammaSeries a) (combOuterSeries a) where
  constantCoeff_γ := by
    rw [← coeff_zero_eq_constantCoeff, coeff_combGammaSeries]; exact Fintype.sum_empty _
  constantCoeff_L := constantCoeff_combOuterSeries a
  γ_eq := by
    classical
    ext n
    rw [coeff_combGammaSeries, map_add, coeff_X, map_sum]
    rcases n with _ | _ | n
    · simp
    · simp [card_compatibleLabeling_one]
    · have hn : 2 ≤ n + 2 := by omega
      rw [ite_eq_right_iff.mpr (by omega), zero_add]
      simp only [coeff_combOuterSeries, hn, ↓reduceDIte]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [compatibleLabelingCount_def, ← card_univ, ← Nat.cast_sum]
      congr 1
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes)))
        (t := (Finset.univ : Finset (Fin m)))
        (f := fun ℓ ↦ (ℓ.toFun (outerTubeSub hn x)).1)
        (fun _ _ ↦ mem_univ _)
      exact hpart
  L_eq j := by
    classical
    ext n
    rw [coeff_combOuterSeries, mul_assoc, coeff_C_mul, coeff_mul]
    rcases n with _ | _ | n
    · simp
    · simp only [show ¬ 2 ≤ 1 by omega, ↓reduceDIte]
      rw [show antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
        sum_insert (by decide), sum_singleton]
      simp [coeff_combGammaSeries]
    · have hn : 2 ≤ n + 2 := by omega
      simp only [hn, ↓reduceDIte]
      have hsum_le : ∀ i : ℕ, 1 ≤ i →
          (∑ x₂ : OrderedTree.PlaneBinaryTubing i,
              ((Finset.univ.filter fun ℓ₂ :
                  CompatibleLabeling a x₂.tree.indexPreOrder x₂.tubing.tubes ↦
                ∀ h₂ : 2 ≤ i, (ℓ₂.toFun (outerTubeSub h₂ x₂)).1 ≤ j).card : ℚ)) =
            coeff i (X + ∑ r : Fin m with r ≤ j, combOuterSeries a r) := fun i hi ↦ by
        rw [map_add, coeff_X, map_sum]
        rcases eq_or_lt_of_le hi with rfl | hlt
        · rw [Fintype.sum_unique]
          have hfilt : (Finset.univ.filter fun ℓ₂ :
              CompatibleLabeling a (default : OrderedTree.PlaneBinaryTubing 1).tree.indexPreOrder
                (default : OrderedTree.PlaneBinaryTubing 1).tubing.tubes ↦
              ∀ h₂ : 2 ≤ 1, (ℓ₂.toFun (outerTubeSub h₂ default)).1 ≤ j) = Finset.univ := by
            ext ℓ; simp
          rw [hfilt, card_univ, ← compatibleLabelingCount_def, card_compatibleLabeling_one]
          simp [coeff_combOuterSeries]
        · have hi2 : 2 ≤ i := by omega
          rw [ite_eq_right_iff.mpr (by omega), zero_add]
          conv_rhs => simp only [coeff_combOuterSeries, hi2, ↓reduceDIte]
          rw [sum_comm]
          refine sum_congr rfl fun x₂ _ ↦ ?_
          rw [← Nat.cast_sum]
          congr 1
          have hfib := Finset.card_eq_sum_card_fiberwise
            (s := Finset.univ.filter fun ℓ₂ :
                CompatibleLabeling a x₂.tree.indexPreOrder x₂.tubing.tubes ↦
              ∀ h₂ : 2 ≤ i, (ℓ₂.toFun (outerTubeSub h₂ x₂)).1 ≤ j)
            (t := Finset.univ.filter fun r : Fin m ↦ r ≤ j)
            (f := fun ℓ₂ ↦ (ℓ₂.toFun (outerTubeSub hi2 x₂)).1)
            (fun ℓ₂ hℓ₂ ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hℓ₂).2 hi2⟩)
          refine hfib.trans (sum_congr rfl fun r hr ↦ ?_)
          congr 1
          ext ℓ₂
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨fun _ ↦ heq ▸ (mem_filter.mp hr).2, heq⟩⟩
      have hL : ∑ x : OrderedTree.PlaneBinaryTubing (n + 2),
            ((Finset.univ.filter fun ℓ : CompatibleLabeling a x.tree.indexPreOrder x.tubing.tubes ↦
              (ℓ.toFun (outerTubeSub hn x)).1 = j).card : ℚ) =
          (a j : ℚ) * ∑ i ∈ Ico 1 (n + 2),
            coeff (n + 2 - i) (combGammaSeries a) *
              ((2 * (i : ℚ) - 1) * coeff i (X + ∑ r : Fin m with r ≤ j, combOuterSeries a r)) := by
        rw [Fintype.sum_equiv (OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn).symm _
          (fun p ↦ (a j : ℚ) *
            (compatibleLabelingCount a p.2.1.tree.indexPreOrder p.2.1.tubing.tubes : ℚ) *
            ((Finset.univ.filter fun ℓ₂ :
                CompatibleLabeling a p.2.2.1.tree.indexPreOrder p.2.2.1.tubing.tubes ↦
              ∀ h₂ : 2 ≤ p.1.1, (ℓ₂.toFun (outerTubeSub h₂ p.2.2.1)).1 ≤ j).card : ℚ))
          fun x ↦ by
            set p := (OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn).symm x
            have hx : OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn p = x :=
              (OrderedTree.planeBinaryTubingGraftEquiv (n + 2) hn).apply_symm_apply x
            rw [← hx, card_outer_fixed_graft a hn p j]; push_cast; rfl]
        rw [Fintype.sum_sigma, mul_sum, ← sum_coe_sort (Ico 1 (n + 2))]
        refine sum_congr rfl fun i _ ↦ ?_
        have hi1 : 1 ≤ i.1 := (mem_Ico.mp i.2).1
        rw [Fintype.sum_prod_type]
        have hinner :
            ∀ x₁ : OrderedTree.PlaneBinaryTubing (n + 2 - i.1),
              (∑ x₂ : OrderedTree.PlaneBinaryTubing i.1,
                ∑ _pos : Finset.Icc 1 (2 * i.1 - 1),
                  (a j : ℚ) *
                    (compatibleLabelingCount a x₁.tree.indexPreOrder x₁.tubing.tubes : ℚ) *
                    ((Finset.univ.filter fun ℓ₂ :
                        CompatibleLabeling a x₂.tree.indexPreOrder x₂.tubing.tubes ↦
                      ∀ h₂ : 2 ≤ i.1, (ℓ₂.toFun (outerTubeSub h₂ x₂)).1 ≤ j).card : ℚ)) =
              ((2 * i.1 - 1 : ℕ) : ℚ) * ((a j : ℚ) *
                (compatibleLabelingCount a x₁.tree.indexPreOrder x₁.tubing.tubes : ℚ) *
                ∑ x₂ : OrderedTree.PlaneBinaryTubing i.1,
                  ((Finset.univ.filter fun ℓ₂ :
                      CompatibleLabeling a x₂.tree.indexPreOrder x₂.tubing.tubes ↦
                    ∀ h₂ : 2 ≤ i.1, (ℓ₂.toFun (outerTubeSub h₂ x₂)).1 ≤ j).card : ℚ)) :=
          fun x₁ ↦ by
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
              show 2 * i.1 - 1 + 1 - 1 = 2 * i.1 - 1 by omega, nsmul_eq_mul, ← mul_sum]
        simp_rw [Fintype.sum_prod_type, hinner]
        rw [← mul_sum, ← sum_mul, ← mul_sum, ← coeff_combGammaSeries, hsum_le i.1 hi1]
        have hcast : ((2 * i.1 - 1 : ℕ) : ℚ) = 2 * (i.1 : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [hcast]; ring
      rw [hL]
      congr 1
      have hR : ∑ p ∈ antidiagonal (n + 2),
            coeff p.1 (combGammaSeries a) *
              coeff p.2 (pointingOp (X + ∑ r : Fin m with r ≤ j, combOuterSeries a r)) =
          ∑ i ∈ range (n + 3),
            coeff (n + 2 - i) (combGammaSeries a) *
              ((2 * (i : ℚ) - 1) * coeff i (X + ∑ r : Fin m with r ≤ j, combOuterSeries a r)) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k₁ k₂ ↦
          coeff k₁ (combGammaSeries a) *
            coeff k₂ (pointingOp (X + ∑ r : Fin m with r ≤ j, combOuterSeries a r)),
          ← sum_flip]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hi)), coeff_pointingOp]
      rw [hR]
      have hsplit : range (n + 3) = insert 0 (insert (n + 2) (Ico 1 (n + 2))) := by
        ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
      simp [coeff_combGammaSeries]

/-- **Theorem 3.5**: `combGammaSeries a` equals `anomalousDimODE`. -/
theorem combGammaSeries_eq_anomalousDimODE {m : ℕ} (a : Fin m → ℕ) :
    combGammaSeries a = anomalousDimODE (fun j ↦ (a j : ℚ)) :=
  (eq_anomalousDimODE_of_isCombDESolution (isCombDESolution_combGammaSeries a)).1

/-- **Theorem 3.5**: `combOuterSeries a` equals `outerLabelODE`. -/
theorem combOuterSeries_eq_outerLabelODE {m : ℕ} (a : Fin m → ℕ) :
    combOuterSeries a = outerLabelODE (fun j ↦ (a j : ℚ)) :=
  (eq_anomalousDimODE_of_isCombDESolution (isCombDESolution_combGammaSeries a)).2

/-- Proposition 3.3 bridge: `combGammaSeries a` equals `anomalousDimTubingSeries` with admissible
word counts `w_i`. -/
theorem combGammaSeries_eq_anomalousDimTubingSeries {m : ℕ} (a : Fin m → ℕ) :
    combGammaSeries a = anomalousDimTubingSeries (fun i ↦ (admissibleWordCount a i : ℚ)) := by
  ext n
  rw [coeff_combGammaSeries, coeff_anomalousDimTubingSeries]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [compatibleLabelingCount_eq_prod a x.tree.isDistinctLabels_indexPreOrder
    x.tubing.isBinaryTubing, anomalousDimMellinWeight_def, Nat.cast_prod]

/-- Full Theorem 3.5 + Proposition 3.3 bridge: the ODE anomalous dimension equals the
binary-tubing Mellin anomalous dimension for `c_i = w_i(a)`. -/
theorem anomalousDimODE_eq_anomalousDimTubingSeries {m : ℕ} (a : Fin m → ℕ) :
    anomalousDimODE (fun j ↦ (a j : ℚ)) =
      anomalousDimTubingSeries (fun i ↦ (admissibleWordCount a i : ℚ)) :=
  (combGammaSeries_eq_anomalousDimODE a).symm.trans
    (combGammaSeries_eq_anomalousDimTubingSeries a)

/-- Full Theorem 3.5 + Proposition 3.3 + Eq. (2)--(3) bridge to the bivariate DSE solution. -/
theorem rgeNegSeries_anomalousDimODE_eq_dseSolution_neg {m : ℕ} (a : Fin m → ℕ) :
    rgeNegSeries (-anomalousDimODE (fun j ↦ (a j : ℚ))) =
      dseSolution (fun i ↦ (admissibleWordCount a i : ℚ)) (-1) := by
  rw [anomalousDimODE_eq_anomalousDimTubingSeries a]
  exact rgeNegSeries_anomalousDimTubingSeries_eq_dseSolution_neg _

end Theorem35CombinatorialProof

section SignedBridgeAndGammaPy

/-- Section 3.2 parity-weighted generating series of signed-root compatible labelings. -/
noncomputable def signedCombGammaSeries {mPos mNeg : ℕ} (a : Fin mPos → ℕ) (b : Fin mNeg → ℕ) :
    PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    ∑ x : OrderedTree.PlaneBinaryTubing n,
      (signedCompatibleLabelingCount a b x.tree.indexPreOrder x.tubing.tubes : ℚ)

/-- Definitional characterization of `signedCombGammaSeries`. -/
theorem signedCombGammaSeries_def {mPos mNeg : ℕ} (a : Fin mPos → ℕ) (b : Fin mNeg → ℕ) :
    signedCombGammaSeries a b =
      PowerSeries.mk fun n ↦
        ∑ x : OrderedTree.PlaneBinaryTubing n,
          (signedCompatibleLabelingCount a b x.tree.indexPreOrder x.tubing.tubes : ℚ) := by rfl

/-- Coefficient `[x^n] (signedCombGammaSeries a b)`. -/
@[simp]
theorem coeff_signedCombGammaSeries {mPos mNeg : ℕ} (a : Fin mPos → ℕ) (b : Fin mNeg → ℕ) (n : ℕ) :
    coeff n (signedCombGammaSeries a b) =
      ∑ x : OrderedTree.PlaneBinaryTubing n,
        (signedCompatibleLabelingCount a b x.tree.indexPreOrder x.tubing.tubes : ℚ) :=
  coeff_mk n _

/-- Section 3.2 bridge: `signedCombGammaSeries a b` equals `anomalousDimTubingSeries` for the
signed admissible-word sequence `w_i(a; -b)`. -/
theorem signedCombGammaSeries_eq_anomalousDimTubingSeries {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) :
    signedCombGammaSeries a b =
      anomalousDimTubingSeries (fun i ↦ (signedAdmissibleWordCount a b i : ℚ)) := by
  ext n
  rw [coeff_signedCombGammaSeries, coeff_anomalousDimTubingSeries]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [signedCompatibleLabelingCount_eq_prod a b x.tree.isDistinctLabels_indexPreOrder
    x.tubing.isBinaryTubing, anomalousDimMellinWeight_def, Int.cast_prod]

/-- Section 3.2 bridge to the bivariate DSE solution `dseSolution _ (-1)`. -/
theorem rgeNegSeries_signedCombGammaSeries_eq_dseSolution_neg {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) :
    rgeNegSeries (-signedCombGammaSeries a b) =
      dseSolution (fun i ↦ (signedAdmissibleWordCount a b i : ℚ)) (-1) := by
  rw [signedCombGammaSeries_eq_anomalousDimTubingSeries a b]
  exact rgeNegSeries_anomalousDimTubingSeries_eq_dseSolution_neg _

/-- Remark 3.8 (`\label{remark gamma program}`, `anc/gamma.py`): verification of the recursive
anomalous-dimension coefficients through order `n = 6` for the Yukawa (`[1]`), Intermediate
(`[1, 2]`), and $\phi^3$ (`[2, 3, 6]`) models. -/
theorem gammaPy_coeffs_match :
    (anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 1 = 1 ∧
     anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 2 = 1 ∧
     anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 3 = 4 ∧
     anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 4 = 27 ∧
     anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 5 = 248 ∧
     anomalousDimCoeff (![(1 : ℤ)] : Fin 1 → ℤ) 6 = 2830) ∧
    (anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 1 = 1 ∧
     anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 2 = 3 ∧
     anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 3 = 30 ∧
     anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 4 = 483 ∧
     anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 5 = 10314 ∧
     anomalousDimCoeff (![(1 : ℤ), 2] : Fin 2 → ℤ) 6 = 268686) ∧
    (anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 1 = 1 ∧
     anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 2 = 11 ∧
     anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 3 = 376 ∧
     anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 4 = 20241 ∧
     anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 5 = 1427156 ∧
     anomalousDimCoeff (![(2 : ℤ), 3, 6] : Fin 3 → ℤ) 6 = 121639250) := by
  decide

end SignedBridgeAndGammaPy

end Papers.arxiv_2408_15883
