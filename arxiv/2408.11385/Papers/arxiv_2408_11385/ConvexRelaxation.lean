module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ConvexKKT
public import Papers.arxiv_2408_11385.TangentSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Convex Relaxation and KKT Reduction for Length-Minimizing LED Trees

Convex relaxation of the length-minimization problem on `BinaryTree Unit` (`arXiv:2408.11385v1`):

1. **Convexity and midpoint rigidity of edge lengths**: global convexity of `edgeLen` and
   `totalLen`, unit-direction equality along segments where `edgeLen` is affine at the midpoint,
   and uniqueness of regular configurations sharing midpoint-affine edge lengths.
2. **Convex relaxation (`Optimization.NonlinearProgram`)**: relaxed variable space `RelaxedSpace`,
   linear leaf-path equality constraints `phiCon`, convex edge-length relaxation functions
   `fRelax`, the canonical nonlinear program `convexRelaxationNLP`, convexity of its objective and
   feasible set, and Fréchet differentiability at positive-edge-length configurations.
3. **Paper Lagrangian, KKT bridge, and convex KKT sufficiency**: the paper's Lagrangian
   `paperLagrangian` and KKT system `IsPaperKKT`, exact equivalence with
   `(convexRelaxationNLP leaves).IsKKTPoint (β, z) (-x) y`, global optimality on the relaxed
   feasible set, reduction to `IsLengthMinimizer` under strictly positive multipliers `y > 0`, and
   midpoint edge-length additivity across optimal feasible configurations.
4. **Explicit KKT stationarity reduction**: exact partial gradients and partial derivatives of
   `paperLagrangian`, equivalence between multiplier equation `EqKT12` and recursive edge-sum
   system `EqY`, and equivalence of `IsPaperKKT` with the reduced `(EqKTy, EqY)` system.

## Main declarations

- `Papers.«arxiv-2408.11385».convexOn_edgeLen`, `Papers.«arxiv-2408.11385».convexOn_totalLen`,
  `Papers.«arxiv-2408.11385».unitDir_eq_of_edgeLen_midpoint_eq`,
  `Papers.«arxiv-2408.11385».eq_of_isRegular_of_edgeLen_midpoint_eq`.
- `Papers.«arxiv-2408.11385».RelaxedSpace`, `Papers.«arxiv-2408.11385».phiCon`,
  `Papers.«arxiv-2408.11385».fRelax`, `Papers.«arxiv-2408.11385».convexRelaxationNLP`,
  `Papers.«arxiv-2408.11385».convex_feasibleSet_convexRelaxationNLP`.
- `Papers.«arxiv-2408.11385».paperLagrangian`, `Papers.«arxiv-2408.11385».IsPaperKKT`,
  `Papers.«arxiv-2408.11385».isKKTPoint_convexRelaxationNLP_iff_isPaperKKT`,
  `Papers.«arxiv-2408.11385».isMinOn_convexRelaxation_of_isPaperKKT`,
  `Papers.«arxiv-2408.11385».isLengthMinimizer_of_isPaperKKT_pos`,
  `Papers.«arxiv-2408.11385».edgeLen_midpoint_eq_avg_of_isPaperKKT_pos`,
  `Papers.«arxiv-2408.11385».eq_of_isPaperKKT_pos_of_isRegular`.
- `Papers.«arxiv-2408.11385».EqKTy`, `Papers.«arxiv-2408.11385».EqKT12`,
  `Papers.«arxiv-2408.11385».EqY`, `Papers.«arxiv-2408.11385».eqKT12_iff_eqY`,
  `Papers.«arxiv-2408.11385».isPaperKKT_iff_reduced`,
  `Papers.«arxiv-2408.11385».isPaperKKT_edgeLen_of_eqKTy_of_eqY`.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secConvexRelaxation}`):

- `\label{eqPhi}`, `\label{eqf}`, `\label{eqConvexRelaxation}`: `convexOn_edgeLen`,
  `convexOn_totalLen`, `RelaxedSpace`, `phiCon`, `phiCon_eq_sum_phiCoef`, `fRelax`,
  `convexRelaxationNLP`, `convex_feasibleSet_convexRelaxationNLP`.
- `\label{eqKT}`, `\label{eqKT1}`–`\label{eqKT5}`: `paperLagrangian`,
  `lagrangian_convexRelaxationNLP_eq_paperLagrangian`, `IsPaperKKT`,
  `isKKTPoint_convexRelaxationNLP_iff_isPaperKKT`, `isMinOn_convexRelaxation_of_isPaperKKT`,
  `isLengthMinimizer_of_isPaperKKT_pos`, `edgeLen_midpoint_eq_avg_of_isPaperKKT_pos`.
- `\label{eqKTy}`, `\label{eqKT11r}`, `\label{eqKT11}`, `\label{eqKT12}`:
  `gradient_paperLagrangian_root`, `gradient_paperLagrangian_child`,
  `deriv_paperLagrangian_z`, `EqKTy`, `EqKT12`.
- `\label{eqYi_R}`, `\label{eqYr_L}`, `\label{eqYi_L}`, `\label{eqY}`,
  `\label{eqY1}`–`\label{eqY3}`: `eqKT12_right_eq`, `eqKT12_root_left_eq`,
  `eqKT12_child_left_eq`, `eqKT12_child_sum_eq`, `EqY`, `eqKT12_iff_eqY`,
  `isPaperKKT_iff_reduced`.
-/

public section

namespace Papers.arxiv_2408_11385

open Finset Set
open scoped BigOperators Gradient RealInnerProductSpace

/-! ### 1. Convexity and Midpoint Rigidity of Edge Lengths -/

section EdgeConvexity

variable {t : BinaryTree Unit} {n : ℕ}

private lemma fullPos_combo (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β₁ β₂ : ConfigSpace t n) {a b : ℝ} (hab : a + b = 1) (v : TreeVertex t) :
    fullPos leaves (a • β₁ + b • β₂) v =
      a • fullPos leaves β₁ v + b • fullPos leaves β₂ v := by
  cases v with
  | inl _ => rfl
  | inr lv => simp only [fullPos_inr]; rw [← add_smul, hab, one_smul]

private lemma edgeVec_combo (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β₁ β₂ : ConfigSpace t n) {a b : ℝ} (hab : a + b = 1) (e : TreeEdge t) :
    (a • β₁ + b • β₂) e.1 - fullPos leaves (a • β₁ + b • β₂) (child e.1 e.2) =
      a • (β₁ e.1 - fullPos leaves β₁ (child e.1 e.2)) +
        b • (β₂ e.1 - fullPos leaves β₂ (child e.1 e.2)) := by
  rw [fullPos_combo leaves β₁ β₂ hab]
  simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel

/-- Every Euclidean edge-length functional `β ↦ edgeLen leaves β e` is convex on `Set.univ`. -/
theorem convexOn_edgeLen (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (e : TreeEdge t) :
    ConvexOn ℝ Set.univ (fun β : ConfigSpace t n ↦ edgeLen leaves β e) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  simp only [edgeLen_def, dist_eq_norm, smul_eq_mul]
  rw [edgeVec_combo leaves β₁ β₂ hab e]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a u ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a u, f i x) = f a + fun x ↦ ∑ i ∈ u, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The total Euclidean tree length `totalLen leaves` is convex on `Set.univ`. -/
theorem convexOn_totalLen (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (totalLen leaves) := by
  have heq : totalLen leaves = fun β ↦ ∑ e : TreeEdge t, edgeLen leaves β e :=
    funext (totalLen_def leaves)
  rw [heq]
  exact convexOn_finset_sum fun e _ ↦ convexOn_edgeLen leaves e

private lemma unitDir_eq_of_norm_add_eq_norms {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : ‖u + v‖ = ‖u‖ + ‖v‖) :
    ‖u‖⁻¹ • u = ‖v‖⁻¹ • v := by
  have hsq : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by rw [h]
  rw [norm_add_sq_real] at hsq
  have hinner : ⟪u, v⟫ = ‖u‖ * ‖v‖ := by linarith
  have hdiff_sq : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right, hinner]
    ring
  have hrel : ‖v‖ • u = ‖u‖ • v := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq))
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  calc ‖u‖⁻¹ • u
      = (‖u‖⁻¹ * ‖v‖⁻¹) • (‖v‖ • u) := by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hnv, mul_one]
    _ = (‖u‖⁻¹ * ‖v‖⁻¹) • (‖u‖ • v) := by rw [hrel]
    _ = ‖v‖⁻¹ • v := by rw [smul_smul, mul_comm ‖u‖⁻¹ ‖v‖⁻¹, mul_assoc, inv_mul_cancel₀ hnu,
          mul_one]

/-- If an edge has positive length at `A` and `B` and `edgeLen` attains the arithmetic mean at
the midpoint `(1 / 2) • A + (1 / 2) • B`, then the edge has the same unit direction vector in `A`
and in `B`. -/
theorem unitDir_eq_of_edgeLen_midpoint_eq {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {A B : ConfigSpace t n} {e : TreeEdge t}
    (hA : 0 < edgeLen leaves A e) (hB : 0 < edgeLen leaves B e)
    (hmid : edgeLen leaves ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) e =
      (1 / 2 : ℝ) * edgeLen leaves A e + (1 / 2 : ℝ) * edgeLen leaves B e) :
    unitDir (A e.1) (fullPos leaves A (child e.1 e.2)) =
      unitDir (B e.1) (fullPos leaves B (child e.1 e.2)) := by
  let u := A e.1 - fullPos leaves A (child e.1 e.2)
  let v := B e.1 - fullPos leaves B (child e.1 e.2)
  have hu : u ≠ 0 := sub_ne_zero.2 (dist_pos.1 hA)
  have hv : v ≠ 0 := sub_ne_zero.2 (dist_pos.1 hB)
  have hcomb : ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) e.1 -
      fullPos leaves ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) (child e.1 e.2) =
      (1 / 2 : ℝ) • (u + v) := by
    rw [edgeVec_combo leaves A B (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) e, smul_add]
  have hnorm : ‖u + v‖ = ‖u‖ + ‖v‖ := by
    simp only [edgeLen_def, dist_eq_norm] at hmid
    rw [hcomb, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmid; linarith
  simpa only [unitDir_def, u, v] using unitDir_eq_of_norm_add_eq_norms hu hv hnorm

private lemma sub_eq_dist_smul_unitDir {x p : EuclideanSpace ℝ (Fin n)} (h : 0 < dist x p) :
    x - p = dist x p • unitDir x p := by
  have hne : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (dist_pos.1 h))
  rw [dist_eq_norm, unitDir_def, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Two regular configurations `A, B` whose edge lengths satisfy midpoint additivity on every
edge must coincide (`A = B`). -/
theorem eq_of_isRegular_of_edgeLen_midpoint_eq :
    ∀ {t : BinaryTree Unit} {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
      {A B : ConfigSpace t n},
      IsRegular leaves A → IsRegular leaves B →
      (∀ e : TreeEdge t,
        edgeLen leaves ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) e =
          (1 / 2 : ℝ) * edgeLen leaves A e + (1 / 2 : ℝ) * edgeLen leaves B e) →
      A = B
  | .nil, _, _, _, _, _, _ => funext fun i ↦ nomatch i
  | .node () l r, leaves, A, B, hA, hB, hmid => by
    let leavesL : LeafVertex l → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves (.left x)
    let leavesR : LeafVertex r → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves (.right x)
    let AL : ConfigSpace l n := fun x ↦ A (.left x)
    let BL : ConfigSpace l n := fun x ↦ B (.left x)
    let AR : ConfigSpace r n := fun x ↦ A (.right x)
    let BR : ConfigSpace r n := fun x ↦ B (.right x)
    have hAL : AL = BL :=
      eq_of_isRegular_of_edgeLen_midpoint_eq (isRegular_left hA) (isRegular_left hB) fun e ↦ by
        have hmap : (fun x ↦ ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) (.left x)) =
            (1 / 2 : ℝ) • AL + (1 / 2 : ℝ) • BL := rfl
        rw [edgeLen_left_map, edgeLen_left_map, ← hmap, edgeLen_left_map]
        exact hmid (.left e.1, e.2)
    have hAR : AR = BR :=
      eq_of_isRegular_of_edgeLen_midpoint_eq (isRegular_right hA) (isRegular_right hB) fun e ↦ by
        have hmap : (fun x ↦ ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) (.right x)) =
            (1 / 2 : ℝ) • AR + (1 / 2 : ℝ) • BR := rfl
        rw [edgeLen_right_map, edgeLen_right_map, ← hmap, edgeLen_right_map]
        exact hmid (.right e.1, e.2)
    have hpL : fullPos leaves A (leftChild .root) = fullPos leaves B (leftChild .root) := by
      rw [leftChild_root, ← fullPos_left_map, ← fullPos_left_map]
      exact congrFun (congrArg (fullPos leavesL) hAL) (rootVertex l)
    have hpR : fullPos leaves A (rightChild .root) = fullPos leaves B (rightChild .root) := by
      rw [rightChild_root, ← fullPos_right_map, ← fullPos_right_map]
      exact congrFun (congrArg (fullPos leavesR) hAR) (rootVertex r)
    have hhL : subtreeHeight leaves A (leftChild .root) =
        subtreeHeight leaves B (leftChild .root) := by
      rw [leftChild_root, subtreeHeight_left_map, subtreeHeight_left_map]
      exact congrFun (congrArg (subtreeHeight leavesL) hAL) (rootVertex l)
    have hhR : subtreeHeight leaves A (rightChild .root) =
        subtreeHeight leaves B (rightChild .root) := by
      rw [rightChild_root, subtreeHeight_right_map, subtreeHeight_right_map]
      exact congrFun (congrArg (subtreeHeight leavesR) hAR) (rootVertex r)
    obtain ⟨hAf, hApos, hAdir⟩ := (isRegular_iff leaves A).1 hA
    obtain ⟨hBf, hBpos, _⟩ := (isRegular_iff leaves B).1 hB
    have hhypA := (mem_feasibleSet_iff_hyperboloid leaves A).1 hAf .root
    have hhypB := (mem_feasibleSet_iff_hyperboloid leaves B).1 hBf .root
    have hδ : edgeLen leaves A (.root, false) - edgeLen leaves B (.root, false) =
        edgeLen leaves A (.root, true) - edgeLen leaves B (.root, true) := by linarith
    have huL : uLeft leaves A .root = uLeft leaves B .root := by
      simpa only [uLeft_def, ← child_false] using
        unitDir_eq_of_edgeLen_midpoint_eq (hApos (.root, false)) (hBpos (.root, false))
          (hmid (.root, false))
    have huR : uRight leaves A .root = uRight leaves B .root := by
      simpa only [uRight_def, ← child_true] using
        unitDir_eq_of_edgeLen_midpoint_eq (hApos (.root, true)) (hBpos (.root, true))
          (hmid (.root, true))
    have hdiffL : A .root - B .root =
        (edgeLen leaves A (.root, false) - edgeLen leaves B (.root, false)) •
          uLeft leaves A .root := by
      have h1 := sub_eq_dist_smul_unitDir (hApos (.root, false))
      have h2 := sub_eq_dist_smul_unitDir (hBpos (.root, false))
      simp only [child_false, ← edgeLen_left, ← uLeft_def] at h1 h2
      rw [← hpL, ← huL] at h2
      calc A .root - B .root
          = (A .root - fullPos leaves A (leftChild .root)) -
              (B .root - fullPos leaves A (leftChild .root)) := by abel
        _ = edgeLen leaves A (.root, false) • uLeft leaves A .root -
              edgeLen leaves B (.root, false) • uLeft leaves A .root := by rw [h1, h2]
        _ = (edgeLen leaves A (.root, false) - edgeLen leaves B (.root, false)) •
              uLeft leaves A .root := (sub_smul _ _ _).symm
    have hdiffR : A .root - B .root =
        (edgeLen leaves A (.root, true) - edgeLen leaves B (.root, true)) •
          uRight leaves A .root := by
      have h1 := sub_eq_dist_smul_unitDir (hApos (.root, true))
      have h2 := sub_eq_dist_smul_unitDir (hBpos (.root, true))
      simp only [child_true, ← edgeLen_right, ← uRight_def] at h1 h2
      rw [← hpR, ← huR] at h2
      calc A .root - B .root
          = (A .root - fullPos leaves A (rightChild .root)) -
              (B .root - fullPos leaves A (rightChild .root)) := by abel
        _ = edgeLen leaves A (.root, true) • uRight leaves A .root -
              edgeLen leaves B (.root, true) • uRight leaves A .root := by rw [h1, h2]
        _ = (edgeLen leaves A (.root, true) - edgeLen leaves B (.root, true)) •
              uRight leaves A .root := (sub_smul _ _ _).symm
    have hzero : (edgeLen leaves A (.root, false) - edgeLen leaves B (.root, false)) •
        (uLeft leaves A .root - uRight leaves A .root) = 0 := by
      rw [smul_sub, ← hdiffL, hδ, ← hdiffR, sub_self]
    have hδ0 : edgeLen leaves A (.root, false) - edgeLen leaves B (.root, false) = 0 :=
      (smul_eq_zero.1 hzero).resolve_right (sub_ne_zero.2 (hAdir .root))
    have hroot : A .root = B .root := sub_eq_zero.1 (by rw [hdiffL, hδ0, zero_smul])
    funext i
    cases i with
    | root => exact hroot
    | left x => exact congrFun hAL x
    | right x => exact congrFun hAR x

end EdgeConvexity

/-! ### 2. Relaxed Variables, Constraints, and Canonical `NonlinearProgram` -/

section RelaxedProgram

variable {t : BinaryTree Unit} {n : ℕ}

/-- Primal ambient space `(ℝⁿ)^{n_v} × ℝ^{n_e}` of the convex relaxation `(β, z)`. -/
abbrev RelaxedSpace (t : BinaryTree Unit) (n : ℕ) := ConfigSpace t n × (TreeEdge t → ℝ)

/-- Linear leaf-path constraint `φ_i(z) = ∑_{e ∈ I_i^L} z_e - ∑_{e ∈ I_i^R} z_e` on relaxed edge
lengths `z`. -/
def phiCon (i : InnerVertex t) (z : TreeEdge t → ℝ) : ℝ :=
  (∑ e ∈ leftLeafPath i, z e) - ∑ e ∈ rightLeafPath i, z e

/-- Definitional unfolding of `phiCon`. -/
theorem phiCon_def (i : InnerVertex t) (z : TreeEdge t → ℝ) :
    phiCon i z = (∑ e ∈ leftLeafPath i, z e) - ∑ e ∈ rightLeafPath i, z e := by rfl

/-- Representation of `phiCon i z` as the `phiCoef` incidence sum over all edges. -/
theorem phiCon_eq_sum_phiCoef (i : InnerVertex t) (z : TreeEdge t → ℝ) :
    phiCon i z = ∑ e : TreeEdge t, phiCoef i e * z e :=
  (sum_phiCoef_mul i z).symm

/-- Evaluating `phiCon i` on `edgeLen leaves β` recovers `constraintComponent leaves i β`. -/
theorem phiCon_edgeLen_eq_constraintComponent (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (i : InnerVertex t) (β : ConfigSpace t n) :
    phiCon i (edgeLen leaves β) = constraintComponent leaves i β := by
  rw [phiCon_def, constraintComponent_def]

/-- Membership in `feasibleSet leaves` is equivalent to `phiCon i (edgeLen leaves β) = 0` for
every inner vertex `i`. -/
theorem mem_feasibleSet_iff_forall_phiCon_edgeLen
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (β : ConfigSpace t n) :
    β ∈ feasibleSet leaves ↔ ∀ i : InnerVertex t, phiCon i (edgeLen leaves β) = 0 := by
  rw [mem_feasibleSet_iff]
  refine forall_congr' fun i ↦ ?_
  rw [phiCon_def, sub_eq_zero]

/-- Relaxed edge-length inequality residual `f_e(β, z) = λ_e(β) - z_e`. -/
noncomputable def fRelax (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (e : TreeEdge t) (p : RelaxedSpace t n) : ℝ :=
  edgeLen leaves p.1 e - p.2 e

/-- Definitional unfolding of `fRelax`. -/
theorem fRelax_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (e : TreeEdge t) (p : RelaxedSpace t n) :
    fRelax leaves e p = edgeLen leaves p.1 e - p.2 e := by rfl

/-- At `z = edgeLen leaves β`, every relaxed residual `fRelax leaves e (β, z)` vanishes. -/
@[simp] theorem fRelax_edgeLen_self (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (e : TreeEdge t) (β : ConfigSpace t n) :
    fRelax leaves e (β, edgeLen leaves β) = 0 := by
  rw [fRelax_def]; exact sub_self _

/-- Canonical `Optimization.NonlinearProgram` encoding the convex relaxation
`min ∑_e z_e` subject to `φ_i(z) = 0` and `-f_e(β, z) = z_e - λ_e(β) ≥ 0`. -/
noncomputable def convexRelaxationNLP (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) :
    Optimization.NonlinearProgram (RelaxedSpace t n) (InnerVertex t) (TreeEdge t) where
  obj p := ∑ e : TreeEdge t, p.2 e
  eqCon i p := phiCon i p.2
  ineqCon e p := -fRelax leaves e p

/-- Definitional unfolding of `convexRelaxationNLP`. -/
theorem convexRelaxationNLP_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) :
    convexRelaxationNLP leaves =
      { obj := fun p ↦ ∑ e : TreeEdge t, p.2 e
        eqCon := fun i p ↦ phiCon i p.2
        ineqCon := fun e p ↦ -fRelax leaves e p } := by rfl

@[simp] theorem convexRelaxationNLP_obj (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (p : RelaxedSpace t n) :
    (convexRelaxationNLP leaves).obj p = ∑ e : TreeEdge t, p.2 e := by rfl

@[simp] theorem convexRelaxationNLP_eqCon (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (i : InnerVertex t) (p : RelaxedSpace t n) :
    (convexRelaxationNLP leaves).eqCon i p = phiCon i p.2 := by rfl

@[simp] theorem convexRelaxationNLP_ineqCon (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (e : TreeEdge t) (p : RelaxedSpace t n) :
    (convexRelaxationNLP leaves).ineqCon e p = -fRelax leaves e p := by rfl

/-- Feasibility in `convexRelaxationNLP leaves` matches `φ_i(z) = 0` and `f_e(β, z) ≤ 0`. -/
theorem isFeasible_convexRelaxationNLP_iff (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (z : TreeEdge t → ℝ) :
    (convexRelaxationNLP leaves).IsFeasible (β, z) ↔
      (∀ i : InnerVertex t, phiCon i z = 0) ∧
        (∀ e : TreeEdge t, fRelax leaves e (β, z) ≤ 0) := by
  simp [Optimization.NonlinearProgram.isFeasible_iff]

/-- Every `β ∈ feasibleSet leaves` embeds into `(convexRelaxationNLP leaves).feasibleSet` via
`z = edgeLen leaves β`, preserving the objective value `totalLen leaves β`. -/
theorem feasibleSet_embed_convexRelaxation {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hβ : β ∈ feasibleSet leaves) :
    (β, edgeLen leaves β) ∈ (convexRelaxationNLP leaves).feasibleSet ∧
      (convexRelaxationNLP leaves).obj (β, edgeLen leaves β) = totalLen leaves β := by
  refine ⟨?_, (totalLen_def leaves β).symm⟩
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_convexRelaxationNLP_iff]
  exact ⟨(mem_feasibleSet_iff_forall_phiCon_edgeLen leaves β).1 hβ, fun _ ↦ by simp⟩

/-! ### 3. Convexity and Differentiability of `convexRelaxationNLP` -/

private noncomputable def fstRelaxCLM : RelaxedSpace t n →L[ℝ] ConfigSpace t n :=
  ContinuousLinearMap.fst ℝ (ConfigSpace t n) (TreeEdge t → ℝ)

private noncomputable def sndRelaxCLM : RelaxedSpace t n →L[ℝ] (TreeEdge t → ℝ) :=
  ContinuousLinearMap.snd ℝ (ConfigSpace t n) (TreeEdge t → ℝ)

private noncomputable def edgeCoordCLM (e : TreeEdge t) : StrongDual ℝ (RelaxedSpace t n) :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := TreeEdge t) (φ := fun _ ↦ ℝ) e).comp sndRelaxCLM

private lemma edgeCoordCLM_apply (e : TreeEdge t) (p : RelaxedSpace t n) :
    edgeCoordCLM e p = p.2 e := rfl

private noncomputable def objRelaxCLM : StrongDual ℝ (RelaxedSpace t n) :=
  ∑ e : TreeEdge t, edgeCoordCLM e

private lemma objRelaxCLM_apply (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (p : RelaxedSpace t n) :
    objRelaxCLM p = (convexRelaxationNLP leaves).obj p := by
  simp [objRelaxCLM, edgeCoordCLM_apply]

private noncomputable def eqConRelaxCLM (i : InnerVertex t) : StrongDual ℝ (RelaxedSpace t n) :=
  ∑ e : TreeEdge t, phiCoef i e • edgeCoordCLM e

private lemma eqConRelaxCLM_apply (i : InnerVertex t) (p : RelaxedSpace t n) :
    eqConRelaxCLM i p = phiCon i p.2 := by
  simp [eqConRelaxCLM, edgeCoordCLM_apply, phiCon_eq_sum_phiCoef]

/-- The objective of `convexRelaxationNLP leaves` is convex on `Set.univ`. -/
theorem convexOn_obj_convexRelaxationNLP (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (convexRelaxationNLP leaves).obj := by
  have heq : (convexRelaxationNLP leaves).obj = (objRelaxCLM (t := t) (n := n)).toLinearMap :=
    funext fun p ↦ (objRelaxCLM_apply leaves p).symm
  rw [heq]
  exact (objRelaxCLM (t := t) (n := n)).toLinearMap.convexOn convex_univ

/-- Every equality constraint `phiCon i` of `convexRelaxationNLP leaves` is both convex and
concave on `Set.univ`. -/
theorem convexOn_and_concaveOn_eqCon_convexRelaxationNLP
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t) :
    ConvexOn ℝ Set.univ ((convexRelaxationNLP leaves).eqCon i) ∧
      ConcaveOn ℝ Set.univ ((convexRelaxationNLP leaves).eqCon i) := by
  have heq : (convexRelaxationNLP leaves).eqCon i =
      (eqConRelaxCLM (t := t) (n := n) i).toLinearMap :=
    funext fun p ↦ (eqConRelaxCLM_apply i p).symm
  rw [heq]
  exact ⟨(eqConRelaxCLM i).toLinearMap.convexOn convex_univ,
    (eqConRelaxCLM i).toLinearMap.concaveOn convex_univ⟩

/-- Each relaxed residual `fRelax leaves e` is convex on `Set.univ`. -/
theorem convexOn_fRelax (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (e : TreeEdge t) :
    ConvexOn ℝ Set.univ (fRelax leaves e) := by
  have heq : fRelax leaves e = fun p ↦ edgeLen leaves p.1 e - p.2 e := funext (fRelax_def leaves e)
  rw [heq]
  have h1 : ConvexOn ℝ Set.univ (fun p : RelaxedSpace t n ↦ edgeLen leaves p.1 e) :=
    (convexOn_edgeLen leaves e).comp_linearMap
      (LinearMap.fst ℝ (ConfigSpace t n) (TreeEdge t → ℝ))
  have h2 : ConcaveOn ℝ Set.univ (fun p : RelaxedSpace t n ↦ p.2 e) :=
    (edgeCoordCLM (t := t) (n := n) e).toLinearMap.concaveOn convex_univ
  exact h1.sub h2

/-- Every inequality constraint `-fRelax leaves e` of `convexRelaxationNLP leaves` is concave on
`Set.univ`. -/
theorem concaveOn_ineqCon_convexRelaxationNLP
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (e : TreeEdge t) :
    ConcaveOn ℝ Set.univ ((convexRelaxationNLP leaves).ineqCon e) := by
  have heq : (convexRelaxationNLP leaves).ineqCon e = -fRelax leaves e :=
    funext fun p ↦ convexRelaxationNLP_ineqCon leaves e p
  rw [heq]
  exact (convexOn_fRelax leaves e).neg

/-- The feasible set of `convexRelaxationNLP leaves` is convex. -/
theorem convex_feasibleSet_convexRelaxationNLP (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (convexRelaxationNLP leaves).feasibleSet :=
  (convexRelaxationNLP leaves).convex_feasibleSet
    (convexOn_and_concaveOn_eqCon_convexRelaxationNLP leaves)
    (concaveOn_ineqCon_convexRelaxationNLP leaves)

private lemma hasFDerivAt_obj_convexRelaxationNLP
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (p : RelaxedSpace t n) :
    HasFDerivAt (convexRelaxationNLP leaves).obj objRelaxCLM p := by
  have heq : (convexRelaxationNLP leaves).obj = objRelaxCLM :=
    funext fun q ↦ (objRelaxCLM_apply leaves q).symm
  rw [heq]; exact objRelaxCLM.hasFDerivAt

private lemma hasFDerivAt_eqCon_convexRelaxationNLP
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t)
    (p : RelaxedSpace t n) :
    HasFDerivAt ((convexRelaxationNLP leaves).eqCon i) (eqConRelaxCLM i) p := by
  have heq : (convexRelaxationNLP leaves).eqCon i = eqConRelaxCLM i :=
    funext fun q ↦ (eqConRelaxCLM_apply i q).symm
  rw [heq]; exact (eqConRelaxCLM i).hasFDerivAt

private lemma hasFDerivAt_fRelax {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {z : TreeEdge t → ℝ} {e : TreeEdge t}
    (hpos : 0 < edgeLen leaves β e) :
    HasFDerivAt (fRelax leaves e)
      ((edgeGrad leaves β e).comp fstRelaxCLM - edgeCoordCLM e) (β, z) := by
  have heq : fRelax leaves e = fun p ↦ edgeLen leaves p.1 e - p.2 e := funext (fRelax_def leaves e)
  rw [heq]
  have h1 : HasFDerivAt (fun p : RelaxedSpace t n ↦ edgeLen leaves p.1 e)
      ((edgeGrad leaves β e).comp fstRelaxCLM) (β, z) := by
    change HasFDerivAt ((fun β' ↦ edgeLen leaves β' e) ∘ fstRelaxCLM) _ (β, z)
    exact (hasFDerivAt_edgeLen hpos).comp (β, z) fstRelaxCLM.hasFDerivAt
  exact h1.sub (edgeCoordCLM e).hasFDerivAt

private lemma hasFDerivAt_ineqCon_convexRelaxationNLP
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {z : TreeEdge t → ℝ} {e : TreeEdge t} (hpos : 0 < edgeLen leaves β e) :
    HasFDerivAt ((convexRelaxationNLP leaves).ineqCon e)
      (edgeCoordCLM e - (edgeGrad leaves β e).comp fstRelaxCLM) (β, z) := by
  have h := (hasFDerivAt_fRelax (z := z) hpos).neg
  have heq : -fRelax leaves e = (convexRelaxationNLP leaves).ineqCon e :=
    funext fun q ↦ (convexRelaxationNLP_ineqCon leaves e q).symm
  rw [heq] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  simp

/-- Differentiability of the objective of `convexRelaxationNLP leaves` at every point. -/
theorem differentiableAt_obj_convexRelaxationNLP
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (p : RelaxedSpace t n) :
    DifferentiableAt ℝ (convexRelaxationNLP leaves).obj p :=
  (hasFDerivAt_obj_convexRelaxationNLP leaves p).differentiableAt

/-- Differentiability of every equality constraint of `convexRelaxationNLP leaves`. -/
theorem differentiableAt_eqCon_convexRelaxationNLP
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (i : InnerVertex t)
    (p : RelaxedSpace t n) :
    DifferentiableAt ℝ ((convexRelaxationNLP leaves).eqCon i) p :=
  (hasFDerivAt_eqCon_convexRelaxationNLP leaves i p).differentiableAt

/-- Differentiability of the `e`-th inequality constraint of `convexRelaxationNLP leaves` whenever
`0 < edgeLen leaves β e`. -/
theorem differentiableAt_ineqCon_convexRelaxationNLP
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {z : TreeEdge t → ℝ} {e : TreeEdge t} (hpos : 0 < edgeLen leaves β e) :
    DifferentiableAt ℝ ((convexRelaxationNLP leaves).ineqCon e) (β, z) :=
  (hasFDerivAt_ineqCon_convexRelaxationNLP hpos).differentiableAt

end RelaxedProgram

/-! ### 4. Paper Lagrangian, KKT Equivalence, and Convex KKT Sufficiency -/

section PaperKKTAndSufficiency

variable {t : BinaryTree Unit} {n : ℕ}

/-- The Lagrangian `ℒ(β, z, x, y) = ∑_e z_e + xᵀ φ(z) + yᵀ f(β, z)` of the convex relaxation. -/
noncomputable def paperLagrangian (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (z : TreeEdge t → ℝ) (x : InnerVertex t → ℝ)
    (y : TreeEdge t → ℝ) : ℝ :=
  (∑ e : TreeEdge t, z e) + (∑ i : InnerVertex t, x i * phiCon i z) +
    ∑ e : TreeEdge t, y e * fRelax leaves e (β, z)

/-- Definitional unfolding of `paperLagrangian`. -/
theorem paperLagrangian_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (z : TreeEdge t → ℝ) (x : InnerVertex t → ℝ)
    (y : TreeEdge t → ℝ) :
    paperLagrangian leaves β z x y =
      (∑ e : TreeEdge t, z e) + (∑ i : InnerVertex t, x i * phiCon i z) +
        ∑ e : TreeEdge t, y e * fRelax leaves e (β, z) := by rfl

/-- Exact bridge between `(convexRelaxationNLP leaves).lagrangian` with equality multiplier `-x`
and `paperLagrangian leaves β z x y`. -/
theorem lagrangian_convexRelaxationNLP_eq_paperLagrangian
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (β : ConfigSpace t n)
    (z : TreeEdge t → ℝ) (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ) :
    (convexRelaxationNLP leaves).lagrangian (β, z) (-x) y =
      paperLagrangian leaves β z x y := by
  simp only [Optimization.NonlinearProgram.lagrangian_apply, convexRelaxationNLP_obj,
    convexRelaxationNLP_eqCon, convexRelaxationNLP_ineqCon, Pi.neg_apply, neg_mul, mul_neg,
    Finset.sum_neg_distrib, paperLagrangian_def]
  ring

/-- Karush–Kuhn–Tucker optimality conditions `(∇_{β_i} ℒ = 0, ∂ℒ/∂z_e = 0, φ(z) = 0,
f_e(β, z) ≤ 0, yᵀ f(β, z) = 0, y_e ≥ 0)` for the convex relaxation. -/
def IsPaperKKT (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (z : TreeEdge t → ℝ) (x : InnerVertex t → ℝ)
    (y : TreeEdge t → ℝ) : Prop :=
  ((∀ i : InnerVertex t,
      ∇ (fun v ↦ paperLagrangian leaves (Function.update β i v) z x y) (β i) = 0) ∧
    (∀ e : TreeEdge t,
      deriv (fun s ↦ paperLagrangian leaves β (Function.update z e s) x y) (z e) = 0)) ∧
  (∀ i : InnerVertex t, phiCon i z = 0) ∧
  (∀ e : TreeEdge t, fRelax leaves e (β, z) ≤ 0) ∧
  (∑ e : TreeEdge t, y e * fRelax leaves e (β, z) = 0) ∧
  (∀ e : TreeEdge t, 0 ≤ y e)

/-- Definitional unfolding of `IsPaperKKT`. -/
theorem isPaperKKT_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (z : TreeEdge t → ℝ) (x : InnerVertex t → ℝ)
    (y : TreeEdge t → ℝ) :
    IsPaperKKT leaves β z x y =
      (((∀ i : InnerVertex t,
          ∇ (fun v ↦ paperLagrangian leaves (Function.update β i v) z x y) (β i) = 0) ∧
        (∀ e : TreeEdge t,
          deriv (fun s ↦ paperLagrangian leaves β (Function.update z e s) x y) (z e) = 0)) ∧
      (∀ i : InnerVertex t, phiCon i z = 0) ∧
      (∀ e : TreeEdge t, fRelax leaves e (β, z) ≤ 0) ∧
      (∑ e : TreeEdge t, y e * fRelax leaves e (β, z) = 0) ∧
      (∀ e : TreeEdge t, 0 ≤ y e)) := by rfl

@[simp, grind =] theorem isPaperKKT_iff (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (z : TreeEdge t → ℝ) (x : InnerVertex t → ℝ)
    (y : TreeEdge t → ℝ) :
    IsPaperKKT leaves β z x y ↔
      ((∀ i : InnerVertex t,
          ∇ (fun v ↦ paperLagrangian leaves (Function.update β i v) z x y) (β i) = 0) ∧
        (∀ e : TreeEdge t,
          deriv (fun s ↦ paperLagrangian leaves β (Function.update z e s) x y) (z e) = 0)) ∧
      (∀ i : InnerVertex t, phiCon i z = 0) ∧
      (∀ e : TreeEdge t, fRelax leaves e (β, z) ≤ 0) ∧
      (∑ e : TreeEdge t, y e * fRelax leaves e (β, z) = 0) ∧
      (∀ e : TreeEdge t, 0 ≤ y e) := by exact Iff.rfl

private noncomputable def singleConfigCLM (i : InnerVertex t) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ConfigSpace t n :=
  ContinuousLinearMap.pi fun j ↦
    if j = i then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) else 0

private lemma singleConfigCLM_apply (i : InnerVertex t) (v : EuclideanSpace ℝ (Fin n)) :
    singleConfigCLM i v = Function.update (0 : ConfigSpace t n) i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [singleConfigCLM]
  · simp [singleConfigCLM, hj]

private lemma hasFDerivAt_update_config (β : ConfigSpace t n) (i : InnerVertex t) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ Function.update β i v)
      (singleConfigCLM i) (β i) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin n) ↦ Function.update β i v) =
      fun v ↦ Function.update β i (0 : EuclideanSpace ℝ (Fin n)) + singleConfigCLM i v := by
    funext v j
    by_cases hj : j = i
    · subst hj; simp [singleConfigCLM]
    · simp [singleConfigCLM, hj]
  rw [heq]
  simpa using (singleConfigCLM i).hasFDerivAt.const_add
    (Function.update β i (0 : EuclideanSpace ℝ (Fin n)))

private noncomputable def singleEdgeCLM (e : TreeEdge t) : ℝ →L[ℝ] (TreeEdge t → ℝ) :=
  ContinuousLinearMap.pi fun e' ↦ if e' = e then ContinuousLinearMap.id ℝ ℝ else 0

private lemma singleEdgeCLM_one (e : TreeEdge t) :
    singleEdgeCLM e 1 = Function.update (0 : TreeEdge t → ℝ) e 1 := by
  funext e'
  by_cases he : e' = e
  · subst he; simp [singleEdgeCLM]
  · simp [singleEdgeCLM, he]

private lemma hasDerivAt_update_edge (z : TreeEdge t → ℝ) (e : TreeEdge t) :
    HasDerivAt (fun s : ℝ ↦ Function.update z e s)
      (Function.update (0 : TreeEdge t → ℝ) e 1) (z e) := by
  have heq : (fun s : ℝ ↦ Function.update z e s) =
      fun s ↦ Function.update z e (0 : ℝ) + singleEdgeCLM e s := by
    funext s e'
    by_cases he : e' = e
    · subst he; simp [singleEdgeCLM]
    · simp [singleEdgeCLM, he]
  rw [heq, ← singleEdgeCLM_one]
  have hd := (singleEdgeCLM e).hasFDerivAt.comp_hasDerivAt (z e) (hasDerivAt_id (z e))
  simpa using hd.const_add (Function.update z e (0 : ℝ))

/-- Partial derivative `∂φ_i/∂z_e` equals the incidence coefficient `phiCoef i e`. -/
theorem deriv_phiCon_update (i : InnerVertex t) (z : TreeEdge t → ℝ) (e : TreeEdge t) :
    deriv (fun s ↦ phiCon i (Function.update z e s)) (z e) = phiCoef i e := by
  let Lphi : (TreeEdge t → ℝ) →L[ℝ] ℝ :=
    ∑ e' : TreeEdge t, phiCoef i e' •
      ContinuousLinearMap.proj (R := ℝ) (ι := TreeEdge t) (φ := fun _ ↦ ℝ) e'
  have hclm : HasFDerivAt (phiCon i) Lphi (Function.update z e (z e)) := by
    have heq : phiCon i = Lphi := by
      funext z'; simp [Lphi, phiCon_eq_sum_phiCoef]
    rw [heq]; exact Lphi.hasFDerivAt
  have hcomp := hclm.comp_hasDerivAt (z e) (hasDerivAt_update_edge z e)
  change deriv (phiCon i ∘ fun s ↦ Function.update z e s) (z e) = phiCoef i e
  rw [hcomp.deriv]
  simp only [Lphi, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ e) hmem

/-- Exact partial derivative `∂ℒ/∂z_e = 1 + ∑_i x_i * phiCoef i e - y_e` at every point. -/
theorem hasDerivAt_paperLagrangian_z (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (z : TreeEdge t → ℝ) (x : InnerVertex t → ℝ)
    (y : TreeEdge t → ℝ) (e : TreeEdge t) :
    HasDerivAt (fun s ↦ paperLagrangian leaves β (Function.update z e s) x y)
      (1 + (∑ i : InnerVertex t, x i * phiCoef i e) - y e) (z e) := by
  let Lz : (TreeEdge t → ℝ) →L[ℝ] ℝ :=
    ∑ e' : TreeEdge t, (1 + (∑ i : InnerVertex t, x i * phiCoef i e') - y e') •
      ContinuousLinearMap.proj (R := ℝ) (ι := TreeEdge t) (φ := fun _ ↦ ℝ) e'
  have hfn : (fun s : ℝ ↦ paperLagrangian leaves β (Function.update z e s) x y) =
      fun s ↦ (∑ e' : TreeEdge t, y e' * edgeLen leaves β e') + Lz (Function.update z e s) := by
    funext s
    simp only [Lz, paperLagrangian_def, phiCon_eq_sum_phiCoef, fRelax_def, mul_sub,
      Finset.sum_sub_distrib, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hswap : (∑ i : InnerVertex t, x i * ∑ e' : TreeEdge t,
          phiCoef i e' * Function.update z e s e') =
        ∑ e' : TreeEdge t, (∑ i : InnerVertex t, x i * phiCoef i e') *
          Function.update z e s e' := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    rw [hswap]
    simp_rw [sub_mul, add_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hfn]
  have hcomp := (Lz.hasFDerivAt (x := Function.update z e (z e))).comp_hasDerivAt (z e)
    (hasDerivAt_update_edge z e)
  have hval : Lz (Function.update (0 : TreeEdge t → ℝ) e 1) =
      1 + (∑ i : InnerVertex t, x i * phiCoef i e) - y e := by
    simp only [Lz, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ e) hmem
  rw [hval] at hcomp
  simpa using hcomp.const_add (∑ e' : TreeEdge t, y e' * edgeLen leaves β e')

/-- Formula for `deriv (fun s ↦ paperLagrangian leaves β (Function.update z e s) x y) (z e)`. -/
theorem deriv_paperLagrangian_z (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (z : TreeEdge t → ℝ) (x : InnerVertex t → ℝ)
    (y : TreeEdge t → ℝ) (e : TreeEdge t) :
    deriv (fun s ↦ paperLagrangian leaves β (Function.update z e s) x y) (z e) =
      1 + (∑ i : InnerVertex t, x i * phiCoef i e) - y e :=
  (hasDerivAt_paperLagrangian_z leaves β z x y e).deriv

private lemma hasFDerivAt_paperLagrangian {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {z : TreeEdge t → ℝ} (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ)
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) :
    HasFDerivAt (fun p : RelaxedSpace t n ↦ paperLagrangian leaves p.1 p.2 x y)
      (objRelaxCLM - (∑ i : InnerVertex t, (-x i) • eqConRelaxCLM i) -
        ∑ e : TreeEdge t, y e • (edgeCoordCLM e - (edgeGrad leaves β e).comp fstRelaxCLM))
      (β, z) := by
  have heq : (fun p : RelaxedSpace t n ↦ paperLagrangian leaves p.1 p.2 x y) =
      fun p ↦ (convexRelaxationNLP leaves).lagrangian p (-x) y :=
    funext fun ⟨β', z'⟩ ↦ (lagrangian_convexRelaxationNLP_eq_paperLagrangian leaves β' z' x y).symm
  rw [heq]
  exact (convexRelaxationNLP leaves).hasFDerivAt_lagrangian (μ := -x) (lam := y)
    (hasFDerivAt_obj_convexRelaxationNLP leaves (β, z))
    (fun i ↦ hasFDerivAt_eqCon_convexRelaxationNLP leaves i (β, z))
    (fun e ↦ hasFDerivAt_ineqCon_convexRelaxationNLP (hpos e))

private lemma fderiv_paperLagrangian_apply {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {z : TreeEdge t → ℝ} (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ)
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (τ : ConfigSpace t n) (w : TreeEdge t → ℝ) :
    fderiv ℝ (fun p : RelaxedSpace t n ↦ paperLagrangian leaves p.1 p.2 x y) (β, z) (τ, w) =
      (∑ e : TreeEdge t, y e * edgeGrad leaves β e τ) +
        ∑ e : TreeEdge t, (1 + (∑ i : InnerVertex t, x i * phiCoef i e) - y e) * w e := by
  rw [(hasFDerivAt_paperLagrangian x y hpos).fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    objRelaxCLM, eqConRelaxCLM, edgeCoordCLM_apply, fstRelaxCLM, ContinuousLinearMap.coe_fst',
    smul_eq_mul, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hswap : (∑ i : InnerVertex t, x i * ∑ e : TreeEdge t, phiCoef i e * w e) =
      ∑ e : TreeEdge t, (∑ i : InnerVertex t, x i * phiCoef i e) * w e := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  rw [hswap]
  simp_rw [mul_sub, sub_mul, add_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private lemma hasFDerivAt_paperLagrangian_beta_i {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {z : TreeEdge t → ℝ} (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ)
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) (i : InnerVertex t) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦
        paperLagrangian leaves (Function.update β i v) z x y)
      ((∑ e : TreeEdge t, y e • edgeGrad leaves β e).comp (singleConfigCLM i)) (β i) := by
  let g : EuclideanSpace ℝ (Fin n) → RelaxedSpace t n := fun v ↦ (Function.update β i v, z)
  have hg : HasFDerivAt g ((singleConfigCLM i).prod 0) (β i) :=
    (hasFDerivAt_update_config β i).prodMk (hasFDerivAt_const z (β i))
  have hg0 : g (β i) = (β, z) := by simp [g, Function.update_eq_self]
  have hL : HasFDerivAt (fun p : RelaxedSpace t n ↦ paperLagrangian leaves p.1 p.2 x y)
      (objRelaxCLM - (∑ k : InnerVertex t, (-x k) • eqConRelaxCLM k) -
        ∑ e : TreeEdge t, y e • (edgeCoordCLM e - (edgeGrad leaves β e).comp fstRelaxCLM))
      (g (β i)) := by
    rw [hg0]; exact hasFDerivAt_paperLagrangian (z := z) x y hpos
  refine (hL.comp (β i) hg).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [objRelaxCLM, eqConRelaxCLM, edgeCoordCLM, fstRelaxCLM, sndRelaxCLM]

private lemma edgeGrad_single_eq (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) (v : EuclideanSpace ℝ (Fin n)) (e : TreeEdge t) :
    edgeGrad leaves β e (Function.update (0 : ConfigSpace t n) i v) =
      (if e = (i, false) then ⟪uLeft leaves β i, v⟫
       else if e = (i, true) then ⟪uRight leaves β i, v⟫
       else if child e.1 e.2 = Sum.inl i then ⟪uUp β i, v⟫
       else 0) := by
  rcases e with ⟨p, b⟩
  simp only [edgeGrad_apply, dFullPos_apply]
  by_cases hp : p = i
  · subst hp
    have hch_ne : child p b ≠ Sum.inl p := fun h ↦
      Nat.lt_irrefl _ (innerDepth_lt_of_child_eq_inl p b p h)
    cases hch : child p b with
    | inl j =>
      have hne : j ≠ p := fun heq ↦ hch_ne (by simpa [heq] using hch)
      cases b <;> simp [uLeft_def, uRight_def, ← child_false, ← child_true, hch,
        Function.update_of_ne hne]
    | inr _ =>
      cases b <;> simp [uLeft_def, uRight_def, ← child_false, ← child_true, hch]
  · have hpi : (p, b) ≠ (i, false) := fun h ↦ hp (Prod.mk.inj h).1
    have hpi' : (p, b) ≠ (i, true) := fun h ↦ hp (Prod.mk.inj h).1
    simp only [hpi, hpi', ↓reduceIte, Function.update_of_ne hp]
    cases hch : child p b with
    | inl j =>
      by_cases hji : j = i
      · subst hji
        have hu : uUp β j = -unitDir (β p) (β j) := by
          rw [uUp_eq_of_parentInner (parentInner_child_eq_inl hch), unitDir_swap]
        simp [hu, fullPos_inl, inner_neg_right, inner_neg_left]
      · simp [hji]
    | inr _ => simp

/-- Unified partial-gradient vector of `paperLagrangian` with respect to `β i`:
`y_{i_L} u_i^L + y_{i_R} u_i^R` at a root vertex (`parentEdge (Sum.inl i) = none`), and
`y_{i_L} u_i^L + y_{i_R} u_i^R + y_{i_U} u_i^U` at a non-root vertex. -/
noncomputable def betaGradVec (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (y : TreeEdge t → ℝ) (i : InnerVertex t) :
    EuclideanSpace ℝ (Fin n) :=
  y (i, false) • uLeft leaves β i + y (i, true) • uRight leaves β i +
    match parentEdge (Sum.inl i) with
    | none => 0
    | some ep => y ep • uUp β i

/-- Definitional unfolding of `betaGradVec`. -/
theorem betaGradVec_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (y : TreeEdge t → ℝ) (i : InnerVertex t) :
    betaGradVec leaves β y i =
      y (i, false) • uLeft leaves β i + y (i, true) • uRight leaves β i +
        match parentEdge (Sum.inl i) with
        | none => 0
        | some ep => y ep • uUp β i := by rfl

private lemma child_eq_inl_of_parentEdge {i p : InnerVertex t} {b : Bool}
    (hpe : parentEdge (Sum.inl i) = some (p, b)) : child p b = Sum.inl i := by
  rcases parentEdge_eq_parentInner i with ⟨hn, hs⟩
  cases hp0 : parentInner i with
  | none => rw [hn.1 hp0] at hpe; cases hpe
  | some q =>
    obtain ⟨b', hpe', hch'⟩ := hs q hp0
    rw [hpe] at hpe'
    injection hpe' with hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact hch'

private lemma sum_y_edgeGrad_single_eq (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (y : TreeEdge t → ℝ) (i : InnerVertex t)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∑ e : TreeEdge t, y e * edgeGrad leaves β e (Function.update (0 : ConfigSpace t n) i v)) =
      ⟪betaGradVec leaves β y i, v⟫ := by
  simp_rw [edgeGrad_single_eq]
  rcases hpe : parentEdge (Sum.inl i) with _ | ⟨p, b⟩
  · have hsplit : ∀ e : TreeEdge t,
        y e * (if e = (i, false) then ⟪uLeft leaves β i, v⟫
          else if e = (i, true) then ⟪uRight leaves β i, v⟫
          else if child e.1 e.2 = Sum.inl i then ⟪uUp β i, v⟫ else 0) =
        (if e = (i, false) then y (i, false) * ⟪uLeft leaves β i, v⟫ else 0) +
          (if e = (i, true) then y (i, true) * ⟪uRight leaves β i, v⟫ else 0) := by
      intro e
      have hnc : child e.1 e.2 ≠ Sum.inl i := fun hch ↦ by
        have hp := parentEdge_child e.1 e.2; rw [hch, hpe] at hp; cases hp
      by_cases h1 : e = (i, false)
      · subst h1; simp
      · by_cases h2 : e = (i, true)
        · subst h2; simp
        · simp [h1, h2, hnc]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp [betaGradVec_def, hpe, inner_add_left, real_inner_smul_left]
  · have hch : child p b = Sum.inl i := child_eq_inl_of_parentEdge hpe
    have hsplit : ∀ e : TreeEdge t,
        y e * (if e = (i, false) then ⟪uLeft leaves β i, v⟫
          else if e = (i, true) then ⟪uRight leaves β i, v⟫
          else if child e.1 e.2 = Sum.inl i then ⟪uUp β i, v⟫ else 0) =
        (if e = (i, false) then y (i, false) * ⟪uLeft leaves β i, v⟫ else 0) +
          (if e = (i, true) then y (i, true) * ⟪uRight leaves β i, v⟫ else 0) +
          (if e = (p, b) then y (p, b) * ⟪uUp β i, v⟫ else 0) := by
      intro e
      by_cases h1 : e = (i, false)
      · subst h1
        have h3 : (i, false) ≠ (p, b) := fun heq ↦ by
          obtain ⟨heq1, _⟩ := Prod.mk.inj heq; subst heq1
          exact Nat.lt_irrefl _ (innerDepth_lt_of_child_eq_inl i b i hch)
        simp [h3]
      · by_cases h2 : e = (i, true)
        · subst h2
          have h3 : (i, true) ≠ (p, b) := fun heq ↦ by
            obtain ⟨heq1, _⟩ := Prod.mk.inj heq; subst heq1
            exact Nat.lt_irrefl _ (innerDepth_lt_of_child_eq_inl i b i hch)
          simp [h3]
        · by_cases h3 : e = (p, b)
          · subst h3; simp [h1, h2, hch]
          · have hnc : child e.1 e.2 ≠ Sum.inl i := fun hch0 ↦ by
              obtain ⟨rfl, rfl⟩ := child_eq_iff.1 (hch0.trans hch.symm)
              exact h3 rfl
            simp [h1, h2, h3, hnc]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp [betaGradVec_def, hpe, inner_add_left, real_inner_smul_left]

/-- Exact `HasGradientAt` certificate for `v ↦ paperLagrangian leaves (Function.update β i v) z x y`
at `β i` when all edge lengths are positive. -/
theorem hasGradientAt_paperLagrangian_beta_i
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {z : TreeEdge t → ℝ} (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ)
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) (i : InnerVertex t) :
    HasGradientAt (fun v ↦ paperLagrangian leaves (Function.update β i v) z x y)
      (betaGradVec leaves β y i) (β i) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_paperLagrangian_beta_i x y hpos i).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, singleConfigCLM_apply,
    InnerProductSpace.toDual_apply_apply]
  exact sum_y_edgeGrad_single_eq leaves β y i v

/-- Partial gradient of `paperLagrangian` with respect to `β i` equals `betaGradVec`. -/
theorem gradient_paperLagrangian_beta_i
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {z : TreeEdge t → ℝ} (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ)
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) (i : InnerVertex t) :
    ∇ (fun v ↦ paperLagrangian leaves (Function.update β i v) z x y) (β i) =
      betaGradVec leaves β y i :=
  (hasGradientAt_paperLagrangian_beta_i x y hpos i).gradient

/-- Root partial gradient `∇_{β_r} ℒ = y_{r_L} u_r^L + y_{r_R} u_r^R` at positive edge lengths. -/
theorem gradient_paperLagrangian_root {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} {z : TreeEdge (.node () l r) → ℝ}
    (x : InnerVertex (.node () l r) → ℝ) (y : TreeEdge (.node () l r) → ℝ)
    (hpos : ∀ e : TreeEdge (.node () l r), 0 < edgeLen leaves β e) :
    ∇ (fun v ↦ paperLagrangian leaves (Function.update β .root v) z x y) (β .root) =
      y (.root, false) • uLeft leaves β .root + y (.root, true) • uRight leaves β .root := by
  rw [gradient_paperLagrangian_beta_i x y hpos .root, betaGradVec_def, parentEdge_node_root,
    add_zero]

/-- Non-root partial gradient `∇_{β_i} ℒ = y_{i_L} u_i^L + y_{i_R} u_i^R + y_{i_U} u_i^U` whenever
`child p b = Sum.inl i` and edge lengths are positive. -/
theorem gradient_paperLagrangian_child
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {z : TreeEdge t → ℝ} (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ)
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    {p i : InnerVertex t} {b : Bool} (hch : child p b = Sum.inl i) :
    ∇ (fun v ↦ paperLagrangian leaves (Function.update β i v) z x y) (β i) =
      y (i, false) • uLeft leaves β i + y (i, true) • uRight leaves β i +
        y (p, b) • uUp β i := by
  have hpe : parentEdge (Sum.inl i) = some (p, b) := by rw [← hch, parentEdge_child]
  rw [gradient_paperLagrangian_beta_i x y hpos i, betaGradVec_def, hpe]

private lemma compl_slackness_iff_sum_eq_zero
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {z y : TreeEdge t → ℝ} (hf : ∀ e : TreeEdge t, fRelax leaves e (β, z) ≤ 0)
    (hy : ∀ e : TreeEdge t, 0 ≤ y e) :
    (∀ e : TreeEdge t, y e * (convexRelaxationNLP leaves).ineqCon e (β, z) = 0) ↔
      ∑ e : TreeEdge t, y e * fRelax leaves e (β, z) = 0 := by
  simp only [convexRelaxationNLP_ineqCon]
  constructor
  · intro h
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have he := h e; linarith
  · intro h e
    have hnonneg : ∀ e' ∈ (Finset.univ : Finset (TreeEdge t)),
        0 ≤ y e' * -fRelax leaves e' (β, z) :=
      fun e' _ ↦ mul_nonneg (hy e') (neg_nonneg.2 (hf e'))
    have hsum : ∑ e' : TreeEdge t, y e' * -fRelax leaves e' (β, z) = 0 := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]; exact neg_eq_zero.2 h
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum e (Finset.mem_univ e)

/-- At any `(β, z)` with positive edge lengths `0 < edgeLen leaves β e`, the canonical KKT
predicate `(convexRelaxationNLP leaves).IsKKTPoint (β, z) (-x) y` is equivalent to the paper's KKT
system `IsPaperKKT leaves β z x y`. -/
theorem isKKTPoint_convexRelaxationNLP_iff_isPaperKKT
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {z : TreeEdge t → ℝ} (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ)
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) :
    (convexRelaxationNLP leaves).IsKKTPoint (β, z) (-x) y ↔
      IsPaperKKT leaves β z x y := by
  rw [(convexRelaxationNLP leaves).isKKTPoint_iff_fderiv_lagrangian (-x) y
    (differentiableAt_obj_convexRelaxationNLP leaves (β, z))
    (fun i ↦ differentiableAt_eqCon_convexRelaxationNLP leaves i (β, z))
    (fun e ↦ differentiableAt_ineqCon_convexRelaxationNLP (hpos e))]
  have hlag_eq : (fun p : RelaxedSpace t n ↦ (convexRelaxationNLP leaves).lagrangian p (-x) y) =
      fun p ↦ paperLagrangian leaves p.1 p.2 x y :=
    funext fun ⟨β', z'⟩ ↦ lagrangian_convexRelaxationNLP_eq_paperLagrangian leaves β' z' x y
  rw [hlag_eq, isFeasible_convexRelaxationNLP_iff, isPaperKKT_iff]
  have hstat_iff :
      fderiv ℝ (fun p : RelaxedSpace t n ↦ paperLagrangian leaves p.1 p.2 x y) (β, z) = 0 ↔
        (∀ i : InnerVertex t,
          ∇ (fun v ↦ paperLagrangian leaves (Function.update β i v) z x y) (β i) = 0) ∧
        (∀ e : TreeEdge t,
          deriv (fun s ↦ paperLagrangian leaves β (Function.update z e s) x y) (z e) = 0) := by
    simp_rw [gradient_paperLagrangian_beta_i x y hpos, deriv_paperLagrangian_z]
    constructor
    · intro h0
      refine ⟨fun i ↦ ?_, fun e ↦ ?_⟩
      · apply ext_inner_right ℝ; intro v
        rw [inner_zero_left, ← sum_y_edgeGrad_single_eq]
        have hv := congrArg (fun L : StrongDual ℝ (RelaxedSpace t n) ↦
          L (Function.update (0 : ConfigSpace t n) i v, 0)) h0
        simpa [fderiv_paperLagrangian_apply x y hpos] using hv
      · have he := congrArg (fun L : StrongDual ℝ (RelaxedSpace t n) ↦
          L (0, Function.update (0 : TreeEdge t → ℝ) e 1)) h0
        simp only [fderiv_paperLagrangian_apply x y hpos, map_zero, mul_zero,
          Finset.sum_const_zero, zero_add, FunLike.coe_zero, Pi.zero_apply] at he
        rw [Finset.sum_eq_single e] at he
        · simpa using he
        · intro e' _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ e) hmem
    · rintro ⟨hβ, hz⟩
      refine ContinuousLinearMap.ext fun ⟨τ, w⟩ ↦ ?_
      simp only [FunLike.coe_zero, Pi.zero_apply,
        fderiv_paperLagrangian_apply x y hpos]
      have hτ_decomp : τ = ∑ i : InnerVertex t, Function.update (0 : ConfigSpace t n) i (τ i) := by
        funext j
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      have h1 : ∑ e : TreeEdge t, y e * edgeGrad leaves β e τ = 0 := by
        conv_lhs => rw [hτ_decomp]
        have hswap : (∑ e : TreeEdge t, y e *
              edgeGrad leaves β e
                (∑ i : InnerVertex t, Function.update (0 : ConfigSpace t n) i (τ i))) =
            ∑ i : InnerVertex t, ∑ e : TreeEdge t,
              y e * edgeGrad leaves β e (Function.update (0 : ConfigSpace t n) i (τ i)) := by
          simp_rw [map_sum, Finset.mul_sum]; exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [sum_y_edgeGrad_single_eq, hβ i, inner_zero_left]
      have h2 : ∑ e : TreeEdge t,
          (1 + (∑ i : InnerVertex t, x i * phiCoef i e) - y e) * w e = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by rw [hz e, zero_mul]
      rw [h1, h2, add_zero]
  rw [hstat_iff]
  constructor
  · rintro ⟨⟨hphi, hf⟩, hy, hcomp, hstat⟩
    exact ⟨hstat, hphi, hf, (compl_slackness_iff_sum_eq_zero hf hy).1 hcomp, hy⟩
  · rintro ⟨hstat, hphi, hf, hsum, hy⟩
    exact ⟨⟨hphi, hf⟩, hy, (compl_slackness_iff_sum_eq_zero hf hy).2 hsum, hstat⟩

/-- **Convex KKT sufficiency for the convex relaxation**: any tuple `(β, z, x, y)` satisfying
`IsPaperKKT leaves β z x y` with positive edge lengths `0 < edgeLen leaves β e` globally minimizes
`(convexRelaxationNLP leaves).obj` on `(convexRelaxationNLP leaves).feasibleSet`. -/
theorem isMinOn_convexRelaxation_of_isPaperKKT
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {z y : TreeEdge t → ℝ} {x : InnerVertex t → ℝ}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (hkkt : IsPaperKKT leaves β z x y) :
    IsMinOn (convexRelaxationNLP leaves).obj (convexRelaxationNLP leaves).feasibleSet (β, z) :=
  (convexRelaxationNLP leaves).isMinOn_feasibleSet_of_isKKTPoint_of_affine
    ((isKKTPoint_convexRelaxationNLP_iff_isPaperKKT x y hpos).2 hkkt)
    (differentiableAt_obj_convexRelaxationNLP leaves (β, z))
    (fun i ↦ differentiableAt_eqCon_convexRelaxationNLP leaves i (β, z))
    (fun e ↦ differentiableAt_ineqCon_convexRelaxationNLP (hpos e))
    (convexOn_obj_convexRelaxationNLP leaves)
    (convexOn_and_concaveOn_eqCon_convexRelaxationNLP leaves)
    (concaveOn_ineqCon_convexRelaxationNLP leaves)

/-- Under strictly positive multipliers `0 < y e`, any `IsPaperKKT` solution activates all
edge-length constraints (`z = edgeLen leaves β`) and satisfies `β ∈ feasibleSet leaves`. -/
theorem eq_edgeLen_of_isPaperKKT_pos {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {z y : TreeEdge t → ℝ} {x : InnerVertex t → ℝ}
    (hkkt : IsPaperKKT leaves β z x y) (hy_pos : ∀ e : TreeEdge t, 0 < y e) :
    z = edgeLen leaves β ∧ β ∈ feasibleSet leaves := by
  obtain ⟨_, hphi, hf, hsum, hy⟩ := (isPaperKKT_iff leaves β z x y).1 hkkt
  have hcomp := (compl_slackness_iff_sum_eq_zero hf hy).2 hsum
  have hz : z = edgeLen leaves β := by
    funext e
    have h0 := (mul_eq_zero.1 (hcomp e)).resolve_left (hy_pos e).ne'
    simp only [convexRelaxationNLP_ineqCon, fRelax_def, neg_sub] at h0; linarith
  subst hz
  exact ⟨rfl, (mem_feasibleSet_iff_forall_phiCon_edgeLen leaves β).2 hphi⟩

/-- **Global optimality for the original LED tree problem from positive KKT multipliers**: if
`(β, z, x, y)` satisfies `IsPaperKKT` with `0 < edgeLen leaves β e` and `0 < y e` for every edge
`e`, then `β` is a global length minimizer (`IsLengthMinimizer leaves β`). -/
theorem isLengthMinimizer_of_isPaperKKT_pos {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {z y : TreeEdge t → ℝ} {x : InnerVertex t → ℝ}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (hkkt : IsPaperKKT leaves β z x y) (hy_pos : ∀ e : TreeEdge t, 0 < y e) :
    IsLengthMinimizer leaves β := by
  obtain ⟨rfl, hβ⟩ := eq_edgeLen_of_isPaperKKT_pos hkkt hy_pos
  have hmin := isMinOn_convexRelaxation_of_isPaperKKT hpos hkkt
  refine (isLengthMinimizer_iff leaves β).2 ⟨hβ, fun β' hβ' ↦ ?_⟩
  obtain ⟨hfeas', _⟩ := feasibleSet_embed_convexRelaxation hβ'
  have hle : (convexRelaxationNLP leaves).obj (β, edgeLen leaves β) ≤
      (convexRelaxationNLP leaves).obj (β', edgeLen leaves β') := hmin hfeas'
  simpa only [convexRelaxationNLP_obj, ← totalLen_def] using hle

/-- **Midpoint active-constraint additivity**: if `(β, z, x, y)` satisfies `IsPaperKKT` with
`0 < edgeLen leaves β e` and `0 < y e` for all `e`, and `β' ∈ feasibleSet leaves` satisfies
`totalLen leaves β' ≤ totalLen leaves β`, then every edge length is additive at the midpoint
`(1 / 2) • β + (1 / 2) • β'`. -/
theorem edgeLen_midpoint_eq_avg_of_isPaperKKT_pos
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β β' : ConfigSpace t n}
    {z y : TreeEdge t → ℝ} {x : InnerVertex t → ℝ}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) (hkkt : IsPaperKKT leaves β z x y)
    (hy_pos : ∀ e : TreeEdge t, 0 < y e) (hβ' : β' ∈ feasibleSet leaves)
    (hle : totalLen leaves β' ≤ totalLen leaves β) (e : TreeEdge t) :
    edgeLen leaves ((1 / 2 : ℝ) • β + (1 / 2 : ℝ) • β') e =
      (1 / 2 : ℝ) * edgeLen leaves β e + (1 / 2 : ℝ) * edgeLen leaves β' e := by
  obtain ⟨rfl, hβ⟩ := eq_edgeLen_of_isPaperKKT_pos hkkt hy_pos
  have hkktP := (isKKTPoint_convexRelaxationNLP_iff_isPaperKKT x y hpos).2 hkkt
  obtain ⟨hfeas₁, hobj₁⟩ := feasibleSet_embed_convexRelaxation hβ
  obtain ⟨hfeas₂, hobj₂⟩ := feasibleSet_embed_convexRelaxation hβ'
  have hact := (convexRelaxationNLP leaves).ineqCon_midpoint_eq_zero_of_isKKTPoint_of_obj_le
    (Ω := Set.univ) (mem_univ _) hkktP
    (differentiableAt_obj_convexRelaxationNLP leaves _)
    (fun i ↦ differentiableAt_eqCon_convexRelaxationNLP leaves i _)
    (fun e' ↦ differentiableAt_ineqCon_convexRelaxationNLP (hpos e'))
    (convexOn_obj_convexRelaxationNLP leaves)
    (convexOn_and_concaveOn_eqCon_convexRelaxationNLP leaves)
    (concaveOn_ineqCon_convexRelaxationNLP leaves)
    ⟨mem_univ _, hfeas₁⟩ ⟨mem_univ _, hfeas₂⟩
    le_rfl (by rw [hobj₂, hobj₁]; exact hle) (hy_pos e)
  simp only [convexRelaxationNLP_ineqCon, fRelax_def, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, neg_sub] at hact
  linarith

/-- Any regular configuration `β'` with `totalLen leaves β' ≤ totalLen leaves β` must equal `β`
whenever `β` is a regular configuration admitting a KKT tuple with strictly positive multipliers
`0 < y e`. -/
theorem eq_of_isPaperKKT_pos_of_isRegular {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β β' : ConfigSpace t n} {z y : TreeEdge t → ℝ} {x : InnerVertex t → ℝ}
    (hreg : IsRegular leaves β) (hkkt : IsPaperKKT leaves β z x y)
    (hy_pos : ∀ e : TreeEdge t, 0 < y e) (hreg' : IsRegular leaves β')
    (hle : totalLen leaves β' ≤ totalLen leaves β) :
    β' = β := by
  obtain ⟨_, hpos, _⟩ := (isRegular_iff leaves β).1 hreg
  obtain ⟨hβ', _, _⟩ := (isRegular_iff leaves β').1 hreg'
  exact (eq_of_isRegular_of_edgeLen_midpoint_eq hreg hreg' fun e ↦
    edgeLen_midpoint_eq_avg_of_isPaperKKT_pos hpos hkkt hy_pos hβ' hle e).symm

end PaperKKTAndSufficiency

/-! ### 5. Explicit Equivalence of KKT Stationarity with `EqKTy` and `EqY` -/

section StationarityReduction

variable {t : BinaryTree Unit} {n : ℕ}

/-- Force-balance system on unit edge directions: `y_{r_L} u_r^L + y_{r_R} u_r^R = 0` at the root
(`parentInner r = none`) and `y_{i_L} u_i^L + y_{i_R} u_i^R + y_{i_U} u_i^U = 0` at every non-root
inner vertex `child p b = Sum.inl i`. -/
def EqKTy (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (y : TreeEdge t → ℝ) : Prop :=
  (∀ r : InnerVertex t, parentInner r = none →
    y (r, false) • uLeft leaves β r + y (r, true) • uRight leaves β r = 0) ∧
  (∀ p i : InnerVertex t, ∀ b : Bool, child p b = Sum.inl i →
    y (i, false) • uLeft leaves β i + y (i, true) • uRight leaves β i +
      y (p, b) • uUp β i = 0)

/-- Definitional unfolding of `EqKTy`. -/
theorem eqKTy_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (y : TreeEdge t → ℝ) :
    EqKTy leaves β y =
      ((∀ r : InnerVertex t, parentInner r = none →
        y (r, false) • uLeft leaves β r + y (r, true) • uRight leaves β r = 0) ∧
      (∀ p i : InnerVertex t, ∀ b : Bool, child p b = Sum.inl i →
        y (i, false) • uLeft leaves β i + y (i, true) • uRight leaves β i +
          y (p, b) • uUp β i = 0)) := by rfl

@[simp, grind =] theorem eqKTy_iff (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (y : TreeEdge t → ℝ) :
    EqKTy leaves β y ↔
      (∀ r : InnerVertex t, parentInner r = none →
        y (r, false) • uLeft leaves β r + y (r, true) • uRight leaves β r = 0) ∧
      (∀ p i : InnerVertex t, ∀ b : Bool, child p b = Sum.inl i →
        y (i, false) • uLeft leaves β i + y (i, true) • uRight leaves β i +
          y (p, b) • uUp β i = 0) := by exact Iff.rfl

/-- Explicit root-and-child characterization of `EqKTy` on a composite tree `.node () l r`. -/
theorem eqKTy_node_iff {l r : BinaryTree Unit}
    (leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace (.node () l r) n) (y : TreeEdge (.node () l r) → ℝ) :
    EqKTy leaves β y ↔
      y (.root, false) • uLeft leaves β .root + y (.root, true) • uRight leaves β .root = 0 ∧
      ∀ p i : InnerVertex (.node () l r), ∀ b : Bool, child p b = Sum.inl i →
        y (i, false) • uLeft leaves β i + y (i, true) • uRight leaves β i +
          y (p, b) • uUp β i = 0 := by
  rw [eqKTy_iff]
  refine and_congr_left' ⟨fun h ↦ h .root (parentInner_root l r), fun h i hi ↦ ?_⟩
  rw [innerVertex_eq_root_of_parentInner_none hi]; exact h

/-- Vanishing of all `β`-partial gradients of `paperLagrangian` is equivalent to `EqKTy`. -/
theorem forall_gradient_paperLagrangian_eq_zero_iff_eqKTy
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    {z : TreeEdge t → ℝ} (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ)
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) :
    (∀ i : InnerVertex t,
      ∇ (fun v ↦ paperLagrangian leaves (Function.update β i v) z x y) (β i) = 0) ↔
      EqKTy leaves β y := by
  constructor
  · intro h
    refine ⟨fun r hr ↦ ?_, fun p i b hch ↦ ?_⟩
    · have hpe : parentEdge (Sum.inl r) = none := (parentEdge_eq_parentInner r).1.1 hr
      have hr0 := h r
      rwa [gradient_paperLagrangian_beta_i x y hpos r, betaGradVec_def, hpe, add_zero] at hr0
    · have hi0 := h i
      rwa [gradient_paperLagrangian_child x y hpos hch] at hi0
  · rintro ⟨hroot, hchild⟩ i
    rcases hp : parentInner i with _ | p
    · have hpe : parentEdge (Sum.inl i) = none := (parentEdge_eq_parentInner i).1.1 hp
      rw [gradient_paperLagrangian_beta_i x y hpos i, betaGradVec_def, hpe, add_zero]
      exact hroot i hp
    · obtain ⟨b, _, hch⟩ := (parentEdge_eq_parentInner i).2 p hp
      rw [gradient_paperLagrangian_child x y hpos hch]
      exact hchild p i b hch

/-- Direct `z`-stationarity multiplier system `y_e = 1 + ∑_i x_i * phiCoef i e`. -/
def EqKT12 (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ) : Prop :=
  ∀ e : TreeEdge t, y e = 1 + ∑ i : InnerVertex t, x i * phiCoef i e

/-- Definitional unfolding of `EqKT12`. -/
theorem eqKT12_def (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ) :
    EqKT12 x y = (∀ e : TreeEdge t, y e = 1 + ∑ i : InnerVertex t, x i * phiCoef i e) := by rfl

@[simp, grind =] theorem eqKT12_iff (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ) :
    EqKT12 x y ↔ ∀ e : TreeEdge t, y e = 1 + ∑ i : InnerVertex t, x i * phiCoef i e := by
  exact Iff.rfl

/-- Vanishing of all `z`-partial derivatives of `paperLagrangian` is equivalent to `EqKT12 x y`. -/
theorem forall_deriv_paperLagrangian_eq_zero_iff_eqKT12
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (β : ConfigSpace t n)
    (z : TreeEdge t → ℝ) (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ) :
    (∀ e : TreeEdge t,
      deriv (fun s ↦ paperLagrangian leaves β (Function.update z e s) x y) (z e) = 0) ↔
      EqKT12 x y := by
  simp_rw [deriv_paperLagrangian_z, eqKT12_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sum_mul_ite_one {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (c : α) :
    (∑ i : α, x i * if i = c then (1 : ℝ) else 0) = x c := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro i _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ c) hmem

/-- Right-edge multiplier equation `y_{i_R} = 1 - x_i` implied by `EqKT12 x y`. -/
theorem eqKT12_right_eq {x : InnerVertex t → ℝ} {y : TreeEdge t → ℝ}
    (h : EqKT12 x y) (k : InnerVertex t) :
    y (k, true) = 1 - x k := by
  rw [(eqKT12_iff x y).1 h (k, true)]
  simp_rw [phiCoef_true_eq]
  rw [Finset.sum_eq_single k]
  · simp; ring
  · intro i _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-- Root left-edge multiplier equation `y_{r_L} = 1 + x_r` implied by `EqKT12 x y`. -/
theorem eqKT12_root_left_eq {l r : BinaryTree Unit}
    {x : InnerVertex (.node () l r) → ℝ} {y : TreeEdge (.node () l r) → ℝ}
    (h : EqKT12 x y) :
    y (.root, false) = 1 + x .root := by
  rw [(eqKT12_iff x y).1 h (.root, false),
    Finset.sum_eq_single (.root : InnerVertex (.node () l r))]
  · rw [phiCoef_root_false, mul_one]
  · intro i _ hne; rw [phiCoef_ne_root_false hne, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ (.root : InnerVertex (.node () l r))) hmem

/-- Child left-edge multiplier propagation `y_{c_L} = y_{p, b} + x_c` implied by `EqKT12 x y` when
`child p b = Sum.inl c`. -/
theorem eqKT12_child_left_eq {x : InnerVertex t → ℝ} {y : TreeEdge t → ℝ}
    (h : EqKT12 x y) {p c : InnerVertex t} {b : Bool} (hch : child p b = Sum.inl c) :
    y (c, false) = y (p, b) + x c := by
  rw [(eqKT12_iff x y).1 h (c, false), (eqKT12_iff x y).1 h (p, b)]
  simp_rw [phiCoef_child_false hch, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_ite_one]; ring

/-- Child edge-sum relation `y_{c_L} + y_{c_R} = y_{p, b} + 1` implied by `EqKT12 x y` when
`child p b = Sum.inl c`. -/
theorem eqKT12_child_sum_eq {x : InnerVertex t → ℝ} {y : TreeEdge t → ℝ}
    (h : EqKT12 x y) {p c : InnerVertex t} {b : Bool} (hch : child p b = Sum.inl c) :
    y (c, false) + y (c, true) = y (p, b) + 1 := by
  rw [eqKT12_child_left_eq h hch, eqKT12_right_eq h c]; ring

/-- Recursive dual-multiplier system equivalent to `EqKT12`:
`y_{r_L} + y_{r_R} = 2` at the root, `y_{i_R} = 1 - x_i` at all inner vertices, and
`y_{c_L} + y_{c_R} = y_{p, b} + 1` whenever `child p b = Sum.inl c`. -/
def EqY (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ) : Prop :=
  (∀ r : InnerVertex t, parentInner r = none → y (r, false) + y (r, true) = 2) ∧
  (∀ i : InnerVertex t, y (i, true) = 1 - x i) ∧
  (∀ p c : InnerVertex t, ∀ b : Bool, child p b = Sum.inl c →
    y (c, false) + y (c, true) = y (p, b) + 1)

/-- Definitional unfolding of `EqY`. -/
theorem eqY_def (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ) :
    EqY x y =
      ((∀ r : InnerVertex t, parentInner r = none → y (r, false) + y (r, true) = 2) ∧
      (∀ i : InnerVertex t, y (i, true) = 1 - x i) ∧
      (∀ p c : InnerVertex t, ∀ b : Bool, child p b = Sum.inl c →
        y (c, false) + y (c, true) = y (p, b) + 1)) := by rfl

@[simp, grind =] theorem eqY_iff (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ) :
    EqY x y ↔
      (∀ r : InnerVertex t, parentInner r = none → y (r, false) + y (r, true) = 2) ∧
      (∀ i : InnerVertex t, y (i, true) = 1 - x i) ∧
      (∀ p c : InnerVertex t, ∀ b : Bool, child p b = Sum.inl c →
        y (c, false) + y (c, true) = y (p, b) + 1) := by exact Iff.rfl

/-- Explicit root-and-child characterization of `EqY` on a composite tree `.node () l r`. -/
theorem eqY_node_iff {l r : BinaryTree Unit}
    (x : InnerVertex (.node () l r) → ℝ) (y : TreeEdge (.node () l r) → ℝ) :
    EqY x y ↔
      y (.root, false) + y (.root, true) = 2 ∧
      (∀ i : InnerVertex (.node () l r), y (i, true) = 1 - x i) ∧
      (∀ p c : InnerVertex (.node () l r), ∀ b : Bool, child p b = Sum.inl c →
        y (c, false) + y (c, true) = y (p, b) + 1) := by
  rw [eqY_iff]
  refine and_congr_left' ⟨fun h ↦ h .root (parentInner_root l r), fun h i hi ↦ ?_⟩
  rw [innerVertex_eq_root_of_parentInner_none hi]; exact h

/-- Defining `x := fun i ↦ 1 - y (i, true)` satisfies `EqY x y` whenever `y` satisfies the root
and child sum equations. -/
theorem eqY_of_root_and_child {y : TreeEdge t → ℝ}
    (hroot : ∀ r : InnerVertex t, parentInner r = none → y (r, false) + y (r, true) = 2)
    (hchild : ∀ p c : InnerVertex t, ∀ b : Bool, child p b = Sum.inl c →
      y (c, false) + y (c, true) = y (p, b) + 1) :
    EqY (fun i ↦ 1 - y (i, true)) y :=
  eqY_iff _ _ |>.2 ⟨hroot, fun _ ↦ by ring, hchild⟩

/-- **Equivalence of the `z`-stationarity equation `EqKT12` and the recursive system `EqY`**. -/
theorem eqKT12_iff_eqY (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ) :
    EqKT12 x y ↔ EqY x y := by
  constructor
  · intro h
    refine eqY_iff _ _ |>.2
      ⟨fun r hr ↦ ?_, fun i ↦ eqKT12_right_eq h i, fun p c b hch ↦ eqKT12_child_sum_eq h hch⟩
    cases t with
    | nil => exact nomatch r
    | node u l₀ r₀ =>
      cases u
      rw [innerVertex_eq_root_of_parentInner_none hr, eqKT12_root_left_eq h,
        eqKT12_right_eq h .root]; ring
  · intro hy
    obtain ⟨hy1, hy2, hy3⟩ := (eqY_iff x y).1 hy
    have htrue : ∀ k : InnerVertex t,
        y (k, true) = 1 + ∑ i : InnerVertex t, x i * phiCoef i (k, true) := fun k ↦ by
      rw [hy2 k]; simp_rw [phiCoef_true_eq]
      rw [Finset.sum_eq_single k]
      · simp; ring
      · intro i _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    have hfalse : ∀ d : ℕ, ∀ k : InnerVertex t, innerDepth k = d →
        y (k, false) = 1 + ∑ i : InnerVertex t, x i * phiCoef i (k, false) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro k hkd
        rcases hp : parentInner k with _ | p
        · cases t with
          | nil => exact nomatch k
          | node u l₀ r₀ =>
            cases u
            have hk : k = .root := innerVertex_eq_root_of_parentInner_none hp
            subst hk
            have hr_sum := hy1 .root (parentInner_root l₀ r₀)
            have hr_true := hy2 .root
            have hy_root : y (.root, false) = 1 + x .root := by linarith
            rw [hy_root, Finset.sum_eq_single (.root : InnerVertex (.node () l₀ r₀))]
            · rw [phiCoef_root_false, mul_one]
            · intro i _ hne; rw [phiCoef_ne_root_false hne, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ (.root : InnerVertex (.node () l₀ r₀))) hmem
        · obtain ⟨b, _, hch⟩ := (parentEdge_eq_parentInner k).2 p hp
          have hlt : innerDepth p < d := hkd ▸ innerDepth_lt_of_child_eq_inl p b k hch
          have hypb : y (p, b) = 1 + ∑ i : InnerVertex t, x i * phiCoef i (p, b) := by
            cases b with
            | false => exact ih (innerDepth p) hlt p rfl
            | true => exact htrue p
          have hsum_c := hy3 p k b hch
          have htrue_c := hy2 k
          have hy_false : y (k, false) = y (p, b) + x k := by linarith
          rw [hy_false, hypb]
          simp_rw [phiCoef_child_false hch, mul_add, Finset.sum_add_distrib]
          rw [sum_mul_ite_one]; ring
    refine (eqKT12_iff x y).2 ?_
    rintro ⟨k, b⟩
    cases b with
    | false => exact hfalse (innerDepth k) k rfl
    | true => exact htrue k

/-- **Equivalence of the KKT system with the reduced `(EqKTy, EqY)` conditions**: whenever
`0 < edgeLen leaves β e` for all `e`, `IsPaperKKT leaves β z x y` is equivalent to
`EqKTy leaves β y`, `EqY x y`, `φ(z) = 0`, `f_e(β, z) ≤ 0`, `yᵀ f(β, z) = 0`, and `y_e ≥ 0`. -/
theorem isPaperKKT_iff_reduced {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {z : TreeEdge t → ℝ}
    (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ)
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) :
    IsPaperKKT leaves β z x y ↔
      EqKTy leaves β y ∧ EqY x y ∧
      (∀ i : InnerVertex t, phiCon i z = 0) ∧
      (∀ e : TreeEdge t, fRelax leaves e (β, z) ≤ 0) ∧
      (∑ e : TreeEdge t, y e * fRelax leaves e (β, z) = 0) ∧
      (∀ e : TreeEdge t, 0 ≤ y e) := by
  rw [isPaperKKT_iff, forall_gradient_paperLagrangian_eq_zero_iff_eqKTy x y hpos,
    forall_deriv_paperLagrangian_eq_zero_iff_eqKT12, eqKT12_iff_eqY, and_assoc]

/-- Direct constructor for `IsPaperKKT` at `z = edgeLen leaves β` from `β ∈ feasibleSet leaves`,
`0 < edgeLen leaves β e`, `EqKTy leaves β y`, `EqY x y`, and `0 ≤ y e`. -/
theorem isPaperKKT_edgeLen_of_eqKTy_of_eqY {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {x : InnerVertex t → ℝ} {y : TreeEdge t → ℝ}
    (hβ : β ∈ feasibleSet leaves) (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (hKTy : EqKTy leaves β y) (hY : EqY x y) (hy : ∀ e : TreeEdge t, 0 ≤ y e) :
    IsPaperKKT leaves β (edgeLen leaves β) x y := by
  rw [isPaperKKT_iff_reduced x y hpos]
  exact ⟨hKTy, hY, (mem_feasibleSet_iff_forall_phiCon_edgeLen leaves β).1 hβ,
    fun _ ↦ by simp, by simp, hy⟩

end StationarityReduction

end Papers.arxiv_2408_11385
