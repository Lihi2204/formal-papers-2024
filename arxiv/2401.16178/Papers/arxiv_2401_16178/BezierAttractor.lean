/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Franco Vivaldi, "Bezier
   curves and the Takagi function", arXiv:2401.16178, https://arxiv.org/abs/2401.16178, DOI:
   https://doi.org/10.1016/j.bulsci.2024.103543. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JointSpectralRadius
public import PaperLib.Analysis.Matrix.RotaStrangNorm
public import PaperLib.Dynamics.IteratedFunctionSystem.Connectedness
public import Papers.arxiv_2401_16178.DeCasteljau
public import Papers.arxiv_2401_16178.TakagiFunction

import Mathlib.Analysis.Complex.Basic

/-!
# Joint Spectral Radius and Connectedness of Complex Bézier IFS Attractors

This module formalizes Section 2 and the remainder of Section 3
(from Lemma 3.1 through Theorem 3.2) of Ptáčková and Vivaldi, establishing hyperbolicity and
attractor connectedness for complex Bézier iterated function systems in both the Type-IV
diagonal/triangular representation and the Schaefer–Goldman Type-II representation on
$|t| < 1 \wedge |1 - t| < 1$, under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2401_16178.banach_fixed_point_attractor`,
  `Papers.arxiv_2401_16178.hutchinson_contraction_attractor`,
  `Papers.arxiv_2401_16178.binary_ifs_connectedness_dichotomy`.
* `Papers.arxiv_2401_16178.familyJointSpectralRadius_pair_eq_max_single`.
* `Papers.arxiv_2401_16178.bezierTypeIVHomogMat0`, `bezierTypeIVHomogMat1`,
  `bezierTypeIVLinMat0`, `bezierTypeIVLinMat1`, `bezierTypeIVTrans0`, `bezierTypeIVTrans1`,
  `bezierTypeIVFixedPt0`, `bezierTypeIVFixedPt1`.
* `Papers.arxiv_2401_16178.familyJointSpectralRadius_bezierTypeIVLinMat_eq`,
  `Papers.arxiv_2401_16178.familyJointSpectralRadius_bezierTypeIVLinMat`.
* `Papers.arxiv_2401_16178.bezierTypeIVMap`, `bezierTypeIVIFS`, `bezierTypeIVAttractor`,
  `isConnected_bezierTypeIVAttractor`, `bezierTypeIVPiAttractor`,
  `isConnected_bezierTypeIVPiAttractor`, `schaeferGoldmanMap`, `schaeferGoldmanAffineEquiv`,
  `schaeferGoldmanPiAttractor`, `isConnected_schaeferGoldmanPiAttractor`,
  `linearBezierAttractor`, `isConnected_linearBezierAttractor`,
  `norm_halfPlusIBeta_lt_one_of_abs_lt`, `isConnected_linearBezierAttractor_halfPlusIBeta`.

## Source correspondence
Sections 2 and 3 of Lenka Ptáčková and
Franco Vivaldi, *Bézier curves and the Takagi function* (`arXiv:2401.16178v2`):
* Theorem 2.1, Theorem 2.2, and Theorem 3.1:
  `Papers.arxiv_2401_16178.banach_fixed_point_attractor`,
  `Papers.arxiv_2401_16178.hutchinson_contraction_attractor`,
  `Papers.arxiv_2401_16178.binary_ifs_connectedness_dichotomy`.
* Lemma 3.1:
  `Papers.arxiv_2401_16178.familyJointSpectralRadius_pair_eq_max_single`.
* Eq. (18) & fixed points: `Papers.arxiv_2401_16178.bezierTypeIVHomogMat0`,
  `bezierTypeIVHomogMat1`, `bezierTypeIVFixedPt0_isFixedPt`, `bezierTypeIVFixedPt1_isFixedPt`,
  `bezierTypeIV_fixedPt_meet`.
* Theorem 3.2:
  `Papers.arxiv_2401_16178.familyJointSpectralRadius_bezierTypeIVLinMat`,
  `isConnected_bezierTypeIVAttractor`, `isConnected_bezierTypeIVPiAttractor`,
  `isConnected_schaeferGoldmanPiAttractor`, `isConnected_linearBezierAttractor`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2401_16178

open Filter Set TopologicalSpace
open scoped BigOperators Matrix NNReal Topology

/-! ### Section 2: Contraction Mappings, Hutchinson Operator, and Connectedness Dichotomy -/

/-- Banach fixed-point theorem: every contraction mapping `f`
on a nonempty complete metric space `X` has a unique fixed point `x*` attracting all orbits. -/
theorem banach_fixed_point_attractor {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {r : ℝ≥0} {f : X → X} (hf : ContractingWith r f) :
    ∃! xStar : X, f xStar = xStar ∧ ∀ x : X, Tendsto (fun n ↦ f^[n] x) atTop (nhds xStar) := by
  refine ⟨hf.fixedPoint, ⟨hf.fixedPoint_isFixedPt, fun x ↦ hf.tendsto_iterate_fixedPoint x⟩, ?_⟩
  rintro y ⟨hy, -⟩; exact hf.fixedPoint_unique hy

/-- Hutchinson's theorem: for a hyperbolic IFS `w` on a nonempty complete
metric space `X`, `Dynamics.hutchinsonOp` is a contraction on `NonemptyCompacts X` with a unique
attractor `A*` attracting every nonempty compact initial set. -/
theorem hutchinson_contraction_attractor {ι X : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {r : ℝ≥0} {w : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFSWith r w) :
    ContractingWith r (Dynamics.hutchinsonOp w hw.continuous) ∧
      ∃! AStar : NonemptyCompacts X,
        Dynamics.hutchinsonOp w hw.continuous AStar = AStar ∧
        ∀ B₀ : NonemptyCompacts X,
          Tendsto (fun n ↦ (Dynamics.hutchinsonOp w hw.continuous)^[n] B₀) atTop (nhds AStar) := by
  refine ⟨Dynamics.contractingWith_hutchinsonOp hw, ?_⟩
  have hifs := hw.isHyperbolicIFS
  refine ⟨hifs.attractor,
    ⟨Dynamics.hutchinsonOp_attractor hifs, Dynamics.tendsto_iterate_hutchinsonOp hifs⟩, ?_⟩
  rintro B ⟨hB, -⟩
  exact (Dynamics.existsUnique_fixedPoint_hutchinsonOp hifs).unique hB
    (Dynamics.hutchinsonOp_attractor hifs)

/-- Binary IFS connectedness dichotomy: for a hyperbolic binary
IFS `{f₀, f₁}` injective on its attractor `A`, `A` is totally disconnected if `f₀(A) ∩ f₁(A) = ∅`
and connected if `f₀(A) ∩ f₁(A) ≠ ∅`. -/
theorem binary_ifs_connectedness_dichotomy {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {w : Fin 2 → X → X} (hw : Dynamics.IsHyperbolicIFS w)
    (hinj : ∀ i : Fin 2, Set.InjOn (w i) (hw.attractor : Set X)) :
    (Disjoint (w 0 '' (hw.attractor : Set X)) (w 1 '' (hw.attractor : Set X)) →
      IsTotallyDisconnected (hw.attractor : Set X)) ∧
    ((w 0 '' (hw.attractor : Set X) ∩ w 1 '' (hw.attractor : Set X)).Nonempty →
      IsConnected (hw.attractor : Set X)) :=
  hw.isConnected_or_isTotallyDisconnected_fin_two hinj

/-! ### Simultaneous Upper-Triangularization and Joint Spectral Radius -/

/-- Lemma 3.1: if `S` simultaneously upper-triangularizes
`A₀` and `A₁`, then `ρ(A₀, A₁) = max (ρ(A₀)) (ρ(A₁))`. -/
theorem familyJointSpectralRadius_pair_eq_max_single {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] (A₀ A₁ : Matrix n n ℂ) (S : (Matrix n n ℂ)ˣ)
    (h₀ : ((↑(S⁻¹) : Matrix n n ℂ) * A₀ * (↑S : Matrix n n ℂ)).BlockTriangular id)
    (h₁ : ((↑(S⁻¹) : Matrix n n ℂ) * A₁ * (↑S : Matrix n n ℂ)).BlockTriangular id) :
    Matrix.familyJointSpectralRadius ![A₀, A₁] =
      max (Matrix.familyJointSpectralRadius (fun _ : Fin 1 ↦ A₀))
        (Matrix.familyJointSpectralRadius (fun _ : Fin 1 ↦ A₁)) := by
  rw [Matrix.familyJointSpectralRadius_pair_eq_max A₀ A₁ S h₀ h₁,
    Matrix.familyJointSpectralRadius_eq_iSup_diag_of_blockTriangular
      (fun _ : Fin 1 ↦ A₀) S (fun _ ↦ h₀),
    Matrix.familyJointSpectralRadius_eq_iSup_diag_of_blockTriangular
      (fun _ : Fin 1 ↦ A₁) S (fun _ ↦ h₁),
    ciSup_const, ciSup_const]

/-! ### Type-IV Homogeneous de Casteljau Matrices and Fixed Points -/

/-- Type-IV homogeneous left matrix
$\mathbf{M}^{(0)} = (\mathbf{S}^{-1} \mathbf{L}(t) \mathbf{S})^{\top}$. -/
def bezierTypeIVHomogMat0 (n : ℕ) (t : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (pascalInvMat n * leftSubdivMat n t * pascalMat n)ᵀ

theorem bezierTypeIVHomogMat0_def (n : ℕ) (t : ℂ) :
    bezierTypeIVHomogMat0 n t = (pascalInvMat n * leftSubdivMat n t * pascalMat n)ᵀ := by
  unfold bezierTypeIVHomogMat0; rfl

/-- Entry formula $\mathbf{M}^{(0)}_{i,j} = \delta_{i,j} t^i$. -/
@[simp] theorem bezierTypeIVHomogMat0_apply (n : ℕ) (t : ℂ) (i j : Fin (n + 1)) :
    bezierTypeIVHomogMat0 n t i j = if i = j then t ^ i.1 else 0 := by
  rw [bezierTypeIVHomogMat0_def, Matrix.transpose_apply,
    pascalInvMat_mul_leftSubdivMat_mul_pascalMat, Matrix.diagonal_apply]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

/-- Type-IV homogeneous right matrix
$\mathbf{M}^{(1)} = (\mathbf{S}^{-1} \mathbf{R}(t) \mathbf{S})^{\top}$. -/
def bezierTypeIVHomogMat1 (n : ℕ) (t : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (pascalInvMat n * rightSubdivMat n t * pascalMat n)ᵀ

theorem bezierTypeIVHomogMat1_def (n : ℕ) (t : ℂ) :
    bezierTypeIVHomogMat1 n t = (pascalInvMat n * rightSubdivMat n t * pascalMat n)ᵀ := by
  unfold bezierTypeIVHomogMat1; rfl

/-- Entry formula $\mathbf{M}^{(1)}_{i,j} = \hat T^{(n)}_{j,i}$. -/
@[simp] theorem bezierTypeIVHomogMat1_apply (n : ℕ) (t : ℂ) (i j : Fin (n + 1)) :
    bezierTypeIVHomogMat1 n t i j = bezierUpperTriangEntry n t j.1 i.1 := by
  rw [bezierTypeIVHomogMat1_def, Matrix.transpose_apply,
    pascalInvMat_mul_rightSubdivMat_mul_pascalMat]

theorem bezierTypeIVHomogMat1_eq_ite (n : ℕ) (t : ℂ) (i j : Fin (n + 1)) :
    bezierTypeIVHomogMat1 n t i j =
      if j.1 ≤ i.1 then
        ((n - j.1).choose (n - i.1) : ℂ) * t ^ (i.1 - j.1) * (1 - t) ^ j.1
      else 0 := by
  simp [bezierUpperTriangEntry_def, show i.1 ≤ n by omega]

/-- Linear part $\mathbf{A}_0 = \mathrm{diag}(t, t^2, \dots, t^n)$ of $\mathbf{M}^{(0)}$. -/
def bezierTypeIVLinMat0 (n : ℕ) (t : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = j then t ^ (i.1 + 1) else 0

theorem bezierTypeIVLinMat0_def (n : ℕ) (t : ℂ) :
    bezierTypeIVLinMat0 n t = Matrix.of fun i j ↦ if i = j then t ^ (i.1 + 1) else 0 := by
  unfold bezierTypeIVLinMat0; rfl

@[simp] theorem bezierTypeIVLinMat0_apply (n : ℕ) (t : ℂ) (i j : Fin n) :
    bezierTypeIVLinMat0 n t i j = if i = j then t ^ (i.1 + 1) else 0 := by
  unfold bezierTypeIVLinMat0; rfl

/-- Linear part $\mathbf{A}_1$ of $\mathbf{M}^{(1)}$ with entries $\hat T^{(n)}_{j+1,i+1}$. -/
def bezierTypeIVLinMat1 (n : ℕ) (t : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ bezierUpperTriangEntry n t (j.1 + 1) (i.1 + 1)

theorem bezierTypeIVLinMat1_def (n : ℕ) (t : ℂ) :
    bezierTypeIVLinMat1 n t =
      Matrix.of fun i j ↦ bezierUpperTriangEntry n t (j.1 + 1) (i.1 + 1) := by
  unfold bezierTypeIVLinMat1; rfl

@[simp] theorem bezierTypeIVLinMat1_apply (n : ℕ) (t : ℂ) (i j : Fin n) :
    bezierTypeIVLinMat1 n t i j = bezierUpperTriangEntry n t (j.1 + 1) (i.1 + 1) := by
  unfold bezierTypeIVLinMat1; rfl

/-- Translation vector $\mathbf{b}_0 = 0 \in \mathbb{C}^n$. -/
def bezierTypeIVTrans0 (n : ℕ) : Fin n → ℂ := 0
theorem bezierTypeIVTrans0_def (n : ℕ) : bezierTypeIVTrans0 n = 0 := by
  unfold bezierTypeIVTrans0; rfl
@[simp] theorem bezierTypeIVTrans0_apply (n : ℕ) (i : Fin n) : bezierTypeIVTrans0 n i = 0 := by
  unfold bezierTypeIVTrans0; rfl

/-- Translation vector $\mathbf{b}_1 = (\binom{n}{1} t, \dots, \binom{n}{n} t^n)^{\top}$. -/
def bezierTypeIVTrans1 (n : ℕ) (t : ℂ) : Fin n → ℂ :=
  fun i ↦ (n.choose (i.1 + 1) : ℂ) * t ^ (i.1 + 1)
theorem bezierTypeIVTrans1_def (n : ℕ) (t : ℂ) :
    bezierTypeIVTrans1 n t = fun i ↦ (n.choose (i.1 + 1) : ℂ) * t ^ (i.1 + 1) := by
  unfold bezierTypeIVTrans1; rfl
@[simp] theorem bezierTypeIVTrans1_apply (n : ℕ) (t : ℂ) (i : Fin n) :
    bezierTypeIVTrans1 n t i = (n.choose (i.1 + 1) : ℂ) * t ^ (i.1 + 1) := by
  unfold bezierTypeIVTrans1; rfl

/-- Block decomposition of $\mathbf{M}^{(0)}$ in Type-IV homogeneous form. -/
theorem bezierTypeIVHomogMat0_eq_homogBlockIV (n : ℕ) (t : ℂ) :
    bezierTypeIVHomogMat0 n t =
      homogBlockIV (bezierTypeIVLinMat0 n t) (bezierTypeIVTrans0 n) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [homogBlockIV_def, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- Block decomposition of $\mathbf{M}^{(1)}$ in Type-IV homogeneous form. -/
theorem bezierTypeIVHomogMat1_eq_homogBlockIV (n : ℕ) (t : ℂ) :
    bezierTypeIVHomogMat1 n t =
      homogBlockIV (bezierTypeIVLinMat1 n t) (bezierTypeIVTrans1 n t) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [homogBlockIV_def, bezierUpperTriangEntry_def]
  · simp [homogBlockIV_def, bezierUpperTriangEntry_def]
  · have hi' : i'.1 + 1 ≤ n := by omega
    simp [homogBlockIV_def, bezierUpperTriangEntry_def, hi', Nat.choose_symm hi']
  · simp [homogBlockIV_def]

/-- Fixed point $z_0^* = 0 \in \mathbb{C}^n$ of the Type-IV left map. -/
def bezierTypeIVFixedPt0 (n : ℕ) : Fin n → ℂ := 0
theorem bezierTypeIVFixedPt0_def (n : ℕ) : bezierTypeIVFixedPt0 n = 0 := by
  unfold bezierTypeIVFixedPt0; rfl
@[simp] theorem bezierTypeIVFixedPt0_apply (n : ℕ) (i : Fin n) : bezierTypeIVFixedPt0 n i = 0 := by
  unfold bezierTypeIVFixedPt0; rfl

/-- Fixed point $z_1^* = (\binom{n}{1}, \dots, \binom{n}{n})^{\top} \in \mathbb{C}^n$ of the
Type-IV right map. -/
def bezierTypeIVFixedPt1 (n : ℕ) : Fin n → ℂ := fun i ↦ (n.choose (i.1 + 1) : ℂ)
theorem bezierTypeIVFixedPt1_def (n : ℕ) :
    bezierTypeIVFixedPt1 n = fun i ↦ (n.choose (i.1 + 1) : ℂ) := by
  unfold bezierTypeIVFixedPt1; rfl
@[simp] theorem bezierTypeIVFixedPt1_apply (n : ℕ) (i : Fin n) :
    bezierTypeIVFixedPt1 n i = (n.choose (i.1 + 1) : ℂ) := by
  unfold bezierTypeIVFixedPt1; rfl

/-- Fixed-point verification $\mathbf{A}_0 z_0^* + \mathbf{b}_0 = z_0^*$. -/
theorem bezierTypeIVFixedPt0_isFixedPt (n : ℕ) (t : ℂ) :
    bezierTypeIVLinMat0 n t *ᵥ bezierTypeIVFixedPt0 n + bezierTypeIVTrans0 n =
      bezierTypeIVFixedPt0 n := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Fixed-point verification $\mathbf{A}_1 z_1^* + \mathbf{b}_1 = z_1^*$. -/
theorem bezierTypeIVFixedPt1_isFixedPt (n : ℕ) (t : ℂ) :
    bezierTypeIVLinMat1 n t *ᵥ bezierTypeIVFixedPt1 n + bezierTypeIVTrans1 n t =
      bezierTypeIVFixedPt1 n := by
  ext i
  let m : ℕ := i.1 + 1
  have hm : m ≤ n := by omega
  have hsplit :
      (bezierTypeIVLinMat1 n t *ᵥ bezierTypeIVFixedPt1 n + bezierTypeIVTrans1 n t) i =
        ∑ j : Fin (n + 1), bezierUpperTriangEntry n t j.1 m * (n.choose j.1 : ℂ) := by
    have h0 : bezierUpperTriangEntry n t 0 m = (n.choose m : ℂ) * t ^ m := by
      simp [bezierUpperTriangEntry_def, hm, Nat.choose_symm hm]
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.val_zero, h0]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Fin.val_succ,
      bezierTypeIVLinMat1_apply, bezierTypeIVFixedPt1_apply, bezierTypeIVTrans1_apply, m]
    ring
  rw [hsplit, Fin.sum_univ_eq_sum_range
    (fun j ↦ bezierUpperTriangEntry n t j m * (n.choose j : ℂ)) (n + 1)]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n + 1))]
  · have hterm :
        ∑ j ∈ Finset.range (m + 1), bezierUpperTriangEntry n t j m * (n.choose j : ℂ) =
          (n.choose m : ℂ) * ∑ j ∈ Finset.range (m + 1), bernsteinVal m (m - j) t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := by rw [Finset.mem_range] at hj; omega
      simp only [bezierUpperTriangEntry_def, hjm, hm, and_self, ↓reduceIte, bernsteinVal_def,
        show m - (m - j) = j by omega]
      have hchoose : ((n - j).choose (n - m) : ℂ) * (n.choose j : ℂ) =
          (n.choose m : ℂ) * (m.choose (m - j) : ℂ) := by
        have hnat : n.choose (n - j) * (n - j).choose (n - m) =
            n.choose (n - m) * (n - (n - m)).choose ((n - j) - (n - m)) :=
          Nat.choose_mul (n := n) (by omega : n - m ≤ n - j)
        rw [Nat.choose_symm (by omega : j ≤ n), Nat.choose_symm hm,
          show n - (n - m) = m by omega, show (n - j) - (n - m) = m - j by omega] at hnat
        have hnat' : (n - j).choose (n - m) * n.choose j = n.choose m * m.choose (m - j) := by
          linarith [hnat, Nat.mul_comm (n.choose j) ((n - j).choose (n - m))]
        simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℂ) hnat'
      calc
        ((n - j).choose (n - m) : ℂ) * t ^ (m - j) * (1 - t) ^ j * (n.choose j : ℂ)
          = (((n - j).choose (n - m) : ℂ) * (n.choose j : ℂ)) * t ^ (m - j) * (1 - t) ^ j := by
              ring
        _ = (n.choose m : ℂ) * ((m.choose (m - j) : ℂ) * t ^ (m - j) * (1 - t) ^ j) := by
              rw [hchoose]; ring
    rw [hterm, show (∑ j ∈ Finset.range (m + 1), bernsteinVal m (m - j) t) =
        ∑ r ∈ Finset.range (m + 1), bernsteinVal m r t by
      simpa only [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun r ↦ bernsteinVal m r t) (m + 1),
      sum_bernsteinVal_eq_one, mul_one]
    simp [bezierTypeIVFixedPt1_apply, m]
  · intro j _ hj; rw [Finset.mem_range] at hj
    simp [bezierUpperTriangEntry_def, show ¬ j ≤ m by omega]

/-- Overlap identity $\mathbf{A}_0 z_1^* + \mathbf{b}_0 = \mathbf{A}_1 z_0^* + \mathbf{b}_1$. -/
theorem bezierTypeIV_fixedPt_meet (n : ℕ) (t : ℂ) :
    bezierTypeIVLinMat0 n t *ᵥ bezierTypeIVFixedPt1 n + bezierTypeIVTrans0 n =
      bezierTypeIVLinMat1 n t *ᵥ bezierTypeIVFixedPt0 n + bezierTypeIVTrans1 n t := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, bezierTypeIVLinMat0_apply,
    bezierTypeIVFixedPt1_apply, bezierTypeIVTrans0_apply, bezierTypeIVFixedPt0_apply,
    mul_zero, Finset.sum_const_zero, zero_add, add_zero, bezierTypeIVTrans1_apply,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp [pow_succ']; ring
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-! ### Joint Spectral Radius of the de Casteljau Linear Parts -/

private def antiDiagUnit (m : ℕ) : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ where
  val := antiDiagMat m
  inv := antiDiagMat m
  val_inv := antiDiagMat_mul_self m
  inv_val := antiDiagMat_mul_self m

private lemma antiDiagUnit_conj_linMat0 (m : ℕ) (t : ℂ) :
    ((↑((antiDiagUnit m)⁻¹) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
      bezierTypeIVLinMat0 (m + 1) t *
      (↑(antiDiagUnit m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).BlockTriangular id := by
  change (antiDiagMat m * bezierTypeIVLinMat0 (m + 1) t * antiDiagMat m).BlockTriangular id
  rw [antiDiagMat_mul_mul_antiDiagMat]
  intro i j hij; change j < i at hij
  simp only [Matrix.submatrix_apply, bezierTypeIVLinMat0_apply, Fin.rev_inj]
  rw [ite_eq_right_iff]; intro h; exact absurd h hij.ne'

private lemma antiDiagUnit_conj_linMat1 (m : ℕ) (t : ℂ) :
    ((↑((antiDiagUnit m)⁻¹) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
      bezierTypeIVLinMat1 (m + 1) t *
      (↑(antiDiagUnit m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)).BlockTriangular id := by
  change (antiDiagMat m * bezierTypeIVLinMat1 (m + 1) t * antiDiagMat m).BlockTriangular id
  rw [antiDiagMat_mul_mul_antiDiagMat]
  intro i j hij; change j < i at hij
  simp only [Matrix.submatrix_apply, bezierTypeIVLinMat1_apply, bezierUpperTriangEntry_def,
    Nat.add_le_add_iff_right]
  rw [ite_eq_right_iff]; rintro ⟨hle, -⟩
  exact absurd (Fin.rev_le_rev.mp (Fin.le_def.mpr hle)) (not_le_of_gt hij)

private lemma iSup_norm_pow_rev (m : ℕ) (z : ℂ) :
    (⨆ j : Fin (m + 1), ‖z ^ (m + 1 - j.1)‖) = max ‖z‖ (‖z‖ ^ (m + 1)) := by
  refine le_antisymm (ciSup_le fun j ↦ ?_) (max_le ?_ ?_)
  · rw [norm_pow]
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · exact le_trans (pow_le_pow_of_le_one (norm_nonneg z) hz (show 1 ≤ m + 1 - j.1 by omega))
        (by simp)
    · exact le_trans (pow_le_pow_right₀ hz.le (show m + 1 - j.1 ≤ m + 1 by omega))
        (le_max_right ‖z‖ (‖z‖ ^ (m + 1)))
  · simpa [norm_pow] using le_ciSup (f := fun j : Fin (m + 1) ↦ ‖z ^ (m + 1 - j.1)‖)
      (Finite.bddAbove_range _) (Fin.last m)
  · simpa [norm_pow] using le_ciSup (f := fun j : Fin (m + 1) ↦ ‖z ^ (m + 1 - j.1)‖)
      (Finite.bddAbove_range _) (0 : Fin (m + 1))

/-- Exact joint spectral radius formula for `(A₀, A₁)` for any degree `n ≥ 1` and `t : ℂ`. -/
theorem familyJointSpectralRadius_bezierTypeIVLinMat_eq {n : ℕ} (hn : 1 ≤ n) (t : ℂ) :
    Matrix.familyJointSpectralRadius ![bezierTypeIVLinMat0 n t, bezierTypeIVLinMat1 n t] =
      max (max ‖t‖ (‖t‖ ^ n)) (max ‖1 - t‖ (‖1 - t‖ ^ n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Matrix.familyJointSpectralRadius_pair_eq_max _ _ (antiDiagUnit m)
    (antiDiagUnit_conj_linMat0 m t) (antiDiagUnit_conj_linMat1 m t)]
  have hd0 : ∀ j : Fin (m + 1),
      ‖((↑((antiDiagUnit m)⁻¹) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        bezierTypeIVLinMat0 (m + 1) t *
        (↑(antiDiagUnit m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) j j‖ =
        ‖t ^ (m + 1 - j.1)‖ := fun j ↦ by
    change ‖((antiDiagMat (R := ℂ) m * bezierTypeIVLinMat0 (m + 1) t * antiDiagMat m :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j j)‖ = _
    rw [antiDiagMat_mul_mul_antiDiagMat]
    simp [Matrix.submatrix_apply, bezierTypeIVLinMat0_apply, Fin.val_rev,
      show m - j.1 + 1 = m + 1 - j.1 by omega]
  have hd1 : ∀ j : Fin (m + 1),
      ‖((↑((antiDiagUnit m)⁻¹) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        bezierTypeIVLinMat1 (m + 1) t *
        (↑(antiDiagUnit m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) j j‖ =
        ‖(1 - t) ^ (m + 1 - j.1)‖ := fun j ↦ by
    change ‖((antiDiagMat (R := ℂ) m * bezierTypeIVLinMat1 (m + 1) t * antiDiagMat m :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j j)‖ = _
    rw [antiDiagMat_mul_mul_antiDiagMat]
    simp [Matrix.submatrix_apply, bezierTypeIVLinMat1_apply, bezierUpperTriangEntry_def,
      Fin.val_rev, show m - j.1 + 1 = m + 1 - j.1 by omega]
  simp_rw [hd0, hd1, iSup_norm_pow_rev]

/-- Joint spectral radius `ρ(A₀, A₁) = max ‖t‖ ‖1 - t‖` on `‖t‖ ≤ 1 ∧ ‖1 - t‖ ≤ 1`. -/
theorem familyJointSpectralRadius_bezierTypeIVLinMat {n : ℕ} (hn : 1 ≤ n) {t : ℂ}
    (ht0 : ‖t‖ ≤ 1) (ht1 : ‖1 - t‖ ≤ 1) :
    Matrix.familyJointSpectralRadius ![bezierTypeIVLinMat0 n t, bezierTypeIVLinMat1 n t] =
      max ‖t‖ ‖1 - t‖ := by
  rw [familyJointSpectralRadius_bezierTypeIVLinMat_eq hn t]
  congr 1
  · exact max_eq_left (by simpa using pow_le_pow_of_le_one (norm_nonneg t) ht0 hn)
  · exact max_eq_left (by simpa using pow_le_pow_of_le_one (norm_nonneg (1 - t)) ht1 hn)

/-! ### Theorem 3.2: Type-IV and Schaefer–Goldman Bézier IFS Attractors -/

/-- Pair of Type-IV linear matrices `(A₀, A₁)`. -/
def bezierTypeIVLinFamily (n : ℕ) (t : ℂ) : Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
  ![bezierTypeIVLinMat0 n t, bezierTypeIVLinMat1 n t]

theorem bezierTypeIVLinFamily_def (n : ℕ) (t : ℂ) :
    bezierTypeIVLinFamily n t = ![bezierTypeIVLinMat0 n t, bezierTypeIVLinMat1 n t] := by
  unfold bezierTypeIVLinFamily; rfl

@[simp]
theorem bezierTypeIVLinFamily_zero (n : ℕ) (t : ℂ) :
    bezierTypeIVLinFamily n t 0 = bezierTypeIVLinMat0 n t := by
  unfold bezierTypeIVLinFamily; rfl

@[simp]
theorem bezierTypeIVLinFamily_one (n : ℕ) (t : ℂ) :
    bezierTypeIVLinFamily n t 1 = bezierTypeIVLinMat1 n t := by unfold bezierTypeIVLinFamily; rfl

/-- Pair of Type-IV translation vectors `(b₀, b₁)`. -/
def bezierTypeIVTransFamily (n : ℕ) (t : ℂ) : Fin 2 → Fin n → ℂ :=
  ![bezierTypeIVTrans0 n, bezierTypeIVTrans1 n t]
theorem bezierTypeIVTransFamily_def (n : ℕ) (t : ℂ) :
    bezierTypeIVTransFamily n t = ![bezierTypeIVTrans0 n, bezierTypeIVTrans1 n t] := by
  unfold bezierTypeIVTransFamily; rfl
@[simp] theorem bezierTypeIVTransFamily_zero (n : ℕ) (t : ℂ) :
    bezierTypeIVTransFamily n t 0 = bezierTypeIVTrans0 n := by unfold bezierTypeIVTransFamily; rfl
@[simp] theorem bezierTypeIVTransFamily_one (n : ℕ) (t : ℂ) :
    bezierTypeIVTransFamily n t 1 = bezierTypeIVTrans1 n t := by unfold bezierTypeIVTransFamily; rfl

/-- Affine Type-IV de Casteljau IFS maps `f_i(z) = A_i z + b_i` on `Fin n → ℂ`. -/
def bezierTypeIVMap (n : ℕ) (t : ℂ) (i : Fin 2) (z : Fin n → ℂ) : Fin n → ℂ :=
  bezierTypeIVLinFamily n t i *ᵥ z + bezierTypeIVTransFamily n t i
theorem bezierTypeIVMap_def (n : ℕ) (t : ℂ) (i : Fin 2) (z : Fin n → ℂ) :
    bezierTypeIVMap n t i z =
      bezierTypeIVLinFamily n t i *ᵥ z + bezierTypeIVTransFamily n t i := by
  unfold bezierTypeIVMap; rfl
@[simp] theorem bezierTypeIVMap_zero (n : ℕ) (t : ℂ) (z : Fin n → ℂ) :
    bezierTypeIVMap n t 0 z = bezierTypeIVLinMat0 n t *ᵥ z + bezierTypeIVTrans0 n := by
  rw [bezierTypeIVMap_def, bezierTypeIVLinFamily_zero, bezierTypeIVTransFamily_zero]
@[simp] theorem bezierTypeIVMap_one (n : ℕ) (t : ℂ) (z : Fin n → ℂ) :
    bezierTypeIVMap n t 1 z = bezierTypeIVLinMat1 n t *ᵥ z + bezierTypeIVTrans1 n t := by
  rw [bezierTypeIVMap_def, bezierTypeIVLinFamily_one, bezierTypeIVTransFamily_one]

/-- Adapted contraction radius `r(t) = (max ‖t‖ ‖1 - t‖ + 1) / 2`. -/
noncomputable def bezierTypeIVContractRadius (t : ℂ) : ℝ≥0 :=
  ⟨(max ‖t‖ ‖1 - t‖ + 1) / 2, by positivity⟩
theorem bezierTypeIVContractRadius_def (t : ℂ) :
    bezierTypeIVContractRadius t = ⟨(max ‖t‖ ‖1 - t‖ + 1) / 2, by positivity⟩ := by
  unfold bezierTypeIVContractRadius; rfl
@[simp] theorem coe_bezierTypeIVContractRadius (t : ℂ) :
    (bezierTypeIVContractRadius t : ℝ) = (max ‖t‖ ‖1 - t‖ + 1) / 2 := by
  unfold bezierTypeIVContractRadius; rfl

theorem bezierTypeIVContractRadius_lt_one {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    bezierTypeIVContractRadius t < 1 := by
  rw [← NNReal.coe_lt_coe, coe_bezierTypeIVContractRadius, NNReal.coe_one]
  linarith [max_lt ht.1 ht.2]

theorem isRotaStrangRadius_bezierTypeIVLinFamily {n : ℕ} (hn : 1 ≤ n) {t : ℂ}
    (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    Matrix.IsRotaStrangRadius (bezierTypeIVLinFamily n t) (bezierTypeIVContractRadius t) := by
  refine Matrix.isRotaStrangRadius_of_familyJointSpectralRadius_lt _ ?_
  rw [bezierTypeIVLinFamily_def, familyJointSpectralRadius_bezierTypeIVLinMat hn ht.1.le ht.2.le,
    coe_bezierTypeIVContractRadius]
  linarith [max_lt ht.1 ht.2]

/-- Type-IV affine Bézier IFS on the Rota–Strang normed space `RotaStrangVec`. -/
noncomputable def bezierTypeIVIFS (n : ℕ) (t : ℂ) (r : ℝ≥0) :
    Fin 2 → Matrix.RotaStrangVec (bezierTypeIVLinFamily n t) r →
      Matrix.RotaStrangVec (bezierTypeIVLinFamily n t) r :=
  Matrix.rotaStrangAffineIFS (bezierTypeIVLinFamily n t) r (bezierTypeIVTransFamily n t)
theorem bezierTypeIVIFS_def (n : ℕ) (t : ℂ) (r : ℝ≥0) :
    bezierTypeIVIFS n t r =
      Matrix.rotaStrangAffineIFS (bezierTypeIVLinFamily n t) r (bezierTypeIVTransFamily n t) := by
  unfold bezierTypeIVIFS; rfl

/-- Hyperbolicity of `bezierTypeIVIFS n t r` for any Rota–Strang radius `r < 1`. -/
theorem isHyperbolicIFS_bezierTypeIVIFS (n : ℕ) (t : ℂ) (r : ℝ≥0)
    [Fact (Matrix.IsRotaStrangRadius (bezierTypeIVLinFamily n t) r)] (hr₁ : r < 1) :
    Dynamics.IsHyperbolicIFS (bezierTypeIVIFS n t r) := by
  rw [bezierTypeIVIFS_def]; exact Matrix.isHyperbolicIFS_rotaStrangAffineIFS _ _ hr₁ _

/-- Unique compact attractor of `bezierTypeIVIFS n t r` in `RotaStrangVec`. -/
noncomputable def bezierTypeIVAttractor (n : ℕ) (t : ℂ) (r : ℝ≥0)
    [Fact (Matrix.IsRotaStrangRadius (bezierTypeIVLinFamily n t) r)] (hr₁ : r < 1) :
    NonemptyCompacts (Matrix.RotaStrangVec (bezierTypeIVLinFamily n t) r) :=
  (isHyperbolicIFS_bezierTypeIVIFS n t r hr₁).attractor

/-- Connectedness of `bezierTypeIVAttractor n t r hr₁`. -/
theorem isConnected_bezierTypeIVAttractor (n : ℕ) (t : ℂ) (r : ℝ≥0)
    [Fact (Matrix.IsRotaStrangRadius (bezierTypeIVLinFamily n t) r)] (hr₁ : r < 1) :
    IsConnected (bezierTypeIVAttractor n t r hr₁ :
      Set (Matrix.RotaStrangVec (bezierTypeIVLinFamily n t) r)) := by
  refine (isHyperbolicIFS_bezierTypeIVIFS n t r hr₁).isConnected_attractor_fin_two_of_fixedPoints
    (z₀ := Matrix.RotaStrangVec.ofPi (bezierTypeIVFixedPt0 n))
    (z₁ := Matrix.RotaStrangVec.ofPi (bezierTypeIVFixedPt1 n)) ?_ ?_ ?_
  · rw [bezierTypeIVIFS_def, Matrix.rotaStrangAffineIFS_apply, Matrix.RotaStrangVec.toPi_ofPi,
      bezierTypeIVLinFamily_zero, bezierTypeIVTransFamily_zero, bezierTypeIVFixedPt0_isFixedPt]
  · rw [bezierTypeIVIFS_def, Matrix.rotaStrangAffineIFS_apply, Matrix.RotaStrangVec.toPi_ofPi,
      bezierTypeIVLinFamily_one, bezierTypeIVTransFamily_one, bezierTypeIVFixedPt1_isFixedPt]
  · rw [bezierTypeIVIFS_def, Matrix.rotaStrangAffineIFS_apply, Matrix.rotaStrangAffineIFS_apply,
      Matrix.RotaStrangVec.toPi_ofPi, Matrix.RotaStrangVec.toPi_ofPi,
      bezierTypeIVLinFamily_zero, bezierTypeIVTransFamily_zero,
      bezierTypeIVLinFamily_one, bezierTypeIVTransFamily_one, bezierTypeIV_fixedPt_meet]

/-- Compact Type-IV Bézier IFS attractor in `Fin n → ℂ`. -/
noncomputable def bezierTypeIVPiAttractor {n : ℕ} (hn : 1 ≤ n) {t : ℂ}
    (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) : NonemptyCompacts (Fin n → ℂ) := by
  have : Fact (Matrix.IsRotaStrangRadius (bezierTypeIVLinFamily n t)
      (bezierTypeIVContractRadius t)) := ⟨isRotaStrangRadius_bezierTypeIVLinFamily hn ht⟩
  exact (bezierTypeIVAttractor n t (bezierTypeIVContractRadius t)
    (bezierTypeIVContractRadius_lt_one ht)).map
    (Matrix.RotaStrangVec.toPiEquiv (bezierTypeIVLinFamily n t) (bezierTypeIVContractRadius t))
    (Matrix.RotaStrangVec.toPiEquiv _ _).continuous

theorem isCompact_bezierTypeIVPiAttractor {n : ℕ} (hn : 1 ≤ n) {t : ℂ}
    (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    IsCompact (bezierTypeIVPiAttractor hn ht : Set (Fin n → ℂ)) :=
  (bezierTypeIVPiAttractor hn ht).isCompact

/-- Connectedness of `bezierTypeIVPiAttractor` in `Fin n → ℂ`. -/
theorem isConnected_bezierTypeIVPiAttractor {n : ℕ} (hn : 1 ≤ n) {t : ℂ}
    (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    IsConnected (bezierTypeIVPiAttractor hn ht : Set (Fin n → ℂ)) := by
  have : Fact (Matrix.IsRotaStrangRadius (bezierTypeIVLinFamily n t)
      (bezierTypeIVContractRadius t)) := ⟨isRotaStrangRadius_bezierTypeIVLinFamily hn ht⟩
  exact (isConnected_bezierTypeIVAttractor n t (bezierTypeIVContractRadius t)
    (bezierTypeIVContractRadius_lt_one ht)).image _
    (Matrix.RotaStrangVec.toPiEquiv _ _).continuous.continuousOn

/-- Invariance `(⋃ i, f_i(A)) = A` of `bezierTypeIVPiAttractor` under `bezierTypeIVMap n t`. -/
theorem iUnion_image_bezierTypeIVPiAttractor {n : ℕ} (hn : 1 ≤ n) {t : ℂ}
    (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    (⋃ i : Fin 2, bezierTypeIVMap n t i '' (bezierTypeIVPiAttractor hn ht : Set (Fin n → ℂ))) =
      (bezierTypeIVPiAttractor hn ht : Set (Fin n → ℂ)) := by
  have : Fact (Matrix.IsRotaStrangRadius (bezierTypeIVLinFamily n t)
      (bezierTypeIVContractRadius t)) := ⟨isRotaStrangRadius_bezierTypeIVLinFamily hn ht⟩
  let r := bezierTypeIVContractRadius t
  let hr₁ := bezierTypeIVContractRadius_lt_one ht
  let e := Matrix.RotaStrangVec.toPiEquiv (bezierTypeIVLinFamily n t) r
  have hcomm : ∀ i : Fin 2,
      bezierTypeIVMap n t i '' (e '' (bezierTypeIVAttractor n t r hr₁ : Set _)) =
        e '' (bezierTypeIVIFS n t r i '' (bezierTypeIVAttractor n t r hr₁ : Set _)) := fun i ↦ by
    ext x; simp only [mem_image, exists_exists_and_eq_and]
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    rw [bezierTypeIVIFS_def, Matrix.rotaStrangAffineIFS_apply,
      Matrix.RotaStrangVec.toPiEquiv_apply, Matrix.RotaStrangVec.toPi_ofPi,
      Matrix.RotaStrangVec.toPiEquiv_apply, bezierTypeIVMap_def]
  change (⋃ i : Fin 2, bezierTypeIVMap n t i '' (e '' (bezierTypeIVAttractor n t r hr₁ : Set _))) =
    e '' (bezierTypeIVAttractor n t r hr₁ : Set _)
  simp_rw [hcomm]; rw [← image_iUnion]; unfold bezierTypeIVAttractor
  rw [Dynamics.iUnion_image_attractor (isHyperbolicIFS_bezierTypeIVIFS n t r hr₁)]

/-- Uniqueness of `bezierTypeIVPiAttractor`: any nonempty compact invariant set under
`bezierTypeIVMap n t` coincides with `bezierTypeIVPiAttractor hn ht`. -/
theorem eq_bezierTypeIVPiAttractor_of_iUnion_image_eq {n : ℕ} (hn : 1 ≤ n) {t : ℂ}
    (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) {B : NonemptyCompacts (Fin n → ℂ)}
    (hB : (⋃ i : Fin 2, bezierTypeIVMap n t i '' (B : Set (Fin n → ℂ))) =
      (B : Set (Fin n → ℂ))) :
    B = bezierTypeIVPiAttractor hn ht := by
  have : Fact (Matrix.IsRotaStrangRadius (bezierTypeIVLinFamily n t)
      (bezierTypeIVContractRadius t)) := ⟨isRotaStrangRadius_bezierTypeIVLinFamily hn ht⟩
  let r := bezierTypeIVContractRadius t
  let hr₁ := bezierTypeIVContractRadius_lt_one ht
  let hifs := isHyperbolicIFS_bezierTypeIVIFS n t r hr₁
  let e := Matrix.RotaStrangVec.toPiEquiv (bezierTypeIVLinFamily n t) r
  have hstep : ∀ i u, e.symm (bezierTypeIVMap n t i u) = bezierTypeIVIFS n t r i (e.symm u) :=
    fun i u ↦ e.injective <| by
      rw [e.apply_symm_apply, bezierTypeIVIFS_def, Matrix.rotaStrangAffineIFS_apply,
        Matrix.RotaStrangVec.toPiEquiv_apply, Matrix.RotaStrangVec.toPi_ofPi,
        ← Matrix.RotaStrangVec.toPiEquiv_apply, e.apply_symm_apply, bezierTypeIVMap_def]
  have hmap : B.map e.symm e.symm.continuous = hifs.attractor := by
    refine Dynamics.eq_attractor_of_iUnion_image_eq hifs ?_
    simp only [NonemptyCompacts.coe_map]; ext u
    simp only [mem_iUnion, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨i, b, hb, rfl⟩
      refine ⟨bezierTypeIVMap n t i b, ?_, hstep i b⟩
      rw [← hB]; exact mem_iUnion.mpr ⟨i, b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [← hB, mem_iUnion] at hb; obtain ⟨i, a, ha, rfl⟩ := hb
      exact ⟨i, a, ha, (hstep i a).symm⟩
  ext x
  have hiff := congrArg (fun K : NonemptyCompacts _ ↦ e.symm x ∈ (K : Set _)) hmap
  simp only [NonemptyCompacts.coe_map, mem_image, e.symm.injective.eq_iff,
    exists_eq_right] at hiff
  change x ∈ (B : Set (Fin n → ℂ)) ↔ x ∈ (e '' (hifs.attractor : Set _))
  rw [hiff]
  exact ⟨fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩,
    fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩

/-! ### Schaefer–Goldman Type-II Representation -/

/-- Linear `n × n` block `A₀` of `P⁻¹ L(t) P`. -/
noncomputable def schaeferGoldmanLinMat0 {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((schaeferGoldmanMat hn p)⁻¹ * leftSubdivMat n t * schaeferGoldmanMat hn p).submatrix
    Fin.castSucc Fin.castSucc
theorem schaeferGoldmanLinMat0_def {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    schaeferGoldmanLinMat0 hn p t =
      ((schaeferGoldmanMat hn p)⁻¹ * leftSubdivMat n t * schaeferGoldmanMat hn p).submatrix
        Fin.castSucc Fin.castSucc := by unfold schaeferGoldmanLinMat0; rfl

/-- Translation row `b₀` of `P⁻¹ L(t) P`. -/
noncomputable def schaeferGoldmanTrans0 {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    Fin n → ℂ :=
  fun j ↦ ((schaeferGoldmanMat hn p)⁻¹ * leftSubdivMat n t * schaeferGoldmanMat hn p)
    (Fin.last n) (Fin.castSucc j)
theorem schaeferGoldmanTrans0_def {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    schaeferGoldmanTrans0 hn p t =
      fun j ↦ ((schaeferGoldmanMat hn p)⁻¹ * leftSubdivMat n t * schaeferGoldmanMat hn p)
        (Fin.last n) (Fin.castSucc j) := by unfold schaeferGoldmanTrans0; rfl

/-- Linear `n × n` block `A₁` of `P⁻¹ R(t) P`. -/
noncomputable def schaeferGoldmanLinMat1 {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((schaeferGoldmanMat hn p)⁻¹ * rightSubdivMat n t * schaeferGoldmanMat hn p).submatrix
    Fin.castSucc Fin.castSucc
theorem schaeferGoldmanLinMat1_def {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    schaeferGoldmanLinMat1 hn p t =
      ((schaeferGoldmanMat hn p)⁻¹ * rightSubdivMat n t * schaeferGoldmanMat hn p).submatrix
        Fin.castSucc Fin.castSucc := by unfold schaeferGoldmanLinMat1; rfl

/-- Translation row `b₁` of `P⁻¹ R(t) P`. -/
noncomputable def schaeferGoldmanTrans1 {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    Fin n → ℂ :=
  fun j ↦ ((schaeferGoldmanMat hn p)⁻¹ * rightSubdivMat n t * schaeferGoldmanMat hn p)
    (Fin.last n) (Fin.castSucc j)
theorem schaeferGoldmanTrans1_def {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    schaeferGoldmanTrans1 hn p t =
      fun j ↦ ((schaeferGoldmanMat hn p)⁻¹ * rightSubdivMat n t * schaeferGoldmanMat hn p)
        (Fin.last n) (Fin.castSucc j) := by unfold schaeferGoldmanTrans1; rfl

/-- Pair of Schaefer–Goldman Type-II linear matrices `(A₀, A₁)`. -/
noncomputable def schaeferGoldmanLinFamily {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
  ![schaeferGoldmanLinMat0 hn p t, schaeferGoldmanLinMat1 hn p t]
theorem schaeferGoldmanLinFamily_def {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    schaeferGoldmanLinFamily hn p t =
      ![schaeferGoldmanLinMat0 hn p t, schaeferGoldmanLinMat1 hn p t] := by
  unfold schaeferGoldmanLinFamily; rfl

/-- Pair of Schaefer–Goldman Type-II translation vectors `(b₀, b₁)`. -/
noncomputable def schaeferGoldmanTransFamily {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    Fin 2 → Fin n → ℂ :=
  ![schaeferGoldmanTrans0 hn p t, schaeferGoldmanTrans1 hn p t]
theorem schaeferGoldmanTransFamily_def {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) :
    schaeferGoldmanTransFamily hn p t =
      ![schaeferGoldmanTrans0 hn p t, schaeferGoldmanTrans1 hn p t] := by
  unfold schaeferGoldmanTransFamily; rfl

/-- Affine maps `x ↦ A_iᵀ x + b_i` induced on `Fin n → ℂ` by the Schaefer–Goldman Type-II
homogeneous matrices. -/
noncomputable def schaeferGoldmanMap {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ)
    (i : Fin 2) (x : Fin n → ℂ) : Fin n → ℂ :=
  (schaeferGoldmanLinFamily hn p t i)ᵀ *ᵥ x + schaeferGoldmanTransFamily hn p t i
theorem schaeferGoldmanMap_def {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ)
    (i : Fin 2) (x : Fin n → ℂ) :
    schaeferGoldmanMap hn p t i x =
      (schaeferGoldmanLinFamily hn p t i)ᵀ *ᵥ x + schaeferGoldmanTransFamily hn p t i := by
  unfold schaeferGoldmanMap; rfl

private def sgChangeMat {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (schaeferGoldmanMat hn p)ᵀ * (pascalInvMat n)ᵀ

private noncomputable def sgChangeInvMat {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (pascalMat n)ᵀ * ((schaeferGoldmanMat hn p)⁻¹)ᵀ

private lemma sgChangeInvMat_mul_sgChangeMat {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) :
    sgChangeInvMat hn p * sgChangeMat hn p = 1 := by
  have hP_unit : IsUnit (schaeferGoldmanMat hn p).det :=
    (isUnit_det_schaeferGoldmanMat_iff hn p).mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hp))
  calc
    (pascalMat n)ᵀ * ((schaeferGoldmanMat hn p)⁻¹)ᵀ *
        ((schaeferGoldmanMat hn p)ᵀ * (pascalInvMat n)ᵀ)
      = (pascalMat n)ᵀ * (schaeferGoldmanMat hn p * (schaeferGoldmanMat hn p)⁻¹)ᵀ *
          (pascalInvMat n)ᵀ := by simp only [Matrix.mul_assoc, ← Matrix.transpose_mul]
    _ = (pascalInvMat n * pascalMat n)ᵀ := by
          rw [Matrix.mul_nonsing_inv _ hP_unit, Matrix.transpose_one, Matrix.mul_one,
            ← Matrix.transpose_mul]
    _ = 1 := by rw [pascalInvMat_mul_pascalMat, Matrix.transpose_one]

private lemma sgChangeMat_mul_sgChangeInvMat {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) :
    sgChangeMat hn p * sgChangeInvMat hn p = 1 := by
  have hP_unit : IsUnit (schaeferGoldmanMat hn p).det :=
    (isUnit_det_schaeferGoldmanMat_iff hn p).mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hp))
  calc
    (schaeferGoldmanMat hn p)ᵀ * (pascalInvMat n)ᵀ *
        ((pascalMat n)ᵀ * ((schaeferGoldmanMat hn p)⁻¹)ᵀ)
      = (schaeferGoldmanMat hn p)ᵀ * (pascalMat n * pascalInvMat n)ᵀ *
          ((schaeferGoldmanMat hn p)⁻¹)ᵀ := by simp only [Matrix.mul_assoc, ← Matrix.transpose_mul]
    _ = ((schaeferGoldmanMat hn p)⁻¹ * schaeferGoldmanMat hn p)ᵀ := by
          rw [pascalMat_mul_pascalInvMat, Matrix.transpose_one, Matrix.mul_one,
            ← Matrix.transpose_mul]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hP_unit, Matrix.transpose_one]

private lemma sgChangeMat_last_row {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ)
    (j : Fin (n + 1)) :
    sgChangeMat hn p (Fin.last n) j = if j = 0 then 1 else 0 := by
  have hmul : (pascalInvMat (R := ℂ) n * pascalMat n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j 0 =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j 0 := by rw [pascalInvMat_mul_pascalMat]
  simp only [sgChangeMat, Matrix.mul_apply, Matrix.transpose_apply, schaeferGoldmanMat_col_last,
    one_mul]
  simpa [Matrix.mul_apply, Matrix.one_apply] using hmul

private lemma sgChangeMat_mulVec_cons {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ)
    (v : Fin n → ℂ) :
    sgChangeMat hn p *ᵥ Fin.cons 1 v =
      Fin.snoc
        ((sgChangeMat hn p).submatrix Fin.castSucc Fin.succ *ᵥ v +
          fun i' : Fin n ↦ sgChangeMat hn p (Fin.castSucc i') 0) 1 := by
  ext i
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp only [Matrix.mulVec, dotProduct, Fin.snoc_last, sgChangeMat_last_row hn p, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.cons_zero]
  · simp only [Matrix.mulVec, dotProduct, Fin.snoc_castSucc, Pi.add_apply,
      Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

private lemma sgChangeInvMat_mulVec_snoc_zero_apply_zero {n : ℕ} (hn : 1 ≤ n)
    {p : Fin (n + 1) → ℂ} (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) (y : Fin n → ℂ) :
    (sgChangeInvMat hn p *ᵥ Fin.snoc y 0) 0 = 0 := by
  have h1 : (sgChangeMat hn p *ᵥ (sgChangeInvMat hn p *ᵥ Fin.snoc y 0)) (Fin.last n) = 0 := by
    rw [Matrix.mulVec_mulVec, sgChangeMat_mul_sgChangeInvMat hn hp, Matrix.one_mulVec,
      Fin.snoc_last]
  simpa [Matrix.mulVec, dotProduct, sgChangeMat_last_row hn p] using h1

private lemma sgChangeInvMat_mulVec_snoc {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) (x : Fin n → ℂ) :
    sgChangeInvMat hn p *ᵥ Fin.snoc x 1 =
      Fin.cons 1
        ((sgChangeInvMat hn p).submatrix Fin.succ Fin.castSucc *ᵥ
          (x - fun i' : Fin n ↦ sgChangeMat hn p (Fin.castSucc i') 0)) := by
  let c : Fin n → ℂ := fun i' ↦ sgChangeMat hn p (Fin.castSucc i') 0
  have h0 : sgChangeMat hn p *ᵥ Fin.cons 1 (0 : Fin n → ℂ) = Fin.snoc c 1 := by
    simpa [c] using sgChangeMat_mulVec_cons hn p 0
  have hinv0 : sgChangeInvMat hn p *ᵥ Fin.snoc c 1 = Fin.cons 1 (0 : Fin n → ℂ) := by
    rw [← h0, Matrix.mulVec_mulVec, sgChangeInvMat_mul_sgChangeMat hn hp, Matrix.one_mulVec]
  have hdecomp :
      (Fin.snoc x (1 : ℂ) : Fin (n + 1) → ℂ) =
        (Fin.snoc c (1 : ℂ) : Fin (n + 1) → ℂ) + (Fin.snoc (x - c) (0 : ℂ) : Fin (n + 1) → ℂ) := by
    ext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp
  rw [hdecomp, Matrix.mulVec_add, hinv0]
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp [sgChangeInvMat_mulVec_snoc_zero_apply_zero hn hp (x - c)]
  · dsimp only [c]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.submatrix_apply]

/-- Explicit affine homeomorphism on `Fin n → ℂ` conjugating `bezierTypeIVMap` to
`schaeferGoldmanMap`. -/
noncomputable def schaeferGoldmanAffineEquiv {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ)
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) : (Fin n → ℂ) ≃ₜ (Fin n → ℂ) where
  toFun v := (sgChangeMat hn p).submatrix Fin.castSucc Fin.succ *ᵥ v +
    fun i' : Fin n ↦ sgChangeMat hn p (Fin.castSucc i') 0
  invFun x := (sgChangeInvMat hn p).submatrix Fin.succ Fin.castSucc *ᵥ
    (x - fun i' : Fin n ↦ sgChangeMat hn p (Fin.castSucc i') 0)
  left_inv v := by
    have h : sgChangeInvMat hn p *ᵥ (sgChangeMat hn p *ᵥ Fin.cons 1 v) = Fin.cons 1 v := by
      rw [Matrix.mulVec_mulVec, sgChangeInvMat_mul_sgChangeMat hn hp, Matrix.one_mulVec]
    rw [sgChangeMat_mulVec_cons, sgChangeInvMat_mulVec_snoc hn hp] at h
    ext i'; simpa only [Fin.cons_succ] using congrFun h i'.succ
  right_inv x := by
    have h : sgChangeMat hn p *ᵥ (sgChangeInvMat hn p *ᵥ Fin.snoc x 1) = Fin.snoc x 1 := by
      rw [Matrix.mulVec_mulVec, sgChangeMat_mul_sgChangeInvMat hn hp, Matrix.one_mulVec]
    rw [sgChangeInvMat_mulVec_snoc hn hp, sgChangeMat_mulVec_cons] at h
    ext i'; simpa only [Fin.snoc_castSucc] using congrFun h i'.castSucc
  continuous_toFun := by
    refine (continuous_pi fun i ↦ ?_).add continuous_const
    simp only [Matrix.mulVec, dotProduct]; continuity
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]; continuity

@[simp] theorem schaeferGoldmanAffineEquiv_apply {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ)
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) (v : Fin n → ℂ) :
    schaeferGoldmanAffineEquiv hn p hp v =
      ((schaeferGoldmanMat hn p)ᵀ * (pascalInvMat n)ᵀ).submatrix Fin.castSucc Fin.succ *ᵥ v +
        fun i' : Fin n ↦ (((schaeferGoldmanMat hn p)ᵀ * (pascalInvMat n)ᵀ :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.castSucc i') 0) := by
  unfold schaeferGoldmanAffineEquiv sgChangeMat; rfl

@[simp] private lemma schaeferGoldmanAffineEquiv_apply_sgChangeMat {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → ℂ) (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) (v : Fin n → ℂ) :
    schaeferGoldmanAffineEquiv hn p hp v =
      (sgChangeMat hn p).submatrix Fin.castSucc Fin.succ *ᵥ v +
        fun i' : Fin n ↦ sgChangeMat hn p (Fin.castSucc i') 0 := rfl

/-- Intertwining identity between `bezierTypeIVMap` and `schaeferGoldmanMap`. -/
theorem schaeferGoldmanMap_conj_bezierTypeIVMap {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ)
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) (t : ℂ) (i : Fin 2) (v : Fin n → ℂ) :
    schaeferGoldmanMap hn p t i (schaeferGoldmanAffineEquiv hn p hp v) =
      schaeferGoldmanAffineEquiv hn p hp (bezierTypeIVMap n t i v) := by
  have hp_unit : IsUnit (p ⟨n - 1, by omega⟩ - p ⟨n, by omega⟩) :=
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hp)
  have hP_unit : IsUnit (schaeferGoldmanMat hn p).det :=
    (isUnit_det_schaeferGoldmanMat_iff hn p).mpr hp_unit
  have hIV : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (b w : Fin n → ℂ),
      homogBlockIV A b *ᵥ Fin.cons 1 w = Fin.cons 1 (A *ᵥ w + b) := fun A b w ↦ by
    ext r; refine Fin.cases ?_ (fun r' ↦ ?_) r <;>
      simp [homogBlockIV_def, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ac_rfl
  have hII : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (b y : Fin n → ℂ),
      (homogBlockII A b)ᵀ *ᵥ Fin.snoc y 1 = Fin.snoc (Aᵀ *ᵥ y + b) 1 := fun A b y ↦ by
    ext r; refine Fin.lastCases ?_ (fun r' ↦ ?_) r
    · simp [homogBlockII_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    · simp [homogBlockII_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  have hmat : ∀ C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      ((schaeferGoldmanMat hn p)⁻¹ * C * schaeferGoldmanMat hn p)ᵀ * sgChangeMat hn p =
        sgChangeMat hn p * (pascalInvMat n * C * pascalMat n)ᵀ := fun C ↦ by
    let P := schaeferGoldmanMat hn p
    have hpasc : (pascalInvMat (R := ℂ) n)ᵀ * (pascalMat n)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, pascalMat_mul_pascalInvMat, Matrix.transpose_one]
    calc
      (P⁻¹ * C * P)ᵀ * (Pᵀ * (pascalInvMat n)ᵀ)
        = Pᵀ * (Cᵀ * (P * P⁻¹)ᵀ) * (pascalInvMat n)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * (((pascalInvMat n)ᵀ * (pascalMat n)ᵀ) * (Cᵀ * (pascalInvMat n)ᵀ)) := by
            rw [Matrix.mul_nonsing_inv _ hP_unit, Matrix.transpose_one, Matrix.mul_one,
              hpasc, Matrix.one_mul, Matrix.mul_assoc]
      _ = (Pᵀ * (pascalInvMat n)ᵀ) * (pascalInvMat n * C * pascalMat n)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  let lhs : Fin n → ℂ := schaeferGoldmanMap hn p t i (schaeferGoldmanAffineEquiv hn p hp v)
  let rhs : Fin n → ℂ := schaeferGoldmanAffineEquiv hn p hp (bezierTypeIVMap n t i v)
  have hvec : (Fin.snoc lhs (1 : ℂ) : Fin (n + 1) → ℂ) = Fin.snoc rhs (1 : ℂ) := by
    fin_cases i
    · have hconj0 := conj_leftSubdivMat_homogBlockII hn p hp_unit t; dsimp only at hconj0
      dsimp only [lhs, rhs]
      rw [schaeferGoldmanMap_def, schaeferGoldmanLinFamily_def, schaeferGoldmanTransFamily_def]
      change (Fin.snoc ((schaeferGoldmanLinMat0 hn p t)ᵀ *ᵥ schaeferGoldmanAffineEquiv hn p hp v +
        schaeferGoldmanTrans0 hn p t) 1 : Fin (n + 1) → ℂ) = _
      rw [← hII, schaeferGoldmanLinMat0_def, schaeferGoldmanTrans0_def, ← hconj0]
      simp only [schaeferGoldmanAffineEquiv_apply_sgChangeMat]
      rw [← sgChangeMat_mulVec_cons, Matrix.mulVec_mulVec, hmat (leftSubdivMat n t),
        ← Matrix.mulVec_mulVec]
      change sgChangeMat hn p *ᵥ (bezierTypeIVHomogMat0 n t *ᵥ Fin.cons 1 v) = _
      rw [bezierTypeIVHomogMat0_eq_homogBlockIV, hIV, sgChangeMat_mulVec_cons]; rfl
    · have hconj1 := conj_rightSubdivMat_homogBlockII hn p hp_unit t; dsimp only at hconj1
      dsimp only [lhs, rhs]
      rw [schaeferGoldmanMap_def, schaeferGoldmanLinFamily_def, schaeferGoldmanTransFamily_def]
      change (Fin.snoc ((schaeferGoldmanLinMat1 hn p t)ᵀ *ᵥ schaeferGoldmanAffineEquiv hn p hp v +
        schaeferGoldmanTrans1 hn p t) 1 : Fin (n + 1) → ℂ) = _
      rw [← hII, schaeferGoldmanLinMat1_def, schaeferGoldmanTrans1_def, ← hconj1]
      simp only [schaeferGoldmanAffineEquiv_apply_sgChangeMat]
      rw [← sgChangeMat_mulVec_cons, Matrix.mulVec_mulVec, hmat (rightSubdivMat n t),
        ← Matrix.mulVec_mulVec]
      change sgChangeMat hn p *ᵥ (bezierTypeIVHomogMat1 n t *ᵥ Fin.cons 1 v) = _
      rw [bezierTypeIVHomogMat1_eq_homogBlockIV, hIV, sgChangeMat_mulVec_cons]; rfl
  exact funext fun r ↦ by simpa only [Fin.snoc_castSucc] using congrFun hvec r.castSucc

/-- Pair of transposed Schaefer–Goldman linear parts `(A₀ᵀ, A₁ᵀ)` acting on column vectors. -/
noncomputable def schaeferGoldmanTransposeLinFamily {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ)
    (t : ℂ) : Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
  fun i ↦ (schaeferGoldmanLinFamily hn p t i)ᵀ
theorem schaeferGoldmanTransposeLinFamily_def {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ)
    (t : ℂ) :
    schaeferGoldmanTransposeLinFamily hn p t = fun i ↦ (schaeferGoldmanLinFamily hn p t i)ᵀ := by
  unfold schaeferGoldmanTransposeLinFamily; rfl

private noncomputable def sgLinUnit {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) : (Matrix (Fin n) (Fin n) ℂ)ˣ where
  val := (sgChangeMat hn p).submatrix Fin.castSucc Fin.succ
  inv := (sgChangeInvMat hn p).submatrix Fin.succ Fin.castSucc
  val_inv := by
    ext i j
    let c : Fin n → ℂ := fun r ↦ sgChangeMat hn p (Fin.castSucc r) 0
    let e_j : Fin n → ℂ := Pi.single (M := fun _ : Fin n ↦ ℂ) j 1
    have h := congrFun ((schaeferGoldmanAffineEquiv hn p hp).right_inv (e_j + c)) i
    change ((sgChangeMat hn p).submatrix Fin.castSucc Fin.succ *ᵥ
      ((sgChangeInvMat hn p).submatrix Fin.succ Fin.castSucc *ᵥ (e_j + c - c)) + c) i =
      (e_j + c) i at h
    rw [add_sub_cancel_right] at h
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    simpa [e_j, Matrix.mulVec, dotProduct, Pi.single_apply] using add_right_cancel h
  inv_val := by
    ext i j
    let e_j : Fin n → ℂ := Pi.single (M := fun _ : Fin n ↦ ℂ) j 1
    have h1 := congrFun ((schaeferGoldmanAffineEquiv hn p hp).left_inv e_j) i
    change ((sgChangeInvMat hn p).submatrix Fin.succ Fin.castSucc *ᵥ
      ((sgChangeMat hn p).submatrix Fin.castSucc Fin.succ *ᵥ e_j +
        (fun r ↦ sgChangeMat hn p (Fin.castSucc r) 0) -
        (fun r ↦ sgChangeMat hn p (Fin.castSucc r) 0))) i = e_j i at h1
    rw [add_sub_cancel_right] at h1
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    simpa [e_j, Matrix.mulVec, dotProduct, Pi.single_apply] using h1

private lemma sgLinUnit_conj_schaeferGoldmanLin {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) (t : ℂ) (i : Fin 2) :
    (↑((sgLinUnit hn hp)⁻¹) : Matrix (Fin n) (Fin n) ℂ) *
      schaeferGoldmanTransposeLinFamily hn p t i *
      (↑(sgLinUnit hn hp) : Matrix (Fin n) (Fin n) ℂ) =
      bezierTypeIVLinFamily n t i := by
  let U : (Matrix (Fin n) (Fin n) ℂ)ˣ := sgLinUnit hn hp
  have hlin : (↑U : Matrix (Fin n) (Fin n) ℂ) * bezierTypeIVLinFamily n t i =
      schaeferGoldmanTransposeLinFamily hn p t i * (↑U : Matrix (Fin n) (Fin n) ℂ) := by
    ext r c
    let e_c : Fin n → ℂ := Pi.single (M := fun _ : Fin n ↦ ℂ) c 1
    have h0 := congrFun (schaeferGoldmanMap_conj_bezierTypeIVMap hn p hp t i 0) r
    have h1 := congrFun (schaeferGoldmanMap_conj_bezierTypeIVMap hn p hp t i e_c) r
    simp only [schaeferGoldmanAffineEquiv_apply_sgChangeMat] at h0 h1
    rw [schaeferGoldmanMap_def, bezierTypeIVMap_def] at h0 h1
    have hdiff := congrArg₂ (· - ·) h1 h0
    simp only [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_zero, zero_add,
      add_sub_add_right_eq_sub, e_c, Matrix.mulVec_single] at hdiff
    simp only [U, sgLinUnit, Matrix.mul_apply, schaeferGoldmanTransposeLinFamily_def,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      Pi.smul_apply, op_smul_eq_smul, one_smul, Matrix.col_apply, add_sub_cancel_right] at hdiff ⊢
    exact hdiff.symm
  calc
    (↑(U⁻¹) : Matrix (Fin n) (Fin n) ℂ) *
        schaeferGoldmanTransposeLinFamily hn p t i * (↑U : Matrix (Fin n) (Fin n) ℂ)
      = ((↑(U⁻¹) : Matrix (Fin n) (Fin n) ℂ) * (↑U : Matrix (Fin n) (Fin n) ℂ)) *
          bezierTypeIVLinFamily n t i := by simp only [Matrix.mul_assoc, ← hlin]
    _ = bezierTypeIVLinFamily n t i := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- Adapted Rota–Strang contraction radius for `schaeferGoldmanTransposeLinFamily` whenever
`‖t‖ < 1 ∧ ‖1 - t‖ < 1` and $p_{n-1} \ne p_n$. -/
theorem isRotaStrangRadius_schaeferGoldmanTransposeLinFamily {n : ℕ} (hn : 1 ≤ n)
    {p : Fin (n + 1) → ℂ} (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) {t : ℂ}
    (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    Matrix.IsRotaStrangRadius (schaeferGoldmanTransposeLinFamily hn p t)
      (bezierTypeIVContractRadius t) := by
  refine Matrix.isRotaStrangRadius_of_familyJointSpectralRadius_lt _ ?_
  have hconj := Matrix.familyJointSpectralRadius_conj
    (schaeferGoldmanTransposeLinFamily hn p t) (sgLinUnit hn hp)
  have heq : (fun i ↦ (↑((sgLinUnit hn hp)⁻¹) : Matrix (Fin n) (Fin n) ℂ) *
      schaeferGoldmanTransposeLinFamily hn p t i *
      (↑(sgLinUnit hn hp) : Matrix (Fin n) (Fin n) ℂ)) =
      bezierTypeIVLinFamily n t := funext (sgLinUnit_conj_schaeferGoldmanLin hn hp t)
  rw [heq] at hconj
  rw [← hconj, bezierTypeIVLinFamily_def,
    familyJointSpectralRadius_bezierTypeIVLinMat hn ht.1.le ht.2.le,
    coe_bezierTypeIVContractRadius]
  linarith [max_lt ht.1 ht.2]

/-- Schaefer–Goldman affine Bézier IFS on the Rota–Strang normed space. -/
noncomputable def schaeferGoldmanIFS {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ)
    (r : ℝ≥0) :
    Fin 2 → Matrix.RotaStrangVec (schaeferGoldmanTransposeLinFamily hn p t) r →
      Matrix.RotaStrangVec (schaeferGoldmanTransposeLinFamily hn p t) r :=
  Matrix.rotaStrangAffineIFS (schaeferGoldmanTransposeLinFamily hn p t) r
    (schaeferGoldmanTransFamily hn p t)
theorem schaeferGoldmanIFS_def {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ) (r : ℝ≥0) :
    schaeferGoldmanIFS hn p t r =
      Matrix.rotaStrangAffineIFS (schaeferGoldmanTransposeLinFamily hn p t) r
        (schaeferGoldmanTransFamily hn p t) := by unfold schaeferGoldmanIFS; rfl

/-- Hyperbolicity of `schaeferGoldmanIFS` for any Rota–Strang radius `r < 1`. -/
theorem isHyperbolicIFS_schaeferGoldmanIFS {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1) → ℂ) (t : ℂ)
    (r : ℝ≥0) [Fact (Matrix.IsRotaStrangRadius (schaeferGoldmanTransposeLinFamily hn p t) r)]
    (hr₁ : r < 1) :
    Dynamics.IsHyperbolicIFS (schaeferGoldmanIFS hn p t r) := by
  rw [schaeferGoldmanIFS_def]; exact Matrix.isHyperbolicIFS_rotaStrangAffineIFS _ _ hr₁ _

/-- Unique compact attractor of the Schaefer–Goldman Bézier IFS in `Fin n → ℂ`. -/
noncomputable def schaeferGoldmanPiAttractor {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    NonemptyCompacts (Fin n → ℂ) := by
  have : Fact (Matrix.IsRotaStrangRadius (schaeferGoldmanTransposeLinFamily hn p t)
      (bezierTypeIVContractRadius t)) :=
    ⟨isRotaStrangRadius_schaeferGoldmanTransposeLinFamily hn hp ht⟩
  exact ((isHyperbolicIFS_schaeferGoldmanIFS hn p t (bezierTypeIVContractRadius t)
    (bezierTypeIVContractRadius_lt_one ht)).attractor).map
    (Matrix.RotaStrangVec.toPiEquiv (schaeferGoldmanTransposeLinFamily hn p t)
      (bezierTypeIVContractRadius t))
    (Matrix.RotaStrangVec.toPiEquiv _ _).continuous

/-- Invariance `(⋃ i, f_i(A)) = A` of `schaeferGoldmanPiAttractor` under `schaeferGoldmanMap`. -/
theorem iUnion_image_schaeferGoldmanPiAttractor {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    (⋃ i : Fin 2, schaeferGoldmanMap hn p t i ''
        (schaeferGoldmanPiAttractor hn hp ht : Set (Fin n → ℂ))) =
      (schaeferGoldmanPiAttractor hn hp ht : Set (Fin n → ℂ)) := by
  have : Fact (Matrix.IsRotaStrangRadius (schaeferGoldmanTransposeLinFamily hn p t)
      (bezierTypeIVContractRadius t)) :=
    ⟨isRotaStrangRadius_schaeferGoldmanTransposeLinFamily hn hp ht⟩
  let r := bezierTypeIVContractRadius t
  let hr₁ := bezierTypeIVContractRadius_lt_one ht
  let hifs := isHyperbolicIFS_schaeferGoldmanIFS hn p t r hr₁
  let eSG := Matrix.RotaStrangVec.toPiEquiv (schaeferGoldmanTransposeLinFamily hn p t) r
  have hstep : ∀ i u, eSG.symm (schaeferGoldmanMap hn p t i u) =
      schaeferGoldmanIFS hn p t r i (eSG.symm u) := fun i u ↦ eSG.injective <| by
    rw [eSG.apply_symm_apply, schaeferGoldmanIFS_def, Matrix.rotaStrangAffineIFS_apply,
      Matrix.RotaStrangVec.toPiEquiv_apply, Matrix.RotaStrangVec.toPi_ofPi,
      ← Matrix.RotaStrangVec.toPiEquiv_apply, eSG.apply_symm_apply, schaeferGoldmanMap_def]; rfl
  have hcomm : ∀ i : Fin 2,
      schaeferGoldmanMap hn p t i '' (eSG '' (hifs.attractor : Set _)) =
        eSG '' (schaeferGoldmanIFS hn p t r i '' (hifs.attractor : Set _)) := fun i ↦ by
    ext x; simp only [mem_image, exists_exists_and_eq_and]
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    have hs := congrArg eSG (hstep i (eSG y))
    simp only [eSG.apply_symm_apply, eSG.symm_apply_apply] at hs
    rw [hs]
  have hpi : (schaeferGoldmanPiAttractor hn hp ht : Set (Fin n → ℂ)) =
      eSG '' (hifs.attractor : Set _) := by unfold schaeferGoldmanPiAttractor; rfl
  rw [hpi]; simp_rw [hcomm]; rw [← image_iUnion, Dynamics.iUnion_image_attractor hifs]

/-- Uniqueness of `schaeferGoldmanPiAttractor`: any nonempty compact invariant set under
`schaeferGoldmanMap hn p t` coincides with `schaeferGoldmanPiAttractor hn hp ht`. -/
theorem eq_schaeferGoldmanPiAttractor_of_iUnion_image_eq {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1)
    {B : NonemptyCompacts (Fin n → ℂ)}
    (hB : (⋃ i : Fin 2, schaeferGoldmanMap hn p t i '' (B : Set (Fin n → ℂ))) =
      (B : Set (Fin n → ℂ))) :
    B = schaeferGoldmanPiAttractor hn hp ht := by
  have : Fact (Matrix.IsRotaStrangRadius (schaeferGoldmanTransposeLinFamily hn p t)
      (bezierTypeIVContractRadius t)) :=
    ⟨isRotaStrangRadius_schaeferGoldmanTransposeLinFamily hn hp ht⟩
  let r := bezierTypeIVContractRadius t
  let hr₁ := bezierTypeIVContractRadius_lt_one ht
  let hifs := isHyperbolicIFS_schaeferGoldmanIFS hn p t r hr₁
  let eSG := Matrix.RotaStrangVec.toPiEquiv (schaeferGoldmanTransposeLinFamily hn p t) r
  have hstep : ∀ i u, eSG.symm (schaeferGoldmanMap hn p t i u) =
      schaeferGoldmanIFS hn p t r i (eSG.symm u) := fun i u ↦ eSG.injective <| by
    rw [eSG.apply_symm_apply, schaeferGoldmanIFS_def, Matrix.rotaStrangAffineIFS_apply,
      Matrix.RotaStrangVec.toPiEquiv_apply, Matrix.RotaStrangVec.toPi_ofPi,
      ← Matrix.RotaStrangVec.toPiEquiv_apply, eSG.apply_symm_apply, schaeferGoldmanMap_def]; rfl
  have hmap : B.map eSG.symm eSG.symm.continuous = hifs.attractor := by
    refine Dynamics.eq_attractor_of_iUnion_image_eq hifs ?_
    simp only [NonemptyCompacts.coe_map]; ext u
    simp only [mem_iUnion, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨i, b, hb, rfl⟩
      refine ⟨schaeferGoldmanMap hn p t i b, ?_, hstep i b⟩
      rw [← hB]; exact mem_iUnion.mpr ⟨i, b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [← hB, mem_iUnion] at hb; obtain ⟨i, a, ha, rfl⟩ := hb
      exact ⟨i, a, ha, (hstep i a).symm⟩
  ext x
  have hiff := congrArg (fun K : NonemptyCompacts _ ↦ eSG.symm x ∈ (K : Set _)) hmap
  simp only [NonemptyCompacts.coe_map, mem_image, eSG.symm.injective.eq_iff,
    exists_eq_right] at hiff
  change x ∈ (B : Set (Fin n → ℂ)) ↔ x ∈ (eSG '' (hifs.attractor : Set _))
  rw [hiff]
  exact ⟨fun hx ↦ ⟨eSG.symm x, hx, eSG.apply_symm_apply x⟩,
    fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩

/-- Identification of `schaeferGoldmanPiAttractor` as the affine homeomorphic image of
`bezierTypeIVPiAttractor`. -/
theorem schaeferGoldmanPiAttractor_eq_map {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    (schaeferGoldmanPiAttractor hn hp ht : Set (Fin n → ℂ)) =
      schaeferGoldmanAffineEquiv hn p hp ''
        (bezierTypeIVPiAttractor hn ht : Set (Fin n → ℂ)) := by
  let eAff := schaeferGoldmanAffineEquiv hn p hp
  let K2 : NonemptyCompacts (Fin n → ℂ) := (bezierTypeIVPiAttractor hn ht).map eAff eAff.continuous
  have hinv2 : (⋃ i : Fin 2, schaeferGoldmanMap hn p t i '' (K2 : Set (Fin n → ℂ))) =
      (K2 : Set (Fin n → ℂ)) := by
    simp only [K2, NonemptyCompacts.coe_map]; ext x
    simp only [mem_iUnion, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨i, y, hy, rfl⟩
      rw [schaeferGoldmanMap_conj_bezierTypeIVMap]
      refine ⟨bezierTypeIVMap n t i y, ?_, rfl⟩
      rw [← iUnion_image_bezierTypeIVPiAttractor hn ht]; exact mem_iUnion.mpr ⟨i, y, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← iUnion_image_bezierTypeIVPiAttractor hn ht, mem_iUnion] at hz
      obtain ⟨i, y, hy, rfl⟩ := hz
      exact ⟨i, y, hy, schaeferGoldmanMap_conj_bezierTypeIVMap hn p hp t i y⟩
  have hBeq : K2 = schaeferGoldmanPiAttractor hn hp ht :=
    eq_schaeferGoldmanPiAttractor_of_iUnion_image_eq hn hp ht hinv2
  simpa only [K2, NonemptyCompacts.coe_map] using
    congrArg (fun K : NonemptyCompacts (Fin n → ℂ) ↦ (K : Set (Fin n → ℂ))) hBeq.symm

theorem isCompact_schaeferGoldmanPiAttractor {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    IsCompact (schaeferGoldmanPiAttractor hn hp ht : Set (Fin n → ℂ)) :=
  (schaeferGoldmanPiAttractor hn hp ht).isCompact

/-- Connectedness of `schaeferGoldmanPiAttractor` in `Fin n → ℂ`. -/
theorem isConnected_schaeferGoldmanPiAttractor {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℂ}
    (hp : p ⟨n - 1, by omega⟩ ≠ p ⟨n, by omega⟩) {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    IsConnected (schaeferGoldmanPiAttractor hn hp ht : Set (Fin n → ℂ)) := by
  rw [schaeferGoldmanPiAttractor_eq_map hn hp ht]
  exact (isConnected_bezierTypeIVPiAttractor hn ht).image _
    (schaeferGoldmanAffineEquiv hn p hp).continuous.continuousOn

/-! ### Degree-1 Specialization and the Two-Point Complex Bézier IFS -/

/-- Canonical homeomorphism `(Fin 1 → ℂ) ≃ₜ ℂ`. -/
def finOneComplexEquiv : (Fin 1 → ℂ) ≃ₜ ℂ where
  toFun v := v 0
  invFun z := fun _ ↦ z
  left_inv v := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ ↦ continuous_id

/-- Degree-1 specialization: `bezierTypeIVMap 1 t` is conjugate via `finOneComplexEquiv` to
`linearBezierMap t`. -/
theorem linearBezierMap_eq_conj_bezierTypeIVMap (t : ℂ) (i : Fin 2) (z : ℂ) :
    linearBezierMap t i z =
      finOneComplexEquiv (bezierTypeIVMap 1 t i (finOneComplexEquiv.symm z)) := by
  fin_cases i <;>
    simp [finOneComplexEquiv, bezierTypeIVMap_def, bezierUpperTriangEntry_def,
      Matrix.mulVec, dotProduct]

/-- Hyperbolicity of `linearBezierMap t` for `‖t‖ < 1 ∧ ‖1 - t‖ < 1`. -/
theorem isHyperbolicIFS_linearBezierMap {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    Dynamics.IsHyperbolicIFS (linearBezierMap t) := by
  let r : ℝ≥0 := ⟨max ‖t‖ ‖1 - t‖, le_max_of_le_left (norm_nonneg t)⟩
  refine ⟨r, ?_, fun i ↦ ?_⟩
  · change max ‖t‖ ‖1 - t‖ < 1; exact max_lt ht.1 ht.2
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rcases i with ⟨_ | _ | _, hi⟩
    · simp only [Fin.zero_eta, linearBezierMap_zero, Complex.dist_eq]
      change ‖t * x - t * y‖ ≤ max ‖t‖ ‖1 - t‖ * ‖x - y‖
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, linearBezierMap_one, linearBezierMap_one]
      simp only [Complex.dist_eq]
      change ‖((1 - t) * x + t) - ((1 - t) * y + t)‖ ≤ max ‖t‖ ‖1 - t‖ * ‖x - y‖
      rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    · omega

/-- Unique compact attractor $\mathcal{A}(t) \subset \mathbb{C}$ of `linearBezierMap t`. -/
noncomputable def linearBezierAttractor {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    NonemptyCompacts ℂ :=
  (isHyperbolicIFS_linearBezierMap ht).attractor

theorem linearBezierAttractor_eq_map {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    (bezierTypeIVPiAttractor le_rfl ht).map finOneComplexEquiv finOneComplexEquiv.continuous =
      linearBezierAttractor ht :=
  Dynamics.map_homeomorph_attractor_eq finOneComplexEquiv
    (iUnion_image_bezierTypeIVPiAttractor le_rfl ht)
    (linearBezierMap_eq_conj_bezierTypeIVMap t)
    (isHyperbolicIFS_linearBezierMap ht)

/-- Connectedness of the two-point complex Bézier attractor $\mathcal{A}(t) \subset \mathbb{C}$
for `‖t‖ < 1 ∧ ‖1 - t‖ < 1`. -/
theorem isConnected_linearBezierAttractor {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    IsConnected (linearBezierAttractor ht : Set ℂ) := by
  rw [← linearBezierAttractor_eq_map ht, NonemptyCompacts.coe_map]
  exact (isConnected_bezierTypeIVPiAttractor le_rfl ht).image _
    finOneComplexEquiv.continuous.continuousOn

/-- Both endpoints `0` and `1` belong to `linearBezierAttractor ht`. -/
theorem zero_and_one_mem_linearBezierAttractor {t : ℂ} (ht : ‖t‖ < 1 ∧ ‖1 - t‖ < 1) :
    (0 : ℂ) ∈ (linearBezierAttractor ht : Set ℂ) ∧
      (1 : ℂ) ∈ (linearBezierAttractor ht : Set ℂ) :=
  ⟨(isHyperbolicIFS_linearBezierMap ht).fixedPoint_mem_attractor (i := 0) (by simp),
    (isHyperbolicIFS_linearBezierMap ht).fixedPoint_mem_attractor (i := 1)
      (by simp [sub_add_cancel])⟩

/-- Along $t(\beta) = \frac{1}{2} + i\beta$, `‖t‖ < 1 ∧ ‖1 - t‖ < 1` holds for
$|\beta| < \sqrt{3}/2$. -/
theorem norm_halfPlusIBeta_lt_one_of_abs_lt {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    ‖halfPlusIBeta β‖ < 1 ∧ ‖1 - halfPlusIBeta β‖ < 1 := by
  have hβsq : β ^ 2 < 3 / 4 := by
    have hsq : β ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
      rw [sq_lt_sq, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)]; exact hβ
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq; linarith
  have h1 : ‖halfPlusIBeta β‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, show halfPlusIBeta β = ((1 / 2 : ℝ) : ℂ) +
      (β : ℂ) * Complex.I by simp [halfPlusIBeta_def, mul_comm], Complex.normSq_add_mul_I]
    linarith
  have h2 : ‖1 - halfPlusIBeta β‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq, show 1 - halfPlusIBeta β = ((1 / 2 : ℝ) : ℂ) +
      ((-β : ℝ) : ℂ) * Complex.I by simp only [halfPlusIBeta_def]; push_cast; ring,
      Complex.normSq_add_mul_I]
    linarith
  exact ⟨by nlinarith [norm_nonneg (halfPlusIBeta β)],
    by nlinarith [norm_nonneg (1 - halfPlusIBeta β)]⟩

/-- Connectedness of the two-point complex Bézier attractor $\mathcal{A}(\beta)$ for
$t = \frac{1}{2} + i\beta$ with $|\beta| < \sqrt{3} / 2$. -/
theorem isConnected_linearBezierAttractor_halfPlusIBeta {β : ℝ} (hβ : |β| < Real.sqrt 3 / 2) :
    IsConnected (linearBezierAttractor (norm_halfPlusIBeta_lt_one_of_abs_lt hβ) : Set ℂ) :=
  isConnected_linearBezierAttractor (norm_halfPlusIBeta_lt_one_of_abs_lt hβ)

end Papers.arxiv_2401_16178
