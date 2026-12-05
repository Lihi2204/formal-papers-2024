module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19639.SubdividedDecomposition

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kac–Ward Operators, Subdivision Arm Decomposition, and Face Triangle Geometry

This module formalizes the Kac–Ward operator setup, arm-dart bijection, degree-2 subdivision
block norm preservation, and face triangle angle identities used in Section 2.3 of
`arXiv:2409.19639` (*Zeros of Planar Ising Models via Flat SU(2) Connections* by Marcin Lis)
under standard Lean axioms:

1. **Kac–Ward operators**: `subdividedLambda`, `subdividedFlipJ`, `subdividedLambdaTilde`
   (`\tilde{\Lambda} = J \Lambda`), and `mem_ker_one_sub_subdividedLambda_iff`.
2. **Arm-dart bijection & degree-2 blocks**: `armDartEquiv`, unimodular `armStepFactor`,
   forward propagation `subdividedLambda_mulVec_armDart_castSucc`, and exact norm preservation
   `subdividedLambdaTilde_inr_norm_sq` and `sum_norm_sq_subdividedLambdaTilde_inr`.
3. **Face triangle geometry**: cyclic dual darts `faceDualDart`, spoke darts `faceSpokeDart`,
   beta-angle ratio `face_exp_beta_ratio`, interior angle sum `face_oppositeFaceAngle_sum_eq_pi`,
   half-angle tangent identity `sum_tan_half_oppositeFaceAngle_mul_eq_one`, Law of Sines
   `face_law_of_sines`, and spoke turning angles `turningAngle_faceSpokeDart_rotate`.

## Source correspondence

* `3d.tex`, lines 339–389: `\tilde{\Lambda} = J \Lambda`,
  degree-2 subdivision blocks, and planar triangle geometry around faces `u \in U`.
-/

public section

universe u w

namespace Papers.arxiv_2409_19639

open Matrix Real SimpleGraph
open scoped ComplexConjugate

/-! ### 1. Kac–Ward operators `Λ`, `J`, and `Λ̃ = J Λ` -/

section KacWardBlocks

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

/-- The Kac–Ward transition matrix `Λ` of `dualSubGraph Φ k` for a subdivided planar
decomposition. -/
noncomputable def subdividedLambda [DecidableEq Φ.Face]
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k) :
    Matrix (dualSubGraph Φ k).Dart (dualSubGraph Φ k).Dart ℂ :=
  (dualSubGraph Φ k).kacWardMatrix decomp.vertexPos (dualSubGraphDirWeight Φ htri ho hsd x n k)

theorem subdividedLambda_def [DecidableEq Φ.Face]
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k) :
    subdividedLambda decomp =
      (dualSubGraph Φ k).kacWardMatrix decomp.vertexPos
        (dualSubGraphDirWeight Φ htri ho hsd x n k) := by rfl

@[simp, grind =]
theorem subdividedLambda_apply [DecidableEq Φ.Face]
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (d₁ d₂ : (dualSubGraph Φ k).Dart) :
    subdividedLambda decomp d₁ d₂ =
      if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then
        dualSubGraphDirWeight Φ htri ho hsd x n k d₁.symm *
          dualSubGraphDirWeight Φ htri ho hsd x n k d₂ *
          Complex.exp (Complex.I / 2 * turningAngle decomp.vertexPos d₁ d₂)
      else 0 := by
  rw [subdividedLambda_def, kacWardMatrix_apply]

/-- The dart-reversal involution matrix `J` on `(dualSubGraph Φ k).Dart`. -/
def subdividedFlipJ (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) [DecidableEq Φ.Face] :
    Matrix (dualSubGraph Φ k).Dart (dualSubGraph Φ k).Dart ℂ :=
  (dualSubGraph Φ k).kacWardReversal ℂ

theorem subdividedFlipJ_def (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) [DecidableEq Φ.Face] :
    subdividedFlipJ Φ k = (dualSubGraph Φ k).kacWardReversal ℂ := by rfl

@[simp, grind =]
theorem subdividedFlipJ_apply (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) [DecidableEq Φ.Face]
    (d₁ d₂ : (dualSubGraph Φ k).Dart) :
    subdividedFlipJ Φ k d₁ d₂ = if d₂ = d₁.symm then 1 else 0 := by
  rw [subdividedFlipJ_def, kacWardReversal_apply]

theorem subdividedFlipJ_mul_self (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] :
    subdividedFlipJ Φ k * subdividedFlipJ Φ k = 1 := by
  rw [subdividedFlipJ_def]
  exact kacWardReversal_mul_self (dualSubGraph Φ k)

@[simp, grind =]
theorem subdividedFlipJ_mulVec_apply (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (φ : (dualSubGraph Φ k).Dart → ℂ) (d : (dualSubGraph Φ k).Dart) :
    (subdividedFlipJ Φ k *ᵥ φ) d = φ d.symm := by
  simp [Matrix.mulVec, dotProduct]

/-- The Hermitian block-diagonal matrix `Λ̃ = J * Λ`. -/
noncomputable def subdividedLambdaTilde
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] :
    Matrix (dualSubGraph Φ k).Dart (dualSubGraph Φ k).Dart ℂ :=
  subdividedFlipJ Φ k * subdividedLambda decomp

theorem subdividedLambdaTilde_def
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] :
    subdividedLambdaTilde decomp = subdividedFlipJ Φ k * subdividedLambda decomp := by rfl

@[simp, grind =]
theorem subdividedLambdaTilde_apply
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (d₁ d₂ : (dualSubGraph Φ k).Dart) :
    subdividedLambdaTilde decomp d₁ d₂ =
      if d₁.fst = d₂.fst ∧ d₁ ≠ d₂ then
        dualSubGraphDirWeight Φ htri ho hsd x n k d₁ *
          dualSubGraphDirWeight Φ htri ho hsd x n k d₂ *
          Complex.exp (Complex.I / 2 * turningAngle decomp.vertexPos d₁.symm d₂)
      else 0 := by
  rw [subdividedLambdaTilde_def, subdividedFlipJ_def, subdividedLambda_def]
  exact kacWardReversal_mul_kacWardMatrix_apply (dualSubGraph Φ k) decomp.vertexPos
    (dualSubGraphDirWeight Φ htri ho hsd x n k) d₁ d₂

theorem subdividedLambdaTilde_eq_zero_of_fst_ne
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    {d₁ d₂ : (dualSubGraph Φ k).Dart} (h : d₁.fst ≠ d₂.fst) :
    subdividedLambdaTilde decomp d₁ d₂ = 0 := by
  rw [subdividedLambdaTilde_apply, ite_eq_right_iff.mpr fun hc ↦ (h hc.1).elim]

theorem subdividedLambdaTilde_mulVec_apply
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (φ : (dualSubGraph Φ k).Dart → ℂ) (d : (dualSubGraph Φ k).Dart) :
    (subdividedLambdaTilde decomp *ᵥ φ) d = (subdividedLambda decomp *ᵥ φ) d.symm := by
  rw [subdividedLambdaTilde_def, ← Matrix.mulVec_mulVec, subdividedFlipJ_mulVec_apply]

/-- Fixed vectors of `Λ` are equivalently solutions of `Λ̃ *ᵥ φ = J *ᵥ φ`. -/
theorem mem_ker_one_sub_subdividedLambda_iff
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (φ : (dualSubGraph Φ k).Dart → ℂ) :
    (1 - subdividedLambda decomp) *ᵥ φ = 0 ↔
      subdividedLambdaTilde decomp *ᵥ φ = subdividedFlipJ Φ k *ᵥ φ := by
  constructor
  · intro h
    have hfix : subdividedLambda decomp *ᵥ φ = φ :=
      (sub_eq_zero.mp (by rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at h)).symm
    rw [subdividedLambdaTilde_def, ← Matrix.mulVec_mulVec, hfix]
  · intro h
    have hmul := congrArg (subdividedFlipJ Φ k *ᵥ ·) h
    rw [subdividedLambdaTilde_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      subdividedFlipJ_mul_self, one_mul, Matrix.mulVec_mulVec, subdividedFlipJ_mul_self,
      Matrix.one_mulVec] at hmul
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hmul, sub_self]

theorem subdividedLambdaTilde_mulVec_eq_subdividedFlipJ_of_mem_ker
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    {φ : (dualSubGraph Φ k).Dart → ℂ} (hφ : (1 - subdividedLambda decomp) *ᵥ φ = 0) :
    subdividedLambdaTilde decomp *ᵥ φ = subdividedFlipJ Φ k *ᵥ φ :=
  (mem_ker_one_sub_subdividedLambda_iff decomp φ).mp hφ

/-! ### 2. Arm-dart bijection and degree-2 subdivision block norm preservation -/

private theorem armDart_fst (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) :
    (SubdividedPlanarDecomposition.armDart (k := k) e j).fst =
      SubdividedPlanarDecomposition.armVertex (k := k) e j.castSucc := by
  rw [SubdividedPlanarDecomposition.armDart_def]

private theorem armDart_snd (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) :
    (SubdividedPlanarDecomposition.armDart (k := k) e j).snd =
      SubdividedPlanarDecomposition.armVertex (k := k) e j.succ := by
  rw [SubdividedPlanarDecomposition.armDart_def]

private theorem armVertex_eq_inl_zero (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)} (h : r.1 = 0) :
    SubdividedPlanarDecomposition.armVertex (k := k) e r = Sum.inl e.fst := by
  rw [SubdividedPlanarDecomposition.armVertex_def, dite_eq_left h]

private theorem armVertex_eq_inr_left (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)}
    (h0 : r.1 ≠ 0) (h1 : r.1 ≤ k + 1) :
    SubdividedPlanarDecomposition.armVertex (k := k) e r = Sum.inr (e, ⟨r.1 - 1, by omega⟩) := by
  rw [SubdividedPlanarDecomposition.armVertex_def, dite_eq_right h0, dite_eq_left h1]

private theorem armVertex_eq_inr_right (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)}
    (h1 : ¬ r.1 ≤ k + 1) (h2 : r.1 ≤ 2 * k + 2) :
    SubdividedPlanarDecomposition.armVertex (k := k) e r =
      Sum.inr (e.symm, ⟨2 * k + 2 - r.1, by omega⟩) := by
  rw [SubdividedPlanarDecomposition.armVertex_def, dite_eq_right (by omega), dite_eq_right h1,
    dite_eq_left h2]

private theorem armVertex_eq_inl_last (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)}
    (h2 : ¬ r.1 ≤ 2 * k + 2) :
    SubdividedPlanarDecomposition.armVertex (k := k) e r = Sum.inl e.snd := by
  rw [SubdividedPlanarDecomposition.armVertex_def, dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right h2]

private def armDartInv (d : (dualSubGraph Φ k).Dart) : Φ.dualGraph.Dart × Fin (2 * k + 3) :=
  match d with
  | ⟨(Sum.inl u, Sum.inl v), hadj⟩ => ((dualSubGraph_adj_inl_inl Φ k u v).mp hadj).elim
  | ⟨(Sum.inl _, Sum.inr (e, _)), _⟩ => (e, 0)
  | ⟨(Sum.inr (e, _), Sum.inl _), _⟩ => (e.symm, Fin.last (2 * k + 2))
  | ⟨(Sum.inr (e₁, i₁), Sum.inr (e₂, i₂)), _⟩ =>
      if i₁.1 + 1 = i₂.1 then (e₁, ⟨i₁.1 + 1, by omega⟩)
      else if i₂.1 + 1 = i₁.1 then (e₁.symm, ⟨2 * k + 2 - i₁.1, by omega⟩)
      else (e₁, ⟨k + 1, by omega⟩)

private theorem armDart_armDartInv (d : (dualSubGraph Φ k).Dart) :
    SubdividedPlanarDecomposition.armDart (k := k) (armDartInv d).1 (armDartInv d).2 = d := by
  rcases d with ⟨⟨a, b⟩, hadj⟩
  rcases a with u | ⟨e₁, i₁⟩ <;> rcases b with v | ⟨e₂, i₂⟩
  · exact ((dualSubGraph_adj_inl_inl Φ k u v).mp hadj).elim
  · obtain ⟨rfl, hi0⟩ := (dualSubGraph_adj_inl_inr Φ k u e₂ i₂).mp hadj
    have hi : i₂ = 0 := Fin.ext hi0; subst hi
    exact SubdividedPlanarDecomposition.armDart_zero e₂
  · obtain ⟨rfl, hi0⟩ := (dualSubGraph_adj_inr_inl Φ k e₁ i₁ v).mp hadj
    have hi : i₁ = 0 := Fin.ext hi0; subst hi
    dsimp only [armDartInv]
    rw [SubdividedPlanarDecomposition.armDart_last]
    apply Dart.ext; simp
  · rcases (dualSubGraph_adj_inr_inr Φ k e₁ i₁ e₂ i₂).mp hadj with ⟨rfl, h1 | h2⟩ | ⟨h1, h2, rfl⟩
    · simp only [armDartInv, h1, ↓reduceIte]
      apply Dart.ext; refine Prod.ext ?_ ?_
      · rw [armDart_fst, armVertex_eq_inr_left e₁
          (r := (⟨i₂.1, by omega⟩ : Fin (2 * k + 3)).castSucc) (by dsimp; omega) (by dsimp; omega)]
        exact congrArg (fun j ↦ Sum.inr (e₁, j)) (Fin.ext (by dsimp; omega))
      · rw [armDart_snd, armVertex_eq_inr_left e₁
          (r := (⟨i₂.1, by omega⟩ : Fin (2 * k + 3)).succ) (by simp) (by dsimp; omega)]
        exact congrArg (fun j ↦ Sum.inr (e₁, j)) (Fin.ext (by simp))
    · have hne : ¬ (i₁.1 + 1 = i₂.1) := by omega
      simp only [armDartInv, hne, h2, ↓reduceIte]
      apply Dart.ext; refine Prod.ext ?_ ?_
      · rw [armDart_fst, armVertex_eq_inr_right e₁.symm
          (r := (⟨2 * k + 2 - i₁.1, by omega⟩ : Fin (2 * k + 3)).castSucc)
          (by simp; omega) (by simp)]
        exact congrArg Sum.inr (Prod.ext (Dart.symm_symm e₁) (Fin.ext (by simp; omega)))
      · rw [armDart_snd, armVertex_eq_inr_right e₁.symm
          (r := (⟨2 * k + 2 - i₁.1, by omega⟩ : Fin (2 * k + 3)).succ)
          (by simp; omega) (by simp; omega)]
        exact congrArg Sum.inr (Prod.ext (Dart.symm_symm e₁) (Fin.ext (by simp; omega)))
    · have hne1 : ¬ (i₁.1 + 1 = i₂.1) := by omega
      have hne2 : ¬ (i₂.1 + 1 = i₁.1) := by omega
      simp only [armDartInv, hne1, hne2, ↓reduceIte]
      apply Dart.ext; refine Prod.ext ?_ ?_
      · rw [armDart_fst, armVertex_eq_inr_left e₁
          (r := (⟨k + 1, by omega⟩ : Fin (2 * k + 3)).castSucc) (by simp) (by simp)]
        exact congrArg (fun j ↦ Sum.inr (e₁, j)) (Fin.ext (by simp [h1]))
      · rw [armDart_snd, armVertex_eq_inr_right e₁
          (r := (⟨k + 1, by omega⟩ : Fin (2 * k + 3)).succ) (by simp) (by simp; omega)]
        exact congrArg (fun j ↦ Sum.inr (e₁.symm, j)) (Fin.ext (by simp [h2]; omega))

private theorem armDartInv_armDart (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) :
    armDartInv (SubdividedPlanarDecomposition.armDart (k := k) e j) = (e, j) := by
  have hj := j.isLt
  have hmk : ∀ (a b : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1)))
      (hadj : (dualSubGraph Φ k).Adj a b),
      SubdividedPlanarDecomposition.armVertex (k := k) e j.castSucc = a →
      SubdividedPlanarDecomposition.armVertex (k := k) e j.succ = b →
      SubdividedPlanarDecomposition.armDart (k := k) e j = ⟨(a, b), hadj⟩ := fun a b hadj ha hb ↦
    Dart.ext _ _ (Prod.ext ((armDart_fst e j).trans ha) ((armDart_snd e j).trans hb))
  by_cases h0 : j.1 = 0
  · have hj0 : j = 0 := Fin.ext h0; subst hj0
    rw [SubdividedPlanarDecomposition.armDart_zero]; rfl
  · by_cases h1 : j.1 ≤ k
    · have ha := armVertex_eq_inr_left e (r := j.castSucc) (by simp [h0]) (by simp; omega)
      have hb := armVertex_eq_inr_left e (r := j.succ) (by simp) (by simp; omega)
      have hadj : (dualSubGraph Φ k).Adj (Sum.inr (e, ⟨j.castSucc.1 - 1, by simp; omega⟩))
          (Sum.inr (e, ⟨j.succ.1 - 1, by simp; omega⟩)) :=
        (dualSubGraph_adj_inr_inr Φ k _ _ _ _).mpr (Or.inl ⟨rfl, Or.inl (by simp; omega)⟩)
      rw [hmk _ _ hadj ha hb]; dsimp only [armDartInv]; split_ifs with hc
      · exact Prod.ext rfl (Fin.ext (by simp; omega))
      · exfalso; simp at hc; omega
      · exfalso; simp at hc; omega
    · by_cases hk : j.1 = k + 1
      · have ha := armVertex_eq_inr_left e (r := j.castSucc) (by simp [hk]) (by simp [hk])
        have hb := armVertex_eq_inr_right e (r := j.succ) (by simp [hk]) (by simp [hk]; omega)
        have hadj : (dualSubGraph Φ k).Adj (Sum.inr (e, ⟨j.castSucc.1 - 1, by simp [hk]⟩))
            (Sum.inr (e.symm, ⟨2 * k + 2 - j.succ.1, by simp [hk]; omega⟩)) :=
          (dualSubGraph_adj_inr_inr Φ k _ _ _ _).mpr
            (Or.inr ⟨by simp [hk], by simp [hk]; omega, rfl⟩)
        rw [hmk _ _ hadj ha hb]; dsimp only [armDartInv]; split_ifs with hc1 hc2
        · exfalso; simp [hk] at hc1; omega
        · exfalso; simp [hk] at hc2; omega
        · exact Prod.ext rfl (Fin.ext (by simp [hk]))
      · by_cases h2 : j.1 ≤ 2 * k + 1
        · have ha := armVertex_eq_inr_right e (r := j.castSucc) (by simp; omega) (by simp; omega)
          have hb := armVertex_eq_inr_right e (r := j.succ) (by simp; omega) (by simp; omega)
          have hadj : (dualSubGraph Φ k).Adj
              (Sum.inr (e.symm, ⟨2 * k + 2 - j.castSucc.1, by simp; omega⟩))
              (Sum.inr (e.symm, ⟨2 * k + 2 - j.succ.1, by simp; omega⟩)) :=
            (dualSubGraph_adj_inr_inr Φ k _ _ _ _).mpr (Or.inl ⟨rfl, Or.inr (by simp; omega)⟩)
          rw [hmk _ _ hadj ha hb]; dsimp only [armDartInv]; split_ifs with hc1 hc2
          · exfalso; simp at hc1; omega
          · exact Prod.ext (Dart.symm_symm e) (Fin.ext (by simp; omega))
          · exfalso; simp at hc2; omega
        · have hlast : j = Fin.last (2 * k + 2) := Fin.ext (by simp; omega)
          subst hlast
          rw [SubdividedPlanarDecomposition.armDart_last]
          exact Prod.ext (Dart.symm_symm e) rfl

/-- Bijection between `Φ.dualGraph.Dart × Fin (2 * k + 3)` and all darts of `dualSubGraph Φ k`. -/
def armDartEquiv (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) :
    Φ.dualGraph.Dart × Fin (2 * k + 3) ≃ (dualSubGraph Φ k).Dart where
  toFun p := SubdividedPlanarDecomposition.armDart (k := k) p.1 p.2
  invFun := armDartInv
  left_inv p := armDartInv_armDart p.1 p.2
  right_inv := armDart_armDartInv

@[simp, grind =]
theorem armDartEquiv_apply (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    (p : Φ.dualGraph.Dart × Fin (2 * k + 3)) :
    armDartEquiv Φ k p = SubdividedPlanarDecomposition.armDart (k := k) p.1 p.2 := by rfl

@[simp, grind =]
theorem armDartEquiv_symm_armDart (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) :
    (armDartEquiv Φ k).symm (SubdividedPlanarDecomposition.armDart (k := k) e j) = (e, j) :=
  (armDartEquiv Φ k).left_inv (e, j)

/-- Unimodular single-step Kac–Ward factor along the `j`-th transition of the subdivided arm of
`e`. -/
noncomputable def armStepFactor
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2)) : ℂ :=
  dualSubGraphDirWeight Φ htri ho hsd x n k
      (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm *
    dualSubGraphDirWeight Φ htri ho hsd x n k
      (SubdividedPlanarDecomposition.armDart (k := k) e j.succ) *
    Complex.exp (Complex.I / 2 *
      turningAngle decomp.vertexPos
        (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc)
        (SubdividedPlanarDecomposition.armDart (k := k) e j.succ))

theorem armStepFactor_def
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2)) :
    armStepFactor decomp e j =
      dualSubGraphDirWeight Φ htri ho hsd x n k
          (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm *
        dualSubGraphDirWeight Φ htri ho hsd x n k
          (SubdividedPlanarDecomposition.armDart (k := k) e j.succ) *
        Complex.exp (Complex.I / 2 *
          turningAngle decomp.vertexPos
            (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc)
            (SubdividedPlanarDecomposition.armDart (k := k) e j.succ)) := by rfl

private theorem norm_dualSubGraphDirWeight_of_fst_inr (d : (dualSubGraph Φ k).Dart)
    (h : ∃ v, d.fst = Sum.inr v) :
    ‖dualSubGraphDirWeight Φ htri ho hsd x n k d‖ = 1 := by
  rcases d with ⟨⟨a, b⟩, hadj⟩
  rcases h with ⟨⟨e₁, i₁⟩, rfl⟩
  rcases b with u | ⟨e₂, i₂⟩
  · rw [dualSubGraphDirWeight_inr_inl, norm_one]
  · rw [dualSubGraphDirWeight_inr_inr]
    split_ifs
    · exact norm_one
    · have hexp : Complex.I *
          (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e₁ : ℂ) / 4 =
          ((dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e₁ / 4 : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]

private theorem armDart_succ_fst_isRight (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2)) :
    ∃ v, (SubdividedPlanarDecomposition.armDart (k := k) e j.succ).fst = Sum.inr v := by
  rw [armDart_fst]
  have hj := j.isLt
  by_cases h1 : j.1 + 1 ≤ k + 1
  · exact ⟨_, armVertex_eq_inr_left e (by simp) (by simp; omega)⟩
  · exact ⟨_, armVertex_eq_inr_right e (by simp; omega) (by simp; omega)⟩

private theorem armDart_castSucc_symm_fst_isRight (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2)) :
    ∃ v, (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm.fst = Sum.inr v := by
  have h : (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm.fst =
      (SubdividedPlanarDecomposition.armDart (k := k) e j.succ).fst := by
    change (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).snd = _
    rw [armDart_snd, armDart_fst]
    exact congrArg (SubdividedPlanarDecomposition.armVertex (k := k) e) (Fin.ext rfl)
  rw [h]; exact armDart_succ_fst_isRight e j

theorem norm_armStepFactor
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2)) :
    ‖armStepFactor decomp e j‖ = 1 := by
  rw [armStepFactor_def, norm_mul, norm_mul,
    norm_dualSubGraphDirWeight_of_fst_inr _ (armDart_castSucc_symm_fst_isRight e j),
    norm_dualSubGraphDirWeight_of_fst_inr _ (armDart_succ_fst_isRight e j), one_mul, one_mul]
  have hexp : Complex.I / 2 *
      (turningAngle decomp.vertexPos
        (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc)
        (SubdividedPlanarDecomposition.armDart (k := k) e j.succ) : ℂ) =
      ((turningAngle decomp.vertexPos
        (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc)
        (SubdividedPlanarDecomposition.armDart (k := k) e j.succ) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private theorem armDart_castSucc_nonbacktrack (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2)) :
    (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).snd =
        (SubdividedPlanarDecomposition.armDart (k := k) e j.succ).fst ∧
      (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).fst ≠
        (SubdividedPlanarDecomposition.armDart (k := k) e j.succ).snd := by
  refine ⟨?_, ?_⟩
  · rw [armDart_snd, armDart_fst]
    exact congrArg (SubdividedPlanarDecomposition.armVertex (k := k) e) (Fin.ext rfl)
  · intro h
    have h1 : (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm.fst =
        (SubdividedPlanarDecomposition.armDart (k := k) e j.succ).fst := by
      change (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).snd = _
      rw [armDart_snd, armDart_fst]
      exact congrArg (SubdividedPlanarDecomposition.armVertex (k := k) e) (Fin.ext rfl)
    have hd : (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm =
        SubdividedPlanarDecomposition.armDart (k := k) e j.succ :=
      Dart.ext _ _ (Prod.ext h1 h)
    have hsym : armDartEquiv Φ k (e.symm, j.castSucc.rev) = armDartEquiv Φ k (e, j.succ) := by
      simp only [armDartEquiv_apply]
      rw [SubdividedPlanarDecomposition.armDart_symm, Fin.rev_rev]; exact hd
    exact e.symm_ne (congrArg Prod.fst ((armDartEquiv Φ k).injective hsym))

private theorem unique_next_dart_at_armDart_castSucc (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2))
    (d : (dualSubGraph Φ k).Dart)
    (hmid : (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).snd = d.fst)
    (hnb : (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).fst ≠ d.snd) :
    d = SubdividedPlanarDecomposition.armDart (k := k) e j.succ := by
  have hsym_ne : d ≠ (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm :=
    fun heq ↦ hnb (by rw [heq]; rfl)
  obtain ⟨⟨e', i'⟩, hv⟩ := armDart_succ_fst_isRight e j
  have hnb0 := armDart_castSucc_nonbacktrack e j
  have hne12 : (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm ≠
      SubdividedPlanarDecomposition.armDart (k := k) e j.succ :=
    fun heq ↦ hnb0.2 (by rw [← heq]; rfl)
  have hmem : ∀ d₀ : (dualSubGraph Φ k).Dart, d₀.fst = Sum.inr (e', i') →
      d₀.snd = (if h0 : i'.1 = 0 then Sum.inl e'.fst
        else Sum.inr (e', ⟨i'.1 - 1, by omega⟩)) ∨
      d₀.snd = (if hk : i'.1 = k then Sum.inr (e'.symm, Fin.last k)
        else Sum.inr (e', ⟨i'.1 + 1, by omega⟩)) := by
    intro ⟨⟨a, b⟩, hadj⟩ hf0
    dsimp only at hf0; subst hf0
    rcases b with u | ⟨e₀, i₀⟩
    · obtain ⟨rfl, hi0⟩ := (dualSubGraph_adj_inr_inl Φ k e' i' u).mp hadj
      left; rw [dite_eq_left hi0]
    · rcases (dualSubGraph_adj_inr_inr Φ k e' i' e₀ i₀).mp hadj with
        ⟨rfl, hinc | hdec⟩ | ⟨hk1, hk2, rfl⟩
      · right; have hlt := i₀.isLt
        rw [dite_eq_right (by omega)]
        exact congrArg (fun m ↦ Sum.inr (e', m)) (Fin.ext (by simp; omega))
      · left; rw [dite_eq_right (by omega)]
        exact congrArg (fun m ↦ Sum.inr (e', m)) (Fin.ext (by simp; omega))
      · right; rw [dite_eq_left hk1]
        exact congrArg (fun m ↦ Sum.inr (e'.symm, m)) (Fin.ext (by simp [hk2]))
  have hf1 : (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm.fst =
      Sum.inr (e', i') := by
    change (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).snd = _
    rw [hnb0.1, hv]
  have hf3 : d.fst = Sum.inr (e', i') := by rw [← hmid, hnb0.1, hv]
  rcases hmem _ hf1 with h₁ | h₁ <;> rcases hmem _ hv with h₂ | h₂ <;>
    rcases hmem _ hf3 with h₃ | h₃
  · exact absurd (Dart.ext _ _ (Prod.ext (hf1.trans hv.symm) (h₁.trans h₂.symm))) hne12
  · exact absurd (Dart.ext _ _ (Prod.ext (hf1.trans hv.symm) (h₁.trans h₂.symm))) hne12
  · exact absurd (Dart.ext _ _ (Prod.ext (hf3.trans hf1.symm) (h₃.trans h₁.symm))) hsym_ne
  · exact Dart.ext _ _ (Prod.ext (hf3.trans hv.symm) (h₃.trans h₂.symm))
  · exact Dart.ext _ _ (Prod.ext (hf3.trans hv.symm) (h₃.trans h₂.symm))
  · exact absurd (Dart.ext _ _ (Prod.ext (hf3.trans hf1.symm) (h₃.trans h₁.symm))) hsym_ne
  · exact absurd (Dart.ext _ _ (Prod.ext (hf1.trans hv.symm) (h₁.trans h₂.symm))) hne12
  · exact absurd (Dart.ext _ _ (Prod.ext (hf1.trans hv.symm) (h₁.trans h₂.symm))) hne12

/-- Applying `Λ` along a non-terminal arm dart shifts forward by `armStepFactor`. -/
theorem subdividedLambda_mulVec_armDart_castSucc
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (φ : (dualSubGraph Φ k).Dart → ℂ) (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2)) :
    (subdividedLambda decomp *ᵥ φ)
        (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc) =
      armStepFactor decomp e j *
        φ (SubdividedPlanarDecomposition.armDart (k := k) e j.succ) := by
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (SubdividedPlanarDecomposition.armDart (k := k) e j.succ)]
  · rw [subdividedLambda_apply, ite_eq_left_iff.mpr fun h ↦
      (h (armDart_castSucc_nonbacktrack e j)).elim, armStepFactor_def]
  · intro d _ hne
    rw [subdividedLambda_apply, ite_eq_right_iff.mpr fun h ↦
      (hne (unique_next_dart_at_armDart_castSucc e j d h.1 h.2)).elim, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- On every degree-2 subdivision vertex `Sum.inr (e, i)`, the `2 × 2` block of `Λ̃` preserves the
sum of squared norms of its two outgoing darts. -/
theorem subdividedLambdaTilde_inr_norm_sq
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (φ : (dualSubGraph Φ k).Dart → ℂ) (e : Φ.dualGraph.Dart) (i : Fin (k + 1)) :
    let j : Fin (2 * k + 2) := ⟨i.1, by omega⟩
    let d₁ := (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm
    let d₂ := SubdividedPlanarDecomposition.armDart (k := k) e j.succ
    ‖(subdividedLambdaTilde decomp *ᵥ φ) d₁‖ ^ 2 +
        ‖(subdividedLambdaTilde decomp *ᵥ φ) d₂‖ ^ 2 =
      ‖φ d₁‖ ^ 2 + ‖φ d₂‖ ^ 2 := by
  intro j d₁ d₂
  have h1 : ‖(subdividedLambdaTilde decomp *ᵥ φ) d₁‖ = ‖φ d₂‖ := by
    rw [subdividedLambdaTilde_mulVec_apply]
    change ‖(subdividedLambda decomp *ᵥ φ)
      (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm.symm‖ = _
    rw [Dart.symm_symm, subdividedLambda_mulVec_armDart_castSucc, norm_mul,
      norm_armStepFactor, one_mul]
  have h2 : ‖(subdividedLambdaTilde decomp *ᵥ φ) d₂‖ = ‖φ d₁‖ := by
    rw [subdividedLambdaTilde_mulVec_apply]
    have hdsym : d₂.symm =
        SubdividedPlanarDecomposition.armDart (k := k) e.symm j.rev.castSucc := by
      have hrev : j.rev.castSucc = j.succ.rev := Fin.ext (by simp [Fin.rev])
      rw [hrev, SubdividedPlanarDecomposition.armDart_symm, Fin.rev_rev]
    have hsucc : SubdividedPlanarDecomposition.armDart (k := k) e.symm j.rev.succ = d₁ := by
      have hrev : j.rev.succ = j.castSucc.rev := Fin.ext (by simp [Fin.rev]; omega)
      rw [hrev, SubdividedPlanarDecomposition.armDart_symm, Fin.rev_rev]
    rw [hdsym, subdividedLambda_mulVec_armDart_castSucc, hsucc, norm_mul,
      norm_armStepFactor, one_mul]
  rw [h1, h2, add_comm]

/-- Global norm preservation of `Λ̃` across all darts originating at subdivision vertices. -/
theorem sum_norm_sq_subdividedLambdaTilde_inr
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (φ : (dualSubGraph Φ k).Dart → ℂ) :
    ∑ e : Φ.dualGraph.Dart, ∑ j : Fin (2 * k + 2),
        ‖(subdividedLambdaTilde decomp *ᵥ φ)
          (SubdividedPlanarDecomposition.armDart (k := k) e j.succ)‖ ^ 2 =
      ∑ e : Φ.dualGraph.Dart, ∑ j : Fin (2 * k + 2),
        ‖φ (SubdividedPlanarDecomposition.armDart (k := k) e j.succ)‖ ^ 2 := by
  have hterm : ∀ (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2)),
      ‖(subdividedLambdaTilde decomp *ᵥ φ)
          (SubdividedPlanarDecomposition.armDart (k := k) e j.succ)‖ ^ 2 =
        ‖φ (SubdividedPlanarDecomposition.armDart (k := k) e.symm j.rev.succ)‖ ^ 2 := by
    intro e j
    rw [subdividedLambdaTilde_mulVec_apply]
    have hdsym : (SubdividedPlanarDecomposition.armDart (k := k) e j.succ).symm =
        SubdividedPlanarDecomposition.armDart (k := k) e.symm j.rev.castSucc := by
      have hrev : j.rev.castSucc = j.succ.rev := Fin.ext (by simp [Fin.rev])
      rw [hrev, SubdividedPlanarDecomposition.armDart_symm, Fin.rev_rev]
    rw [hdsym, subdividedLambda_mulVec_armDart_castSucc, norm_mul, norm_armStepFactor, one_mul]
  simp_rw [hterm]
  let σ : Φ.dualGraph.Dart × Fin (2 * k + 2) ≃ Φ.dualGraph.Dart × Fin (2 * k + 2) :=
    { toFun := fun p ↦ (p.1.symm, p.2.rev)
      invFun := fun p ↦ (p.1.symm, p.2.rev)
      left_inv := fun ⟨e, j⟩ ↦ Prod.ext (Dart.symm_symm e) (Fin.rev_rev j)
      right_inv := fun ⟨e, j⟩ ↦ Prod.ext (Dart.symm_symm e) (Fin.rev_rev j) }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp σ (fun p : Φ.dualGraph.Dart × Fin (2 * k + 2) ↦
    ‖φ (SubdividedPlanarDecomposition.armDart (k := k) p.1 p.2.succ)‖ ^ 2)

end KacWardBlocks

/-! ### 3. Face dual darts, spoke darts, and Euclidean triangle geometry -/

section FaceGeometry

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

private theorem finRotate3_zero : finRotate 3 0 = 1 := rfl
private theorem finRotate3_one : finRotate 3 1 = 2 := rfl
private theorem finRotate3_two : finRotate 3 2 = 0 := rfl

/-- The `i`-th cyclic outgoing dual dart around triangular face `u : Φ.Face`. -/
noncomputable def faceDualDart (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (u : Φ.Face) (i : Fin 3) :
    Φ.dualGraph.Dart :=
  (Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd).symm
    (Φ.side u (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i))

theorem faceDualDart_def (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (u : Φ.Face) (i : Fin 3) :
    faceDualDart Φ htri ho hsd u i =
      (Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd).symm
        (Φ.side u (Fin.cast ((Φ.isTriangulation_iff.mp htri).2 u).symm i)) := by rfl

@[simp, grind =]
theorem faceDualDart_fst (u : Φ.Face) (i : Fin 3) :
    (faceDualDart Φ htri ho hsd u i).fst = u := by
  rw [faceDualDart_def, Φ.dualDartEquiv_symm_fst, Φ.faceOfDart_side]

theorem faceDualDart_injective (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (u : Φ.Face) :
    Function.Injective (faceDualDart Φ htri ho hsd u) := by
  intro i₁ i₂ h
  rw [faceDualDart_def, faceDualDart_def] at h
  have hs := (Φ.dualDartEquiv (Φ.isTriangulation_iff.mp htri).1 ho hsd).symm.injective h
  have hc := congrArg (Φ.cornerOfDart ho) hs
  rw [Φ.cornerOfDart_side, Φ.cornerOfDart_side] at hc
  exact Fin.ext (congrArg (fun c : Φ.toSurfaceModel.Corner ↦ (c.2 : ℕ)) hc)

theorem exists_faceDualDart_of_fst {e : Φ.dualGraph.Dart} {u : Φ.Face} (hu : e.fst = u) :
    ∃ i : Fin 3, faceDualDart Φ htri ho hsd u i = e := by
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  have hs3 := (Φ.isTriangulation_iff.mp htri).2 u
  set d := Φ.dualDartEquiv hstr ho hsd e
  have hfd : Φ.faceOfDart ho d = u := (Φ.faceOfDart_dualDartEquiv hstr ho hsd e).trans hu
  have hc1 : (Φ.cornerOfDart ho d).1 = u := (Φ.faceOfDart_def ho d).symm.trans hfd
  refine ⟨Fin.cast hs3 (Fin.cast (congrArg Φ.sides hc1) (Φ.cornerOfDart ho d).2), ?_⟩
  rw [faceDualDart_def]
  apply (Φ.dualDartEquiv hstr ho hsd).injective
  rw [Equiv.apply_symm_apply]
  have hcast : ∀ {f₁ f₂ : Φ.Face} (hf : f₁ = f₂) (j₁ : Fin (Φ.sides f₁)) (j₂ : Fin (Φ.sides f₂)),
      (j₁ : ℕ) = (j₂ : ℕ) → Φ.side f₁ j₁ = Φ.side f₂ j₂ := by
    rintro f₁ _ rfl j₁ j₂ hj; exact congrArg (Φ.side f₁) (Fin.ext hj)
  exact (hcast hfd.symm _ _ rfl).trans (Φ.side_cornerOfDart ho d)

/-- The spoke dart `Sum.inl e.fst → Sum.inr (e, 0)` of `dualSubGraph Φ k` associated to a dual
dart `e : Φ.dualGraph.Dart`. -/
def faceSpokeDart (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) (e : Φ.dualGraph.Dart) :
    (dualSubGraph Φ k).Dart :=
  SubdividedPlanarDecomposition.armDart (k := k) e 0

theorem faceSpokeDart_def (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) (e : Φ.dualGraph.Dart) :
    faceSpokeDart Φ k e = SubdividedPlanarDecomposition.armDart (k := k) e 0 := by rfl

@[simp, grind =]
theorem faceSpokeDart_fst (e : Φ.dualGraph.Dart) :
    (faceSpokeDart Φ k e).fst = Sum.inl e.fst := by
  rw [faceSpokeDart_def, SubdividedPlanarDecomposition.armDart_zero]

@[simp, grind =]
theorem faceSpokeDart_snd (e : Φ.dualGraph.Dart) :
    (faceSpokeDart Φ k e).snd = Sum.inr (e, 0) := by
  rw [faceSpokeDart_def, SubdividedPlanarDecomposition.armDart_zero]

theorem faceSpokeDart_injective : Function.Injective (faceSpokeDart Φ k) := fun e₁ e₂ h ↦ by
  have h' : armDartEquiv Φ k (e₁, 0) = armDartEquiv Φ k (e₂, 0) := h
  exact congrArg Prod.fst ((armDartEquiv Φ k).injective h')

theorem faceSpokeDart_symm_eq_armDart_last (e : Φ.dualGraph.Dart) :
    (faceSpokeDart Φ k e).symm =
      SubdividedPlanarDecomposition.armDart (k := k) e.symm (Fin.last (2 * k + 2)) := by
  rw [faceSpokeDart_def, show (0 : Fin (2 * k + 3)) = (Fin.last (2 * k + 2)).rev by simp,
    ← SubdividedPlanarDecomposition.armDart_symm]

theorem cornerZ_faceDualDart (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face) (i : Fin 3) :
    let hs3 := (Φ.isTriangulation_iff.mp htri).2 u
    let z : Fin 3 → ℂ := fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩
    iso.cornerZ hsd (faceDualDart Φ htri ho hsd u i) 0 = z i ∧
      iso.cornerZ hsd (faceDualDart Φ htri ho hsd u i) 1 = z (finRotate 3 i) ∧
      iso.cornerZ hsd (faceDualDart Φ htri ho hsd u i) 2 = z (finRotate 3 (finRotate 3 i)) := by
  intro hs3 z
  have hstr := (Φ.isTriangulation_iff.mp htri).1
  have hd : Φ.dualDartEquiv hstr ho hsd (faceDualDart Φ htri ho hsd u i) =
      Φ.side u (Fin.cast hs3.symm i) := by
    rw [faceDualDart_def, Equiv.apply_symm_apply]
  have hc : Φ.cornerOfDart ho (Φ.side u (Fin.cast hs3.symm i)) = ⟨u, Fin.cast hs3.symm i⟩ :=
    Φ.cornerOfDart_side ho u _
  have hnext : ∀ m : Fin 3,
      Φ.toSurfaceModel.nextCorner ⟨u, Fin.cast hs3.symm m⟩ =
        ⟨u, Fin.cast hs3.symm (finRotate 3 m)⟩ := fun m ↦ by
    rw [Φ.toSurfaceModel.nextCorner_def]
    refine Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr ?_)
    have hrot : ∀ (r : ℕ) (hr : r = 3) (m : Fin 3),
        ((finRotate r (Fin.cast hr.symm m) : Fin r) : ℕ) = ((finRotate 3 m : Fin 3) : ℕ) := by
      rintro _ rfl m; rfl
    exact hrot (Φ.sides u) hs3 m
  refine ⟨?_, ?_, ?_⟩ <;> simp only [FaceIsometryData.cornerZ_def, hd, hc, hnext, z]

/-- Cyclic edge-direction ratio on face `u`: `-exp(i (β_{i+1} - β_i)) = exp(i φ_{i+2})`. -/
theorem face_exp_beta_ratio (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) (i : Fin 3) :
    let e := faceDualDart Φ htri ho hsd u
    let β := fun m ↦ iso.betaAngle hsd (e m)
    let φ := fun m ↦ oppositeFaceAngle Φ htri ho hsd x (e m)
    (-Complex.exp (Complex.I * ((β (finRotate 3 i) - β i : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (φ (finRotate 3 (finRotate 3 i)) : ℂ)) := by
  intro e β φ
  set i₁ := finRotate 3 i; set i₂ := finRotate 3 i₁
  have hi₂_rot : finRotate 3 i₂ = i := by fin_cases i <;> decide
  have hi₂_rot2 : finRotate 3 (finRotate 3 i₂) = i₁ := by fin_cases i <;> decide
  set hs3 := (Φ.isTriangulation_iff.mp htri).2 u
  set z : Fin 3 → ℂ := fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩
  have hcz0 := cornerZ_faceDualDart (hsd := hsd) iso u i
  have hcz1 := cornerZ_faceDualDart (hsd := hsd) iso u i₁
  have hcz2 := cornerZ_faceDualDart (hsd := hsd) iso u i₂
  set w₀ := z i - z i₁; set w₁ := z i₁ - z i₂; set w₂ := z i₂ - z i
  have hcw0 := iso.clockwise_and_angles hori hsd (e i)
  have hcw1 := iso.clockwise_and_angles hori hsd (e i₁)
  have hcw2 := iso.clockwise_and_angles hori hsd (e i₂)
  have hρ0_pos : 0 < iso.edgeRhoSq hsd (e i) := by
    rw [FaceIsometryData.edgeRhoSq_def]; exact hcw0.1
  have hρ1_pos : 0 < iso.edgeRhoSq hsd (e i₁) := by
    rw [FaceIsometryData.edgeRhoSq_def]; exact hcw1.1
  have hw0_norm : ‖w₀‖ = iso.edgeRhoSq hsd (e i) := by
    rw [FaceIsometryData.edgeRhoSq_def, hcz0.1, hcz0.2.1]
  have hw1_norm : ‖w₁‖ = iso.edgeRhoSq hsd (e i₁) := by
    rw [FaceIsometryData.edgeRhoSq_def, hcz1.1, hcz1.2.1]
  have hw0_eq : w₀ = (iso.edgeRhoSq hsd (e i) : ℂ) * Complex.exp (Complex.I * (β i : ℂ)) := by
    have he := iso.exp_I_mul_betaAngle hori hsd (e i); rw [hcz0.1, hcz0.2.1] at he
    rw [he, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ0_pos.ne')]
  have hw1_eq : w₁ = (iso.edgeRhoSq hsd (e i₁) : ℂ) * Complex.exp (Complex.I * (β i₁ : ℂ)) := by
    have he := iso.exp_I_mul_betaAngle hori hsd (e i₁); rw [hcz1.1, hcz1.2.1] at he
    rw [he, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ1_pos.ne')]
  set q : ℂ := -Complex.exp (Complex.I * ((β i₁ - β i : ℝ) : ℂ))
  have hq_eq : q = -w₁ / w₀ * ((iso.edgeRhoSq hsd (e i) / iso.edgeRhoSq hsd (e i₁) : ℝ) : ℂ) := by
    have hne0 : (iso.edgeRhoSq hsd (e i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0_pos.ne'
    have hne1 : (iso.edgeRhoSq hsd (e i₁) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ1_pos.ne'
    have hexp0 : Complex.exp (Complex.I * (β i : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [hw0_eq, hw1_eq]
    simp only [q, Complex.ofReal_sub, mul_sub, Complex.exp_sub, Complex.ofReal_div]
    field_simp [hne0, hne1, hexp0]
  have hnorm_q : ‖q‖ = 1 := by
    simp only [q, norm_neg]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hcos : q.re = Real.cos (φ i₂) := by
    have harccos := hcw2.2.2.2
    rw [hcz2.1, hcz2.2.1, hcz2.2.2, hi₂_rot] at harccos
    have hdot_arg : (((z i₂).re - (z i₁).re) * ((z i).re - (z i₁).re) +
        ((z i₂).im - (z i₁).im) * ((z i).im - (z i₁).im)) / (‖z i₂ - z i₁‖ * ‖z i - z i₁‖) =
        (-w₁ / w₀).re * (iso.edgeRhoSq hsd (e i) / iso.edgeRhoSq hsd (e i₁)) := by
      have hnorm_sym : ‖z i₂ - z i₁‖ = ‖w₁‖ := by
        rw [show z i₂ - z i₁ = -w₁ by dsimp only [w₁]; ring, norm_neg]
      rw [hnorm_sym, hw1_norm, show z i - z i₁ = w₀ from rfl, hw0_norm, Complex.div_re,
        Complex.normSq_eq_norm_sq, hw0_norm]
      simp only [w₀, w₁, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im]
      field_simp [hρ0_pos.ne', hρ1_pos.ne']; ring
    have hq_re_eq : q.re =
        (-w₁ / w₀).re * (iso.edgeRhoSq hsd (e i) / iso.edgeRhoSq hsd (e i₁)) := by
      rw [hq_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hq_abs : |q.re| ≤ 1 := by
      calc |q.re| ≤ ‖q‖ := Complex.abs_re_le_norm q
        _ = 1 := hnorm_q
    have hcos_eq : Real.cos (φ i₂) = q.re := by
      dsimp only [φ]
      rw [← harccos, show (((fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) i₂).re -
          ((fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) (finRotate 3 i)).re) *
          (((fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) i).re -
          ((fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) (finRotate 3 i)).re) +
          (((fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) i₂).im -
          ((fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) (finRotate 3 i)).im) *
          (((fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) i).im -
          ((fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) (finRotate 3 i)).im) =
          ((z i₂).re - (z i₁).re) * ((z i).re - (z i₁).re) +
          ((z i₂).im - (z i₁).im) * ((z i).im - (z i₁).im) from rfl,
        show ‖(fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) i₂ -
          (fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) (finRotate 3 i)‖ *
          ‖(fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) i -
          (fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩) (finRotate 3 i)‖ =
          ‖z i₂ - z i₁‖ * ‖z i - z i₁‖ from rfl,
        hdot_arg, ← hq_re_eq,
        Real.cos_arccos (abs_le.mp hq_abs).1 (abs_le.mp hq_abs).2]
    exact hcos_eq.symm
  have him_pos : 0 < q.im := by
    have hpos_div : 0 < (w₂ / w₀).im := by
      have h3 := hcw0.2.2.1; rw [hcz0.1, hcz0.2.1, hcz0.2.2] at h3; exact h3
    have hw2_eq : w₂ / w₀ = -1 - w₁ / w₀ := by
      have hw0_ne : w₀ ≠ 0 := fun h0 ↦ hρ0_pos.ne' (by rw [← hw0_norm, h0, norm_zero])
      rw [show w₂ = -w₀ - w₁ by dsimp only [w₀, w₁, w₂]; ring, sub_div, neg_div, div_self hw0_ne]
    have hneg_im : 0 < (-w₁ / w₀).im := by
      rw [hw2_eq, Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, zero_sub] at hpos_div
      rwa [neg_div, Complex.neg_im]
    rw [hq_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact mul_pos hneg_im (div_pos hρ0_pos hρ1_pos)
  have hsin_pos : 0 < Real.sin (φ i₂) :=
    Real.sin_pos_of_pos_of_lt_pi (hori.oppositeFaceAngle_mem_Ioo hsd (e i₂)).1
      (hori.oppositeFaceAngle_mem_Ioo hsd (e i₂)).2
  have hsq : q.re ^ 2 + q.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq q
    rw [hnorm_q, one_pow, Complex.normSq_apply] at hns; nlinarith
  have him : q.im = Real.sin (φ i₂) := by
    have hs2 : Real.sin (φ i₂) ^ 2 = q.im ^ 2 := by
      have := Real.sin_sq_add_cos_sq (φ i₂); rw [← hcos] at this; linarith
    nlinarith [sq_nonneg (q.im - Real.sin (φ i₂))]
  apply Complex.ext
  · rw [hcos, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  · rw [him, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

/-- In every oriented triangular face `u`, the three interior angles sum to `π`. -/
theorem face_oppositeFaceAngle_sum_eq_pi (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    ∑ i : Fin 3, oppositeFaceAngle Φ htri ho hsd x (faceDualDart Φ htri ho hsd u i) = π := by
  set e := faceDualDart Φ htri ho hsd u
  set β := fun m ↦ iso.betaAngle hsd (e m)
  set φ := fun m ↦ oppositeFaceAngle Φ htri ho hsd x (e m)
  have h0 := face_exp_beta_ratio (hsd := hsd) iso hori u 0
  have h1 := face_exp_beta_ratio (hsd := hsd) iso hori u 1
  have h2 := face_exp_beta_ratio (hsd := hsd) iso hori u 2
  simp only [finRotate3_zero, finRotate3_one, finRotate3_two] at h0 h1 h2
  have hprod : Complex.exp (Complex.I * ((φ 0 + φ 1 + φ 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (π : ℂ)) := by
    rw [show Complex.exp (Complex.I * (π : ℂ)) = -1 by rw [mul_comm]; exact Complex.exp_pi_mul_I]
    have hlhs : Complex.exp (Complex.I * ((φ 0 + φ 1 + φ 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ 2 : ℂ)) * Complex.exp (Complex.I * (φ 0 : ℂ)) *
          Complex.exp (Complex.I * (φ 1 : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hlhs, ← h0, ← h1, ← h2]
    have hmul : Complex.exp (Complex.I * ((β 1 - β 0 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((β 2 - β 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((β 0 - β 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      convert Complex.exp_zero; push_cast; ring
    linear_combination -hmul
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hprod
  have hm_real : φ 0 + φ 1 + φ 2 = π + m * (2 * π) := by
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hb0 := hori.oppositeFaceAngle_mem_Ioo hsd (e 0)
  have hb1 := hori.oppositeFaceAngle_mem_Ioo hsd (e 1)
  have hb2 := hori.oppositeFaceAngle_mem_Ioo hsd (e 2)
  have hm0 : m = 0 := by
    have hi1 : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < m)
    have hi2 : m < (1 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < 1)
    omega
  rw [Fin.sum_univ_three, hm_real, hm0]; simp

/-- Half-angle tangent identity for any triangular face `u`:
`tan(φ₀/2) tan(φ₁/2) + tan(φ₁/2) tan(φ₂/2) + tan(φ₂/2) tan(φ₀/2) = 1`. -/
theorem sum_tan_half_oppositeFaceAngle_mul_eq_one (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    let t := fun i : Fin 3 ↦
      Real.tan (oppositeFaceAngle Φ htri ho hsd x (faceDualDart Φ htri ho hsd u i) / 2)
    t 0 * t 1 + t 1 * t 2 + t 2 * t 0 = 1 := by
  intro t
  set φ := fun i : Fin 3 ↦ oppositeFaceAngle Φ htri ho hsd x (faceDualDart Φ htri ho hsd u i)
  have hsum : φ 0 + φ 1 + φ 2 = π := by
    simpa [Fin.sum_univ_three] using face_oppositeFaceAngle_sum_eq_pi (hsd := hsd) iso hori u
  have hc : ∀ i : Fin 3, 0 < Real.cos (φ i / 2) := fun i ↦ by
    have h := hori.oppositeFaceAngle_mem_Ioo hsd (faceDualDart Φ htri ho hsd u i)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : Real.cos (φ 0 / 2) * Real.cos (φ 1 / 2) - Real.sin (φ 0 / 2) * Real.sin (φ 1 / 2) =
      Real.sin (φ 2 / 2) := by
    rw [← Real.cos_add, show φ 0 / 2 + φ 1 / 2 = π / 2 - φ 2 / 2 by linarith,
      Real.cos_pi_div_two_sub]
  have h2 : Real.sin (φ 0 / 2) * Real.cos (φ 1 / 2) + Real.cos (φ 0 / 2) * Real.sin (φ 1 / 2) =
      Real.cos (φ 2 / 2) := by
    rw [← Real.sin_add, show φ 0 / 2 + φ 1 / 2 = π / 2 - φ 2 / 2 by linarith,
      Real.sin_pi_div_two_sub]
  change Real.tan (φ 0 / 2) * Real.tan (φ 1 / 2) +
    Real.tan (φ 1 / 2) * Real.tan (φ 2 / 2) + Real.tan (φ 2 / 2) * Real.tan (φ 0 / 2) = 1
  simp only [Real.tan_eq_sin_div_cos]
  field_simp [(hc 0).ne', (hc 1).ne', (hc 2).ne']
  linear_combination -Real.cos (φ 2 / 2) * h1 + Real.sin (φ 2 / 2) * h2

/-- Law of Sines on face `u`: there exists `K > 0` with `ρ_{e_i}^2 = K sin φ_{e_i}` for all
`i : Fin 3`. -/
theorem face_law_of_sines (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    ∃ K : ℝ, 0 < K ∧ ∀ i : Fin 3,
      iso.edgeRhoSq hsd (faceDualDart Φ htri ho hsd u i) =
        K * Real.sin (oppositeFaceAngle Φ htri ho hsd x (faceDualDart Φ htri ho hsd u i)) := by
  set e := faceDualDart Φ htri ho hsd u
  set ρ2 := fun i : Fin 3 ↦ iso.edgeRhoSq hsd (e i)
  set φ := fun i : Fin 3 ↦ oppositeFaceAngle Φ htri ho hsd x (e i)
  set hs3 := (Φ.isTriangulation_iff.mp htri).2 u
  set z : Fin 3 → ℂ := fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩
  set w : Fin 3 → ℂ := fun i ↦ z i - z (finRotate 3 i)
  have hw_sum : w 0 + w 1 + w 2 = 0 := by
    simp only [w, finRotate3_zero, finRotate3_one, finRotate3_two]; ring
  have hρ_pos : ∀ i, 0 < ρ2 i := fun i ↦ by
    dsimp only [ρ2]; rw [FaceIsometryData.edgeRhoSq_def]
    exact (iso.clockwise_and_angles hori hsd (e i)).1
  have hw_eq : ∀ i, w i = (ρ2 i : ℂ) * Complex.exp (Complex.I * (iso.betaAngle hsd (e i) : ℂ)) := by
    intro i
    have hcz := cornerZ_faceDualDart (hsd := hsd) iso u i
    have he := iso.exp_I_mul_betaAngle hori hsd (e i); rw [hcz.1, hcz.2.1] at he
    rw [he, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hρ_pos i).ne')]
  have him_eq : ∀ i : Fin 3,
      (star (w i) * (-w (finRotate 3 i))).im = ρ2 i * ρ2 (finRotate 3 i) *
        Real.sin (φ (finRotate 3 (finRotate 3 i))) := fun i ↦ by
    rw [hw_eq i, hw_eq (finRotate 3 i)]
    have hst : star ((ρ2 i : ℂ) * Complex.exp (Complex.I * (iso.betaAngle hsd (e i) : ℂ))) =
        (ρ2 i : ℂ) * Complex.exp (-Complex.I * (iso.betaAngle hsd (e i) : ℂ)) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [mul_comm]
    rw [hst]
    have hmul : (ρ2 i : ℂ) * Complex.exp (-Complex.I * (iso.betaAngle hsd (e i) : ℂ)) *
        -((ρ2 (finRotate 3 i) : ℂ) *
          Complex.exp (Complex.I * (iso.betaAngle hsd (e (finRotate 3 i)) : ℂ))) =
        ((ρ2 i * ρ2 (finRotate 3 i) : ℝ) : ℂ) *
          (-Complex.exp (Complex.I *
            ((iso.betaAngle hsd (e (finRotate 3 i)) - iso.betaAngle hsd (e i) : ℝ) : ℂ))) := by
      rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, Complex.ofReal_mul]
      have h1 : Complex.exp (-Complex.I * (iso.betaAngle hsd (e i) : ℂ)) =
          (Complex.exp (Complex.I * (iso.betaAngle hsd (e i) : ℂ)))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      rw [h1]; ring
    rw [hmul, face_exp_beta_ratio (hsd := hsd) iso hori u i, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hconst01 : (star (w 0) * (-w 1)).im = (star (w 1) * (-w 2)).im := by
    rw [show w 2 = -(w 0 + w 1) by linear_combination hw_sum, neg_neg, mul_add]
    simp only [Complex.star_def, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im]; ring
  have hconst12 : (star (w 1) * (-w 2)).im = (star (w 2) * (-w 0)).im := by
    rw [show w 0 = -(w 1 + w 2) by linear_combination hw_sum, neg_neg, mul_add]
    simp only [Complex.star_def, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im]; ring
  have hA0 : (star (w 0) * (-w 1)).im = ρ2 0 * ρ2 1 * Real.sin (φ 2) := him_eq 0
  have hA1 : (star (w 1) * (-w 2)).im = ρ2 1 * ρ2 2 * Real.sin (φ 0) := him_eq 1
  have hA2 : (star (w 2) * (-w 0)).im = ρ2 2 * ρ2 0 * Real.sin (φ 1) := him_eq 2
  have hsin_pos : ∀ i, 0 < Real.sin (φ i) := fun i ↦
    Real.sin_pos_of_pos_of_lt_pi (hori.oppositeFaceAngle_mem_Ioo hsd (e i)).1
      (hori.oppositeFaceAngle_mem_Ioo hsd (e i)).2
  set A := (star (w 0) * (-w 1)).im
  have hA_pos : 0 < A := by
    rw [hA0]; exact mul_pos (mul_pos (hρ_pos 0) (hρ_pos 1)) (hsin_pos 2)
  refine ⟨ρ2 0 * ρ2 1 * ρ2 2 / A, div_pos (mul_pos (mul_pos (hρ_pos 0) (hρ_pos 1)) (hρ_pos 2))
    hA_pos, fun i ↦ ?_⟩
  fin_cases i
  · change ρ2 0 = ρ2 0 * ρ2 1 * ρ2 2 / A * Real.sin (φ 0)
    have hA1' : A = ρ2 1 * ρ2 2 * Real.sin (φ 0) := hconst01.trans hA1
    field_simp [hA_pos.ne']; rw [hA1']; ring
  · change ρ2 1 = ρ2 0 * ρ2 1 * ρ2 2 / A * Real.sin (φ 1)
    have hA2' : A = ρ2 2 * ρ2 0 * Real.sin (φ 1) := (hconst01.trans hconst12).trans hA2
    field_simp [hA_pos.ne']; rw [hA2']; ring
  · change ρ2 2 = ρ2 0 * ρ2 1 * ρ2 2 / A * Real.sin (φ 2)
    have hA0' : A = ρ2 0 * ρ2 1 * Real.sin (φ 2) := hA0
    field_simp [hA_pos.ne']; rw [hA0']; ring

/-- Turning angle between consecutive cyclic spokes around face `u`. -/
theorem turningAngle_faceSpokeDart_rotate
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) (i : Fin 3) :
    turningAngle decomp.vertexPos
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)).symm
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u (finRotate 3 i))) =
      oppositeFaceAngle Φ htri ho hsd x
        (faceDualDart Φ htri ho hsd u (finRotate 3 (finRotate 3 i))) := by
  set e := faceDualDart Φ htri ho hsd u
  set i₁ := finRotate 3 i; set i₂ := finRotate 3 i₁
  obtain ⟨h0, h0_pos, hv0, -⟩ :=
    (decomp.toFaceIsometry.zPort_mem_openSegment_and_spoke hori hsd (e i)).2.2
  obtain ⟨h1, h1_pos, hv1, -⟩ :=
    (decomp.toFaceIsometry.zPort_mem_openSegment_and_spoke hori hsd (e i₁)).2.2
  have hnum : decomp.vertexPos (faceSpokeDart Φ k (e i₁)).snd -
      decomp.vertexPos (faceSpokeDart Φ k (e i₁)).fst =
      (h1 : ℂ) * (-Complex.I *
        Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd (e i₁) : ℂ))) := by
    rw [faceSpokeDart_snd, faceSpokeDart_fst, SubdividedPlanarDecomposition.vertexPos_inr,
      SubdividedPlanarDecomposition.vertexPos_inl, decomp.zBridge_zero]
    exact hv1
  have hden : decomp.vertexPos (faceSpokeDart Φ k (e i)).symm.snd -
      decomp.vertexPos (faceSpokeDart Φ k (e i)).symm.fst =
      -((h0 : ℂ) * (-Complex.I *
        Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd (e i) : ℂ)))) := by
    change decomp.vertexPos (faceSpokeDart Φ k (e i)).fst -
        decomp.vertexPos (faceSpokeDart Φ k (e i)).snd = _
    rw [faceSpokeDart_fst, faceSpokeDart_snd, SubdividedPlanarDecomposition.vertexPos_inl,
      SubdividedPlanarDecomposition.vertexPos_inr, decomp.zBridge_zero, ← hv0]
    ring
  rw [turningAngle_def, hnum, hden]
  have hratio : ((h1 : ℂ) * (-Complex.I *
      Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd (e i₁) : ℂ)))) /
      -((h0 : ℂ) * (-Complex.I *
        Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd (e i) : ℂ)))) =
      ((h1 / h0 : ℝ) : ℂ) *
        (-Complex.exp (Complex.I *
          ((decomp.toFaceIsometry.betaAngle hsd (e i₁) -
            decomp.toFaceIsometry.betaAngle hsd (e i) : ℝ) : ℂ))) := by
    have hI : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    have hh0 : (h0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0_pos.ne'
    have he0 : Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd (e i) : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [Complex.ofReal_div, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    field_simp [hI, hh0, he0]
  rw [hratio, face_exp_beta_ratio (hsd := hsd) decomp.toFaceIsometry hori u i,
    Complex.arg_real_mul _ (div_pos h1_pos h0_pos), mul_comm Complex.I]
  have hmem := hori.oppositeFaceAngle_mem_Ioo hsd (e i₂)
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hmem.1, Real.pi_pos], hmem.2.le⟩

end FaceGeometry

end Papers.arxiv_2409_19639
