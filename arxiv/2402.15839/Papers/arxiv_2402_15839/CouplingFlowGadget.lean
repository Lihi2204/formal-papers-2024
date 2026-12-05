module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Serino, Allen Alvarez Loya,
   Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang, "Fast-Slow Neural Networks for Learning
   Singularly Perturbed Dynamical Systems", arXiv:2402.15839, https://arxiv.org/abs/2402.15839.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15839.CouplingFlowNetwork

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Ridge Vector-Field Gadgets for Invertible Coupling Flow Networks

This module constructs single-step invertible coupling flow gadgets parameterized by genuine
single-hidden-layer `Real.tanh` MLPs (`MLPInvertibleCouplingFlowNet`) for proving Theorem 3.7 of
`arXiv:2402.15839` (`Papers.«arxiv-2402.15839».CouplingFlowApproximation`):

* Orthogonal shear blocks, a 3-block finite-difference scaling commutator gadget approximating 1D
  parallel ridge steps $z_0 \mapsto z_0 + \epsilon^2 \alpha \tanh(a z_0 + \beta)$ to
  $O(\epsilon^3)$, Householder orthogonal frame rotations, and `ridgeSumGadget` /
  `ridgeSumGadget_error_bound` approximating arbitrary finite sums of rank-1 `Real.tanh` ridge
  vector fields on $\mathbb{R}^M$ ($M \ge 2$) to $O(\Delta t^{3/2})$.

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.15839`), Section 3.1
  (`\label{sec:inn}`, Theorem 3.7 supporting construction, `main.tex:955–989`).

## Formalization notes

None in this module; see `Papers.«arxiv-2402.15839».CouplingFlowNetwork`.
-/

public section

namespace Papers.arxiv_2402_15839

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal Polynomial

section RidgeFlowGadgets

private lemma mlp_eval_cast_blocks {M K₁ K₂ : ℕ} (hK : K₁ = K₂)
    (net : MLPInvertibleCouplingFlowNet M K₂) (x : EuclideanSpace ℝ (Fin M)) :
    (⟨fun idx ↦ net.blocks (Fin.cast hK idx)⟩ :
      MLPInvertibleCouplingFlowNet M K₁).toNet.eval x = net.toNet.eval x := by
  have hcast : (⟨fun idx ↦ net.blocks (Fin.cast hK idx)⟩ :
      MLPInvertibleCouplingFlowNet M K₁).toNet =
      ⟨fun idx ↦ net.toNet.blocks (Fin.cast hK idx)⟩ := rfl
  rw [hcast]
  exact eval_cast_blocks hK.symm net.toNet x

private lemma ofLp_single {n : ℕ} (i j : Fin n) (c : ℝ) :
    (EuclideanSpace.single i c).ofLp j = if j = i then c else 0 := by
  simp [EuclideanSpace.single]

private def idBLATLayer (M : ℕ) : BLATLayer M M 1 where
  U := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  V := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  s := fun _ ↦ 1
  b := 0
  hL := le_rfl
  hU := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.ext_iff]
    have hi_lt : i.1 < M := (Fin.cast (min_self M) i).2
    rw [Finset.sum_eq_single ⟨i.1, hi_lt⟩]
    · simp
    · intro k _ hk
      have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  hV := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.ext_iff]
    have hi_lt : i.1 < M := (Fin.cast (min_self M) i).2
    rw [Finset.sum_eq_single ⟨i.1, hi_lt⟩]
    · simp
    · intro k _ hk
      have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  hs_lo _ := by norm_num
  hs_hi _ := by norm_num

@[simp]
private lemma idBLATLayer_eval {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    (idBLATLayer M).eval x = x := by
  have hmat : (idBLATLayer M).matrix = 1 := by
    ext i j
    simp only [BLATLayer.matrix_def, idBLATLayer, Matrix.diagonal_one, Matrix.mul_one,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
    rw [Finset.sum_eq_single (Fin.cast (min_self M).symm i)]
    · simp [eq_comm]
    · intro k _ hk
      have hne : i.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hb : (idBLATLayer M).b = 0 := rfl
  ext i
  simp [BLATLayer.eval_def, hmat, hb]

/-- Orthogonal shear 1-block `MLPInvertibleCouplingFlowNet M 1` (`M ≥ 2`): maps
$(z_0, z_{\ge 1}) \mapsto (z_0, z_{\ge 1} + \tanh(a z_0 + \beta) w_\perp)$. -/
private noncomputable def orthShearMLPFlowNet {M : ℕ} (hM : 2 ≤ M) (a β : ℝ)
    (w_perp : Fin (M - 1) → ℝ) : MLPInvertibleCouplingFlowNet M 1 :=
  let cp : MLPCouplingParams M 1 :=
    { hd_pos := le_rfl
      hd_lt := by omega
      L := 1
      hL := le_rfl
      wF := 1
      wB := 1
      wG := 1
      wC := 1
      θF := zeroMLPParams (M - 1) 1
      θB := zeroMLPParams (M - 1) 1
      θG := zeroMLPParams 1 (M - 1)
      θC := mkMLPParams (Matrix.of fun _ _ ↦ a) (fun _ ↦ β)
        (Matrix.of fun j _ ↦ w_perp j) 0 }
  ⟨fun _ ↦ ⟨1, idBLATLayer M, 1, cp⟩⟩

private lemma orthShearMLPFlowNet_eval {M : ℕ} (hM : 2 ≤ M) (a β : ℝ)
    (w_perp : Fin (M - 1) → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    (orthShearMLPFlowNet hM a β w_perp).toNet.eval z =
      WithLp.toLp 2 fun k : Fin M ↦
        if k.1 = 0 then z.ofLp k
        else z.ofLp k + w_perp ⟨k.1 - 1, by omega⟩ * Real.tanh (a * z.ofLp ⟨0, by omega⟩ + β) := by
  simp only [orthShearMLPFlowNet, MLPInvertibleCouplingFlowNet.toNet_singleton_eval,
    idBLATLayer_eval, MLPCouplingParams.toLayer_eval]
  ext k
  simp only [joinSplit_def, WithLp.ofLp_toLp]
  by_cases hk0 : k.1 = 0
  · have hk_lt : k.1 < 1 := by omega
    rw [dite_eq_left hk_lt, ite_eq_left hk0]
    simp only [realize_zeroMLPParams, couplingScale_zero, one_mul, add_zero, splitHead_def,
      WithLp.ofLp_toLp]
  · have hk_nlt : ¬ k.1 < 1 := by omega
    have hk2 : k.1 - 1 < M - 1 := by have := k.2; omega
    rw [dite_eq_right hk_nlt, dite_eq_left hk2, ite_eq_right hk0]
    simp only [realize_zeroMLPParams, couplingScale_zero, one_mul, splitTail_def]
    rw [mlp_realize_apply]
    simp only [Fin.sum_univ_one, mkMLPParams_zero, mkMLPParams_one, Matrix.of_apply,
      Pi.zero_apply, add_zero, splitHead_def, WithLp.ofLp_toLp]
    have h0 : (⟨(0 : Fin 1).1, by omega⟩ : Fin M) = ⟨0, by omega⟩ := rfl
    have hidx : (⟨1 + (k.1 - 1), by omega⟩ : Fin M) = k := Fin.ext (by dsimp only; omega)
    rw [h0, hidx]

/-- Upper-triangular shear matrix $A_\epsilon$ mapping $(w_0, w_1, w_{\ge 2}) \mapsto
(w_0 + \epsilon w_1, w_1, w_{\ge 2})$ for $M \ge 2$. -/
private def shearMat01 (M : ℕ) (ε : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.1 = 0 ∧ j.1 = 1 then ε else 0

private lemma det_shearMat01 (M : ℕ) (ε : ℝ) : (shearMat01 M ε).det ≠ 0 := by
  have htri : (shearMat01 M ε).BlockTriangular id := by
    intro i j hlt
    have hne : i ≠ j := ne_of_gt hlt
    have hi0 : i.1 ≠ 0 := by change j < i at hlt; omega
    simp [shearMat01, hne, hi0]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [shearMat01]

private lemma shearMat01_mulVec {M : ℕ} (hM : 2 ≤ M) (ε : ℝ) (w : Fin M → ℝ) (k : Fin M) :
    (shearMat01 M ε *ᵥ w) k =
      if k.1 = 0 then w ⟨0, by omega⟩ + ε * w ⟨1, by omega⟩ else w k := by
  simp only [Matrix.mulVec, dotProduct, shearMat01, Matrix.of_apply]
  by_cases hk0 : k.1 = 0
  · rw [ite_eq_left hk0]
    have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq]
    let s01 : Finset (Fin M) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hsub : Finset.univ.sum (fun j : Fin M ↦
        (if (⟨0, by omega⟩ : Fin M) = j then 1
          else if (0 : ℕ) = 0 ∧ j.1 = 1 then ε else 0) * w j) =
        s01.sum (fun j : Fin M ↦
          (if (⟨0, by omega⟩ : Fin M) = j then 1
            else if (0 : ℕ) = 0 ∧ j.1 = 1 then ε else 0) * w j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hj0 : (⟨0, by omega⟩ : Fin M) ≠ j := fun h ↦
        hj (Finset.mem_insert.mpr (Or.inl h.symm))
      have hj1 : j.1 ≠ 1 := fun h ↦
        hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
      simp [hj0, hj1]
    rw [hsub]
    have hne01 : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    rw [Finset.sum_pair hne01]
    simp [hne01]
  · rw [ite_eq_right hk0]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : k ≠ j := hjk.symm
      simp [hne, hk0]
    · exact fun h ↦ absurd (Finset.mem_univ k) h

/-- 3-block finite-difference scaling commutator gadget approximating the 1D parallel ridge step
$(z_0, z_1, z_{\ge 2}) \mapsto (z_0 + \epsilon^2 \alpha \tanh(a z_0 + \beta), z_1, z_{\ge 2})$
to $O(\epsilon^3)$ using genuine single-hidden-layer `Real.tanh` MLPs (`M ≥ 2`). -/
private noncomputable def parallelRidgeGadget {M : ℕ} (hM : 2 ≤ M) (α a β ε : ℝ) :
    MLPInvertibleCouplingFlowNet M 3 :=
  let b0 := orthShearMLPFlowNet hM a β (fun j ↦ if j.1 = 0 then ε * α else 0)
  let S_pos := BLATLayer.ofInvertibleMatrix (shearMat01 M ε) (det_shearMat01 M ε) 0
  let L_e : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos 1).le⟩
  have hLe : 1 ≤ (L_e : ℝ) := Real.one_le_exp zero_le_one
  let cp1 : MLPCouplingParams M 1 :=
    { hd_pos := le_rfl
      hd_lt := by omega
      L := L_e
      hL := hLe
      wF := 1
      wB := 1
      wG := 2
      wC := 1
      θF := zeroMLPParams (M - 1) 1
      θB := zeroMLPParams (M - 1) 1
      θG := mkMLPParams (Matrix.of fun _ _ ↦ a) ![a * ε + β, -a * ε + β]
        (Matrix.of fun j r ↦
          if j.1 = 0 then (if r = 0 then (ε / 2) * α else -(ε / 2) * α) else 0) 0
      θC := mkMLPParams (Matrix.of fun _ _ ↦ a) (fun _ ↦ β)
        (Matrix.of fun j _ ↦ if j.1 = 0 then -ε * α else 0) 0 }
  let b1 : MLPInvertibleCouplingFlowNet M 1 := ⟨fun _ ↦ ⟨S_pos.1, S_pos.2.1, 1, cp1⟩⟩
  let b2 := affineMLPFlowNet hM (shearMat01 M (-ε)) (det_shearMat01 M (-ε)) 0
  let b012 := (b0.append b1).append b2
  ⟨fun idx ↦ b012.blocks (Fin.cast (by decide) idx)⟩

private lemma parallelRidgeGadget_eval {M : ℕ} (hM : 2 ≤ M) (α a β ε : ℝ)
    (z : EuclideanSpace ℝ (Fin M)) :
    let u := fun t : ℝ ↦ α * Real.tanh (a * t + β)
    let z₀ := z.ofLp ⟨0, by omega⟩
    let z₁ := z.ofLp ⟨1, by omega⟩
    let y₀ := z₀ + ε * (z₁ + ε * u z₀)
    let s_fd := (ε / 2) * (u (y₀ + ε) - u (y₀ - ε))
    let y₁' := Real.exp (Real.tanh s_fd) * (z₁ + ε * u z₀) - ε * u y₀
    (parallelRidgeGadget hM α a β ε).toNet.eval z =
      WithLp.toLp 2 fun k : Fin M ↦
        if k.1 = 0 then y₀ - ε * y₁'
        else if k.1 = 1 then y₁'
        else z.ofLp k := by
  intro u z₀ z₁ y₀ s_fd y₁'
  dsimp only [parallelRidgeGadget]
  rw [mlp_eval_cast_blocks (by decide) _ z]
  rw [MLPInvertibleCouplingFlowNet.toNet_append_eval,
    MLPInvertibleCouplingFlowNet.toNet_append_eval]
  -- Step 1: output of `b0`
  let z_b0 := (orthShearMLPFlowNet hM a β (fun j ↦ if j.1 = 0 then ε * α else 0)).toNet.eval z
  have hz_b0 : ∀ k : Fin M, z_b0.ofLp k =
      if k.1 = 0 then z₀ else if k.1 = 1 then z₁ + ε * u z₀ else z.ofLp k := by
    intro k
    dsimp only [z_b0]
    rw [orthShearMLPFlowNet_eval hM]
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      simp [hk_eq, z₀]
    · by_cases hk1 : k.1 = 1
      · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
        simp [hk_eq, z₁, z₀, u]
        ring
      · have hne0 : k.1 - 1 ≠ 0 := by omega
        simp [hk0, hk1, hne0]
  -- Step 2: output of `S_pos` (`shearMat01 M ε`)
  let S_pos := BLATLayer.ofInvertibleMatrix (shearMat01 M ε) (det_shearMat01 M ε) 0
  let L_e : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos 1).le⟩
  have hlog_e : Real.log (L_e : ℝ) = 1 := Real.log_exp 1
  simp only [MLPInvertibleCouplingFlowNet.toNet_singleton_eval]
  rw [S_pos.2.2, add_zero]
  let w_in : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (shearMat01 M ε *ᵥ z_b0.ofLp)
  have hw0 : w_in.ofLp ⟨0, by omega⟩ = y₀ := by
    simp only [w_in, shearMat01_mulVec hM, ↓reduceIte, hz_b0]
    have h10 : ¬ (1 : ℕ) = 0 := by decide
    simp [h10, y₀]
  have hw_tail : ∀ j : Fin (M - 1),
      (splitTail (by omega : 1 ≤ M) w_in).ofLp j =
        if j.1 = 0 then z₁ + ε * u z₀ else z.ofLp ⟨1 + j.1, by omega⟩ := by
    intro j
    have hne0 : 1 + j.1 ≠ 0 := by omega
    simp only [splitTail_def, w_in, WithLp.ofLp_toLp, shearMat01_mulVec hM, hne0,
      ↓reduceIte, hz_b0]
    by_cases hj0 : j.1 = 0
    · simp [hj0]
    · simp [hj0]
  let cp1_layer : MLPCouplingParams M 1 :=
    { hd_pos := le_rfl
      hd_lt := by omega
      L := L_e
      hL := Real.one_le_exp zero_le_one
      wF := 1
      wB := 1
      wG := 2
      wC := 1
      θF := zeroMLPParams (M - 1) 1
      θB := zeroMLPParams (M - 1) 1
      θG := mkMLPParams (Matrix.of fun _ _ ↦ a) ![a * ε + β, -a * ε + β]
        (Matrix.of fun j r ↦
          if j.1 = 0 then (if r = 0 then (ε / 2) * α else -(ε / 2) * α) else 0) 0
      θC := mkMLPParams (Matrix.of fun _ _ ↦ a) (fun _ ↦ β)
        (Matrix.of fun j _ ↦ if j.1 = 0 then -ε * α else 0) 0 }
  let y_b1 := cp1_layer.toLayer.eval w_in
  have hy_b1_val : ∀ k : Fin M, y_b1.ofLp k =
      if k.1 = 0 then y₀ else if k.1 = 1 then y₁' else z.ofLp k := by
    intro k
    dsimp only [y_b1]
    rw [MLPCouplingParams.toLayer_eval]
    simp only [cp1_layer, joinSplit_def, WithLp.ofLp_toLp]
    by_cases hk0 : k.1 = 0
    · have hk_lt : k.1 < 1 := by omega
      rw [dite_eq_left hk_lt, ite_eq_left hk0]
      have hk_fin : (⟨k.1, hk_lt⟩ : Fin 1) = 0 := Fin.ext hk0
      rw [hk_fin]
      simp only [realize_zeroMLPParams, couplingScale_zero, one_mul, add_zero, splitHead_def,
        WithLp.ofLp_toLp]
      exact hw0
    · have hk_nlt : ¬ k.1 < 1 := by omega
      have hk2 : k.1 - 1 < M - 1 := by have := k.2; omega
      rw [dite_eq_right hk_nlt, dite_eq_left hk2, ite_eq_right hk0]
      let j : Fin (M - 1) := ⟨k.1 - 1, hk2⟩
      rw [mlp_realize_apply, mlp_realize_apply, hw_tail j]
      simp only [realize_zeroMLPParams, couplingScale_zero, one_mul, add_zero, splitHead_def,
        WithLp.ofLp_toLp]
      have h0_fin : (⟨(0 : Fin 1).1, by omega⟩ : Fin M) = ⟨0, by omega⟩ := rfl
      by_cases hk1 : k.1 = 1
      · have hj0 : j.1 = 0 := by dsimp [j]; omega
        have hj0' : k.1 - 1 = 0 := hj0
        rw [ite_eq_left hk1, ite_eq_left hj0]
        simp only [mkMLPParams_zero, mkMLPParams_one, Fin.sum_univ_two, Fin.sum_univ_one,
          Matrix.of_apply, hj0', ↓reduceIte, Fin.isValue, Pi.zero_apply,
          add_zero, h0_fin, hw0, couplingScale_def, hlog_e, one_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hs_eq : (ε / 2 * α * Real.tanh (a * y₀ + (a * ε + β)) +
            -(ε / 2) * α * Real.tanh (a * y₀ + (-a * ε + β))) = s_fd := by
          dsimp [s_fd, u]
          have harg1 : a * y₀ + (a * ε + β) = a * (y₀ + ε) + β := by ring
          have harg2 : a * y₀ + (-a * ε + β) = a * (y₀ - ε) + β := by ring
          rw [harg1, harg2]
          ring
        rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hs_eq]
        dsimp [y₁', u]
        ring
      · have hj0 : ¬ j.1 = 0 := by dsimp [j]; omega
        have hj0' : ¬ k.1 - 1 = 0 := hj0
        rw [ite_eq_right hk1, ite_eq_right hj0]
        simp only [mkMLPParams_zero, mkMLPParams_one, Fin.sum_univ_two, Fin.sum_univ_one,
          Matrix.of_apply, hj0', ↓reduceIte, zero_mul, add_zero,
          Pi.zero_apply, couplingScale_zero, one_mul]
        have hidx : (⟨1 + j.1, by omega⟩ : Fin M) = k := Fin.ext (by dsimp [j]; omega)
        rw [hidx]
  change (affineMLPFlowNet hM (shearMat01 M (-ε)) (det_shearMat01 M (-ε)) 0).toNet.eval y_b1 = _
  rw [affineMLPFlowNet_eval hM, add_zero]
  ext k
  simp only [shearMat01_mulVec hM, hy_b1_val]
  by_cases hk0 : k.1 = 0
  · have h10 : ¬ (1 : ℕ) = 0 := by decide
    simp [hk0, h10]
    ring
  · simp [hk0]

private lemma norm_two_single_le {M : ℕ} (hM : 2 ≤ M) {ε Δ C : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hΔ : |Δ| ≤ C) :
    ‖(-ε * Δ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin M) (1 : ℝ) +
      Δ • EuclideanSpace.single (⟨1, by omega⟩ : Fin M) (1 : ℝ)‖ ≤ 2 * C := by
  let e₀ : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  calc ‖(-ε * Δ) • e₀ + Δ • e₁‖
      ≤ ‖(-ε * Δ) • e₀‖ + ‖Δ • e₁‖ := norm_add_le _ _
    _ = |-ε * Δ| * 1 + |Δ| * 1 := by rw [norm_smul, norm_smul, he₀, he₁, Real.norm_eq_abs,
        Real.norm_eq_abs]
    _ = (ε + 1) * |Δ| := by rw [abs_mul, abs_neg, abs_of_pos hε]; ring
    _ ≤ 2 * C := by nlinarith [abs_nonneg Δ]

private lemma parallelRidge_vec_sub {M : ℕ} (hM : 2 ≤ M) (z : EuclideanSpace ℝ (Fin M))
    (ε uz₀ y₁' : ℝ) :
    (WithLp.toLp 2 fun k : Fin M ↦
        if k.1 = 0 then (z.ofLp ⟨0, by omega⟩ + ε * (z.ofLp ⟨1, by omega⟩ + ε * uz₀)) - ε * y₁'
        else if k.1 = 1 then y₁'
        else z.ofLp k) -
      (z + (ε ^ 2 * uz₀) • EuclideanSpace.single (⟨0, by omega⟩ : Fin M) 1) =
    (-ε * (y₁' - z.ofLp ⟨1, by omega⟩)) • EuclideanSpace.single (⟨0, by omega⟩ : Fin M) (1 : ℝ) +
      (y₁' - z.ofLp ⟨1, by omega⟩) • EuclideanSpace.single (⟨1, by omega⟩ : Fin M) (1 : ℝ) := by
  ext k
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofLp_single]
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    have hk1 : k ≠ ⟨1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val (hk_eq.symm.trans h); simp at hv
    rw [ite_eq_left hk0, ite_eq_left hk_eq, ite_eq_right hk1, hk_eq]
    ring
  · by_cases hk1 : k.1 = 1
    · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
      have hk0' : k ≠ ⟨0, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val (hk_eq.symm.trans h); simp at hv
      rw [ite_eq_right hk0, ite_eq_left hk1, ite_eq_right hk0', ite_eq_left hk_eq, hk_eq]
      ring
    · have hk0' : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h)
      have hk1' : k ≠ ⟨1, by omega⟩ := fun h ↦ hk1 (congrArg Fin.val h)
      rw [ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk0', ite_eq_right hk1']
      ring

private lemma lipschitz_tanh_sub (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hderiv : ∀ t ∈ Set.univ, HasDerivWithinAt Real.tanh (1 / Real.cosh t ^ 2) Set.univ t :=
    fun t _ ↦ (Real.hasDerivAt_tanh t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.univ, ‖1 / Real.cosh t ^ 2‖ ≤ (1 : ℝ) := by
    intro t _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hc : 1 ≤ Real.cosh t ^ 2 := by nlinarith [Real.one_le_cosh t]
    exact div_le_one_of_le₀ hc (by positivity)
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound convex_univ (mem_univ y)
      (mem_univ x)

private lemma lipschitz_inv_cosh_sq (x y : ℝ) :
    |1 / Real.cosh x ^ 2 - 1 / Real.cosh y ^ 2| ≤ 2 * |x - y| := by
  let f := fun t : ℝ ↦ (Real.cosh t ^ 2)⁻¹
  have hf_eq : ∀ t, 1 / Real.cosh t ^ 2 = f t := fun t ↦ one_div _
  rw [hf_eq x, hf_eq y]
  have hderiv : ∀ t ∈ Set.univ,
      HasDerivWithinAt f (-(2 * Real.cosh t * Real.sinh t) / (Real.cosh t ^ 2) ^ 2)
        Set.univ t := by
    intro t _
    have hc_mul : HasDerivAt (fun s ↦ Real.cosh s * Real.cosh s)
        (2 * Real.cosh t * Real.sinh t) t := by
      convert (Real.hasDerivAt_cosh t).mul (Real.hasDerivAt_cosh t) using 1
      ring
    have hc : HasDerivAt (fun s ↦ Real.cosh s ^ 2) (2 * Real.cosh t * Real.sinh t) t :=
      hc_mul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ sq (Real.cosh s))
    have hne : Real.cosh t ^ 2 ≠ 0 := by positivity [Real.cosh_pos t]
    have hinv : HasDerivAt f (-(2 * Real.cosh t * Real.sinh t) / (Real.cosh t ^ 2) ^ 2) t := by
      convert hc.inv hne using 1
    exact hinv.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.univ,
      ‖-(2 * Real.cosh t * Real.sinh t) / (Real.cosh t ^ 2) ^ 2‖ ≤ (2 : ℝ) := by
    intro t _
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (Real.cosh_pos t),
      abs_of_pos (by positivity [Real.cosh_pos t] : 0 < (Real.cosh t ^ 2) ^ 2)]
    have hcs := Real.cosh_sq_sub_sinh_sq t
    have hsinh_le : |Real.sinh t| ≤ Real.cosh t := by
      have hsq : |Real.sinh t| ^ 2 ≤ Real.cosh t ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (Real.sinh t), Real.cosh_pos t]
    have hc1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hc_pow : Real.cosh t ^ 2 ≤ (Real.cosh t ^ 2) ^ 2 := by nlinarith
    have hnum : 2 * Real.cosh t * |Real.sinh t| ≤ 2 * (Real.cosh t ^ 2) ^ 2 := by
      calc 2 * Real.cosh t * |Real.sinh t|
          ≤ 2 * Real.cosh t * Real.cosh t := by nlinarith [Real.cosh_pos t]
        _ = 2 * Real.cosh t ^ 2 := by ring
        _ ≤ 2 * (Real.cosh t ^ 2) ^ 2 := by linarith
    exact (div_le_iff₀ (by positivity [Real.cosh_pos t])).mpr hnum
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound convex_univ (mem_univ y)
      (mem_univ x)

private lemma taylor_tanh_ridge (α a β t₁ t₂ : ℝ) :
    let u := fun t : ℝ ↦ α * Real.tanh (a * t + β)
    let u' := fun t : ℝ ↦ α * a * (1 / Real.cosh (a * t + β) ^ 2)
    |u t₁ - u t₂ - u' t₂ * (t₁ - t₂)| ≤ 2 * |α| * a ^ 2 * (t₁ - t₂) ^ 2 := by
  intro u u'
  let g := fun ξ : ℝ ↦ u ξ - u' t₂ * ξ
  have hg_diff : u t₁ - u t₂ - u' t₂ * (t₁ - t₂) = g t₁ - g t₂ := by dsimp [g]; ring
  rw [hg_diff]
  let S := Set.Icc (min t₁ t₂) (max t₁ t₂)
  have hS_conv : Convex ℝ S := convex_Icc _ _
  have ht₁ : t₁ ∈ S := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht₂ : t₂ ∈ S := ⟨min_le_right _ _, le_max_right _ _⟩
  have hderiv : ∀ ξ ∈ S, HasDerivWithinAt g (u' ξ - u' t₂) S ξ := by
    intro ξ _
    have h1 : HasDerivAt (fun s ↦ a * s + β) a ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul a).add_const β
    have h2 : HasDerivAt u (u' ξ) ξ := by
      have ht := (Real.hasDerivAt_tanh (a * ξ + β)).comp ξ h1
      exact (ht.const_mul α).congr_deriv (by dsimp [u']; ring)
    have hlin : HasDerivAt (fun s ↦ u' t₂ * s) (u' t₂) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (u' t₂)
    exact (h2.sub hlin).hasDerivWithinAt
  have hbound : ∀ ξ ∈ S, ‖u' ξ - u' t₂‖ ≤ 2 * |α| * a ^ 2 * |t₁ - t₂| := by
    intro ξ hξ
    rw [Real.norm_eq_abs]
    have heq : u' ξ - u' t₂ =
        α * a * (1 / Real.cosh (a * ξ + β) ^ 2 - 1 / Real.cosh (a * t₂ + β) ^ 2) := by
      dsimp [u']; ring
    have hξ_dist : |ξ - t₂| ≤ |t₁ - t₂| := by
      rcases hξ with ⟨hlo, hhi⟩
      rcases le_total t₁ t₂ with hle | hle
      · rw [min_eq_left hle] at hlo
        rw [max_eq_right hle] at hhi
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right hle] at hlo
        rw [max_eq_left hle] at hhi
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
    rw [heq, abs_mul, abs_mul]
    have ha2 : |a| * |a| = a ^ 2 := by rw [← sq, sq_abs]
    calc |α| * |a| * |1 / Real.cosh (a * ξ + β) ^ 2 - 1 / Real.cosh (a * t₂ + β) ^ 2|
        ≤ |α| * |a| * (2 * |(a * ξ + β) - (a * t₂ + β)|) := by
          refine mul_le_mul_of_nonneg_left (lipschitz_inv_cosh_sq _ _) (by positivity)
      _ = 2 * |α| * (|a| * |a|) * |ξ - t₂| := by
          rw [show (a * ξ + β) - (a * t₂ + β) = a * (ξ - t₂) by ring, abs_mul]
          ring
      _ = 2 * |α| * a ^ 2 * |ξ - t₂| := by rw [ha2]
      _ ≤ 2 * |α| * a ^ 2 * |t₁ - t₂| :=
          mul_le_mul_of_nonneg_left hξ_dist (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hS_conv ht₂ ht₁
  simpa only [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using hmvt

private lemma exp_tanh_sub_one_sub_le {s : ℝ} (hs : |s| ≤ 1) :
    |Real.exp (Real.tanh s) - 1 - s| ≤ 5 * s ^ 2 := by
  let _ := hs
  let φ := fun ξ : ℝ ↦ Real.exp (Real.tanh ξ) - ξ
  have hval : Real.exp (Real.tanh s) - 1 - s = φ s - φ 0 := by simp [φ]; ring
  rw [hval]
  let S := Set.Icc (min s 0) (max s 0)
  have hs_mem : s ∈ S := ⟨min_le_left _ _, le_max_left _ _⟩
  have h0_mem : (0 : ℝ) ∈ S := ⟨min_le_right _ _, le_max_right _ _⟩
  have hderiv : ∀ ξ ∈ S,
      HasDerivWithinAt φ (Real.exp (Real.tanh ξ) * (1 / Real.cosh ξ ^ 2) - 1) S ξ := by
    intro ξ _
    have h1 := Real.hasDerivAt_tanh ξ
    have h2 := (Real.hasDerivAt_exp (Real.tanh ξ)).comp ξ h1
    exact (h2.sub (hasDerivAt_id ξ)).hasDerivWithinAt
  have hbound : ∀ ξ ∈ S,
      ‖Real.exp (Real.tanh ξ) * (1 / Real.cosh ξ ^ 2) - 1‖ ≤ 5 * |s| := by
    intro ξ hξ
    rw [Real.norm_eq_abs]
    have hξ_abs : |ξ| ≤ |s| := by
      rcases hξ with ⟨hlo, hhi⟩
      rcases le_total s 0 with hle | hle
      · rw [min_eq_left hle] at hlo
        rw [max_eq_right hle] at hhi
        rw [abs_of_nonpos hhi, abs_of_nonpos hle]; linarith
      · rw [min_eq_right hle] at hlo
        rw [max_eq_left hle] at hhi
        rw [abs_of_nonneg hlo, abs_of_nonneg hle]; linarith
    have ht_abs : |Real.tanh ξ| ≤ |ξ| := by
      simpa using lipschitz_tanh_sub ξ 0
    have hexp1_le3 : Real.exp 1 ≤ 3 := by
      have h56 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
        linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
      have hpow : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) h56 6
      rw [← Real.exp_nat_mul] at hpow
      have harg : ((6 : ℕ) : ℝ) * (-1 / 6) = -1 := by norm_num
      rw [harg, Real.exp_neg] at hpow
      have h13 : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ :=
        (by norm_num : (1 / 3 : ℝ) ≤ (5 / 6) ^ 6).trans hpow
      have hmul := mul_le_mul_of_nonneg_right h13 (Real.exp_pos 1).le
      rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hmul
      linarith
    have hexp_sub : |Real.exp (Real.tanh ξ) - 1| ≤ 3 * |Real.tanh ξ| := by
      let T := Set.Icc (min (Real.tanh ξ) 0) (max (Real.tanh ξ) 0)
      have hd_exp : ∀ w ∈ T, HasDerivWithinAt Real.exp (Real.exp w) T w :=
        fun w _ ↦ (Real.hasDerivAt_exp w).hasDerivWithinAt
      have hb_exp : ∀ w ∈ T, ‖Real.exp w‖ ≤ (3 : ℝ) := by
        intro w hw
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos w)]
        have hw1 : w ≤ 1 := by
          have h1 := hw.2
          have ht1 : Real.tanh ξ ≤ 1 := (Real.abs_tanh_lt_one ξ).le |> abs_le.mp |>.2
          exact h1.trans (max_le ht1 zero_le_one)
        exact (Real.exp_le_exp.mpr hw1).trans hexp1_le3
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd_exp hb_exp (convex_Icc _ _)
        ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      simpa [Real.norm_eq_abs] using hm
    have hcosh_le1 : 0 ≤ 1 / Real.cosh ξ ^ 2 ∧ 1 / Real.cosh ξ ^ 2 ≤ 1 := by
      refine ⟨by positivity, ?_⟩
      have hc : 1 ≤ Real.cosh ξ ^ 2 := by nlinarith [Real.one_le_cosh ξ]
      exact div_le_one_of_le₀ hc (by positivity)
    have hcosh_diff : |1 / Real.cosh ξ ^ 2 - 1| ≤ 2 * |ξ| := by
      simpa using lipschitz_inv_cosh_sq ξ 0
    have hsplit : Real.exp (Real.tanh ξ) * (1 / Real.cosh ξ ^ 2) - 1 =
        (Real.exp (Real.tanh ξ) - 1) * (1 / Real.cosh ξ ^ 2) + (1 / Real.cosh ξ ^ 2 - 1) := by ring
    rw [hsplit]
    calc |(Real.exp (Real.tanh ξ) - 1) * (1 / Real.cosh ξ ^ 2) + (1 / Real.cosh ξ ^ 2 - 1)|
        ≤ |(Real.exp (Real.tanh ξ) - 1) * (1 / Real.cosh ξ ^ 2)| +
            |1 / Real.cosh ξ ^ 2 - 1| := abs_add_le _ _
      _ = |Real.exp (Real.tanh ξ) - 1| * (1 / Real.cosh ξ ^ 2) + |1 / Real.cosh ξ ^ 2 - 1| := by
          rw [abs_mul, abs_of_nonneg hcosh_le1.1]
      _ ≤ (3 * |Real.tanh ξ|) * 1 + 2 * |ξ| := by
          nlinarith [hcosh_le1.1, hcosh_le1.2, abs_nonneg (Real.exp (Real.tanh ξ) - 1)]
      _ ≤ 3 * |ξ| + 2 * |ξ| := by linarith
      _ ≤ 5 * |s| := by linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _)
    h0_mem hs_mem
  simpa only [Real.norm_eq_abs, sub_zero, mul_assoc, ← sq, sq_abs] using hmvt

private lemma parallelRidgeGadget_error_bound {M : ℕ} (hM : 2 ≤ M) (α a β R : ℝ) (hR : 0 ≤ R) :
    ∃ C_par > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → (|α| * |a| + 1) * ε ^ 2 ≤ 1 →
      ∀ z : EuclideanSpace ℝ (Fin M), ‖z‖ ≤ R →
        ‖(parallelRidgeGadget hM α a β ε).toNet.eval z -
          (z + (ε ^ 2 * (α * Real.tanh (a * z.ofLp ⟨0, by omega⟩ + β))) •
            EuclideanSpace.single ⟨0, by omega⟩ 1)‖ ≤ C_par * ε ^ 3 := by
  let Bz : ℝ := R + |α| + 1
  let C_raw : ℝ := (5 * (|α| * |a|) ^ 2 + 2 * |α| * a ^ 2) * Bz + 2 * |α| * a ^ 2 * Bz ^ 2 + 1
  refine ⟨2 * C_raw, by positivity, fun {ε} hε hε1 hε_small z hz ↦ ?_⟩
  let u := fun t : ℝ ↦ α * Real.tanh (a * t + β)
  let u' := fun t : ℝ ↦ α * a * (1 / Real.cosh (a * t + β) ^ 2)
  let z₀ : ℝ := z.ofLp ⟨0, by omega⟩
  let z₁ : ℝ := z.ofLp ⟨1, by omega⟩
  let y₀ : ℝ := z₀ + ε * (z₁ + ε * u z₀)
  let s_fd : ℝ := (ε / 2) * (u (y₀ + ε) - u (y₀ - ε))
  let y₁' : ℝ := Real.exp (Real.tanh s_fd) * (z₁ + ε * u z₀) - ε * u y₀
  let Δ₁ : ℝ := y₁' - z₁
  have hz₁_abs : |z₁| ≤ R := by
    have hsq : z₁ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hterm : z₁ ^ 2 = ‖z.ofLp ⟨1, by omega⟩‖ ^ 2 := by simp [z₁, Real.norm_eq_abs]
      rw [hterm]
      exact Finset.single_le_sum (f := fun i : Fin M ↦ ‖z.ofLp i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨1, by omega⟩ : Fin M))
    nlinarith [abs_nonneg z₁, sq_abs z₁, norm_nonneg z]
  have hu_abs : ∀ t, |u t| ≤ |α| := fun t ↦ by
    dsimp [u]
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg α) (Real.abs_tanh_lt_one _).le
  have hw_abs : |z₁ + ε * u z₀| ≤ Bz := by
    have h1 : |ε * u z₀| ≤ |α| := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_of_le_one_left (abs_nonneg _) hε1).trans (hu_abs z₀)
    dsimp [Bz]
    linarith [abs_add_le z₁ (ε * u z₀)]
  -- Bound `|s_fd|` and `|s_fd - ε^2 * u' y₀|`
  have hs_abs : |s_fd| ≤ |α| * |a| * ε ^ 2 := by
    dsimp [s_fd, u]
    have hsub : α * Real.tanh (a * (y₀ + ε) + β) - α * Real.tanh (a * (y₀ - ε) + β) =
        α * (Real.tanh (a * (y₀ + ε) + β) - Real.tanh (a * (y₀ - ε) + β)) := by ring
    rw [hsub, abs_mul, abs_mul, abs_div, abs_of_pos hε, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hlip := lipschitz_tanh_sub (a * (y₀ + ε) + β) (a * (y₀ - ε) + β)
    rw [show (a * (y₀ + ε) + β) - (a * (y₀ - ε) + β) = a * (2 * ε) by ring, abs_mul,
      abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hε] at hlip
    calc ε / 2 * (|α| * |Real.tanh (a * (y₀ + ε) + β) - Real.tanh (a * (y₀ - ε) + β)|)
        ≤ ε / 2 * (|α| * (|a| * (2 * ε))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip (abs_nonneg α)) (by positivity)
      _ = |α| * |a| * ε ^ 2 := by ring
  have hs_le1 : |s_fd| ≤ 1 := hs_abs.trans (by nlinarith)
  have hs_err : |s_fd - ε ^ 2 * u' y₀| ≤ 2 * |α| * a ^ 2 * ε ^ 3 := by
    have ht_pos := taylor_tanh_ridge α a β (y₀ + ε) y₀
    have ht_neg := taylor_tanh_ridge α a β (y₀ - ε) y₀
    dsimp only at ht_pos ht_neg
    rw [show y₀ + ε - y₀ = ε by ring] at ht_pos
    rw [show y₀ - ε - y₀ = -ε by ring, neg_sq] at ht_neg
    have hcomb : s_fd - ε ^ 2 * u' y₀ =
        (ε / 2) * ((u (y₀ + ε) - u y₀ - u' y₀ * ε) - (u (y₀ - ε) - u y₀ - u' y₀ * (-ε))) := by
      dsimp [s_fd]; ring
    rw [hcomb, abs_mul, abs_div, abs_of_pos hε, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have htri := (abs_sub (u (y₀ + ε) - u y₀ - u' y₀ * ε)
      (u (y₀ - ε) - u y₀ - u' y₀ * (-ε))).trans (add_le_add ht_pos ht_neg)
    nlinarith
  have hG_err : |Real.exp (Real.tanh s_fd) - 1 - ε ^ 2 * u' y₀| ≤
      (5 * (|α| * |a|) ^ 2 + 2 * |α| * a ^ 2) * ε ^ 3 := by
    have hexp_s := exp_tanh_sub_one_sub_le hs_le1
    have hs_sq : s_fd ^ 2 ≤ (|α| * |a|) ^ 2 * ε ^ 3 := by
      have h1 : s_fd ^ 2 ≤ (|α| * |a| * ε ^ 2) ^ 2 := by
        rw [← sq_abs s_fd]
        exact pow_le_pow_left₀ (abs_nonneg _) hs_abs 2
      have h2 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by decide)
      have heq4 : (|α| * |a| * ε ^ 2) ^ 2 = (|α| * |a|) ^ 2 * ε ^ 4 := by ring
      calc s_fd ^ 2 ≤ (|α| * |a|) ^ 2 * ε ^ 4 := by linarith
        _ ≤ (|α| * |a|) ^ 2 * ε ^ 3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hsplit : Real.exp (Real.tanh s_fd) - 1 - ε ^ 2 * u' y₀ =
        (Real.exp (Real.tanh s_fd) - 1 - s_fd) + (s_fd - ε ^ 2 * u' y₀) := by ring
    rw [hsplit]
    calc |(Real.exp (Real.tanh s_fd) - 1 - s_fd) + (s_fd - ε ^ 2 * u' y₀)|
        ≤ |Real.exp (Real.tanh s_fd) - 1 - s_fd| + |s_fd - ε ^ 2 * u' y₀| := abs_add_le _ _
      _ ≤ 5 * ((|α| * |a|) ^ 2 * ε ^ 3) + 2 * |α| * a ^ 2 * ε ^ 3 := by linarith
      _ = (5 * (|α| * |a|) ^ 2 + 2 * |α| * a ^ 2) * ε ^ 3 := by ring
  have hu_diff : |ε * (u z₀ - u y₀) + ε ^ 2 * u' y₀ * (z₁ + ε * u z₀)| ≤
      2 * |α| * a ^ 2 * Bz ^ 2 * ε ^ 3 := by
    have ht := taylor_tanh_ridge α a β z₀ y₀
    dsimp only at ht
    have hzy : z₀ - y₀ = -ε * (z₁ + ε * u z₀) := by dsimp [y₀]; ring
    rw [hzy] at ht
    have hmul := mul_le_mul_of_nonneg_left ht hε.le
    have habs_lhs : ε * |α * Real.tanh (a * z₀ + β) - α * Real.tanh (a * y₀ + β) -
          α * a * (1 / Real.cosh (a * y₀ + β) ^ 2) * (-ε * (z₁ + ε * u z₀))| =
        |ε * (u z₀ - u y₀) + ε ^ 2 * u' y₀ * (z₁ + ε * u z₀)| := by
      have hrew : ε * (u z₀ - u y₀ - u' y₀ * (-ε * (z₁ + ε * u z₀))) =
          ε * (u z₀ - u y₀) + ε ^ 2 * u' y₀ * (z₁ + ε * u z₀) := by ring
      rw [← hrew, abs_mul, abs_of_pos hε]
    rw [habs_lhs] at hmul
    have hrhs : ε * (2 * |α| * a ^ 2 * (-ε * (z₁ + ε * u z₀)) ^ 2) ≤
        2 * |α| * a ^ 2 * Bz ^ 2 * ε ^ 3 := by
      have hsq_le : (z₁ + ε * u z₀) ^ 2 ≤ Bz ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : 0 ≤ Bz)])
      calc ε * (2 * |α| * a ^ 2 * (-ε * (z₁ + ε * u z₀)) ^ 2)
          = 2 * |α| * a ^ 2 * ε ^ 3 * (z₁ + ε * u z₀) ^ 2 := by ring
        _ ≤ 2 * |α| * a ^ 2 * ε ^ 3 * Bz ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 2 * |α| * a ^ 2 * Bz ^ 2 * ε ^ 3 := by ring
    exact hmul.trans hrhs
  have hΔ_bound : |Δ₁| ≤ C_raw * ε ^ 3 := by
    have hΔ_eq : Δ₁ =
        (Real.exp (Real.tanh s_fd) - 1 - ε ^ 2 * u' y₀) * (z₁ + ε * u z₀) +
          (ε * (u z₀ - u y₀) + ε ^ 2 * u' y₀ * (z₁ + ε * u z₀)) := by
      dsimp [Δ₁, y₁']; ring
    rw [hΔ_eq]
    have hp1 : |(Real.exp (Real.tanh s_fd) - 1 - ε ^ 2 * u' y₀) * (z₁ + ε * u z₀)| ≤
        (5 * (|α| * |a|) ^ 2 + 2 * |α| * a ^ 2) * Bz * ε ^ 3 := by
      rw [abs_mul]
      calc |Real.exp (Real.tanh s_fd) - 1 - ε ^ 2 * u' y₀| * |z₁ + ε * u z₀|
          ≤ ((5 * (|α| * |a|) ^ 2 + 2 * |α| * a ^ 2) * ε ^ 3) * Bz :=
            mul_le_mul hG_err hw_abs (abs_nonneg _) (by positivity)
        _ = (5 * (|α| * |a|) ^ 2 + 2 * |α| * a ^ 2) * Bz * ε ^ 3 := by ring
    calc |(Real.exp (Real.tanh s_fd) - 1 - ε ^ 2 * u' y₀) * (z₁ + ε * u z₀) +
            (ε * (u z₀ - u y₀) + ε ^ 2 * u' y₀ * (z₁ + ε * u z₀))|
        ≤ |(Real.exp (Real.tanh s_fd) - 1 - ε ^ 2 * u' y₀) * (z₁ + ε * u z₀)| +
            |ε * (u z₀ - u y₀) + ε ^ 2 * u' y₀ * (z₁ + ε * u z₀)| := abs_add_le _ _
      _ ≤ (5 * (|α| * |a|) ^ 2 + 2 * |α| * a ^ 2) * Bz * ε ^ 3 +
            2 * |α| * a ^ 2 * Bz ^ 2 * ε ^ 3 := add_le_add hp1 hu_diff
      _ ≤ C_raw * ε ^ 3 := by dsimp [C_raw]; nlinarith [pow_pos hε 3]
  -- Euclidean norm of `(-ε * Δ₁) e₀ + Δ₁ e₁`
  rw [parallelRidgeGadget_eval hM, parallelRidge_vec_sub hM z ε (u z₀) y₁']
  exact (norm_two_single_le hM hε hε1 hΔ_bound).trans_eq (by ring)

/-! #### Householder-Rotated General Ridge Atom Gadget -/

/-- Householder orthogonal matrix mapping $e_0 \mapsto q_0$ for any unit vector $q_0 \in
\mathbb{R}^M$ ($M \ge 2$). -/
private noncomputable def householderToFirst {M : ℕ} (hM : 2 ≤ M)
    (q₀ : EuclideanSpace ℝ (Fin M)) : Matrix (Fin M) (Fin M) ℝ :=
  let e₀ : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single ⟨0, by omega⟩ 1
  if q₀ = e₀ then 1
  else
    let u := q₀ - e₀
    (1 : Matrix (Fin M) (Fin M) ℝ) - ((2 : ℝ) / ‖u‖ ^ 2) • Matrix.vecMulVec u.ofLp u.ofLp

private lemma householderToFirst_props {M : ℕ} (hM : 2 ≤ M) {q₀ : EuclideanSpace ℝ (Fin M)}
    (hq₀ : ‖q₀‖ = 1) :
    let Q := householderToFirst hM q₀
    Q ∈ Matrix.orthogonalGroup (Fin M) ℝ ∧
      Q.det ≠ 0 ∧
      Qᵀ.det ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin M), (Qᵀ *ᵥ x.ofLp) ⟨0, by omega⟩ = dotProduct q₀.ofLp x.ofLp) ∧
      (∀ v : Fin M → ℝ,
        ‖(WithLp.toLp 2 (Q *ᵥ v) : EuclideanSpace ℝ (Fin M))‖ =
          ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin M))‖) := by
  intro Q
  let e₀ : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hQ_symm_and_orth : Qᵀ = Q ∧ Q * Qᵀ = 1 ∧
      Q *ᵥ e₀.ofLp = q₀.ofLp := by
    dsimp only [Q, householderToFirst]
    by_cases hqe : q₀ = e₀
    · rw [ite_eq_left hqe]
      refine ⟨Matrix.transpose_one, by simp, ?_⟩
      rw [hqe, Matrix.one_mulVec]
    · rw [ite_eq_right hqe]
      let u := q₀ - e₀
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hqe
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      have hvec_t : (Matrix.vecMulVec u.ofLp u.ofLp)ᵀ = Matrix.vecMulVec u.ofLp u.ofLp := by
        ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
      have hsym : ((1 : Matrix (Fin M) (Fin M) ℝ) -
          ((2 : ℝ) / ‖u‖ ^ 2) • Matrix.vecMulVec u.ofLp u.ofLp)ᵀ =
          (1 : Matrix (Fin M) (Fin M) ℝ) -
            ((2 : ℝ) / ‖u‖ ^ 2) • Matrix.vecMulVec u.ofLp u.ofLp := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hvec_t]
      have hu_dot : dotProduct u.ofLp u.ofLp = ‖u‖ ^ 2 :=
        (norm_sq_toLp_eq_dotProduct u.ofLp).symm
      have hvv_mul : Matrix.vecMulVec u.ofLp u.ofLp * Matrix.vecMulVec u.ofLp u.ofLp =
          (‖u‖ ^ 2) • Matrix.vecMulVec u.ofLp u.ofLp := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
        calc ∑ k : Fin M, u.ofLp i * u.ofLp k * (u.ofLp k * u.ofLp j)
            = (∑ k : Fin M, u.ofLp k * u.ofLp k) * (u.ofLp i * u.ofLp j) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ‖u‖ ^ 2 * (u.ofLp i * u.ofLp j) := by rw [← dotProduct, hu_dot]
      have horth : ((1 : Matrix (Fin M) (Fin M) ℝ) -
          ((2 : ℝ) / ‖u‖ ^ 2) • Matrix.vecMulVec u.ofLp u.ofLp) *
          ((1 : Matrix (Fin M) (Fin M) ℝ) -
            ((2 : ℝ) / ‖u‖ ^ 2) • Matrix.vecMulVec u.ofLp u.ofLp) = 1 := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, hvv_mul, smul_sub, smul_smul]
        have hcancel : (2 : ℝ) / ‖u‖ ^ 2 * ((2 : ℝ) / ‖u‖ ^ 2 * ‖u‖ ^ 2) =
            (2 : ℝ) / ‖u‖ ^ 2 + (2 : ℝ) / ‖u‖ ^ 2 := by
          field_simp [hu_pos.ne']; ring
        rw [hcancel, add_smul]
        abel
      have hue₀ : dotProduct u.ofLp e₀.ofLp = -(‖u‖ ^ 2 / 2) := by
        have hq_sq : dotProduct q₀.ofLp q₀.ofLp = 1 := by
          rw [← norm_sq_toLp_eq_dotProduct]; change ‖q₀‖ ^ 2 = 1; rw [hq₀, one_pow]
        have he_sq : dotProduct e₀.ofLp e₀.ofLp = 1 := by
          rw [← norm_sq_toLp_eq_dotProduct]; change ‖e₀‖ ^ 2 = 1; rw [he₀_norm, one_pow]
        have hu_exp : ‖u‖ ^ 2 =
            dotProduct q₀.ofLp q₀.ofLp - 2 * dotProduct q₀.ofLp e₀.ofLp +
              dotProduct e₀.ofLp e₀.ofLp := by
          rw [← hu_dot]
          dsimp [u]
          simp only [sub_dotProduct, dotProduct_sub]
          rw [dotProduct_comm e₀.ofLp q₀.ofLp]
          ring
        have hdiff : dotProduct u.ofLp e₀.ofLp =
            dotProduct q₀.ofLp e₀.ofLp - dotProduct e₀.ofLp e₀.ofLp :=
          sub_dotProduct q₀.ofLp e₀.ofLp e₀.ofLp
        linarith
      refine ⟨hsym, by rw [hsym]; exact horth, ?_⟩
      change ((1 : Matrix (Fin M) (Fin M) ℝ) -
          ((2 : ℝ) / ‖u‖ ^ 2) • Matrix.vecMulVec u.ofLp u.ofLp) *ᵥ e₀.ofLp = q₀.ofLp
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply]
      have hsum : ∑ j : Fin M, u.ofLp i * u.ofLp j * e₀.ofLp j =
          u.ofLp i * dotProduct u.ofLp e₀.ofLp := by
        simp only [dotProduct, Finset.mul_sum, mul_assoc]
      rw [hsum, hue₀]
      have hsimp : e₀.ofLp i - 2 / ‖u‖ ^ 2 * (u.ofLp i * -(‖u‖ ^ 2 / 2)) =
          e₀.ofLp i + u.ofLp i := by
        field_simp [hu_pos.ne']; ring
      rw [hsimp]
      dsimp [u]
      simp
  rcases hQ_symm_and_orth with ⟨hsym, hQQ, hQe₀⟩
  have hmem : Q ∈ Matrix.orthogonalGroup (Fin M) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin M) ℝ).mpr hQQ
  have hTQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin M) ℝ).mp hmem
  have hdet1 : Q.det * Qᵀ.det = 1 := by rw [← Matrix.det_mul, hQQ, Matrix.det_one]
  have hdet_ne : Q.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet1
  have hdetT_ne : Qᵀ.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet1
  refine ⟨hmem, hdet_ne, hdetT_ne, fun x ↦ ?_, fun v ↦ norm_mulVec_orthonormalCols hTQ v⟩
  have hdot : (Qᵀ *ᵥ x.ofLp) ⟨0, by omega⟩ = dotProduct (Q *ᵥ e₀.ofLp) x.ofLp := by
    have he0_pick : (Qᵀ *ᵥ x.ofLp) ⟨0, by omega⟩ =
        dotProduct e₀.ofLp (Qᵀ *ᵥ x.ofLp) := by
      simp [e₀, dotProduct, EuclideanSpace.single]
    rw [he0_pick, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot, hQe₀]

/-- 5-block gadget approximating any general rank-1 ridge vector field step
$x \mapsto x + \Delta t \cdot \tanh(\langle a, x\rangle + \beta) w$ on $\mathbb{R}^M$ ($M \ge 2$)
to $O(\Delta t^{3/2})$. -/
private noncomputable def ridgeAtomGadget {M : ℕ} (hM : 2 ≤ M)
    (a w : EuclideanSpace ℝ (Fin M)) (β Δt : ℝ) : MLPInvertibleCouplingFlowNet M 6 :=
  if ha : a = 0 then
    let b0 := affineMLPFlowNet hM 1 (by simp) ((Δt * Real.tanh β) • w)
    let id1 := affineMLPFlowNet hM 1 (by simp) 0
    let net6 := ((((b0.append id1).append id1).append id1).append id1).append id1
    ⟨fun idx ↦ net6.blocks (Fin.cast (by decide) idx)⟩
  else
    let q₀ : EuclideanSpace ℝ (Fin M) := (‖a‖⁻¹ : ℝ) • a
    let Q := householderToFirst hM q₀
    have hnorm_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hq₀_norm : ‖q₀‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hnorm_ne]
    have hQ := householderToFirst_props hM hq₀_norm
    let w_rot : Fin M → ℝ := Qᵀ *ᵥ w.ofLp
    let α := w_rot ⟨0, by omega⟩
    let w_perp : Fin (M - 1) → ℝ := fun j ↦ Δt * w_rot ⟨1 + j.1, by omega⟩
    let step_in := affineMLPFlowNet hM Qᵀ hQ.2.2.1 0
    let step_orth := orthShearMLPFlowNet hM ‖a‖ β w_perp
    let step_par := parallelRidgeGadget hM α ‖a‖ β (Real.sqrt Δt)
    let step_out := affineMLPFlowNet hM Q hQ.2.1 0
    let net6 := ((step_in.append step_orth).append step_par).append step_out
    ⟨fun idx ↦ net6.blocks (Fin.cast (by decide) idx)⟩

private lemma ridgeAtomGadget_error_bound {M : ℕ} (hM : 2 ≤ M)
    (a w : EuclideanSpace ℝ (Fin M)) (β R : ℝ) (hR : 0 ≤ R) :
    ∃ (C_atom : ℝ) (Δt_max : ℝ), 0 < C_atom ∧ 0 < Δt_max ∧
      ∀ {Δt : ℝ}, 0 < Δt → Δt ≤ Δt_max →
        ∀ x : EuclideanSpace ℝ (Fin M), ‖x‖ ≤ R →
          ‖(ridgeAtomGadget hM a w β Δt).toNet.eval x -
            (x + (Δt * Real.tanh (dotProduct a.ofLp x.ofLp + β)) • w)‖ ≤
            C_atom * (Real.sqrt Δt) ^ 3 := by
  by_cases ha : a = 0
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun {Δt} hΔt _ x _ ↦ ?_⟩
    have heval : (ridgeAtomGadget hM a w β Δt).toNet.eval x =
        x + (Δt * Real.tanh β) • w := by
      simp only [ridgeAtomGadget, ha, ↓reduceDIte]
      rw [mlp_eval_cast_blocks (by decide)]
      simp only [MLPInvertibleCouplingFlowNet.toNet_append_eval, affineMLPFlowNet_eval hM]
      ext i
      simp
    rw [heval, ha]
    have h0 : dotProduct (0 : EuclideanSpace ℝ (Fin M)).ofLp x.ofLp = 0 := by simp
    rw [h0, zero_add, sub_self, norm_zero]
    positivity
  · let q₀ : EuclideanSpace ℝ (Fin M) := (‖a‖⁻¹ : ℝ) • a
    have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hq₀_norm : ‖q₀‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
    let Q := householderToFirst hM q₀
    obtain ⟨hQ_orth, hQ_det, hQT_det, hQ_first, hQ_iso⟩ := householderToFirst_props hM hq₀_norm
    let w_rot : Fin M → ℝ := Qᵀ *ᵥ w.ofLp
    let α := w_rot ⟨0, by omega⟩
    obtain ⟨C_par, hC_par_pos, hC_par⟩ :=
      parallelRidgeGadget_error_bound hM α ‖a‖ β (R + ‖w‖ + 1) (by positivity)
    let Δt_max : ℝ := min 1 ((|α| * ‖a‖ + 1)⁻¹)
    have hΔt_max_pos : 0 < Δt_max := lt_min zero_lt_one (inv_pos.mpr (by positivity))
    refine ⟨C_par, Δt_max, hC_par_pos, hΔt_max_pos, fun {Δt} hΔt hΔt_le x hx ↦ ?_⟩
    have hΔt_le1 : Δt ≤ 1 := hΔt_le.trans (min_le_left _ _)
    have hsq_pos : 0 < Real.sqrt Δt := Real.sqrt_pos.mpr hΔt
    have hsq_le1 : Real.sqrt Δt ≤ 1 := Real.sqrt_le_one.mpr hΔt_le1
    have hsq_sq : (Real.sqrt Δt) ^ 2 = Δt := Real.sq_sqrt hΔt.le
    have hsmall : (|α| * |‖a‖| + 1) * (Real.sqrt Δt) ^ 2 ≤ 1 := by
      rw [abs_of_pos hnorm_pos, hsq_sq]
      have hle_inv : Δt ≤ (|α| * ‖a‖ + 1)⁻¹ := hΔt_le.trans (min_le_right _ _)
      have hpos_c : 0 < |α| * ‖a‖ + 1 := by positivity
      calc (|α| * ‖a‖ + 1) * Δt
          ≤ (|α| * ‖a‖ + 1) * (|α| * ‖a‖ + 1)⁻¹ := mul_le_mul_of_nonneg_left hle_inv hpos_c.le
        _ = 1 := mul_inv_cancel₀ hpos_c.ne'
    -- Unfold `ridgeAtomGadget` in the `a ≠ 0` branch
    have hg_eq : (ridgeAtomGadget hM a w β Δt).toNet.eval x =
        (affineMLPFlowNet hM Q hQ_det 0).toNet.eval
          ((parallelRidgeGadget hM α ‖a‖ β (Real.sqrt Δt)).toNet.eval
            ((orthShearMLPFlowNet hM ‖a‖ β (fun j ↦ Δt * w_rot ⟨1 + j.1, by omega⟩)).toNet.eval
              ((affineMLPFlowNet hM Qᵀ hQT_det 0).toNet.eval x))) := by
      simp only [ridgeAtomGadget, ha, ↓reduceDIte]
      rw [mlp_eval_cast_blocks (by decide)]
      simp only [MLPInvertibleCouplingFlowNet.toNet_append_eval]
      rfl
    rw [hg_eq, affineMLPFlowNet_eval hM Qᵀ hQT_det 0 x, add_zero]
    let z_in : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (Qᵀ *ᵥ x.ofLp)
    have hz_in_0 : ‖a‖ * z_in.ofLp ⟨0, by omega⟩ = dotProduct a.ofLp x.ofLp := by
      change ‖a‖ * (Qᵀ *ᵥ x.ofLp) ⟨0, by omega⟩ = _
      rw [hQ_first x]
      simp only [q₀, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
      exact mul_inv_cancel_left₀ hnorm_pos.ne' _
    let z_orth :=
      (orthShearMLPFlowNet hM ‖a‖ β (fun j ↦ Δt * w_rot ⟨1 + j.1, by omega⟩)).toNet.eval z_in
    have hz_orth_0 : z_orth.ofLp ⟨0, by omega⟩ = z_in.ofLp ⟨0, by omega⟩ := by
      dsimp [z_orth]
      rw [orthShearMLPFlowNet_eval hM]
      simp
    have hQT_orth : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin M) ℝ).mp hQ_orth
    have hz_in_norm : ‖z_in‖ = ‖x‖ := norm_mulVec_orthonormalCols hQT_orth x.ofLp
    have hw_rot_norm : ‖(WithLp.toLp 2 w_rot : EuclideanSpace ℝ (Fin M))‖ = ‖w‖ :=
      norm_mulVec_orthonormalCols hQT_orth w.ofLp
    have hz_orth_eq : z_orth = z_in +
        WithLp.toLp 2 (fun k : Fin M ↦
          if k.1 = 0 then 0
          else Δt * w_rot k * Real.tanh (dotProduct a.ofLp x.ofLp + β)) := by
      dsimp [z_orth]
      rw [orthShearMLPFlowNet_eval hM, hz_in_0]
      ext k
      simp only [WithLp.ofLp_add, Pi.add_apply]
      by_cases hk0 : k.1 = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        have hidx : (⟨1 + (k.1 - 1), by omega⟩ : Fin M) = k := Fin.ext (by dsimp only; omega)
        rw [hidx]
    have hz_orth_norm : ‖z_orth‖ ≤ R + ‖w‖ + 1 := by
      rw [hz_orth_eq]
      let shift : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 fun k : Fin M ↦
        if k.1 = 0 then 0 else Δt * w_rot k * Real.tanh (dotProduct a.ofLp x.ofLp + β)
      have hshift_le : ‖shift‖ ≤ ‖w‖ := by
        have hsq : ‖shift‖ ^ 2 ≤ ‖(WithLp.toLp 2 w_rot : EuclideanSpace ℝ (Fin M))‖ ^ 2 := by
          rw [norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct]
          simp only [dotProduct]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hk0 : k.1 = 0
          · simp [hk0, mul_self_nonneg]
          · simp only [hk0, ↓reduceIte]
            have ht : |Real.tanh (dotProduct a.ofLp x.ofLp + β)| ≤ 1 :=
              (Real.abs_tanh_lt_one _).le
            have h1 : |Δt * w_rot k * Real.tanh (dotProduct a.ofLp x.ofLp + β)| ≤ |w_rot k| := by
              rw [abs_mul, abs_mul, abs_of_pos hΔt]
              calc Δt * |w_rot k| * |Real.tanh (dotProduct a.ofLp x.ofLp + β)|
                  ≤ 1 * |w_rot k| * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hΔt_le1 (abs_nonneg _)) ht
                      (abs_nonneg _) (by positivity)
                _ = |w_rot k| := by ring
            have hsq_k : (Δt * w_rot k * Real.tanh (dotProduct a.ofLp x.ofLp + β)) *
                (Δt * w_rot k * Real.tanh (dotProduct a.ofLp x.ofLp + β)) ≤
                w_rot k * w_rot k := by simpa only [sq] using sq_le_sq.mpr h1
            simpa only [dotProduct] using hsq_k
        rw [hw_rot_norm] at hsq
        nlinarith [norm_nonneg shift, norm_nonneg w]
      calc ‖z_in + shift‖ ≤ ‖z_in‖ + ‖shift‖ := norm_add_le _ _
        _ ≤ R + ‖w‖ := by rw [hz_in_norm]; exact add_le_add hx hshift_le
        _ ≤ R + ‖w‖ + 1 := by linarith
    -- Exact target in rotated coordinates
    let z_target : EuclideanSpace ℝ (Fin M) :=
      z_orth + ((Real.sqrt Δt) ^ 2 * (α * Real.tanh (‖a‖ * z_orth.ofLp ⟨0, by omega⟩ + β))) •
        EuclideanSpace.single ⟨0, by omega⟩ 1
    have hz_target_eq : WithLp.toLp 2 (Q *ᵥ z_target.ofLp) =
        x + (Δt * Real.tanh (dotProduct a.ofLp x.ofLp + β)) • w := by
      have hz_t_coord : z_target.ofLp =
          z_in.ofLp + (Δt * Real.tanh (dotProduct a.ofLp x.ofLp + β)) • w_rot := by
        ext k
        dsimp only [z_target]
        rw [hz_orth_0, hz_in_0, hsq_sq, hz_orth_eq]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ofLp_single]
        by_cases hk0 : k.1 = 0
        · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
          simp [hk_eq, α]
          ring
        · have hk_ne : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h)
          simp [hk0, hk_ne]
          ring
      ext i
      simp only [hz_t_coord, Matrix.mulVec_add, Matrix.mulVec_smul, z_in, w_rot,
        Matrix.mulVec_mulVec, hQT_orth, Matrix.one_mulVec, WithLp.ofLp_add, WithLp.ofLp_smul]
    rw [affineMLPFlowNet_eval hM Q hQ_det 0, add_zero, ← hz_target_eq]
    have hsub_lp : (WithLp.toLp 2 (Q *ᵥ
        ((parallelRidgeGadget hM α ‖a‖ β (Real.sqrt Δt)).toNet.eval z_orth).ofLp) :
          EuclideanSpace ℝ (Fin M)) - WithLp.toLp 2 (Q *ᵥ z_target.ofLp) =
        WithLp.toLp 2 (Q *ᵥ
          (((parallelRidgeGadget hM α ‖a‖ β (Real.sqrt Δt)).toNet.eval z_orth -
            z_target).ofLp)) := by
      ext i; simp [Matrix.mulVec_sub]
    rw [hsub_lp, hQ_iso]
    exact hC_par hsq_pos hsq_le1 hsmall z_orth hz_orth_norm

/-! #### Finite Sum of Ridge Atoms Gadget -/

/-- Multi-atom `MLPInvertibleCouplingFlowNet` gadget approximating a step of size `Δt` along a
finite sum of `P` rank-1 `Real.tanh` ridge vector fields on $\mathbb{R}^M$ ($M \ge 2$). -/
noncomputable def ridgeSumGadget {M : ℕ} (hM : 2 ≤ M) :
    ∀ {P : ℕ}, (Fin P → EuclideanSpace ℝ (Fin M)) → (Fin P → EuclideanSpace ℝ (Fin M)) →
      (Fin P → ℝ) → ℝ → MLPInvertibleCouplingFlowNet M (6 * P)
  | 0, _, _, _, _ => ⟨Fin.elim0⟩
  | P + 1, dirs, weights, biases, Δt =>
      let prev := (ridgeSumGadget hM (fun r : Fin P ↦ dirs r.castSucc)
        (fun r : Fin P ↦ weights r.castSucc) (fun r : Fin P ↦ biases r.castSucc) Δt).append
        (ridgeAtomGadget hM (dirs (Fin.last P)) (weights (Fin.last P)) (biases (Fin.last P)) Δt)
      ⟨fun idx ↦ prev.blocks (Fin.cast (by ring) idx)⟩

/-- Quantitative $O(\Delta t^{3/2})$ uniform approximation bound for `ridgeSumGadget` on any
closed Euclidean ball $\|x\| \le R$ ($M \ge 2$). -/
theorem ridgeSumGadget_error_bound {M : ℕ} (hM : 2 ≤ M) :
    ∀ (P : ℕ) (dirs weights : Fin P → EuclideanSpace ℝ (Fin M)) (biases : Fin P → ℝ)
      (R : ℝ), 0 ≤ R →
      ∃ (C_sum : ℝ) (Δt_max : ℝ), 0 < C_sum ∧ 0 < Δt_max ∧
        ∀ {Δt : ℝ}, 0 < Δt → Δt ≤ Δt_max →
          ∀ x : EuclideanSpace ℝ (Fin M), ‖x‖ ≤ R →
            ‖(ridgeSumGadget hM dirs weights biases Δt).toNet.eval x -
              (x + ∑ r : Fin P,
                (Δt * Real.tanh (dotProduct (dirs r).ofLp x.ofLp + biases r)) • weights r)‖ ≤
              C_sum * (Real.sqrt Δt) ^ 3
  | 0, _, _, _, _, _ => by
      refine ⟨1, 1, zero_lt_one, zero_lt_one, fun {Δt} hΔt _ x _ ↦ ?_⟩
      change ‖x - (x + 0)‖ ≤ _
      simp only [add_zero, sub_self, norm_zero]
      positivity
  | P + 1, dirs, weights, biases, R, hR => by
      obtain ⟨C_prev, Δt_prev, hC_prev, hΔt_prev, hprev⟩ :=
        ridgeSumGadget_error_bound hM P (fun r ↦ dirs r.castSucc) (fun r ↦ weights r.castSucc)
          (fun r ↦ biases r.castSucc) R hR
      let W_sum : ℝ := ∑ r : Fin P, ‖weights r.castSucc‖
      let R_mid : ℝ := R + W_sum + 1
      let aL := dirs (Fin.last P)
      let wL := weights (Fin.last P)
      let βL := biases (Fin.last P)
      obtain ⟨C_atom, Δt_atom, hC_atom, hΔt_atom, hatom⟩ :=
        ridgeAtomGadget_error_bound hM aL wL βL R_mid (by positivity)
      let Δt_max : ℝ := min 1 (min Δt_prev (min Δt_atom ((C_prev + 1)⁻¹)))
      have hΔt_max_pos : 0 < Δt_max :=
        lt_min zero_lt_one (lt_min hΔt_prev (lt_min hΔt_atom (inv_pos.mpr (by positivity))))
      let C_lip : ℝ := ‖aL‖ * ‖wL‖ * (W_sum + C_prev)
      refine ⟨C_prev + C_atom + C_lip, Δt_max, by positivity, hΔt_max_pos,
        fun {Δt} hΔt hΔt_le x hx ↦ ?_⟩
      have hΔt_1 : Δt ≤ 1 := hΔt_le.trans (min_le_left _ _)
      have hΔt_p : Δt ≤ Δt_prev := hΔt_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hΔt_a : Δt ≤ Δt_atom :=
        hΔt_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hΔt_c : Δt ≤ (C_prev + 1)⁻¹ :=
        hΔt_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      let x_mid := (ridgeSumGadget hM (fun r : Fin P ↦ dirs r.castSucc)
        (fun r : Fin P ↦ weights r.castSucc) (fun r : Fin P ↦ biases r.castSucc) Δt).toNet.eval x
      let sum_prev : EuclideanSpace ℝ (Fin M) :=
        ∑ r : Fin P,
          (Δt * Real.tanh (dotProduct (dirs r.castSucc).ofLp x.ofLp + biases r.castSucc)) •
            weights r.castSucc
      have herr_prev : ‖x_mid - (x + sum_prev)‖ ≤ C_prev * (Real.sqrt Δt) ^ 3 :=
        hprev hΔt hΔt_p x hx
      have hsum_prev_norm : ‖sum_prev‖ ≤ Δt * W_sum := by
        calc ‖sum_prev‖
            ≤ ∑ r : Fin P,
                ‖(Δt * Real.tanh (dotProduct (dirs r.castSucc).ofLp x.ofLp + biases r.castSucc)) •
                  weights r.castSucc‖ := norm_sum_le _ _
          _ ≤ ∑ r : Fin P, Δt * ‖weights r.castSucc‖ := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hΔt]
              exact mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right hΔt.le (Real.abs_tanh_lt_one _).le) (norm_nonneg _)
          _ = Δt * W_sum := by rw [← Finset.mul_sum]
      have hsq_le_Δt : (Real.sqrt Δt) ^ 3 ≤ Δt := by
        have h1 : (Real.sqrt Δt) ^ 3 = Δt * Real.sqrt Δt := by
          calc (Real.sqrt Δt) ^ 3 = (Real.sqrt Δt) ^ 2 * Real.sqrt Δt := by ring
            _ = Δt * Real.sqrt Δt := by rw [Real.sq_sqrt hΔt.le]
        rw [h1]
        exact mul_le_of_le_one_right hΔt.le (Real.sqrt_le_one.mpr hΔt_1)
      have hx_mid_sub : ‖x_mid - x‖ ≤ Δt * (W_sum + C_prev) := by
        calc ‖x_mid - x‖ = ‖(x_mid - (x + sum_prev)) + sum_prev‖ := by congr 1; abel
          _ ≤ ‖x_mid - (x + sum_prev)‖ + ‖sum_prev‖ := norm_add_le _ _
          _ ≤ C_prev * Δt + Δt * W_sum :=
              add_le_add (herr_prev.trans (mul_le_mul_of_nonneg_left hsq_le_Δt hC_prev.le))
                hsum_prev_norm
          _ = Δt * (W_sum + C_prev) := by ring
      have hx_mid_norm : ‖x_mid‖ ≤ R_mid := by
        have hcp1 : C_prev * Δt ≤ 1 := by
          have hpos_cp : 0 < C_prev + 1 := by positivity
          have h1 : (C_prev + 1) * Δt ≤ 1 := by
            calc (C_prev + 1) * Δt
                ≤ (C_prev + 1) * (C_prev + 1)⁻¹ := mul_le_mul_of_nonneg_left hΔt_c hpos_cp.le
              _ = 1 := mul_inv_cancel₀ hpos_cp.ne'
          nlinarith
        have hW_nn : 0 ≤ W_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        calc ‖x_mid‖ = ‖x + (x_mid - x)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖x_mid - x‖ := norm_add_le _ _
          _ ≤ R + (W_sum * 1 + C_prev * Δt) := by nlinarith [hΔt_1, hW_nn]
          _ ≤ R + W_sum + 1 := by linarith
      have herr_atom := hatom hΔt hΔt_a x_mid hx_mid_norm
      -- Lipschitz bound on `(Δt * tanh(aL · y + βL)) • wL` between `x_mid` and `x`
      have hlip_last : ‖(Δt * Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL)) • wL -
          (Δt * Real.tanh (dotProduct aL.ofLp x.ofLp + βL)) • wL‖ ≤
          C_lip * (Real.sqrt Δt) ^ 3 := by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hΔt]
        have ht := lipschitz_tanh_sub (dotProduct aL.ofLp x_mid.ofLp + βL)
          (dotProduct aL.ofLp x.ofLp + βL)
        rw [show (dotProduct aL.ofLp x_mid.ofLp + βL) - (dotProduct aL.ofLp x.ofLp + βL) =
          dotProduct aL.ofLp (x_mid - x).ofLp by simp [dotProduct_sub]] at ht
        have hcs : |dotProduct aL.ofLp (x_mid - x).ofLp| ≤ ‖aL‖ * ‖x_mid - x‖ := by
          have hinn : dotProduct aL.ofLp (x_mid - x).ofLp = inner ℝ aL (x_mid - x) := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          rw [hinn]
          exact abs_real_inner_le_norm aL (x_mid - x)
        have hΔt_sq_le_cube : Δt ^ 2 ≤ (Real.sqrt Δt) ^ 3 := by
          have h1 : Δt ^ 2 = (Real.sqrt Δt) ^ 3 * Real.sqrt Δt := by
            have hs : (Real.sqrt Δt) ^ 2 = Δt := Real.sq_sqrt hΔt.le
            calc Δt ^ 2 = ((Real.sqrt Δt) ^ 2) ^ 2 := by rw [hs]
              _ = (Real.sqrt Δt) ^ 3 * Real.sqrt Δt := by ring
          rw [h1]
          exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr hΔt_1)
        calc Δt * |Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL) -
              Real.tanh (dotProduct aL.ofLp x.ofLp + βL)| * ‖wL‖
            ≤ Δt * (‖aL‖ * (Δt * (W_sum + C_prev))) * ‖wL‖ := by
              have h1 := ht.trans (hcs.trans (mul_le_mul_of_nonneg_left hx_mid_sub (norm_nonneg _)))
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hΔt.le) (norm_nonneg _)
          _ = C_lip * Δt ^ 2 := by dsimp [C_lip]; ring
          _ ≤ C_lip * (Real.sqrt Δt) ^ 3 :=
              mul_le_mul_of_nonneg_left hΔt_sq_le_cube (by dsimp [C_lip]; positivity)
      have heval_succ : (ridgeSumGadget hM dirs weights biases Δt).toNet.eval x =
          (ridgeAtomGadget hM aL wL βL Δt).toNet.eval x_mid := by
        dsimp only [ridgeSumGadget]
        rw [mlp_eval_cast_blocks (by ring), MLPInvertibleCouplingFlowNet.toNet_append_eval]
      rw [heval_succ, Fin.sum_univ_castSucc]
      have hdecomp : (ridgeAtomGadget hM aL wL βL Δt).toNet.eval x_mid -
          (x + (sum_prev + (Δt * Real.tanh (dotProduct aL.ofLp x.ofLp + βL)) • wL)) =
          ((ridgeAtomGadget hM aL wL βL Δt).toNet.eval x_mid -
            (x_mid + (Δt * Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL)) • wL)) +
          (x_mid - (x + sum_prev)) +
          ((Δt * Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL)) • wL -
            (Δt * Real.tanh (dotProduct aL.ofLp x.ofLp + βL)) • wL) := by abel
      change ‖(ridgeAtomGadget hM aL wL βL Δt).toNet.eval x_mid -
        (x + (sum_prev + (Δt * Real.tanh (dotProduct aL.ofLp x.ofLp + βL)) • wL))‖ ≤ _
      rw [hdecomp]
      calc ‖((ridgeAtomGadget hM aL wL βL Δt).toNet.eval x_mid -
              (x_mid + (Δt * Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL)) • wL)) +
            (x_mid - (x + sum_prev)) +
            ((Δt * Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL)) • wL -
              (Δt * Real.tanh (dotProduct aL.ofLp x.ofLp + βL)) • wL)‖
          ≤ ‖(ridgeAtomGadget hM aL wL βL Δt).toNet.eval x_mid -
              (x_mid + (Δt * Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL)) • wL)‖ +
            ‖x_mid - (x + sum_prev)‖ +
            ‖(Δt * Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL)) • wL -
              (Δt * Real.tanh (dotProduct aL.ofLp x.ofLp + βL)) • wL‖ := by
              linarith [norm_add_le
                (((ridgeAtomGadget hM aL wL βL Δt).toNet.eval x_mid -
                  (x_mid + (Δt * Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL)) • wL)) +
                  (x_mid - (x + sum_prev)))
                ((Δt * Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL)) • wL -
                  (Δt * Real.tanh (dotProduct aL.ofLp x.ofLp + βL)) • wL),
                norm_add_le
                  ((ridgeAtomGadget hM aL wL βL Δt).toNet.eval x_mid -
                    (x_mid + (Δt * Real.tanh (dotProduct aL.ofLp x_mid.ofLp + βL)) • wL))
                  (x_mid - (x + sum_prev))]
        _ ≤ C_atom * (Real.sqrt Δt) ^ 3 + C_prev * (Real.sqrt Δt) ^ 3 +
              C_lip * (Real.sqrt Δt) ^ 3 := add_le_add (add_le_add herr_atom herr_prev) hlip_last
        _ = (C_prev + C_atom + C_lip) * (Real.sqrt Δt) ^ 3 := by ring

end RidgeFlowGadgets

end Papers.arxiv_2402_15839
