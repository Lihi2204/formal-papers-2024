module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.GeneralSystem

/-!
# Nonlocal Error and Linear Lyapunov–Schmidt Theory (`P.error3`, `P.linear3`)

Formalizes the nonlocal Lyapunov–Schmidt operators `\tilde{\mathcal{E}}_1^*`,
`\tilde{\mathcal{E}}_2^*`, `\tilde{\mathcal{N}}_1^*`, `\tilde{\mathcal{N}}_2^*`, and
`\tilde{\mathbf{L}}_*^\perp` in Section `\ref{S.generalcase}` and proves Propositions
`\ref{P.error3}` and `\ref{P.linear3}` for Fernández–Medina–Pistoia (*Blowing-up solutions to
competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.tildeE1Star`, `tildeE2Star`, `tildeN1Star`, `tildeN2Star`:
  nonlocal error and nonlinear coupling operators (`\eqref{E.error3}`,
  `\eqref{E.nonlinearCoupling3}`, L1514–1523) and their symmetry invariance in `\tilde{X}_k` and
  `X_k`.
* `prop_error3`:
  Proposition `\ref{P.error3}` (`arXiv:2411.07951`, L1537–1543).
* `tildeL1Star`, `tildeLPerpStar`, `tildeLPerpStarEquiv`, `prop_linear3_bound`,
  `prop_linear3_prod_bound`:
  Proposition `\ref{P.linear3}` (`arXiv:2411.07951`, L1573–1579).

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.systemLyapunov-Schmidt3}`, `\eqref{E.error3}`, `\eqref{E.nonlinearCoupling3}`
    (L1504–1529): `tildeE1Star`, `tildeE2Star`, `tildeN1Star`, `tildeN2Star`,
    `L1StarDotH1_sub_tildeE1Star_sub_tildeN1Star`, `L2StarDotH1_sub_tildeE2Star_sub_tildeN2Star`.
  * Proposition `\ref{P.error3}` (L1537–1564): `prop_error3`.
  * Proposition `\ref{P.linear3}` (L1573–1585): `tildeL1Star`, `tildeLPerpStar`,
    `prop_linear3_bound`, `prop_linear3_prod_bound`, `tildeLPerpStarEquiv`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open ContinuousLinearMap EuclideanGeometry Filter InnerProductSpace MeasureTheory Metric Real Set
open TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

private lemma fact_dual_nl : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
  ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩

/-! ### 1. Symmetry Helpers and Nonlocal Operators `tildeE*`, `tildeN*` -/

/-- Almost-everywhere evaluation of `Sobolev.d1p0CompLinearIsometryEquiv T u`. -/
theorem embVal_d1p0Comp_nn (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u : DotH1) :
    embVal (Sobolev.d1p0CompLinearIsometryEquiv T u) =ᵐ[volume] fun x ↦ embVal u (T x) := by
  simpa only [embVal_def, emb6_def] using
    Sobolev.sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae (n := 3) (by omega) T u

private lemma d1p0Comp_comp_nn (T₁ T₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u : DotH1) :
    Sobolev.d1p0CompLinearIsometryEquiv T₁ (Sobolev.d1p0CompLinearIsometryEquiv T₂ u) =
      Sobolev.d1p0CompLinearIsometryEquiv (T₁.trans T₂) u := by
  apply eq_of_embVal_ae_eq
  filter_upwards [embVal_d1p0Comp_nn T₁ (Sobolev.d1p0CompLinearIsometryEquiv T₂ u),
    T₁.measurePreserving.quasiMeasurePreserving.ae_eq_comp (embVal_d1p0Comp_nn T₂ u),
    embVal_d1p0Comp_nn (T₁.trans T₂) u] with x hx1 hx2 hx3
  simp only [Function.comp_apply, LinearIsometryEquiv.trans_apply] at hx2 hx3
  rw [hx1, hx2, hx3]

private lemma d1p0Comp_refl_nn (u : DotH1) :
    Sobolev.d1p0CompLinearIsometryEquiv
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) u = u := by
  apply eq_of_embVal_ae_eq
  filter_upwards [embVal_d1p0Comp_nn
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) u] with x hx
  simpa only [LinearIsometryEquiv.coe_refl, id_eq] using hx

private lemma rot_trans_nn (θ₁ θ₂ : ℝ) : (rot θ₁).trans (rot θ₂) = rot (θ₁ + θ₂) :=
  LinearIsometryEquiv.ext fun x ↦ by
    dsimp only [LinearIsometryEquiv.trans_apply]
    rw [rot_add, add_comm θ₂ θ₁]

private lemma d1p0Comp_congr_op
    {T₁ T₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : T₁ = T₂) (u : DotH1) :
    Sobolev.d1p0CompLinearIsometryEquiv T₁ u = Sobolev.d1p0CompLinearIsometryEquiv T₂ u :=
  congrArg (fun T ↦ Sobolev.d1p0CompLinearIsometryEquiv T u) h

private lemma rotPolyOp_apply_nn (m k : ℕ) (r : Fin (m - 1)) (w : DotH1) :
    rotPolyOp m k r w = Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) w := by
  rw [rotPolyOp_def]

private lemma kelvin_d1p0Comp_comm_nn
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (u : DotH1) :
    Sobolev.kelvinD1p0Equiv 3 (by omega) (Sobolev.d1p0CompLinearIsometryEquiv T u) =
      Sobolev.d1p0CompLinearIsometryEquiv T (Sobolev.kelvinD1p0Equiv 3 (by omega) u) := by
  have hembK (w : DotH1) :
      embVal (Sobolev.kelvinD1p0Equiv 3 (by omega) w) =ᵐ[volume] kelvinTransform (embVal w) := by
    simpa only [embVal_def, emb6_def] using
      Sobolev.sobolevEmbeddingL_kelvinD1p0Equiv_ae 3 (by omega) inv_sobolevConjugate_three w
  apply eq_of_embVal_ae_eq
  have hT_ne : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [hembK (Sobolev.d1p0CompLinearIsometryEquiv T u),
    Sobolev.kelvinTransform_ae_eq_of_ae_eq (embVal_d1p0Comp_nn T u) (μ := volume),
    embVal_d1p0Comp_nn T (Sobolev.kelvinD1p0Equiv 3 (by omega) u),
    T.measurePreserving.quasiMeasurePreserving.ae_eq_comp (hembK u), hT_ne] with
    x hx1 hx2 hx3 hx4 hx0
  simp only [Function.comp_apply] at hx4
  have hTx0 : T x ≠ 0 := fun h ↦ hx0 (T.injective (h.trans T.map_zero.symm))
  have hinv : inversion 0 1 (T x) = T (inversion 0 1 x) := by
    simp only [inversion, dist_zero_right, T.norm_map, vsub_eq_sub, vadd_eq_add, sub_zero,
      add_zero, map_smul]
  rw [hx1, hx2, hx3, hx4, kelvinTransform_of_ne_zero _ hx0, kelvinTransform_of_ne_zero _ hTx0,
    T.norm_map, hinv]

private lemma d1p0Comp_reflX2_rotPolyOp {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) {w : DotH1}
    (hw : w ∈ Xk k) (r : Fin (m - 1)) :
    let _ : NeZero (m - 1) := ⟨by omega⟩
    Sobolev.d1p0CompLinearIsometryEquiv reflX2 (rotPolyOp m k r w) = rotPolyOp m k (-r) w := by
  have _ := hk
  let _ : NeZero (m - 1) := ⟨by omega⟩
  have hq_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hw2, _, hw_rot, _⟩ := mem_Xk_iff.mp hw
  have h_comm (θ : ℝ) : reflX2.trans (rot θ) = (rot (-θ)).trans reflX2 :=
    LinearIsometryEquiv.ext fun x ↦ by
      dsimp only [LinearIsometryEquiv.trans_apply]
      rw [reflX2_rot (-θ) x, neg_neg]
  by_cases hr0 : r = 0
  · subst hr0
    have h0 : rotPolyOp m k (0 : Fin (m - 1)) w = w := rotPolyOp_zero w
    have hn : (-0 : Fin (m - 1)) = 0 := neg_zero
    exact (congrArg (Sobolev.d1p0CompLinearIsometryEquiv reflX2) h0).trans
      (hw2.trans (h0.symm.trans (congrArg (fun s ↦ rotPolyOp m k s w) hn.symm)))
  · have hval : ((-r : Fin (m - 1)) : ℕ) = (m - 1) - (r : ℕ) := by
      simp only [Fin.val_neg, hr0, ↓reduceIte]
    have h_rot_cancel : (rot (-(2 * Real.pi / k))).trans (rot (2 * Real.pi / k)) =
        LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (rot_trans_nn _ _).trans ((congrArg rot (neg_add_cancel _)).trans rot_zero)
    have hw_inv : Sobolev.d1p0CompLinearIsometryEquiv (rot (-(2 * Real.pi / k))) w = w :=
      (congrArg (Sobolev.d1p0CompLinearIsometryEquiv (rot (-(2 * Real.pi / k)))) hw_rot).symm.trans
        ((d1p0Comp_comp_nn _ _ w).trans
          ((d1p0Comp_congr_op h_rot_cancel w).trans (d1p0Comp_refl_nn w)))
    let θ := ((r : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (2 * Real.pi / k)
    let θ_neg := (((-r : Fin (m - 1)) : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (2 * Real.pi / k)
    have hang : -θ = θ_neg + -(2 * Real.pi / k) := by
      dsimp only [θ, θ_neg]
      rw [hval, Nat.cast_sub r.isLt.le]
      field_simp [hq_ne]; ring
    have h_op1 : rotPolyOp m k r w = Sobolev.d1p0CompLinearIsometryEquiv (rot θ) w :=
      (rotPolyOp_apply_nn m k r w).trans (d1p0Comp_congr_op (rotPoly_def (m - 1) k r) w)
    have h_op2 : rotPolyOp m k (-r) w = Sobolev.d1p0CompLinearIsometryEquiv (rot θ_neg) w :=
      (rotPolyOp_apply_nn m k (-r) w).trans (d1p0Comp_congr_op (rotPoly_def (m - 1) k (-r)) w)
    have h_ang_op : rot (-θ) = (rot θ_neg).trans (rot (-(2 * Real.pi / k))) :=
      (congrArg rot hang).trans (rot_trans_nn θ_neg (-(2 * Real.pi / k))).symm
    exact (congrArg (Sobolev.d1p0CompLinearIsometryEquiv reflX2) h_op1).trans
      ((d1p0Comp_comp_nn reflX2 (rot θ) w).trans
        ((d1p0Comp_congr_op (h_comm θ) w).trans
          ((d1p0Comp_comp_nn (rot (-θ)) reflX2 w).symm.trans
            ((congrArg (Sobolev.d1p0CompLinearIsometryEquiv (rot (-θ))) hw2).trans
              ((d1p0Comp_congr_op h_ang_op w).trans
                ((d1p0Comp_comp_nn (rot θ_neg) (rot (-(2 * Real.pi / k))) w).symm.trans
                  ((congrArg (Sobolev.d1p0CompLinearIsometryEquiv (rot θ_neg)) hw_inv).trans
                    h_op2.symm)))))))

private lemma d1p0Comp_reflX3_rotPolyOp {m k : ℕ} {w : DotH1} (hw : w ∈ Xk k)
    (r : Fin (m - 1)) :
    Sobolev.d1p0CompLinearIsometryEquiv reflX3 (rotPolyOp m k r w) = rotPolyOp m k r w := by
  have hw3 := (mem_Xk_iff.mp hw).2.1
  let θ := ((r : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (2 * Real.pi / k)
  have h_comm : reflX3.trans (rot θ) = (rot θ).trans reflX3 :=
    LinearIsometryEquiv.ext fun x ↦ (reflX3_rot θ x).symm
  have h_op : rotPolyOp m k r w = Sobolev.d1p0CompLinearIsometryEquiv (rot θ) w :=
    (rotPolyOp_apply_nn m k r w).trans (d1p0Comp_congr_op (rotPoly_def (m - 1) k r) w)
  exact (congrArg (Sobolev.d1p0CompLinearIsometryEquiv reflX3) h_op).trans
    ((d1p0Comp_comp_nn reflX3 (rot θ) w).trans
      ((d1p0Comp_congr_op h_comm w).trans
        ((d1p0Comp_comp_nn (rot θ) reflX3 w).symm.trans
          ((congrArg (Sobolev.d1p0CompLinearIsometryEquiv (rot θ)) hw3).trans h_op.symm))))

private lemma d1p0Comp_rot2pi_rotPolyOp {m k : ℕ} {w : DotH1} (hw : w ∈ Xk k)
    (r : Fin (m - 1)) :
    Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ))) (rotPolyOp m k r w) =
      rotPolyOp m k r w := by
  have hw_rot := (mem_Xk_iff.mp hw).2.2.1
  let θ := ((r : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) * (2 * Real.pi / k)
  have h_comm : (rot (2 * Real.pi / (k : ℝ))).trans (rot θ) =
      (rot θ).trans (rot (2 * Real.pi / (k : ℝ))) := by
    rw [rot_trans_nn, rot_trans_nn, add_comm]
  have h_op : rotPolyOp m k r w = Sobolev.d1p0CompLinearIsometryEquiv (rot θ) w :=
    (rotPolyOp_apply_nn m k r w).trans (d1p0Comp_congr_op (rotPoly_def (m - 1) k r) w)
  exact (congrArg (Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ)))) h_op).trans
    ((d1p0Comp_comp_nn _ (rot θ) w).trans
      ((d1p0Comp_congr_op h_comm w).trans
        ((d1p0Comp_comp_nn (rot θ) _ w).symm.trans
          ((congrArg (Sobolev.d1p0CompLinearIsometryEquiv (rot θ)) hw_rot).trans h_op.symm))))

private lemma kelvin_rotPolyOp {m k : ℕ} {w : DotH1} (hw : w ∈ Xk k) (r : Fin (m - 1)) :
    Sobolev.kelvinD1p0Equiv 3 (by omega) (rotPolyOp m k r w) = rotPolyOp m k r w := by
  rw [rotPolyOp_apply_nn]
  exact (kelvin_d1p0Comp_comm_nn (rotPoly (m - 1) k r) w).trans
    (congrArg (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r)) (mem_Xk_iff.mp hw).2.2.2)

private lemma lie_d1p0_map_sum {ι : Type*} (L : DotH1 ≃ₗᵢ[ℝ] DotH1) (s : Finset ι)
    (f : ι → DotH1) : L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) :=
  map_sum L.toLinearMap f s

private lemma sum_posPartBilinRiesz_rotPolyOp_mem_tildeXk {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    {u w : DotH1} (hu : u ∈ tildeXk m k) (hw : w ∈ Xk k) :
    (∑ r : Fin (m - 1), posPartBilinRiesz u (rotPolyOp m k r w)) ∈ tildeXk m k := by
  have hq : 2 ≤ m - 1 := by omega
  let _ : NeZero (m - 1) := ⟨by omega⟩
  obtain ⟨huX, huR⟩ := mem_tildeXk_iff.mp hu
  obtain ⟨hu2, hu3, hu_rot, huK⟩ := mem_Xk_iff.mp huX
  have h_r2 : Sobolev.d1p0CompLinearIsometryEquiv reflX2
      (∑ r : Fin (m - 1), posPartBilinRiesz u (rotPolyOp m k r w)) =
      ∑ r : Fin (m - 1), posPartBilinRiesz u (rotPolyOp m k r w) := by
    rw [lie_d1p0_map_sum]
    have h_term : ∀ r : Fin (m - 1),
        Sobolev.d1p0CompLinearIsometryEquiv reflX2 (posPartBilinRiesz u (rotPolyOp m k r w)) =
          posPartBilinRiesz u (rotPolyOp m k (-r) w) := fun r ↦
      (d1p0Comp_posPartBilinRiesz reflX2 u (rotPolyOp m k r w)).trans
        (congrArg₂ posPartBilinRiesz hu2 (d1p0Comp_reflX2_rotPolyOp hm hk hw r))
    exact Fintype.sum_equiv (Equiv.neg (Fin (m - 1))) _ _ h_term
  have h_r3 : Sobolev.d1p0CompLinearIsometryEquiv reflX3
      (∑ r : Fin (m - 1), posPartBilinRiesz u (rotPolyOp m k r w)) =
      ∑ r : Fin (m - 1), posPartBilinRiesz u (rotPolyOp m k r w) := by
    rw [lie_d1p0_map_sum]
    exact Finset.sum_congr rfl fun r _ ↦
      (d1p0Comp_posPartBilinRiesz reflX3 u (rotPolyOp m k r w)).trans
        (congrArg₂ posPartBilinRiesz hu3 (d1p0Comp_reflX3_rotPolyOp hw r))
  have h_rot : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ)))
      (∑ r : Fin (m - 1), posPartBilinRiesz u (rotPolyOp m k r w)) =
      ∑ r : Fin (m - 1), posPartBilinRiesz u (rotPolyOp m k r w) := by
    rw [lie_d1p0_map_sum]
    exact Finset.sum_congr rfl fun r _ ↦
      (d1p0Comp_posPartBilinRiesz _ u (rotPolyOp m k r w)).trans
        (congrArg₂ posPartBilinRiesz hu_rot (d1p0Comp_rot2pi_rotPolyOp hw r))
  have h_kel : Sobolev.kelvinD1p0Equiv 3 (by omega)
      (∑ r : Fin (m - 1), posPartBilinRiesz u (rotPolyOp m k r w)) =
      ∑ r : Fin (m - 1), posPartBilinRiesz u (rotPolyOp m k r w) := by
    rw [lie_d1p0_map_sum]
    exact Finset.sum_congr rfl fun r _ ↦
      (kelvin_posPartBilinRiesz u (rotPolyOp m k r w)).trans
        (congrArg₂ posPartBilinRiesz huK (kelvin_rotPolyOp hw r))
  refine mem_tildeXk_iff.mpr ⟨mem_Xk_iff.mpr ⟨h_r2, h_r3, h_rot, h_kel⟩, fun s ↦ ?_⟩
  rw [lie_d1p0_map_sum]
  have hw_rot := (mem_Xk_iff.mp hw).2.2.1
  have h_shift : ∀ r : Fin (m - 1),
      Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k s)
        (posPartBilinRiesz u (rotPolyOp m k r w)) =
        posPartBilinRiesz u (rotPolyOp m k (r + s) w) := fun r ↦ by
    have h_rot_add : Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k s) (rotPolyOp m k r w) =
        rotPolyOp m k (r + s) w :=
      (congrArg (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k s))
        (rotPolyOp_apply_nn m k r w)).trans
        ((d1p0Comp_rotPoly_add hq hk hw_rot r s).trans (rotPolyOp_apply_nn m k (r + s) w).symm)
    exact (d1p0Comp_posPartBilinRiesz (rotPoly (m - 1) k s) u (rotPolyOp m k r w)).trans
      (congrArg₂ posPartBilinRiesz (huR s) h_rot_add)
  exact Fintype.sum_equiv (Equiv.addRight s) _ _ h_shift

private lemma filter_posPartBilinRiesz_rotPolyOp_mem_Xk {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    {v w : DotH1} (hv : v ∈ Xk k) (hw : w ∈ Xk k) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
      posPartBilinRiesz v (rotPolyOp m k r w)) ∈ Xk k := by
  let _ : NeZero (m - 1) := ⟨by omega⟩
  obtain ⟨hv2, hv3, hv_rot, hvK⟩ := mem_Xk_iff.mp hv
  let S := Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0)
  have h_r2 : Sobolev.d1p0CompLinearIsometryEquiv reflX2
      (∑ r ∈ S, posPartBilinRiesz v (rotPolyOp m k r w)) =
      ∑ r ∈ S, posPartBilinRiesz v (rotPolyOp m k r w) := by
    rw [lie_d1p0_map_sum]
    have h_term : ∀ r : Fin (m - 1),
        Sobolev.d1p0CompLinearIsometryEquiv reflX2 (posPartBilinRiesz v (rotPolyOp m k r w)) =
          posPartBilinRiesz v (rotPolyOp m k (-r) w) := fun r ↦
      (d1p0Comp_posPartBilinRiesz reflX2 v (rotPolyOp m k r w)).trans
        (congrArg₂ posPartBilinRiesz hv2 (d1p0Comp_reflX2_rotPolyOp hm hk hw r))
    refine Finset.sum_bij (fun r _ ↦ -r) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ (fun r _ ↦ h_term r)
    · intro r hr
      have hr0 : r ≠ 0 := fun h ↦ (Finset.mem_filter.mp hr).2 (by simp [h])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hr0 (neg_eq_zero.mp (Fin.ext h))⟩
    · intro r hr
      have hr0 : r ≠ 0 := fun h ↦ (Finset.mem_filter.mp hr).2 (by simp [h])
      exact ⟨-r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h ↦ hr0 (neg_eq_zero.mp (Fin.ext h))⟩, neg_neg r⟩
  have h_r3 : Sobolev.d1p0CompLinearIsometryEquiv reflX3
      (∑ r ∈ S, posPartBilinRiesz v (rotPolyOp m k r w)) =
      ∑ r ∈ S, posPartBilinRiesz v (rotPolyOp m k r w) := by
    rw [lie_d1p0_map_sum]
    exact Finset.sum_congr rfl fun r _ ↦
      (d1p0Comp_posPartBilinRiesz reflX3 v (rotPolyOp m k r w)).trans
        (congrArg₂ posPartBilinRiesz hv3 (d1p0Comp_reflX3_rotPolyOp hw r))
  have h_rot : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ)))
      (∑ r ∈ S, posPartBilinRiesz v (rotPolyOp m k r w)) =
      ∑ r ∈ S, posPartBilinRiesz v (rotPolyOp m k r w) := by
    rw [lie_d1p0_map_sum]
    exact Finset.sum_congr rfl fun r _ ↦
      (d1p0Comp_posPartBilinRiesz _ v (rotPolyOp m k r w)).trans
        (congrArg₂ posPartBilinRiesz hv_rot (d1p0Comp_rot2pi_rotPolyOp hw r))
  have h_kel : Sobolev.kelvinD1p0Equiv 3 (by omega)
      (∑ r ∈ S, posPartBilinRiesz v (rotPolyOp m k r w)) =
      ∑ r ∈ S, posPartBilinRiesz v (rotPolyOp m k r w) := by
    rw [lie_d1p0_map_sum]
    exact Finset.sum_congr rfl fun r _ ↦
      (kelvin_posPartBilinRiesz v (rotPolyOp m k r w)).trans
        (congrArg₂ posPartBilinRiesz hvK (kelvin_rotPolyOp hw r))
  exact mem_Xk_iff.mpr ⟨h_r2, h_r3, h_rot, h_kel⟩

/-- First nonlocal error operator `\tilde{\mathcal{E}}_1^*` (`\eqref{E.error3}`, L1515):
`\mathcal{E}_1^* + (-Δ)⁻¹(β U² ∑_{r=2}^q V_r³)`. -/
def tildeE1Star (m k : ℕ) (t β : ℝ) : DotH1 :=
  E1Star k t β +
    ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
      β • posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β))

/-- Unfolding lemma for `tildeE1Star`. -/
theorem tildeE1Star_def (m k : ℕ) (t β : ℝ) :
    tildeE1Star m k t β =
      E1Star k t β +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          β • posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β)) := by rfl

/-- Second nonlocal error operator `\tilde{\mathcal{E}}_2^*` (`\eqref{E.error3}`, L1515):
`\mathcal{E}_2^* + (-Δ)⁻¹(α V² ∑_{r=2}^q V_r³)`. -/
def tildeE2Star (m k : ℕ) (α t β : ℝ) : DotH1 :=
  E2Star k t β +
    ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
      α • posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))

/-- Unfolding lemma for `tildeE2Star`. -/
theorem tildeE2Star_def (m k : ℕ) (α t β : ℝ) :
    tildeE2Star m k α t β =
      E2Star k t β +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          α • posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β)) := by rfl

/-- First nonlocal nonlinear coupling operator `\tilde{\mathcal{N}}_1^*`
(`\eqref{E.nonlinearCoupling3}`, L1520). -/
def tildeN1Star (m k : ℕ) (t β : ℝ) (φ ψ : DotH1) : DotH1 :=
  N1Star k t β φ ψ +
    ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
      β • (posPartBilinRiesz (U_D1p0 + φ) (rotPolyOp m k r (VD1p0 k t β + ψ)) -
        posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β)))

/-- Unfolding lemma for `tildeN1Star`. -/
theorem tildeN1Star_def (m k : ℕ) (t β : ℝ) (φ ψ : DotH1) :
    tildeN1Star m k t β φ ψ =
      N1Star k t β φ ψ +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          β • (posPartBilinRiesz (U_D1p0 + φ) (rotPolyOp m k r (VD1p0 k t β + ψ)) -
            posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β))) := by rfl

/-- Second nonlocal nonlinear coupling operator `\tilde{\mathcal{N}}_2^*`
(`\eqref{E.nonlinearCoupling3}`, L1521). -/
def tildeN2Star (m k : ℕ) (α t β : ℝ) (φ ψ : DotH1) : DotH1 :=
  N2Star k t β φ ψ +
    ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
      α • (posPartBilinRiesz (VD1p0 k t β + ψ) (rotPolyOp m k r (VD1p0 k t β + ψ)) -
        posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β)))

/-- Unfolding lemma for `tildeN2Star`. -/
theorem tildeN2Star_def (m k : ℕ) (α t β : ℝ) (φ ψ : DotH1) :
    tildeN2Star m k α t β φ ψ =
      N2Star k t β φ ψ +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          α • (posPartBilinRiesz (VD1p0 k t β + ψ) (rotPolyOp m k r (VD1p0 k t β + ψ)) -
            posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))) := by rfl

@[simp]
theorem tildeN1Star_zero (m k : ℕ) (t β : ℝ) : tildeN1Star m k t β 0 0 = 0 := by
  simp [tildeN1Star, N1Star_zero]

@[simp]
theorem tildeN2Star_zero (m k : ℕ) (α t β : ℝ) : tildeN2Star m k α t β 0 0 = 0 := by
  simp [tildeN2Star, N2Star_zero]

private lemma E1Star_eq_smul_posPartBilinRiesz (k : ℕ) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) :
    E1Star k t β = β • posPartBilinRiesz U_D1p0 (VD1p0 k t β) := by
  apply ext_inner_right ℝ; intro w
  rw [E1Star_of_pos k ht hβ, inner_rieszInv_toLp, real_inner_smul_left, inner_posPartBilinRiesz,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [embVal_U_D1p0_ae, embVal_VD1p0_ae ht hβ] with x hux hvx
  rw [E1_def, hux, hvx, max_eq_left (U_nonneg x), max_eq_left (V_nonneg ht.le hβ x)]
  ring

private lemma finset_sum_zero_add_filter_ne_zero {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : Fin q → M) :
    f 0 + (∑ r ∈ Finset.univ.filter (fun r : Fin q ↦ (r : ℕ) ≠ 0), f r) = ∑ r : Fin q, f r := by
  classical
  have h_eq : Finset.univ.filter (fun r : Fin q ↦ (r : ℕ) ≠ 0) = Finset.univ.erase 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h h0 ↦ h (by rw [h0]; rfl), fun h h0 ↦ h (Fin.ext h0)⟩
  rw [h_eq, Finset.add_sum_erase _ _ (Finset.mem_univ 0)]

/-- Exact identity `tildeE1Star = β • ∑_{r : Fin (m - 1)} posPartBilinRiesz U_D1p0 (V_r)`. -/
theorem tildeE1Star_eq_sum {m k : ℕ} (hm : 3 ≤ m) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) :
    tildeE1Star m k t β =
      β • ∑ r : Fin (m - 1), posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β)) := by
  let _ : NeZero (m - 1) := ⟨by omega⟩
  rw [tildeE1Star, E1Star_eq_smul_posPartBilinRiesz k ht hβ, Finset.smul_sum]
  have h0 : β • posPartBilinRiesz U_D1p0 (VD1p0 k t β) =
      β • posPartBilinRiesz U_D1p0 (rotPolyOp m k 0 (VD1p0 k t β)) := by
    rw [rotPolyOp_zero (m := m) (k := k) (VD1p0 k t β)]
  rw [h0]
  exact finset_sum_zero_add_filter_ne_zero
    (fun r ↦ β • posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β)))

/-- Exact weak integral formula for `tildeE2Star` (`\eqref{E.error3}`, L1515, L1696):
`⟪tildeE2Star, w⟫ = ∫ (V⁵ - ∑_j U_{t,j}⁵ + β U³ V²) w + α ∑_{r ≠ 0} ∫ V² V_r³ w`. -/
theorem inner_tildeE2Star (m k : ℕ) (α : ℝ) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (w : DotH1) :
    ⟪tildeE2Star m k α t β, w⟫_ℝ =
      (∫ x, E2 k t β x * embVal w x) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          α * ∫ x, V k t β x ^ 2 * V k t β (rotPoly (m - 1) k r x) ^ 3 * embVal w x := by
  rw [tildeE2Star, inner_add_left, E2Star_of_pos k ht hβ, inner_rieszInv_toLp, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [real_inner_smul_left, inner_posPartBilinRiesz]
  congr 1
  have h_emb_r : embVal (rotPolyOp m k r (VD1p0 k t β)) =ᵐ[volume]
      fun x ↦ V k t β (rotPoly (m - 1) k r x) := by
    rw [rotPolyOp_def]
    filter_upwards [embVal_d1p0Comp_nn (rotPoly (m - 1) k r) (VD1p0 k t β),
      (rotPoly (m - 1) k r).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (embVal_VD1p0_ae ht hβ)] with x hx1 hx2
    simp only [Function.comp_apply] at hx2
    exact hx1.trans hx2
  refine integral_congr_ae ?_
  filter_upwards [embVal_VD1p0_ae ht hβ, h_emb_r] with x hvx hvrx
  rw [hvx, hvrx, max_eq_left (V_nonneg ht.le hβ x), max_eq_left (V_nonneg ht.le hβ _)]

/-- Exact identity connecting `L1StarDotH1 φ - tildeE1Star - tildeN1Star` to the first nonlocal
PDE residual (`\eqref{E.systemLyapunov-Schmidt3}`, L1507–1523). -/
theorem L1StarDotH1_sub_tildeE1Star_sub_tildeN1Star {m : ℕ} (hm : 3 ≤ m) (k : ℕ) {t β : ℝ}
    (ht : 0 < t) (hβ : β < -Real.sqrt 2) (φ ψ : DotH1) :
    L1StarDotH1 φ - tildeE1Star m k t β - tildeN1Star m k t β φ ψ =
      (U_D1p0 + φ) - posPartBilinRiesz (U_D1p0 + φ) (U_D1p0 + φ) -
        ∑ r : Fin (m - 1),
          β • posPartBilinRiesz (U_D1p0 + φ) (rotPolyOp m k r (VD1p0 k t β + ψ)) := by
  let _ : NeZero (m - 1) := ⟨by omega⟩
  have h_base := L1StarDotH1_sub_E1Star_sub_N1Star k ht hβ φ ψ
  have h_split := finset_sum_zero_add_filter_ne_zero
    (fun r : Fin (m - 1) ↦
      β • posPartBilinRiesz (U_D1p0 + φ) (rotPolyOp m k r (VD1p0 k t β + ψ)))
  rw [rotPolyOp_zero (m := m) (k := k) (VD1p0 k t β + ψ)] at h_split
  rw [tildeE1Star, tildeN1Star, ← h_split]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have h_rearr : L1StarDotH1 φ -
      (E1Star k t β +
        ∑ x ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          β • posPartBilinRiesz U_D1p0 (rotPolyOp m k x (VD1p0 k t β))) -
      (N1Star k t β φ ψ +
        ((∑ x ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
            β • posPartBilinRiesz (U_D1p0 + φ) (rotPolyOp m k x (VD1p0 k t β + ψ))) -
          ∑ x ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
            β • posPartBilinRiesz U_D1p0 (rotPolyOp m k x (VD1p0 k t β)))) =
      (L1StarDotH1 φ - E1Star k t β - N1Star k t β φ ψ) -
        ∑ x ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          β • posPartBilinRiesz (U_D1p0 + φ) (rotPolyOp m k x (VD1p0 k t β + ψ)) := by abel
  rw [h_rearr, h_base]
  abel

/-- Exact identity connecting `L2StarDotH1 ψ - tildeE2Star - tildeN2Star` to the second nonlocal
PDE residual (`\eqref{E.systemLyapunov-Schmidt3}`, L1507–1523). -/
theorem L2StarDotH1_sub_tildeE2Star_sub_tildeN2Star (m k : ℕ) (α : ℝ) {t β : ℝ}
    (ht : 0 < t) (hβ : β < -Real.sqrt 2) (φ ψ : DotH1) :
    L2StarDotH1 k t β ψ - tildeE2Star m k α t β - tildeN2Star m k α t β φ ψ =
      (VD1p0 k t β + ψ) - posPartBilinRiesz (VD1p0 k t β + ψ) (VD1p0 k t β + ψ) -
        β • posPartBilinRiesz (VD1p0 k t β + ψ) (U_D1p0 + φ) -
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          α • posPartBilinRiesz (VD1p0 k t β + ψ) (rotPolyOp m k r (VD1p0 k t β + ψ)) := by
  have h_base := L2StarDotH1_sub_E2Star_sub_N2Star k ht hβ φ ψ
  rw [tildeE2Star, tildeN2Star]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have h_rearr : L2StarDotH1 k t β ψ -
      (E2Star k t β +
        ∑ x ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          α • posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k x (VD1p0 k t β))) -
      (N2Star k t β φ ψ +
        ((∑ x ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
            α • posPartBilinRiesz (VD1p0 k t β + ψ) (rotPolyOp m k x (VD1p0 k t β + ψ))) -
          ∑ x ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
            α • posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k x (VD1p0 k t β)))) =
      (L2StarDotH1 k t β ψ - E2Star k t β - N2Star k t β φ ψ) -
        ∑ x ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          α • posPartBilinRiesz (VD1p0 k t β + ψ) (rotPolyOp m k x (VD1p0 k t β + ψ)) := by abel
  rw [h_rearr, h_base]

/-- `L1StarDotH1` preserves `\tilde{X}_k` for `m ≥ 3`, `k ≥ 1` (Proposition `\ref{P.linear3}`,
L1582). -/
theorem L1StarDotH1_mem_tildeXk {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) {φ : DotH1}
    (hφ : φ ∈ tildeXk m k) : L1StarDotH1 φ ∈ tildeXk m k := by
  rw [tildeXk_eq_Xk_mul hm hk] at hφ ⊢
  exact L1StarDotH1_mem_Xk hφ

/-- `tildeE1Star m k t β ∈ tildeXk m k` when `m ≥ 3`, `k ≥ 2`, `t > 0`, `β < -√2`, and
`t * δ_β ≤ 1` (L1636). -/
theorem tildeE1Star_mem_tildeXk {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) {t β : ℝ}
    (ht : 0 < t) (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) :
    tildeE1Star m k t β ∈ tildeXk m k := by
  rw [tildeE1Star_eq_sum hm ht hβ]
  exact (tildeXk m k).smul_mem β
    (sum_posPartBilinRiesz_rotPolyOp_mem_tildeXk hm (by omega)
      (U_D1p0_mem_tildeXk m k) (VD1p0_mem_Xk hk ht hβ htδ))

/-- `tildeE2Star m k α t β ∈ Xk k` when `m ≥ 3`, `k ≥ 2`, `t > 0`, `β < -√2`, and
`t * δ_β ≤ 1` (L1628). -/
theorem tildeE2Star_mem_Xk {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ) {t β : ℝ}
    (ht : 0 < t) (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) :
    tildeE2Star m k α t β ∈ Xk k := by
  rw [tildeE2Star, ← Finset.smul_sum]
  exact (Xk k).add_mem (E2Star_mem_Xk hk htδ)
    ((Xk k).smul_mem α
      (filter_posPartBilinRiesz_rotPolyOp_mem_Xk hm (by omega)
        (VD1p0_mem_Xk hk ht hβ htδ) (VD1p0_mem_Xk hk ht hβ htδ)))

/-- `tildeN1Star m k t β φ ψ ∈ tildeXk m k` when `φ ∈ tildeXk m k` and `ψ ∈ Xk k` (L1636). -/
theorem tildeN1Star_mem_tildeXk {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) {t β : ℝ}
    (ht : 0 < t) (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1)
    {φ ψ : DotH1} (hφ : φ ∈ tildeXk m k) (hψ : ψ ∈ Xk k) :
    tildeN1Star m k t β φ ψ ∈ tildeXk m k := by
  have h_id := L1StarDotH1_sub_tildeE1Star_sub_tildeN1Star hm k ht hβ φ ψ
  have h_solve : tildeN1Star m k t β φ ψ =
      L1StarDotH1 φ - tildeE1Star m k t β -
        ((U_D1p0 + φ) - posPartBilinRiesz (U_D1p0 + φ) (U_D1p0 + φ) -
          β • ∑ r : Fin (m - 1),
            posPartBilinRiesz (U_D1p0 + φ) (rotPolyOp m k r (VD1p0 k t β + ψ))) := by
    rw [← Finset.smul_sum] at h_id
    have h_zero : L1StarDotH1 φ - tildeE1Star m k t β - tildeN1Star m k t β φ ψ -
        ((U_D1p0 + φ) - posPartBilinRiesz (U_D1p0 + φ) (U_D1p0 + φ) -
          β • ∑ r : Fin (m - 1),
            posPartBilinRiesz (U_D1p0 + φ) (rotPolyOp m k r (VD1p0 k t β + ψ))) = 0 :=
      sub_eq_zero.mpr h_id
    have h_target : tildeN1Star m k t β φ ψ =
        (L1StarDotH1 φ - tildeE1Star m k t β -
          ((U_D1p0 + φ) - posPartBilinRiesz (U_D1p0 + φ) (U_D1p0 + φ) -
            β • ∑ r : Fin (m - 1),
              posPartBilinRiesz (U_D1p0 + φ) (rotPolyOp m k r (VD1p0 k t β + ψ)))) -
        (L1StarDotH1 φ - tildeE1Star m k t β - tildeN1Star m k t β φ ψ -
          ((U_D1p0 + φ) - posPartBilinRiesz (U_D1p0 + φ) (U_D1p0 + φ) -
            β • ∑ r : Fin (m - 1),
              posPartBilinRiesz (U_D1p0 + φ) (rotPolyOp m k r (VD1p0 k t β + ψ)))) := by abel
    rw [h_target, h_zero, sub_zero]
  rw [h_solve]
  have hu_mem : U_D1p0 + φ ∈ tildeXk m k := (tildeXk m k).add_mem (U_D1p0_mem_tildeXk m k) hφ
  have hv_mem : VD1p0 k t β + ψ ∈ Xk k := (Xk k).add_mem (VD1p0_mem_Xk hk ht hβ htδ) hψ
  exact (tildeXk m k).sub_mem
    ((tildeXk m k).sub_mem (L1StarDotH1_mem_tildeXk hm (by omega) hφ)
      (tildeE1Star_mem_tildeXk hm hk ht hβ htδ))
    ((tildeXk m k).sub_mem
      ((tildeXk m k).sub_mem hu_mem (posPartBilinRiesz_mem_tildeXk hu_mem hu_mem))
      ((tildeXk m k).smul_mem β
        (sum_posPartBilinRiesz_rotPolyOp_mem_tildeXk hm (by omega) hu_mem hv_mem)))

/-- `tildeN2Star m k α t β φ ψ ∈ Xk k` when `φ ∈ tildeXk m k` and `ψ ∈ Xk k` (L1628). -/
theorem tildeN2Star_mem_Xk {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ) {t β : ℝ}
    (ht : 0 < t) (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1)
    {φ ψ : DotH1} (hφ : φ ∈ tildeXk m k) (hψ : ψ ∈ Xk k) :
    tildeN2Star m k α t β φ ψ ∈ Xk k := by
  have hφX : φ ∈ Xk k := tildeXk_le_Xk m k hφ
  have hv_mem : VD1p0 k t β + ψ ∈ Xk k := (Xk k).add_mem (VD1p0_mem_Xk hk ht hβ htδ) hψ
  have hV0 : VD1p0 k t β ∈ Xk k := VD1p0_mem_Xk hk ht hβ htδ
  rw [tildeN2Star]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum]
  exact (Xk k).add_mem (N2Star_mem_Xk hk htδ hφX hψ)
    ((Xk k).sub_mem
      ((Xk k).smul_mem α
        (filter_posPartBilinRiesz_rotPolyOp_mem_Xk hm (by omega) hv_mem hv_mem))
      ((Xk k).smul_mem α
        (filter_posPartBilinRiesz_rotPolyOp_mem_Xk hm (by omega) hV0 hV0)))

/-! ### 2. Proposition `\ref{P.error3}` and Proposition `\ref{P.linear3}` -/

/-- Lower bound on `deltaBeta β` and upper bound on `|log (deltaBeta β)|` on `(β₀, -√2)`. -/
theorem deltaBeta_ge_and_log_le_of_gt {β₀ β : ℝ} (hβ₀ : β₀ < -Real.sqrt 2)
    (hgt : β₀ < β) (hβ : β < -Real.sqrt 2) :
    ((4 * |β₀|)⁻¹) ^ 4 ≤ deltaBeta β ∧ |Real.log (deltaBeta β)| ≤ 16 * |β₀| := by
  have _ := hβ₀
  have hδ := deltaBeta_pos hβ
  have hβ_neg : β < 0 := hβ.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
  have hβ₀_neg : β₀ < 0 := hgt.trans hβ_neg
  have habs_lt : |β| < |β₀| := by rw [abs_of_neg hβ_neg, abs_of_neg hβ₀_neg]; linarith
  have habs_pos : 0 < |β| := abs_pos.mpr hβ_neg.ne
  have habs0_pos : 0 < |β₀| := abs_pos.mpr hβ₀_neg.ne
  have h_inv_le : |β₀|⁻¹ ≤ -1 / β := by
    have h1 : |β₀|⁻¹ ≤ |β|⁻¹ := inv_anti₀ habs_pos habs_lt.le
    rwa [abs_of_neg hβ_neg, show (-β)⁻¹ = -1 / β by ring] at h1
  have h_log_ub : |Real.log (deltaBeta β)| ≤ 4 * deltaBeta β ^ (-(1 / 4 : ℝ)) := by
    rw [abs_log_deltaBeta_eq_neg_log hβ]
    have hr := Real.log_rpow hδ (-(1 / 4 : ℝ))
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hδ (-(1 / 4 : ℝ)))
    linarith
  have h_bal := sqrt_deltaBeta_mul_abs_log hβ
  have h_prod : Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)| ≤
      4 * deltaBeta β ^ (1 / 4 : ℝ) := by
    calc Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)|
        ≤ deltaBeta β ^ (1 / 2 : ℝ) * (4 * deltaBeta β ^ (-(1 / 4 : ℝ))) := by
          rw [← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left h_log_ub (Real.sqrt_nonneg _)
      _ = 4 * (deltaBeta β ^ (1 / 2 : ℝ) * deltaBeta β ^ (-(1 / 4 : ℝ))) := by ring
      _ = 4 * deltaBeta β ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hδ]; norm_num
  have h_r14 : (4 * |β₀|)⁻¹ ≤ deltaBeta β ^ (1 / 4 : ℝ) := by
    have h1 : |β₀|⁻¹ ≤ 4 * deltaBeta β ^ (1 / 4 : ℝ) := by linarith
    rw [mul_inv_rev]
    linarith
  have h_lo : ((4 * |β₀|)⁻¹) ^ 4 ≤ deltaBeta β := by
    calc ((4 * |β₀|)⁻¹) ^ 4
        ≤ (deltaBeta β ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h_r14 4
      _ = deltaBeta β := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hδ.le]
          norm_num
  have h_hi : |Real.log (deltaBeta β)| ≤ 16 * |β₀| := by
    have h_inv_r : deltaBeta β ^ (-(1 / 4 : ℝ)) ≤ 4 * |β₀| := by
      rw [Real.rpow_neg hδ.le]
      have h1 := inv_anti₀ (by positivity : 0 < (4 * |β₀|)⁻¹) h_r14
      rwa [inv_inv] at h1
    linarith
  exact ⟨h_lo, h_hi⟩

private lemma norm_posPartBilinRiesz_le_mul (u v : DotH1) :
    ‖posPartBilinRiesz u v‖ ≤ TauCeti.sharpSobolevConst 3 2 ^ 6 * ‖u‖ ^ 2 * ‖v‖ ^ 3 := by
  let _ := fact_dual_nl
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  let fn := fun x ↦ max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3
  have hu6 := memLp_posPart_six (memLp_embVal u)
  have hv6 := memLp_posPart_six (memLp_embVal v)
  have hfn : MemLp fn (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six hu6 hu6 hv6 hv6 hv6).ae_eq (ae_of_all _ fun _ ↦ by ring)
  have h_eq : posPartBilinRiesz u v = rieszInv (hfn.toLp fn) :=
    (eq_rieszInv_toLp_iff hfn).mpr (inner_posPartBilinRiesz u v)
  have hu_n : (eLpNorm (fun x ↦ max (embVal u x) 0) 6 volume).toReal ≤ S * ‖u‖ := by
    have hle : eLpNorm (fun x ↦ max (embVal u x) 0) 6 volume ≤ eLpNorm (embVal u) 6 volume :=
      eLpNorm_mono hu6.aestronglyMeasurable fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _)
    exact (ENNReal.toReal_mono (memLp_embVal u).eLpNorm_ne_top hle).trans
      (eLpNorm_six_embVal_toReal_le u)
  have hv_n : (eLpNorm (fun x ↦ max (embVal v x) 0) 6 volume).toReal ≤ S * ‖v‖ := by
    have hle : eLpNorm (fun x ↦ max (embVal v x) 0) 6 volume ≤ eLpNorm (embVal v) 6 volume :=
      eLpNorm_mono hv6.aestronglyMeasurable fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _)
    exact (ENNReal.toReal_mono (memLp_embVal v).eLpNorm_ne_top hle).trans
      (eLpNorm_six_embVal_toReal_le v)
  have hlp := norm_toLp_dual_le_mul_five_six hfn hu6 hu6 hv6 hv6 hv6 (c := 1) (by norm_num)
    (ae_of_all _ fun x ↦ by
      dsimp only [fn]
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg (le_max_right _ _) 2)
        (pow_nonneg (le_max_right _ _) 3)),
        abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
      exact le_of_eq (by ring))
  rw [h_eq]
  calc ‖rieszInv (hfn.toLp fn)‖
      ≤ S * ‖hfn.toLp fn‖ := norm_rieszInv_le _
    _ ≤ S * (1 * (S * ‖u‖) * (S * ‖u‖) * (S * ‖v‖) * (S * ‖v‖) * (S * ‖v‖)) := by
        gcongr; exact hlp.trans (by gcongr)
    _ = S ^ 6 * ‖u‖ ^ 2 * ‖v‖ ^ 3 := by ring

/-- `L^p` norm upper bound from an integral bound on `f ^ p` (`p ≥ 1`, `f ≥ 0`). -/
theorem eLpNorm_toReal_le_of_rpow_integral {p : ℝ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (hf_nn : ∀ x, 0 ≤ f x) {B : ℝ} (_hB : 0 ≤ B)
    (hint : ∫ x, f x ^ p ≤ B) :
    (eLpNorm f (ENNReal.ofReal p) volume).toReal ≤ B ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have hf_int : Integrable (fun x ↦ f x ^ p) volume := by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hf_nn _)] using
      hf.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  have h_lint : (∫⁻ x, ‖f x‖ₑ ^ p).toReal = ∫ x, f x ^ p := by
    have hcongr : (∫⁻ x, ‖f x‖ₑ ^ p) = ∫⁻ x, ENNReal.ofReal (f x ^ p) :=
      lintegral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        rw [Real.eNorm_of_nonneg (hf_nn x), ENNReal.ofReal_rpow_of_nonneg (hf_nn x) hp0.le])
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (hf_nn x) p),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) p)]
  rw [← ENNReal.toReal_rpow, h_lint]
  exact Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) p) hint
    (by positivity)

/-- Proposition `\ref{P.error3}` (`arXiv:2411.07951`, L1537–1543): for fixed `m ≥ 3`, `k ≥ 2`,
`α ∈ ℝ`, and `0 < a < b`, there exists `C > 0` such that
`‖tildeE1Star m k t β‖ + ‖tildeE2Star m k α t β‖ ≤ C * deltaBeta β * (1 + |β|)` for all
`β < -√2` and `t ∈ [a, b]`. -/
theorem prop_error3 {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b →
      ‖tildeE1Star m k t β‖ + ‖tildeE2Star m k α t β‖ ≤
        C * deltaBeta β * (1 + |β|) := by
  let _ := fact_dual_nl
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  obtain ⟨C_base, hC_base, hE_base⟩ := prop_error_star k hk ha hab
  obtain ⟨β₀, hβ₀, C_cr, hCcr, h_cr⟩ := integral_V_rpow_mul_V_rotPoly_rpow_le hm hk
    (p := 12 / 5) (q := 18 / 5) (by norm_num) (by norm_num) (by norm_num) ha hab
  have hβ₀_abs_pos : 0 < |β₀| := by
    have := one_lt_abs_of_lt_neg_sqrt_two hβ₀; positivity
  let δ_min : ℝ := ((4 * |β₀|)⁻¹) ^ 4
  have hδ_min_pos : 0 < δ_min := by dsimp only [δ_min]; positivity
  let C_e2_asymp : ℝ := S * (2 * C_cr) ^ (5 / 6 : ℝ)
  let C_e2_triv : ℝ := S ^ 6 * ((k : ℝ) * ‖U_D1p0‖) ^ 5 / δ_min
  let C_e2_one : ℝ := max C_e2_asymp C_e2_triv
  let C_tot : ℝ := (((m - 1 : ℕ) : ℝ) + 1) * C_base + ((m - 1 : ℕ) : ℝ) * |α| * C_e2_one + 1
  refine ⟨C_tot, by dsimp only [C_tot, C_e2_one, C_e2_asymp]; positivity,
    fun {β} hβ {t} ht ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have h_base := hE_base hβ ht
  have hE1_rot : ∀ r : Fin (m - 1),
      ‖β • posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β))‖ = ‖E1Star k t β‖ :=
    fun r ↦ by
      have h_eq : β • posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β)) =
          rotPolyOp m k r (E1Star k t β) := by
        rw [E1Star_eq_smul_posPartBilinRiesz k ht0 hβ, lie_d1p0_map_smul, rotPolyOp_def,
          d1p0Comp_posPartBilinRiesz _ U_D1p0, d1p0Comp_U_D1p0]
      rw [h_eq, LinearIsometryEquiv.norm_map]
  have hE1_bd : ‖tildeE1Star m k t β‖ ≤
      ((m - 1 : ℕ) : ℝ) * C_base * deltaBeta β * (1 + |β|) := by
    rw [tildeE1Star_eq_sum hm ht0 hβ, Finset.smul_sum]
    calc ‖∑ r : Fin (m - 1), β • posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β))‖
        ≤ ∑ r : Fin (m - 1), ‖β • posPartBilinRiesz U_D1p0 (rotPolyOp m k r (VD1p0 k t β))‖ :=
          norm_sum_le _ _
      _ = ((m - 1 : ℕ) : ℝ) * ‖E1Star k t β‖ := by
          simp_rw [hE1_rot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((m - 1 : ℕ) : ℝ) * (C_base * deltaBeta β * (1 + |β|)) :=
          mul_le_mul_of_nonneg_left
            ((le_add_of_nonneg_right (norm_nonneg _)).trans h_base) (Nat.cast_nonneg _)
      _ = ((m - 1 : ℕ) : ℝ) * C_base * deltaBeta β * (1 + |β|) := by ring
  have h_e2_r : ∀ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
      ‖posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))‖ ≤
        C_e2_one * deltaBeta β := fun r hr ↦ by
    have hr_ne : (r : ℕ) ≠ 0 := (Finset.mem_filter.mp hr).2
    rcases le_or_gt β β₀ with hle | hgt
    · let fn := fun x ↦ V k t β x ^ 2 * V k t β (rotPoly (m - 1) k r x) ^ 3
      have hm_v : MemLp (V k t β) 6 volume := memLp_V ht0 hβ
      have h_emb_r : embVal (rotPolyOp m k r (VD1p0 k t β)) =ᵐ[volume]
          fun x ↦ V k t β (rotPoly (m - 1) k r x) := by
        rw [rotPolyOp_def]
        filter_upwards [embVal_d1p0Comp_nn (rotPoly (m - 1) k r) (VD1p0 k t β),
          (rotPoly (m - 1) k r).measurePreserving.quasiMeasurePreserving.ae_eq_comp
            (embVal_VD1p0_ae ht0 hβ)] with x hx1 hx2
        simp only [Function.comp_apply] at hx2
        exact hx1.trans hx2
      have hm_vr : MemLp (fun x ↦ V k t β (rotPoly (m - 1) k r x)) 6 volume :=
        (memLp_embVal (rotPolyOp m k r (VD1p0 k t β))).ae_eq h_emb_r
      have hfn : MemLp fn (Sobolev.sobolevDualExp 3) volume :=
        (memLp_dual_of_five_memLp_six hm_v hm_v hm_vr hm_vr hm_vr).ae_eq
          (ae_of_all _ fun _ ↦ by dsimp only [fn]; ring)
      have h_eq : posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β)) =
          rieszInv (hfn.toLp fn) := by
        refine (eq_rieszInv_toLp_iff hfn).mpr fun w ↦ ?_
        rw [inner_posPartBilinRiesz]
        refine integral_congr_ae ?_
        filter_upwards [embVal_VD1p0_ae ht0 hβ, h_emb_r] with x hvx hvrx
        dsimp only [fn]
        rw [hvx, hvrx, max_eq_left (V_nonneg ht0.le hβ x), max_eq_left (V_nonneg ht0.le hβ _)]
      have h_dual_val : Sobolev.sobolevDualExp 3 = ENNReal.ofReal (6 / 5 : ℝ) :=
        Sobolev.sobolevDualExp_three
      have hfn' : MemLp fn (ENNReal.ofReal (6 / 5 : ℝ)) volume := h_dual_val ▸ hfn
      have h_int_65 : ∫ x, fn x ^ (6 / 5 : ℝ) ≤ 2 * C_cr * deltaBeta β ^ (6 / 5 : ℝ) := by
        have h_pt_eq : (fun x ↦ fn x ^ (6 / 5 : ℝ)) =
            fun x ↦ V k t β x ^ (12 / 5 : ℝ) *
              V k t β (rotPoly (m - 1) k r x) ^ (18 / 5 : ℝ) :=
          funext fun x ↦ by
            dsimp only [fn]
            rw [Real.mul_rpow (pow_nonneg (V_nonneg ht0.le hβ x) 2)
                (pow_nonneg (V_nonneg ht0.le hβ _) 3),
              ← Real.rpow_natCast (V k t β x) 2, ← Real.rpow_mul (V_nonneg ht0.le hβ x),
              ← Real.rpow_natCast (V k t β _) 3, ← Real.rpow_mul (V_nonneg ht0.le hβ _)]
            norm_num
        rw [h_pt_eq]
        refine (h_cr hle ht r hr_ne).trans ?_
        have hδ1 : deltaBeta β ≤ 1 :=
          (deltaBeta_lt_exp_neg_two hβ).le.trans (Real.exp_le_one_iff.mpr (by norm_num))
        have h95 : deltaBeta β ^ ((18 / 5 : ℝ) / 2) ≤ deltaBeta β ^ ((12 / 5 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
        have h12 : (12 / 5 : ℝ) / 2 = 6 / 5 := by norm_num
        rw [h12] at h95 ⊢
        nlinarith [Real.rpow_nonneg hδ.le (6 / 5 : ℝ)]
      have h_lp := eLpNorm_toReal_le_of_rpow_integral (by norm_num : (1 : ℝ) ≤ 6 / 5) hfn'
        (fun x ↦ mul_nonneg (pow_nonneg (V_nonneg ht0.le hβ x) 2)
          (pow_nonneg (V_nonneg ht0.le hβ _) 3)) (by positivity) h_int_65
      have h_norm_fn : ‖hfn.toLp fn‖ ≤ (2 * C_cr) ^ (5 / 6 : ℝ) * deltaBeta β := by
        rw [Lp.norm_toLp, h_dual_val]
        refine h_lp.trans_eq ?_
        rw [show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le,
          show (6 / 5 : ℝ) * (5 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
      rw [h_eq]
      calc ‖rieszInv (hfn.toLp fn)‖
          ≤ S * ‖hfn.toLp fn‖ := norm_rieszInv_le _
        _ ≤ S * ((2 * C_cr) ^ (5 / 6 : ℝ) * deltaBeta β) :=
            mul_le_mul_of_nonneg_left h_norm_fn hS.le
        _ = C_e2_asymp * deltaBeta β := by dsimp only [C_e2_asymp]; ring
        _ ≤ C_e2_one * deltaBeta β :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le
    · have hδ_ge : δ_min ≤ deltaBeta β := (deltaBeta_ge_and_log_le_of_gt hβ₀ hgt hβ).1
      have hV_norm : ‖VD1p0 k t β‖ ≤ (k : ℝ) * ‖U_D1p0‖ := by
        rw [VD1p0_def]
        refine (norm_sum_le _ _).trans ?_
        have h_u : ∀ j : Fin k, ‖UtjD1p0 k t β j‖ = ‖U_D1p0‖ := fun j ↦ by
          rw [UtjD1p0_def, norm_bubbleD1p0 (mul_pos ht0 hδ)]
        simp_rw [h_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_rfl
      have h_triv := norm_posPartBilinRiesz_le_mul (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))
      rw [LinearIsometryEquiv.norm_map] at h_triv
      have hV5 : S ^ 6 * ‖VD1p0 k t β‖ ^ 2 * ‖VD1p0 k t β‖ ^ 3 ≤
          S ^ 6 * ((k : ℝ) * ‖U_D1p0‖) ^ 5 := by
        calc S ^ 6 * ‖VD1p0 k t β‖ ^ 2 * ‖VD1p0 k t β‖ ^ 3
            = S ^ 6 * ‖VD1p0 k t β‖ ^ 5 := by ring
          _ ≤ S ^ 6 * ((k : ℝ) * ‖U_D1p0‖) ^ 5 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hV_norm 5) (pow_nonneg hS.le 6)
      calc ‖posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))‖
          ≤ S ^ 6 * ((k : ℝ) * ‖U_D1p0‖) ^ 5 := h_triv.trans hV5
        _ = C_e2_triv * δ_min := by
            dsimp only [C_e2_triv]; field_simp [hδ_min_pos.ne']
        _ ≤ C_e2_triv * deltaBeta β :=
            mul_le_mul_of_nonneg_left hδ_ge (by dsimp only [C_e2_triv]; positivity)
        _ ≤ C_e2_one * deltaBeta β :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  have hE2_bd : ‖tildeE2Star m k α t β‖ ≤
      (C_base + ((m - 1 : ℕ) : ℝ) * |α| * C_e2_one) * deltaBeta β * (1 + |β|) := by
    rw [tildeE2Star]
    have h1 : ‖E2Star k t β‖ ≤ C_base * deltaBeta β * (1 + |β|) :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans h_base
    have h2 : ‖∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          α • posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))‖ ≤
        ((m - 1 : ℕ) : ℝ) * |α| * C_e2_one * deltaBeta β * (1 + |β|) := by
      refine (norm_sum_le _ _).trans ?_
      have h_each : ∀ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          ‖α • posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))‖ ≤
            |α| * C_e2_one * deltaBeta β := fun r hr ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (h_e2_r r hr) (abs_nonneg α)).trans_eq (by ring)
      refine (Finset.sum_le_sum h_each).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.card (Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0)) : ℝ) ≤
          ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m - 1))
      have h1_le : 1 ≤ 1 + |β| := by linarith [abs_nonneg β]
      have hc0 : 0 ≤ |α| * C_e2_one * deltaBeta β := by
        dsimp only [C_e2_one, C_e2_asymp]; positivity
      calc (Finset.card (Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0)) : ℝ) *
              (|α| * C_e2_one * deltaBeta β)
          ≤ ((m - 1 : ℕ) : ℝ) * (|α| * C_e2_one * deltaBeta β) :=
            mul_le_mul_of_nonneg_right hcard hc0
        _ ≤ ((m - 1 : ℕ) : ℝ) * (|α| * C_e2_one * deltaBeta β) * (1 + |β|) :=
            le_mul_of_one_le_right (by positivity) h1_le
        _ = ((m - 1 : ℕ) : ℝ) * |α| * C_e2_one * deltaBeta β * (1 + |β|) := by ring
    calc ‖E2Star k t β + _‖
        ≤ ‖E2Star k t β‖ + ‖_‖ := norm_add_le _ _
      _ ≤ C_base * deltaBeta β * (1 + |β|) +
            ((m - 1 : ℕ) : ℝ) * |α| * C_e2_one * deltaBeta β * (1 + |β|) := add_le_add h1 h2
      _ = (C_base + ((m - 1 : ℕ) : ℝ) * |α| * C_e2_one) * deltaBeta β * (1 + |β|) := by ring
  have h1b_nn : 0 ≤ 1 + |β| := by linarith only [abs_nonneg β]
  have h_pos_d1b : 0 ≤ deltaBeta β * (1 + |β|) := mul_nonneg hδ.le h1b_nn
  have h_sum_eq : ((((m - 1 : ℕ) : ℝ) + 1) * C_base + ((m - 1 : ℕ) : ℝ) * |α| * C_e2_one + 1) *
      deltaBeta β * (1 + |β|) =
      ((m - 1 : ℕ) : ℝ) * C_base * deltaBeta β * (1 + |β|) +
        (C_base + ((m - 1 : ℕ) : ℝ) * |α| * C_e2_one) * deltaBeta β * (1 + |β|) +
        deltaBeta β * (1 + |β|) := by ring
  dsimp only [C_tot]
  linarith only [hE1_bd, hE2_bd, h_pos_d1b, h_sum_eq]

/-- Restriction `\tilde{\mathcal{L}}_1^* : \tilde{X}_k →L[ℝ] \tilde{X}_k` of `L1StarDotH1`
(`m ≥ 3`, `k ≥ 1`). -/
def tildeL1Star (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) : tildeXk m k →L[ℝ] tildeXk m k where
  toLinearMap := L1StarDotH1.toLinearMap.restrict fun _ hφ ↦ L1StarDotH1_mem_tildeXk hm hk hφ
  cont := Continuous.subtype_mk (L1StarDotH1.continuous.comp continuous_subtype_val) _

@[simp]
theorem tildeL1Star_apply_coe {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) (φ : tildeXk m k) :
    ((tildeL1Star m k hm hk φ : tildeXk m k) : DotH1) = L1StarDotH1 φ := by rfl

theorem tildeL1Star_isSymmetric {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) :
    (tildeL1Star m k hm hk : tildeXk m k →ₗ[ℝ] tildeXk m k).IsSymmetric := fun u v ↦ by
  rw [Submodule.coe_inner, Submodule.coe_inner]
  exact L1StarDotH1_isSymmetric u v

/-- Coercivity `‖φ‖ ≤ C * ‖tildeL1Star m k hm hk φ‖` on `\tilde{X}_k` (`m ≥ 3`, `k ≥ 2`). -/
theorem exists_norm_le_mul_tildeL1Star (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) :
    ∃ C > 0, ∀ φ : tildeXk m k, ‖φ‖ ≤ C * ‖tildeL1Star m k hm (by omega) φ‖ := by
  have hmk : 2 ≤ (m - 1) * k := le_trans hk (Nat.le_mul_of_pos_left k (by omega))
  obtain ⟨C, hC, hbd⟩ := exists_norm_le_mul_L1Star ((m - 1) * k) hmk
  refine ⟨C, hC, fun φ ↦ ?_⟩
  have hφ_mem : (φ : DotH1) ∈ Xk ((m - 1) * k) := by
    rw [← tildeXk_eq_Xk_mul hm (by omega)]; exact φ.prop
  let u : Xk ((m - 1) * k) := ⟨(φ : DotH1), hφ_mem⟩
  have h := hbd u
  rwa [← Submodule.norm_coe u, ← Submodule.norm_coe (L1Star ((m - 1) * k) u), L1Star_apply,
    show (u : DotH1) = (φ : DotH1) from rfl, ← tildeL1Star_apply_coe hm (by omega) φ,
    Submodule.norm_coe, Submodule.norm_coe] at h

/-- Projected linear operator `\tilde{\mathbf{L}}_*^\perp` on
`\tilde{X}_k × \mathcal{K}_{k,t}^\perp` (L1569). -/
def tildeLPerpStar (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) :
    (tildeXk m k × KktPerp k t β) →L[ℝ] (tildeXk m k × KktPerp k t β) :=
  (tildeL1Star m k hm (by omega)).prodMap (L2PerpStar k hk ht hβ htδ)

@[simp]
theorem tildeLPerpStar_apply {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1)
    (p : tildeXk m k × KktPerp k t β) :
    tildeLPerpStar m k hm hk ht hβ htδ p =
      (tildeL1Star m k hm (by omega) p.1, L2PerpStar k hk ht hβ htδ p.2) := by rfl

/-- Proposition `\ref{P.linear3}` (`arXiv:2411.07951`, L1573–1579, componentwise norm):
uniform coercivity `‖φ‖ + ‖ψ‖ ≤ C * (‖tildeL1Star φ‖ + ‖L2PerpStar ψ‖)` on
`\tilde{X}_k × \mathcal{K}_{k,t}^\perp`. -/
theorem prop_linear3_bound {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∀ {β : ℝ}, β ≤ βstar → ∀ {t : ℝ}, t ∈ Icc a b →
        (ht : 0 < t) → (hβ : β < -Real.sqrt 2) → (htδ : t * deltaBeta β ≤ 1) →
        ∀ (φ : tildeXk m k) (ψ : KktPerp k t β),
          ‖φ‖ + ‖ψ‖ ≤
            C * (‖tildeL1Star m k hm (by omega) φ‖ + ‖L2PerpStar k hk ht hβ htδ ψ‖) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_le_mul_tildeL1Star m k hm hk
  obtain ⟨βstar, hβstar, C₂, hC₂, hbd₂⟩ := exists_beta_norm_le_mul_L2PerpStar k hk ha hab
  refine ⟨βstar, hβstar, max C₁ C₂, lt_max_of_lt_left hC₁,
    fun {β} hβ_le {t} ht_mem ht hβ htδ φ ψ ↦ ?_⟩
  have h1 : ‖φ‖ ≤ max C₁ C₂ * ‖tildeL1Star m k hm (by omega) φ‖ :=
    (hbd₁ φ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 : ‖ψ‖ ≤ max C₁ C₂ * ‖L2PerpStar k hk ht hβ htδ ψ‖ :=
    (hbd₂ hβ_le ht_mem ht hβ htδ ψ).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  linarith

/-- Proposition `\ref{P.linear3}` (`arXiv:2411.07951`, `\eqref{1576}`, L1573–1579, product norm):
`‖p‖ ≤ C * ‖tildeLPerpStar p‖` on `\tilde{X}_k × \mathcal{K}_{k,t}^\perp`. -/
theorem prop_linear3_prod_bound {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∀ {β : ℝ}, β ≤ βstar → ∀ {t : ℝ}, t ∈ Icc a b →
        (ht : 0 < t) → (hβ : β < -Real.sqrt 2) → (htδ : t * deltaBeta β ≤ 1) →
        ∀ p : tildeXk m k × KktPerp k t β,
          ‖p‖ ≤ C * ‖tildeLPerpStar m k hm hk ht hβ htδ p‖ := by
  obtain ⟨βstar, hβstar, C, hC, hbd⟩ := prop_linear3_bound hm hk ha hab
  refine ⟨βstar, hβstar, C, hC, fun {β} hβ_le {t} ht_mem ht hβ htδ p ↦ ?_⟩
  have h1 : ‖p.1‖ ≤ C * ‖(tildeLPerpStar m k hm hk ht hβ htδ p).1‖ := by
    have h := hbd hβ_le ht_mem ht hβ htδ p.1 0
    rw [tildeLPerpStar_apply]
    simpa only [norm_zero, add_zero, map_zero] using h
  have h2 : ‖p.2‖ ≤ C * ‖(tildeLPerpStar m k hm hk ht hβ htδ p).2‖ := by
    have h := hbd hβ_le ht_mem ht hβ htδ 0 p.2
    rw [tildeLPerpStar_apply]
    simpa only [norm_zero, zero_add, map_zero] using h
  exact norm_prod_le_iff.mpr
    ⟨h1.trans (mul_le_mul_of_nonneg_left (norm_fst_le _) hC.le),
      h2.trans (mul_le_mul_of_nonneg_left (norm_snd_le _) hC.le)⟩

/-- Continuous linear equivalence on `\tilde{X}_k × \mathcal{K}_{k,t}^\perp` witnessing continuous
invertibility of `\tilde{\mathbf{L}}_*^\perp` (Proposition `\ref{P.linear3}`, L1578). -/
def tildeLPerpStarEquiv (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    {β : ℝ} (hβ_le : β ≤ (prop_linear3_bound (m := m) hm hk ha hab).choose)
    {t : ℝ} (ht_mem : t ∈ Icc a b) (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) :
    (tildeXk m k × KktPerp k t β) ≃L[ℝ] (tildeXk m k × KktPerp k t β) :=
  let hC := (prop_linear3_bound (m := m) hm hk ha hab).choose_spec.2.choose_spec.1
  let hbd := (prop_linear3_bound (m := m) hm hk ha hab).choose_spec.2.choose_spec.2
    hβ_le ht_mem ht hβ htδ
  (continuousLinearEquiv_of_isSymmetric_of_bound (tildeL1Star m k hm (by omega))
    (tildeL1Star_isSymmetric hm (by omega)) hC
    (fun φ ↦ by simpa only [norm_zero, add_zero, map_zero] using hbd φ 0)).prodCongr
  (L2PerpStarEquivOfBound hk ht hβ htδ hC
    (fun ψ ↦ by simpa only [norm_zero, zero_add, map_zero] using hbd 0 ψ))

@[simp]
theorem coeFn_tildeLPerpStarEquiv (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    {β : ℝ} (hβ_le : β ≤ (prop_linear3_bound (m := m) hm hk ha hab).choose)
    {t : ℝ} (ht_mem : t ∈ Icc a b) (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) :
    ⇑(tildeLPerpStarEquiv m k hm hk ha hab hβ_le ht_mem ht hβ htδ) =
      tildeLPerpStar m k hm hk ht hβ htδ := by
  ext p : 1
  simp only [tildeLPerpStarEquiv,
    ContinuousLinearEquiv.prodCongr_apply, coeFn_continuousLinearEquiv_of_isSymmetric_of_bound,
    coeFn_L2PerpStarEquivOfBound, tildeLPerpStar_apply]

end Papers.arxiv_2411_07951
