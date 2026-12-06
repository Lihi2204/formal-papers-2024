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

public import Papers.arxiv_2411_07951.ReductionM3

import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile

/-!
# Counterexamples for Repairable Source Discrepancies (`Errata`)

Proves counterexamples under standard Lean axioms for the three minor repairable notation /
remainder discrepancies in Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical
systems in dimension 3*, `arXiv:2411.07951`), accompanying the repaired definitions and theorems in
`SymmetryAndProjections.lean` and `ReductionM3.lean`:

1. **`errata_E_Kk_Zkt_notMem_Xk` (`\eqref{E.Kk}`, L788–796)**:
   For `1 ≤ k`, `0 < t`, `β < -√2`, and `t δ_β ≤ 1`, the kernel element `Z_{k,t}` does **not**
   belong to `X_k` (`K[Z_{k,t}] ≠ Z_{k,t}`), so `\mathcal{K}_{k,t}^\perp =
   \{ψ ∈ X_k : ⟪ψ, Z_{k,t}⟫ = 0\}` is orthogonal to `P_{X_k}(Z_{k,t})` inside `X_k` rather than to
   `Z_{k,t} ∈ X_k` directly.
2. **`errata_T_mainResultIntro_strictPos_impossible` and
   `errata_T_mainResultIntro_lsBall_impossible` (`\ref{T.mainResultIntro}`, L515 vs
   `\eqref{E.beta}` / L593 / L1443 / L1476)**:
   For `3 ≤ m`, `2 ≤ k`, and `α ≠ β`, placing the single-bubble component first (`u_1 = U + φ_β`,
   `u_i = v_β ∘ \mathscr{R}_{i-2,k}`, `uVecIntro`) cannot solve `\eqref{E.systemGeneralIntro}` with
   `couplingMatrix m α β` (`β_{im} = β_{mi} = β`), either when `u > 0` a.e. or on any
   `O(δ_β (1 + |β|))` Lyapunov–Schmidt neighborhood of `(U, V)`.
3. **`errata_P_reduction3_remainder` (`\ref{P.reduction3}`, L1657 vs L1732)**:
   At `m = 3, k = 2, α = 0, a = 1, b = 2`, the remainder `θ_{3,β}(t)` in
   `\tilde{\mathtt{c}}(t) = -\tilde{\mathtt{c}}_1 t δ_β -
   \tilde{\mathtt{c}}_2 β (t δ_β)^{3/2} |log δ_β| + θ_{3,β}(t)` cannot satisfy
   `|θ_{3,β}(t)| ≤ C δ_β² (1 + |β|)²` (`= O(δ_β / |log δ_β|²)`) uniformly on `[1, 2]`, because
   `\log(t δ_β) = \log δ_β + \log t` produces a genuine `( \tilde{\mathtt{c}}_2 \log t )
   (-β) (t δ_β)^{3/2} = Θ(δ_β / |log δ_β|)` subleading term.
-/

public section

noncomputable section

open Asymptotics ContinuousLinearMap EuclideanGeometry Filter InnerProductSpace MeasureTheory
open Metric Real Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. `\eqref{E.Kk}`: `Z_{k,t} ∉ X_k` -/

private lemma kelvinTransform_three_of_ne_zero_er {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    kelvinTransform f x = ‖x‖⁻¹ * f (inversion 0 1 x) := by
  rw [kelvinTransform_of_ne_zero _ hx, finrank_euclideanSpace_fin, smul_eq_mul,
    show (2 : ℝ) - (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

/-- Counterexample to `Z_{k,t} ∈ X_k` (`\eqref{E.Kk}`, L788–796): for `1 ≤ k`, `0 < t`,
`β < -√2`, and `t * δ_β ≤ 1`, `ZktD1p0 k t β` is not fixed by the Kelvin isometry on `\dot{H}^1`,
hence `ZktD1p0 k t β ∉ Xk k`. -/
theorem errata_E_Kk_Zkt_notMem_Xk {k : ℕ} (hk : 1 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) :
    ZktD1p0 k t β ∉ Xk k := by
  let _ : NeZero k := ⟨by omega⟩
  intro hmem
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hsq : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ htd.le htδ 2
    linarith [mul_pow t (deltaBeta β) 2]
  have hnorm (j : Fin k) : (t * deltaBeta β) ^ 2 + ‖xi k t β j‖ ^ 2 = 1 := by
    rw [norm_sq_xi hsq j, mul_pow]; ring
  have hK_emb := (mem_Xk_iff_embVal_ae.mp hmem).2.2.2
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      x ≠ 0 ∧ kelvinTransform (Zkt k t β) x - Zkt k t β x = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3))),
      Sobolev.kelvinTransform_ae_eq_of_ae_eq (embVal_ZktD1p0_ae ht hβ) (μ := volume),
      hK_emb, embVal_ZktD1p0_ae ht hβ] with x hx0 hx1 hx2 hx3
    exact ⟨hx0, sub_eq_zero.mpr (hx1.symm.trans (hx2.trans hx3))⟩
  have hex : ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2),
      x ≠ 0 ∧ kelvinTransform (Zkt k t β) x - Zkt k t β x = 0 := by
    by_contra hno
    have hpos := Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3))
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆
        {y | ¬(y ≠ 0 ∧ kelvinTransform (Zkt k t β) y - Zkt k t β y = 0)} :=
      fun y hy h ↦ hno ⟨y, hy, h⟩
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  obtain ⟨x, hxB, hx0, hdiff0⟩ := hex
  have hx_lt : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hxB
  have h1mx2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hsum_eq : kelvinTransform (Zkt k t β) x - Zkt k t β x =
      ∑ j : Fin k,
        (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (5 / 2 : ℝ) * (1 - ‖x‖ ^ 2) /
          ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ) := by
    rw [kelvinTransform_three_of_ne_zero_er hx0, Zkt_def, Zkt_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Z0tj_def, Z0tj_def, ← kelvinTransform_three_of_ne_zero_er hx0,
      kelvinTransform_Z0Bubble_sub htd (hnorm j) hx0]
  have hsum_pos : 0 < kelvinTransform (Zkt k t β) x - Zkt k t β x := by
    rw [hsum_eq]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    positivity
  linarith

/-! ### 2. `\ref{T.mainResultIntro}` L515 vs `\eqref{E.beta}` Component Index Order -/

private lemma integrable_add_pt_er {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x ↦ f x + g x) volume :=
  hf.add hg

private lemma uVecIntro_zero {m k : ℕ} (hm : 1 ≤ m) (u v : DotH1) :
    uVecIntro m k u v ⟨0, hm⟩ = u := by
  simp [uVecIntro_def]

private lemma uVecIntro_succ {m k : ℕ} (u v : DotH1) (r : Fin (m - 1)) :
    uVecIntro m k u v ⟨(r : ℕ) + 1, by omega⟩ =
      Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v := by
  rw [uVecIntro_def, dite_eq_right (by dsimp only; omega)]
  exact congrArg (fun r' ↦ Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r') v)
    (Fin.ext (by dsimp only; omega))

private lemma uVecIntro_one {m k : ℕ} (hm : 2 ≤ m) (u v : DotH1) :
    uVecIntro m k u v ⟨1, by omega⟩ = v := by
  let _ : NeZero (m - 1) := ⟨by omega⟩
  have hi : (⟨1, by omega⟩ : Fin m) = ⟨((0 : Fin (m - 1)) : ℕ) + 1, by omega⟩ := Fin.ext rfl
  exact (congrArg (uVecIntro m k u v) hi).trans
    ((uVecIntro_succ u v 0).trans
      ((congrArg (fun f : DotH1 ≃ₗᵢ[ℝ] DotH1 ↦ f v) (rotPolyOp_def m k 0).symm).trans
        (rotPolyOp_zero v)))

private lemma embVal_rotPolyOp_eq_er (m k : ℕ) (r : Fin (m - 1)) (v : DotH1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    embVal (rotPolyOp m k r v) x =
      embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x :=
  congrArg (fun f : DotH1 ≃ₗᵢ[ℝ] DotH1 ↦ embVal (f v) x) (rotPolyOp_def m k r)

private lemma integrable_embVal_pow_three_mul_er {a b : DotH1}
    (ha : ∀ᵐ x ∂volume, 0 ≤ embVal a x) (hb : ∀ᵐ x ∂volume, 0 ≤ embVal b x) :
    Integrable (fun y ↦ embVal a y ^ 3 * embVal b y ^ 3) volume := by
  have ma := (memLp_embVal a).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have mb := (memLp_embVal b).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hm := (integral_six_L6_toReal_le_m3 ma ma ma mb mb mb
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).1
  exact hm.congr (by
    filter_upwards [ha, hb] with y hay hby
    rw [abs_of_nonneg hay, abs_of_nonneg hby]; ring)

private lemma eq2_G_of_isWeakSysM_uVecIntro {m k : ℕ} [NeZero (m - 1)]
    (hm : 3 ≤ m) (hk : 1 ≤ k) {α β : ℝ} {u v : DotH1}
    (hu_sym : ∀ r : Fin (m - 1),
      Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) u = u)
    (hv_sym : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ))) v = v)
    (hsys : IsWeakSysM (couplingMatrix m α β) (uVecIntro m k u v)) :
    ⟪v, v⟫_ℝ = ∫ y,
      (β * embVal v y ^ 2 * embVal u y ^ 3 + embVal v y ^ 5 +
        ∑ r' ∈ Finset.univ.erase (0 : Fin (m - 1)),
          β * embVal v y ^ 2 * embVal (rotPolyOp m k r' v) y ^ 3) * embVal v y := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  let r_last : Fin (m - 1) := ⟨m - 2, by omega⟩
  let i₂ : Fin m := ⟨m - 1, by omega⟩
  have hi₂_eq : i₂ = ⟨(r_last : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp [i₂, r_last]; omega)
  let R := rotPoly (m - 1) k r_last
  let L : DotH1 ≃ₗᵢ[ℝ] DotH1 := Sobolev.d1p0CompLinearIsometryEquiv R
  have hu0 : uVecIntro m k u v i₀ = u := uVecIntro_zero (by omega) u v
  have hu2 : uVecIntro m k u v i₂ = L v := by rw [hi₂_eq, uVecIntro_succ]
  have eq2 : ⟪v, v⟫_ℝ = ∫ x,
      (∑ j : Fin m, couplingMatrix m α β i₂ j *
        embVal (L v) x ^ 2 * embVal (uVecIntro m k u v j) x ^ 3) * embVal (L v) x :=
    (L.inner_map_map v v).symm.trans
      ((congrArg (fun w : DotH1 ↦ ⟪w, L v⟫_ℝ) hu2.symm).trans
        (((((isWeakSysM_def _ _).mp hsys) i₂).2.2 (L v)).trans
          (congrArg (fun w : DotH1 ↦ ∫ x,
            (∑ j : Fin m, couplingMatrix m α β i₂ j *
              embVal w x ^ 2 * embVal (uVecIntro m k u v j) x ^ 3) * embVal (L v) x) hu2)))
  have hu_R : embVal u =ᵐ[volume] fun x ↦ embVal u (R x) :=
    (Filter.EventuallyEq.of_eq (congrArg embVal (hu_sym r_last).symm)).trans
      (embVal_d1p0Comp_nn R u)
  have hv_R : embVal (L v) =ᵐ[volume] fun x ↦ embVal v (R x) := embVal_d1p0Comp_nn R v
  have hvr_R : ∀ r : Fin (m - 1),
      embVal (uVecIntro m k u v ⟨(r : ℕ) + 1, by omega⟩) =ᵐ[volume]
        fun x ↦ embVal (rotPolyOp m k (r - r_last) v) (R x) := fun r ↦ by
    have h1 : uVecIntro m k u v ⟨(r : ℕ) + 1, by omega⟩ =
        Sobolev.d1p0CompLinearIsometryEquiv R (rotPolyOp m k (r - r_last) v) := by
      have h_add := d1p0Comp_rotPoly_add (by omega : 2 ≤ m - 1) hk hv_sym (r - r_last) r_last
      rw [sub_add_cancel] at h_add
      exact (uVecIntro_succ u v r).trans (h_add.symm.trans
        (congrArg (fun f : DotH1 ≃ₗᵢ[ℝ] DotH1 ↦ Sobolev.d1p0CompLinearIsometryEquiv R (f v))
          (rotPolyOp_def m k (r - r_last)).symm))
    exact (Filter.EventuallyEq.of_eq (congrArg embVal h1)).trans
      (embVal_d1p0Comp_nn R (rotPolyOp m k (r - r_last) v))
  have hall_vr : ∀ᵐ x ∂volume, ∀ r : Fin (m - 1),
      embVal (uVecIntro m k u v ⟨(r : ℕ) + 1, by omega⟩) x =
        embVal (rotPolyOp m k (r - r_last) v) (R x) := ae_all_iff.mpr hvr_R
  let G := fun y ↦
    (β * embVal v y ^ 2 * embVal u y ^ 3 + embVal v y ^ 5 +
      ∑ r' ∈ Finset.univ.erase (0 : Fin (m - 1)),
        β * embVal v y ^ 2 * embVal (rotPolyOp m k r' v) y ^ 3) * embVal v y
  change ⟪v, v⟫_ℝ = ∫ y, G y
  rw [eq2, ← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding G]
  refine integral_congr_ae ?_
  filter_upwards [hu_R, hv_R, hall_vr] with x hux hvx hvrx
  dsimp only [G, Function.comp_apply]
  rw [hvx]
  congr 1
  have h_split : (∑ j : Fin m, couplingMatrix m α β i₂ j *
        embVal v (R x) ^ 2 * embVal (uVecIntro m k u v j) x ^ 3) =
      couplingMatrix m α β i₂ i₀ * embVal v (R x) ^ 2 * embVal u (R x) ^ 3 +
        ∑ r : Fin (m - 1), couplingMatrix m α β i₂ ⟨(r : ℕ) + 1, by omega⟩ *
          embVal v (R x) ^ 2 * embVal (rotPolyOp m k (r - r_last) v) (R x) ^ 3 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hu0, hux]
    congr 1
    symm
    refine Finset.sum_bij
      (fun (r : Fin (m - 1)) _ ↦ (⟨(r : ℕ) + 1, by omega⟩ : Fin m))
      (fun r _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by have := Fin.mk.inj h; omega,
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
      (fun j hj ↦ by
        have hj0 : (j : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        exact ⟨⟨(j : ℕ) - 1, by have := j.isLt; omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp only; omega)⟩)
      (fun r _ ↦ by rw [hvrx r])
  have hcm0 : couplingMatrix m α β i₂ i₀ = β := by
    rw [couplingMatrix_def,
      ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp [i₂, i₀] at this; omega),
      ite_eq_left (Or.inl (by dsimp [i₂]; omega))]
  rw [h_split, hcm0, ← Finset.add_sum_erase _ _ (Finset.mem_univ r_last)]
  have h_diag : couplingMatrix m α β i₂ ⟨(r_last : ℕ) + 1, by omega⟩ *
      embVal v (R x) ^ 2 * embVal (rotPolyOp m k (r_last - r_last) v) (R x) ^ 3 =
      embVal v (R x) ^ 5 := by
    have h0 : embVal (rotPolyOp m k 0 v) (R x) = embVal v (R x) :=
      congrArg (fun w ↦ embVal w (R x)) (rotPolyOp_zero v)
    rw [← hi₂_eq, couplingMatrix_def, ite_eq_left rfl, sub_self, h0]; ring
  rw [h_diag, ← add_assoc]
  congr 1
  refine Finset.sum_bij (fun r _ ↦ r - r_last)
    (fun r hr ↦ Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hr).1,
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun r' hr' ↦ ⟨r' + r_last, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hr').1
        (by rw [← add_sub_cancel_right r' r_last, h, sub_self]),
        Finset.mem_univ _⟩, add_sub_cancel_right _ _⟩)
    (fun r hr ↦ ?_)
  have hr_ne : r ≠ r_last := (Finset.mem_erase.mp hr).1
  have hr_val_ne : (r : ℕ) ≠ m - 2 := fun h ↦ hr_ne (Fin.ext h)
  have hij_ne : i₂ ≠ ⟨(r : ℕ) + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [i₂] at this; omega
  have hcm : couplingMatrix m α β i₂ ⟨(r : ℕ) + 1, by omega⟩ = β := by
    rw [couplingMatrix_def, ite_eq_right hij_ne, ite_eq_left (Or.inl (by dsimp [i₂]; omega))]
  rw [hcm]

private lemma eq1_F_of_isWeakSysM_uVecIntro {m k : ℕ} [NeZero (m - 1)]
    (hm : 3 ≤ m) {α β : ℝ} {u v : DotH1}
    (hsys : IsWeakSysM (couplingMatrix m α β) (uVecIntro m k u v)) :
    ⟪v, v⟫_ℝ = ∫ y,
      (α * embVal v y ^ 2 * embVal u y ^ 3 + embVal v y ^ 5 +
        β * embVal v y ^ 2 * embVal (rotPolyOp m k ⟨m - 2, by omega⟩ v) y ^ 3 +
        ∑ r' ∈ (Finset.univ.erase (0 : Fin (m - 1))).erase ⟨m - 2, by omega⟩,
          α * embVal v y ^ 2 * embVal (rotPolyOp m k r' v) y ^ 3) * embVal v y := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let r_last : Fin (m - 1) := ⟨m - 2, by omega⟩
  let i₂ : Fin m := ⟨m - 1, by omega⟩
  have hi₁_eq : i₁ = ⟨((0 : Fin (m - 1)) : ℕ) + 1, by omega⟩ := Fin.ext rfl
  have hi₂_eq : i₂ = ⟨(r_last : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp [i₂, r_last]; omega)
  have hu0 : uVecIntro m k u v i₀ = u := uVecIntro_zero (by omega) u v
  have hu1 : uVecIntro m k u v i₁ = v := uVecIntro_one (by omega) u v
  have eq1 := (((isWeakSysM_def _ _).mp hsys) i₁).2.2 v
  rw [hu1] at eq1
  rw [eq1]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hu0]
  have hcm10 : couplingMatrix m α β i₁ i₀ = α := by
    rw [couplingMatrix_def,
      ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₀] at this; omega),
      ite_eq_right (by dsimp [i₁, i₀]; omega)]
  rw [hcm10]
  have h_sum_q : (∑ j ∈ Finset.univ.erase i₀,
        couplingMatrix m α β i₁ j * embVal v y ^ 2 * embVal (uVecIntro m k u v j) y ^ 3) =
      ∑ r' : Fin (m - 1),
        couplingMatrix m α β i₁ ⟨(r' : ℕ) + 1, by omega⟩ *
          embVal v y ^ 2 * embVal (rotPolyOp m k r' v) y ^ 3 := by
    symm
    refine Finset.sum_bij
      (fun (r' : Fin (m - 1)) _ ↦ (⟨(r' : ℕ) + 1, by omega⟩ : Fin m))
      (fun r' _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by have := Fin.mk.inj h; omega,
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
      (fun j hj ↦ by
        have hj0 : (j : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        exact ⟨⟨(j : ℕ) - 1, by have := j.isLt; omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp only; omega)⟩)
      (fun r' _ ↦ by rw [uVecIntro_succ, ← embVal_rotPolyOp_eq_er])
  have hr_last_mem : r_last ∈ Finset.univ.erase (0 : Fin (m - 1)) :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [r_last]; omega), Finset.mem_univ _⟩
  rw [h_sum_q, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m - 1))),
    ← Finset.add_sum_erase _ _ hr_last_mem]
  have h_d0 : couplingMatrix m α β i₁ ⟨((0 : Fin (m - 1)) : ℕ) + 1, by omega⟩ *
      embVal v y ^ 2 * embVal (rotPolyOp m k 0 v) y ^ 3 = embVal v y ^ 5 := by
    rw [← hi₁_eq, couplingMatrix_def, ite_eq_left rfl, rotPolyOp_zero v]; ring
  have h_dl : couplingMatrix m α β i₁ ⟨(r_last : ℕ) + 1, by omega⟩ = β := by
    rw [← hi₂_eq, couplingMatrix_def,
      ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega),
      ite_eq_left (Or.inr (by dsimp [i₂]; omega))]
  rw [h_d0, h_dl]
  have h_rest : ∀ r' ∈ (Finset.univ.erase (0 : Fin (m - 1))).erase r_last,
      couplingMatrix m α β i₁ ⟨(r' : ℕ) + 1, by omega⟩ = α := fun r' hr' ↦ by
    have hr'_ne_l : r' ≠ r_last := (Finset.mem_erase.mp hr').1
    have hr'_ne_0 : r' ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr').2).1
    have h0_val : (r' : ℕ) ≠ 0 := fun h ↦ hr'_ne_0 (Fin.ext h)
    have hl_val : (r' : ℕ) ≠ m - 2 := fun h ↦ hr'_ne_l (Fin.ext h)
    rw [couplingMatrix_def,
      ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega),
      ite_eq_right (by dsimp [i₁]; have := r'.isLt; omega)]
  have h_sum_eq : (∑ x_1 ∈ (Finset.univ.erase 0).erase r_last,
        couplingMatrix m α β i₁ ⟨(x_1 : ℕ) + 1, by omega⟩ * embVal v y ^ 2 *
          embVal (rotPolyOp m k x_1 v) y ^ 3) =
      ∑ r' ∈ (Finset.univ.erase 0).erase r_last,
        α * embVal v y ^ 2 * embVal (rotPolyOp m k r' v) y ^ 3 :=
    Finset.sum_congr rfl fun r' hr' ↦ by rw [h_rest r' hr']
  rw [h_sum_eq]; ring

private lemma integral_u_cubed_v_cubed_eq_zero_of_isWeakSysM_uVecIntro {m k : ℕ}
    (hm : 3 ≤ m) (hk : 1 ≤ k) {α β : ℝ} (hαβ : α ≠ β) {u v : DotH1}
    (hu_sym : ∀ r : Fin (m - 1),
      Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) u = u)
    (hv_sym : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ))) v = v)
    (hsys : IsWeakSysM (couplingMatrix m α β) (uVecIntro m k u v)) :
    ∫ x, embVal u x ^ 3 * embVal v x ^ 3 = 0 := by
  classical
  let _ : NeZero (m - 1) := ⟨by omega⟩
  let r_last : Fin (m - 1) := ⟨m - 2, by omega⟩
  have hu_nn : ∀ᵐ x ∂volume, 0 ≤ embVal u x := by
    simpa only [uVecIntro_zero (by omega : 1 ≤ m) u v] using
      (((isWeakSysM_def _ _).mp hsys) ⟨0, by omega⟩).1
  have hv_nn : ∀ᵐ x ∂volume, 0 ≤ embVal v x := by
    simpa only [uVecIntro_one (by omega : 2 ≤ m) u v] using
      (((isWeakSysM_def _ _).mp hsys) ⟨1, by omega⟩).1
  have eq2_G := eq2_G_of_isWeakSysM_uVecIntro hm hk hu_sym hv_sym hsys
  have eq1_F := eq1_F_of_isWeakSysM_uVecIntro hm hsys
  let G := fun y ↦
    (β * embVal v y ^ 2 * embVal u y ^ 3 + embVal v y ^ 5 +
      ∑ r' ∈ Finset.univ.erase (0 : Fin (m - 1)),
        β * embVal v y ^ 2 * embVal (rotPolyOp m k r' v) y ^ 3) * embVal v y
  let F := fun y ↦
    (α * embVal v y ^ 2 * embVal u y ^ 3 + embVal v y ^ 5 +
      β * embVal v y ^ 2 * embVal (rotPolyOp m k r_last v) y ^ 3 +
      ∑ r' ∈ (Finset.univ.erase (0 : Fin (m - 1))).erase r_last,
        α * embVal v y ^ 2 * embVal (rotPolyOp m k r' v) y ^ 3) * embVal v y
  let H := fun y ↦ embVal u y ^ 3 * embVal v y ^ 3 +
    ∑ r' ∈ (Finset.univ.erase (0 : Fin (m - 1))).erase r_last,
      embVal v y ^ 3 * embVal (rotPolyOp m k r' v) y ^ 3
  have hFG_diff : ∀ y, F y - G y = (α - β) * H y := fun y ↦ by
    have hr_last_mem : r_last ∈ Finset.univ.erase (0 : Fin (m - 1)) :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [r_last]; omega), Finset.mem_univ _⟩
    dsimp only [F, G, H]
    rw [← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (m - 1)))
      (fun r' ↦ β * embVal v y ^ 2 * embVal (rotPolyOp m k r' v) y ^ 3) hr_last_mem]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    have h_sub : (∑ x ∈ (Finset.univ.erase (0 : Fin (m - 1))).erase r_last,
          α * embVal v y ^ 2 * embVal (rotPolyOp m k x v) y ^ 3 * embVal v y) -
        (∑ x ∈ (Finset.univ.erase (0 : Fin (m - 1))).erase r_last,
          β * embVal v y ^ 2 * embVal (rotPolyOp m k x v) y ^ 3 * embVal v y) =
        ∑ x ∈ (Finset.univ.erase (0 : Fin (m - 1))).erase r_last,
          (α - β) * (embVal v y ^ 3 * embVal (rotPolyOp m k x v) y ^ 3) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linear_combination h_sub
  have hvr_nn (r' : Fin (m - 1)) : ∀ᵐ y ∂volume, 0 ≤ embVal (rotPolyOp m k r' v) y := by
    filter_upwards [embVal_d1p0Comp_nn (rotPoly (m - 1) k r') v,
      (rotPoly (m - 1) k r').measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (hv_nn.mono fun x hx ↦ max_eq_left hx)] with y hy1 hy2
    simp only [Function.comp_apply] at hy2
    rw [embVal_rotPolyOp_eq_er, hy1, ← hy2]; exact le_max_right _ _
  have hint_uv : Integrable (fun y ↦ embVal u y ^ 3 * embVal v y ^ 3) volume :=
    integrable_embVal_pow_three_mul_er hu_nn hv_nn
  have hint_vr (r' : Fin (m - 1)) :
      Integrable (fun y ↦ embVal v y ^ 3 * embVal (rotPolyOp m k r' v) y ^ 3) volume :=
    integrable_embVal_pow_three_mul_er hv_nn (hvr_nn r')
  have hint_H : Integrable H volume :=
    hint_uv.add (integrable_finset_sum_fn _ fun r' _ ↦ hint_vr r')
  have hint_vv : Integrable (fun y ↦ embVal v y ^ 5 * embVal v y) volume :=
    (integrable_embVal_pow_three_mul_er hv_nn hv_nn).congr (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hint_G : Integrable G volume := by
    have hsum_G : Integrable (fun y ↦
        β * (embVal u y ^ 3 * embVal v y ^ 3) + embVal v y ^ 5 * embVal v y +
          ∑ r' ∈ Finset.univ.erase (0 : Fin (m - 1)),
            β * (embVal v y ^ 3 * embVal (rotPolyOp m k r' v) y ^ 3)) volume :=
      ((hint_uv.const_mul β).add hint_vv).add
        (integrable_finset_sum_fn _ fun r' _ ↦ (hint_vr r').const_mul β)
    exact hsum_G.congr (ae_of_all _ fun y ↦ by
      dsimp only [G]
      rw [add_mul, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hint_F : Integrable F volume := by
    have hF_eq : F = fun y ↦ G y + (α - β) * H y :=
      funext fun y ↦ eq_add_of_sub_eq' (hFG_diff y)
    rw [hF_eq]
    exact hint_G.add (hint_H.const_mul (α - β))
  have hint_zero : (α - β) * ∫ y, H y = 0 := by
    rw [← integral_const_mul, ← integral_congr_ae (ae_of_all _ hFG_diff),
      integral_sub hint_F hint_G]
    change (∫ y, F y) - ∫ y, G y = 0
    rw [← eq1_F, ← eq2_G, sub_self]
  have hH_int_zero : ∫ y, H y = 0 :=
    (mul_eq_zero.mp hint_zero).resolve_left (sub_ne_zero.mpr hαβ)
  have h_uv_nn : ∀ᵐ y ∂volume, 0 ≤ embVal u y ^ 3 * embVal v y ^ 3 :=
    (hu_nn.and hv_nn).mono fun _ ⟨h1, h2⟩ ↦ mul_nonneg (pow_nonneg h1 3) (pow_nonneg h2 3)
  have h_le_H : ∀ᵐ y ∂volume, embVal u y ^ 3 * embVal v y ^ 3 ≤ H y := by
    filter_upwards [hv_nn, ae_all_iff.mpr hvr_nn] with y hvy hvry
    dsimp only [H]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun r' _ ↦
      mul_nonneg (pow_nonneg hvy 3) (pow_nonneg (hvry r') 3))
  exact le_antisymm
    ((integral_mono_ae hint_uv hint_H h_le_H).trans_eq hH_int_zero)
    (integral_nonneg_of_ae h_uv_nn)

/-- Counterexample to the literal L515 component ordering in `\ref{T.mainResultIntro}` when
`3 ≤ m`, `1 ≤ k`, and `α ≠ β`: no `(u, v)` with `\mathscr{R}_{r,k}`-invariant `u`,
`\mathscr{R}_{2π/k}`-invariant `v`, and `embVal u > 0` a.e. can solve
`IsWeakSysM (couplingMatrix m α β) (uVecIntro m k u v)`. -/
theorem errata_T_mainResultIntro_strictPos_impossible {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    {α β : ℝ} (hαβ : α ≠ β) {u v : DotH1}
    (hu_sym : ∀ r : Fin (m - 1),
      Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) u = u)
    (hv_sym : Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / (k : ℝ))) v = v)
    (hu_pos : ∀ᵐ x ∂volume, 0 < embVal u x) :
    ¬ IsWeakSysM (couplingMatrix m α β) (uVecIntro m k u v) := by
  intro hsys
  have hint0 :=
    integral_u_cubed_v_cubed_eq_zero_of_isWeakSysM_uVecIntro hm hk hαβ hu_sym hv_sym hsys
  let i₁ : Fin m := ⟨1, by omega⟩
  have hu1 : uVecIntro m k u v i₁ = v := uVecIntro_one (by omega) u v
  have hv_nn : ∀ᵐ x ∂volume, 0 ≤ embVal v x := by
    simpa only [hu1] using (((isWeakSysM_def _ _).mp hsys) i₁).1
  have hv_ne : v ≠ 0 := by
    simpa only [hu1] using (((isWeakSysM_def _ _).mp hsys) i₁).2.1
  have hint_uv : Integrable (fun y ↦ embVal u y ^ 3 * embVal v y ^ 3) volume :=
    integrable_embVal_pow_three_mul_er (hu_pos.mono fun _ h ↦ h.le) hv_nn
  have hae_zero : (fun y ↦ embVal u y ^ 3 * embVal v y ^ 3) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((hu_pos.and hv_nn).mono fun _ ⟨h1, h2⟩ ↦ mul_nonneg (pow_nonneg h1.le 3) (pow_nonneg h2 3))
      hint_uv).mp hint0
  have hv_ae0 : embVal v =ᵐ[volume] embVal (0 : DotH1) := by
    filter_upwards [hae_zero, hu_pos, embVal_zero_ae] with y hy0 huy hz0
    dsimp only [Pi.zero_apply] at hy0
    have hv3 : embVal v y ^ 3 = 0 :=
      (mul_eq_zero.mp hy0).resolve_left (pow_pos huy 3).ne'
    exact (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hv3 |>.trans hz0.symm
  exact hv_ne (eq_of_embVal_ae_eq hv_ae0)

/-- Counterexample on the Lyapunov–Schmidt ball without assuming strict a.e. positivity of `u`:
for `3 ≤ m`, `2 ≤ k`, `0 < a < b`, and `D > 0`, for all sufficiently negative `β` with `α ≠ β`, no
`(φ, ψ) ∈ \tilde{X}_k × X_k` with `‖φ‖ + ‖ψ‖ ≤ D δ_β (1 + |β|)` solves
`IsWeakSysM (couplingMatrix m α β) (uVecIntro m k (U_D1p0 + φ) (VD1p0 k t β + ψ))`. -/
theorem errata_T_mainResultIntro_lsBall_impossible {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k)
    {a b D : ℝ} (ha : 0 < a) (hab : a < b) (hD : 0 < D) :
    ∃ β₀ < -Real.sqrt 2, ∀ {β : ℝ}, β ≤ β₀ → ∀ {α : ℝ}, α ≠ β →
      ∀ t ∈ Icc a b, ∀ {φ ψ : DotH1},
        φ ∈ tildeXk m k → ψ ∈ Xk k →
        ‖φ‖ + ‖ψ‖ ≤ D * deltaBeta β * (1 + |β|) →
        ¬ IsWeakSysM (couplingMatrix m α β)
          (uVecIntro m k (U_D1p0 + φ) (VD1p0 k t β + ψ)) := by
  have hb : 0 < b := ha.trans hab
  let S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hc2 : 0 < c2Const k := c2Const_pos (by omega)
  obtain ⟨β_UV, hβ_UV, C_UV, hCUV, h_UV⟩ := integral_U_cubed_V_cubed_sub_le k hk ha hab
  have h_db_lim : Tendsto (fun β ↦ D * deltaBeta β * (1 + |β|)) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h1 : Tendsto (fun β ↦ (2 * D) * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|))
        atBot (𝓝 0) := by
      have hs : Tendsto (fun β ↦ Real.sqrt (deltaBeta β)) atBot (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_deltaBeta_atBot
      have hl : Tendsto (fun β ↦ |Real.log (deltaBeta β)|⁻¹) atBot (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_abs_log_deltaBeta_atBot
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul (hs.mul hl)
    filter_upwards [eventually_lt_atBot (-Real.sqrt 2),
      (Metric.tendsto_nhds.mp h1) ε hε] with β hβ hlt
    have hδ := deltaBeta_pos hβ
    have h1β : 1 < |β| := one_lt_abs_of_lt_neg_sqrt_two hβ
    have hle : D * deltaBeta β * (1 + |β|) ≤
        (2 * D) * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by
      calc D * deltaBeta β * (1 + |β|) ≤ D * deltaBeta β * (2 * |β|) := by gcongr; linarith
        _ = (2 * D) * (deltaBeta β * |β|) := by ring
        _ = (2 * D) * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by
            rw [deltaBeta_mul_abs_eq hβ]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt ⊢
    exact hle.trans_lt hlt
  obtain ⟨B_r, hB_r⟩ := Filter.eventually_atBot.mp
    (((Metric.tendsto_nhds.mp h_db_lim) 1 zero_lt_one).and
      ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (1 / (2 * b)) (by positivity)))
  let Cu : ℝ := S * (‖U_D1p0‖ + 1)
  let Cv : ℝ := (k : ℝ) * S ^ (-(1 / 2 : ℝ)) + S
  let K_err : ℝ := 16 * (Cu ^ 3 + Cv ^ 3 + S ^ 3) * S ^ 3 * (2 * D) ^ 3
  let L_need : ℝ := (C_UV + K_err + 1) / (3 * c2Const k * a ^ (3 / 2 : ℝ))
  obtain ⟨B_log, hB_log⟩ := Filter.eventually_atBot.mp
    (tendsto_abs_log_deltaBeta_atBot.eventually_gt_atTop L_need)
  let β₀ : ℝ := min β_UV (min B_r B_log)
  refine ⟨β₀, lt_of_le_of_lt (min_le_left _ _) hβ_UV,
    fun {β} hβ_le {α} hαβ t ht {φ ψ} hφ hψ hbd hsys ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt (hβ_le.trans (min_le_left _ _)) hβ_UV
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have hlog2 := two_lt_abs_log_deltaBeta hβ
  have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith
  obtain ⟨hR_lt1, hbδ_lt⟩ := hB_r β (hβ_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hR_lt1 hbδ_lt
  have htδ1 : t * deltaBeta β ≤ 1 := by
    have h1 : t * deltaBeta β ≤ b * deltaBeta β := mul_le_mul_of_nonneg_right ht.2 hδ.le
    have h2 : b * deltaBeta β < b * (1 / (2 * b)) := mul_lt_mul_of_pos_left hbδ_lt hb
    have h3 : b * (1 / (2 * b)) = 1 / 2 := by field_simp [hb.ne']
    linarith
  let u := U_D1p0 + φ
  let v := VD1p0 k t β + ψ
  change IsWeakSysM (couplingMatrix m α β) (uVecIntro m k u v) at hsys
  have hint_uv0 : ∫ x, embVal u x ^ 3 * embVal v x ^ 3 = 0 := by
    have hu_sym : ∀ r : Fin (m - 1),
        Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) u = u := fun r ↦ by
      dsimp only [u]; rw [lie_d1p0_map_add, d1p0Comp_U_D1p0, (mem_tildeXk_iff.mp hφ).2 r]
    have hv_Xk : v ∈ Xk k := (Xk k).add_mem (VD1p0_mem_Xk hk ht0 hβ htδ1) hψ
    exact integral_u_cubed_v_cubed_eq_zero_of_isWeakSysM_uVecIntro hm (by omega) hαβ hu_sym
      (mem_Xk_iff.mp hv_Xk).2.2.1 hsys
  have hu_nn : ∀ᵐ x ∂volume, 0 ≤ embVal u x := by
    simpa only [uVecIntro_zero (by omega : 1 ≤ m) u v] using
      (((isWeakSysM_def _ _).mp hsys) ⟨0, by omega⟩).1
  have hv_nn : ∀ᵐ x ∂volume, 0 ≤ embVal v x := by
    let i₁ : Fin m := ⟨1, by omega⟩
    have hu1 : uVecIntro m k u v i₁ = v := uVecIntro_one (by omega) u v
    simpa only [hu1] using (((isWeakSysM_def _ _).mp hsys) i₁).1
  let R := D * deltaBeta β * (1 + |β|)
  have hφ_R : ‖φ‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg ψ)).trans hbd
  have hψ_R : ‖ψ‖ ≤ R := (le_add_of_nonneg_left (norm_nonneg φ)).trans hbd
  have hu_norm : ‖u‖ ≤ ‖U_D1p0‖ + 1 :=
    (norm_add_le U_D1p0 φ).trans (by linarith [hφ_R, hR_lt1.le])
  let gu := fun x ↦ |embVal u x|
  let gv := fun x ↦ |embVal v x|
  let gφ := fun x ↦ |embVal φ x|
  let gψ := fun x ↦ |embVal ψ x|
  have hgu_m : MemLp gu 6 volume :=
    (memLp_embVal u).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hgv_m : MemLp gv 6 volume :=
    (memLp_embVal v).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hgφ_m : MemLp gφ 6 volume :=
    (memLp_embVal φ).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hgψ_m : MemLp gψ 6 volume :=
    (memLp_embVal ψ).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hgu_raw : (eLpNorm gu 6 volume).toReal ≤ S * ‖u‖ := by
    simpa only [gu, ← Real.norm_eq_abs, eLpNorm_norm _ (memLp_embVal u).aestronglyMeasurable]
      using eLpNorm_six_embVal_toReal_le u
  have hgφ_raw : (eLpNorm gφ 6 volume).toReal ≤ S * ‖φ‖ := by
    simpa only [gφ, ← Real.norm_eq_abs, eLpNorm_norm _ (memLp_embVal φ).aestronglyMeasurable]
      using eLpNorm_six_embVal_toReal_le φ
  have hgψ_raw : (eLpNorm gψ 6 volume).toReal ≤ S * ‖ψ‖ := by
    simpa only [gψ, ← Real.norm_eq_abs, eLpNorm_norm _ (memLp_embVal ψ).aestronglyMeasurable]
      using eLpNorm_six_embVal_toReal_le ψ
  have hgu_n : (eLpNorm gu 6 volume).toReal ≤ Cu :=
    hgu_raw.trans (mul_le_mul_of_nonneg_left hu_norm hS.le)
  have hgφ_n : (eLpNorm gφ 6 volume).toReal ≤ S * R :=
    hgφ_raw.trans (mul_le_mul_of_nonneg_left hφ_R hS.le)
  have hgψ_n : (eLpNorm gψ 6 volume).toReal ≤ S * R :=
    hgψ_raw.trans (mul_le_mul_of_nonneg_left hψ_R hS.le)
  have hgv_n : (eLpNorm gv 6 volume).toReal ≤ Cv := by
    have hv_ae : gv =ᵐ[volume] fun x ↦ |V k t β x + embVal ψ x| :=
      (embVal_add_ae (VD1p0 k t β) ψ).and (embVal_VD1p0_ae (k := k) ht0 hβ) |>.mono
        fun x ⟨hx1, hx2⟩ ↦ by dsimp only [gv, v]; rw [hx1]; dsimp only; rw [hx2]
    have hle_pt : ∀ x, |V k t β x + embVal ψ x| ≤ V k t β x + gψ x := fun x ↦
      (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (V_nonneg (k := k) ht0.le hβ x)])
    have hm_sum : MemLp (fun x ↦ V k t β x + gψ x) 6 volume :=
      (memLp_V (k := k) ht0 hβ).add hgψ_m
    have he1 : eLpNorm gv 6 volume ≤ eLpNorm (fun x ↦ V k t β x + gψ x) 6 volume :=
      eLpNorm_mono_ae hgv_m.aestronglyMeasurable (hv_ae.mono fun x hx ↦ by
        rw [hx, Real.norm_of_nonneg (abs_nonneg _),
          Real.norm_of_nonneg (add_nonneg (V_nonneg (k := k) ht0.le hβ x) (abs_nonneg _))]
        exact hle_pt x)
    have htr := ENNReal.toReal_mono hm_sum.eLpNorm_ne_top he1
    have h2 := eLpNorm_six_add_toReal_le (memLp_V (k := k) ht0 hβ) hgψ_m
      (eLpNorm_six_V_toReal_le (k := k) ht0 hβ) hgψ_n
    dsimp only [Cv]
    nlinarith only [htr, h2, hS.le, hR_lt1.le]
  have i_uv := integral_six_L6_toReal_le_m3 hgu_m hgu_m hgu_m hgv_m hgv_m hgv_m
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have i_uψ := integral_six_L6_toReal_le_m3 hgu_m hgu_m hgu_m hgψ_m hgψ_m hgψ_m
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have i_φv := integral_six_L6_toReal_le_m3 hgφ_m hgφ_m hgφ_m hgv_m hgv_m hgv_m
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have i_φψ := integral_six_L6_toReal_le_m3 hgφ_m hgφ_m hgφ_m hgψ_m hgψ_m hgψ_m
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have hUV_int : Integrable (fun x ↦ U x ^ 3 * V k t β x ^ 3) volume := by
    have hUm : MemLp U 6 volume := (memLp_embVal U_D1p0).ae_eq embVal_U_D1p0_ae
    have hVm := memLp_V (k := k) ht0 hβ
    exact (integral_six_L6_toReal_le_m3 hUm hUm hUm hVm hVm hVm
      U_nonneg U_nonneg U_nonneg
      (V_nonneg ht0.le hβ) (V_nonneg ht0.le hβ) (V_nonneg ht0.le hβ)).1.congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hUV_upper : ∫ x, U x ^ 3 * V k t β x ^ 3 ≤
      16 * (Cu ^ 3 + Cv ^ 3 + S ^ 3) * S ^ 3 * R ^ 3 := by
    let dom := fun x ↦
      16 * (gu x * gu x * gu x * gv x * gv x * gv x) +
      16 * (gu x * gu x * gu x * gψ x * gψ x * gψ x) +
      16 * (gφ x * gφ x * gφ x * gv x * gv x * gv x) +
      16 * (gφ x * gφ x * gφ x * gψ x * gψ x * gψ x)
    have hdom_int : Integrable dom volume :=
      (((i_uv.1.const_mul 16).add (i_uψ.1.const_mul 16)).add (i_φv.1.const_mul 16)).add
        (i_φψ.1.const_mul 16)
    have hpt : ∀ᵐ x ∂volume, U x ^ 3 * V k t β x ^ 3 ≤ dom x := by
      filter_upwards [hu_nn, hv_nn, embVal_add_ae U_D1p0 φ, embVal_U_D1p0_ae,
        embVal_add_ae (VD1p0 k t β) ψ, embVal_VD1p0_ae ht0 hβ] with
        x hux hvx hu_add hUx hv_add hVx
      have hU_le : U x ≤ gu x + gφ x := by
        have hsub : U x = embVal u x - embVal φ x := by linarith only [hu_add, hUx]
        rw [hsub, show gu x = embVal u x from abs_of_nonneg hux]
        linarith only [neg_abs_le (embVal φ x)]
      have hV_le : V k t β x ≤ gv x + gψ x := by
        have hsub : V k t β x = embVal v x - embVal ψ x := by linarith only [hv_add, hVx]
        rw [hsub, show gv x = embVal v x from abs_of_nonneg hvx]
        linarith only [neg_abs_le (embVal ψ x)]
      have hcube (x₁ x₂ : ℝ) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) :
          (x₁ + x₂) ^ 3 ≤ 4 * (x₁ ^ 3 + x₂ ^ 3) := by
        have h0 : 0 ≤ (x₁ - x₂) ^ 2 * (x₁ + x₂) := mul_nonneg (sq_nonneg _) (by positivity)
        nlinarith only [h0]
      have hU3 : U x ^ 3 ≤ 4 * (gu x ^ 3 + gφ x ^ 3) :=
        (pow_le_pow_left₀ (U_nonneg x) hU_le 3).trans (hcube _ _ (abs_nonneg _) (abs_nonneg _))
      have hV3 : V k t β x ^ 3 ≤ 4 * (gv x ^ 3 + gψ x ^ 3) :=
        (pow_le_pow_left₀ (V_nonneg ht0.le hβ x) hV_le 3).trans
          (hcube _ _ (abs_nonneg _) (abs_nonneg _))
      calc U x ^ 3 * V k t β x ^ 3
          ≤ (4 * (gu x ^ 3 + gφ x ^ 3)) * (4 * (gv x ^ 3 + gψ x ^ 3)) :=
            mul_le_mul hU3 hV3 (pow_nonneg (V_nonneg ht0.le hβ x) 3) (by positivity)
        _ = dom x := by dsimp only [dom]; ring
    have hint_uv_zero' : ∫ x, gu x * gu x * gu x * gv x * gv x * gv x = 0 := by
      rw [← hint_uv0]
      refine integral_congr_ae ?_
      filter_upwards [hu_nn, hv_nn] with x hux hvx
      dsimp only [gu, gv]
      rw [abs_of_nonneg hux, abs_of_nonneg hvx]; ring
    refine (integral_mono_ae hUV_int hdom_int hpt).trans ?_
    dsimp only [dom]
    have ha12 := integrable_add_pt_er (i_uv.1.const_mul 16) (i_uψ.1.const_mul 16)
    have ha123 := integrable_add_pt_er ha12 (i_φv.1.const_mul 16)
    rw [integral_add ha123 (i_φψ.1.const_mul 16),
      integral_add ha12 (i_φv.1.const_mul 16),
      integral_add (i_uv.1.const_mul 16) (i_uψ.1.const_mul 16),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hint_uv_zero', mul_zero, zero_add]
    have b1 : ∫ x, gu x * gu x * gu x * gψ x * gψ x * gψ x ≤ Cu ^ 3 * S ^ 3 * R ^ 3 :=
      (i_uψ.2.trans (by gcongr : _ ≤ Cu * Cu * Cu * (S * R) * (S * R) * (S * R))).trans_eq
        (by ring)
    have b2 : ∫ x, gφ x * gφ x * gφ x * gv x * gv x * gv x ≤ Cv ^ 3 * S ^ 3 * R ^ 3 :=
      (i_φv.2.trans (by gcongr : _ ≤ (S * R) * (S * R) * (S * R) * Cv * Cv * Cv)).trans_eq
        (by ring)
    have b3 : ∫ x, gφ x * gφ x * gφ x * gψ x * gψ x * gψ x ≤ S ^ 3 * S ^ 3 * R ^ 3 := by
      have hR6 : R ^ 6 ≤ R ^ 3 := by
        have hR0 : 0 ≤ R := by dsimp only [R]; positivity
        have hR3 : R ^ 3 ≤ 1 := pow_le_one₀ hR0 hR_lt1.le
        calc R ^ 6 = R ^ 3 * R ^ 3 := by ring
          _ ≤ 1 * R ^ 3 := mul_le_mul_of_nonneg_right hR3 (pow_nonneg hR0 3)
          _ = R ^ 3 := one_mul _
      have h0 := (i_φψ.2.trans (by gcongr :
        _ ≤ (S * R) * (S * R) * (S * R) * (S * R) * (S * R) * (S * R))).trans_eq
        (by ring : (S * R) * (S * R) * (S * R) * (S * R) * (S * R) * (S * R) =
          S ^ 6 * R ^ 6)
      exact h0.trans ((mul_le_mul_of_nonneg_left hR6 (by positivity)).trans_eq (by ring))
    linarith only [b1, b2, b3]
  have hR_cube : R ^ 3 ≤ (2 * D) ^ 3 * deltaBeta β ^ (3 / 2 : ℝ) := by
    have h1β : 1 < |β| := one_lt_abs_of_lt_neg_sqrt_two hβ
    have hR_le : R ≤ 2 * D * Real.sqrt (deltaBeta β) := by
      calc R = D * deltaBeta β * (1 + |β|) := rfl
        _ ≤ D * deltaBeta β * (2 * |β|) := by gcongr; linarith
        _ = 2 * D * (deltaBeta β * |β|) := by ring
        _ = 2 * D * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by
            rw [deltaBeta_mul_abs_eq hβ]
        _ ≤ 2 * D * Real.sqrt (deltaBeta β) :=
            mul_le_mul_of_nonneg_left
              (div_le_self (Real.sqrt_nonneg _) (by linarith)) (by positivity)
    have hsqrt_3 : Real.sqrt (deltaBeta β) ^ 3 = deltaBeta β ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hδ.le]
      norm_num
    calc R ^ 3 ≤ (2 * D * Real.sqrt (deltaBeta β)) ^ 3 :=
          pow_le_pow_left₀ (by dsimp only [R]; positivity) hR_le 3
      _ = (2 * D) ^ 3 * Real.sqrt (deltaBeta β) ^ 3 := by ring
      _ = (2 * D) ^ 3 * deltaBeta β ^ (3 / 2 : ℝ) := by rw [hsqrt_3]
  have hUV_hi : ∫ x, U x ^ 3 * V k t β x ^ 3 ≤ K_err * deltaBeta β ^ (3 / 2 : ℝ) := by
    refine hUV_upper.trans ?_
    dsimp only [K_err]
    calc 16 * (Cu ^ 3 + Cv ^ 3 + S ^ 3) * S ^ 3 * R ^ 3
        ≤ 16 * (Cu ^ 3 + Cv ^ 3 + S ^ 3) * S ^ 3 *
            ((2 * D) ^ 3 * deltaBeta β ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hR_cube (by dsimp only [Cu, Cv]; positivity)
      _ = _ := by ring
  have hUV_asymp := (abs_le.mp (h_UV (hβ_le.trans (min_le_left _ _)) ht)).1
  have ha_le_t : a ^ (3 / 2 : ℝ) * deltaBeta β ^ (3 / 2 : ℝ) ≤
      (t * deltaBeta β) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow ha.le hδ.le]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right ht.1 hδ.le) (by norm_num)
  have hUV_lo : (3 * c2Const k * a ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| - C_UV) *
      deltaBeta β ^ (3 / 2 : ℝ) ≤ ∫ x, U x ^ 3 * V k t β x ^ 3 := by
    have h1 : 3 * c2Const k * a ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| *
          deltaBeta β ^ (3 / 2 : ℝ) ≤
        3 * c2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| := by
      calc 3 * c2Const k * a ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| *
              deltaBeta β ^ (3 / 2 : ℝ)
          = 3 * c2Const k * |Real.log (deltaBeta β)| *
              (a ^ (3 / 2 : ℝ) * deltaBeta β ^ (3 / 2 : ℝ)) := by ring
        _ ≤ 3 * c2Const k * |Real.log (deltaBeta β)| *
              (t * deltaBeta β) ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left ha_le_t (by positivity)
        _ = 3 * c2Const k * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| := by ring
    linarith only [hUV_asymp, h1]
  have hδ32_pos : 0 < deltaBeta β ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hineq := le_of_mul_le_mul_right (hUV_lo.trans hUV_hi) hδ32_pos
  have hlog_gt := hB_log β (hβ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hlog_mul := (div_lt_iff₀ (by positivity : 0 < 3 * c2Const k * a ^ (3 / 2 : ℝ))).mp hlog_gt
  linarith only [hineq, hlog_mul]

/-! ### 3. `\ref{P.reduction3}` L1657 vs L1732: Refutation of `O(δ_β² (1 + |β|)²)` Remainder -/

private lemma xi_eq_of_mul_deltaBeta_eq (k : ℕ) {t₁ β₁ t₂ β₂ : ℝ}
    (heq : t₁ * deltaBeta β₁ = t₂ * deltaBeta β₂) :
    xi k t₁ β₁ = xi k t₂ β₂ := by
  funext j
  have hsq : t₁ ^ 2 * deltaBeta β₁ ^ 2 = t₂ ^ 2 * deltaBeta β₂ ^ 2 := by
    calc t₁ ^ 2 * deltaBeta β₁ ^ 2 = (t₁ * deltaBeta β₁) ^ 2 := by ring
      _ = (t₂ * deltaBeta β₂) ^ 2 := by rw [heq]
      _ = t₂ ^ 2 * deltaBeta β₂ ^ 2 := by ring
  rw [xi_eq_rScale_smul_eDir, xi_eq_rScale_smul_eDir, rScale_def, rScale_def, hsq]

private lemma V_and_Zkt_eq_of_mul_deltaBeta_eq (k : ℕ) {t₁ β₁ t₂ β₂ : ℝ}
    (heq : t₁ * deltaBeta β₁ = t₂ * deltaBeta β₂) :
    V k t₁ β₁ = V k t₂ β₂ ∧ Zkt k t₁ β₁ = Zkt k t₂ β₂ := by
  have hxi := xi_eq_of_mul_deltaBeta_eq k heq
  constructor <;> funext x
  · rw [V_def, V_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Utj_def, Utj_def, heq, hxi]
  · rw [Zkt_def, Zkt_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Z0tj_def, Z0tj_def, heq, hxi]

/-- Counterexample to the stated `O(δ_β² (1 + |β|)²)` remainder bound in Proposition
`\ref{P.reduction3}` (`arXiv:2411.07951`, L1657 vs L1732) at `m = 3, k = 2, α = 0, a = 1, b = 2`:
no Lyapunov–Schmidt family `(φSol, ψSol)` in the `O(δ_β (1 + |β|))` ball satisfies
`\tilde{\mathtt{c}}(t) = -\tilde{\mathtt{c}}_1 t δ_β -
\tilde{\mathtt{c}}_2 β (t δ_β)^{3/2} |log δ_β| + θ_{3,β}(t)` with
`|θ_{3,β}(t)| ≤ C δ_β² (1 + |β|)²` uniformly on `t ∈ [1, 2]`. -/
theorem errata_P_reduction3_remainder :
    ¬ ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∃ (φSol ψSol : ℝ → ℝ → DotH1) (θ3 : ℝ → ℝ → ℝ),
        ∀ {β : ℝ}, β ≤ βstar → ∀ t ∈ Icc (1 : ℝ) 2,
          ψSol β t ∈ KktPerp 2 t β ∧
          ‖φSol β t‖ + ‖ψSol β t‖ ≤ C * deltaBeta β * (1 + |β|) ∧
          tildeCProj 3 2 0 β φSol ψSol t =
            -tildeC1Const 2 * t * deltaBeta β -
              tildeC2Const 2 * β * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)| +
              θ3 β t ∧
          |θ3 β t| ≤ C * deltaBeta β ^ 2 * (1 + |β|) ^ 2 := by
  rintro ⟨βstar, hβstar, C, hC, φSol, ψSol, θ3, h_assm⟩
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hab : (1 : ℝ) < 2 := one_lt_two
  obtain ⟨β_proj, hβ_proj_le, C_proj, hCproj, h_proj⟩ :=
    abs_tildeCProj_add_I1_add_I2_add_I3_le (m := 3) (k := 2) (by omega) (by omega) 0
      hC ha hab φSol ψSol hβstar
      (fun hβ t ht ↦ (h_assm hβ t ht).1)
      (fun hβ t ht ↦ (h_assm hβ t ht).2.1)
  obtain ⟨β_I1, hβ_I1, C_I1, hCI1, h_I1⟩ :=
    integral_V_pow_five_sub_sum_mul_Zkt_sub_le 2 (by omega) ha hab
  let β₀ : ℝ := min β_proj β_I1
  have hβ₀_lt : β₀ < -Real.sqrt 2 :=
    lt_of_le_of_lt ((min_le_left _ _).trans hβ_proj_le) hβstar
  let K : ℝ := 4 * (C_proj + C) + C_I1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let J (t β : ℝ) : ℝ := ∫ x, U x ^ 3 * V 2 t β x ^ 2 * Zkt 2 t β x
  have hJ_bd : ∀ {β : ℝ}, β ≤ β₀ → ∀ t ∈ Icc (1 : ℝ) 2,
      |J t β - tildeC2Const 2 * (t * deltaBeta β) ^ (3 / 2 : ℝ) * (|Real.log (deltaBeta β)|)| ≤
        K * (deltaBeta β ^ (3 / 2 : ℝ) / |Real.log (deltaBeta β)|) := fun {β} hβ_le t ht ↦ by
    have hβ_p : β ≤ β_proj := hβ_le.trans (min_le_left _ _)
    have hβ_s : β ≤ βstar := hβ_p.trans hβ_proj_le
    have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_s hβstar
    have hβ_neg : β < 0 := hβ.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
    have hδ := deltaBeta_pos hβ
    have hlog2 := two_lt_abs_log_deltaBeta hβ
    have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith
    have h1β : 1 < |β| := one_lt_abs_of_lt_neg_sqrt_two hβ
    obtain ⟨_, _, hc_eq, hθ_bd⟩ := h_assm hβ_s t ht
    have bp := h_proj hβ_p t ht
    simp only [zero_mul, Finset.sum_const_zero, add_zero] at bp
    have bi1 := h_I1 (hβ_le.trans (min_le_right _ _)) ht
    let I1 := ∫ x, (V 2 t β x ^ 5 - ∑ j : Fin 2, Utj 2 t β j x ^ 5) * Zkt 2 t β x
    have h_id : β * (J t β -
        tildeC2Const 2 * (t * deltaBeta β) ^ (3 / 2 : ℝ) * |Real.log (deltaBeta β)|) =
        (tildeCProj 3 2 0 β φSol ψSol t + (I1 + β * J t β)) -
          (I1 - tildeC1Const 2 * t * deltaBeta β) - θ3 β t := by
      dsimp only [I1, J]; linear_combination -hc_eq
    have h_tri : |β * (J t β -
        tildeC2Const 2 * (t * deltaBeta β) ^ (3 / 2 : ℝ) * (|Real.log (deltaBeta β)|))| ≤
        (C_proj + C) * deltaBeta β ^ 2 * (1 + |β|) ^ 2 + C_I1 * deltaBeta β ^ 2 := by
      rw [h_id]
      have h1 := ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
        (add_le_add (add_le_add bp bi1) hθ_bd)
      linarith only [h1]
    have h_1b : (1 + |β|) ^ 2 ≤ 4 * |β| ^ 2 := by nlinarith only [h1β]
    have h_d2 : deltaBeta β ^ 2 ≤ deltaBeta β ^ 2 * |β| ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [h1β])
    have h_rhs : (C_proj + C) * deltaBeta β ^ 2 * (1 + |β|) ^ 2 + C_I1 * deltaBeta β ^ 2 ≤
        K * (deltaBeta β ^ 2 * |β| ^ 2) := by
      have h1 : (C_proj + C) * deltaBeta β ^ 2 * (1 + |β|) ^ 2 ≤
          (C_proj + C) * deltaBeta β ^ 2 * (4 * |β| ^ 2) :=
        mul_le_mul_of_nonneg_left h_1b (by positivity)
      have h2 : C_I1 * deltaBeta β ^ 2 ≤ C_I1 * (deltaBeta β ^ 2 * |β| ^ 2) :=
        mul_le_mul_of_nonneg_left h_d2 hCI1.le
      exact (add_le_add h1 h2).trans_eq (by dsimp only [K]; ring)
    have h_bal_mul : |β|⁻¹ * (deltaBeta β ^ 2 * |β| ^ 2) =
        deltaBeta β ^ (3 / 2 : ℝ) / |Real.log (deltaBeta β)| := by
      have habs_pos : 0 < |β| := abs_pos.mpr hβ_neg.ne
      have hd_32 : deltaBeta β ^ (3 / 2 : ℝ) = deltaBeta β * Real.sqrt (deltaBeta β) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hδ, Real.rpow_one,
          Real.sqrt_eq_rpow]
      calc |β|⁻¹ * (deltaBeta β ^ 2 * |β| ^ 2)
          = deltaBeta β * (deltaBeta β * |β|) := by field_simp [habs_pos.ne']
        _ = deltaBeta β * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by
            rw [deltaBeta_mul_abs_eq hβ]
        _ = deltaBeta β ^ (3 / 2 : ℝ) / |Real.log (deltaBeta β)| := by rw [hd_32]; ring
    have habs_pos : 0 < |β| := abs_pos.mpr hβ_neg.ne
    rw [abs_mul] at h_tri
    calc |J t β - tildeC2Const 2 * (t * deltaBeta β) ^ (3 / 2 : ℝ) * (|Real.log (deltaBeta β)|)|
        = |β|⁻¹ * (|β| * |J t β -
            tildeC2Const 2 * (t * deltaBeta β) ^ (3 / 2 : ℝ) * (|Real.log (deltaBeta β)|)|) := by
          rw [← mul_assoc, inv_mul_cancel₀ habs_pos.ne', one_mul]
      _ ≤ |β|⁻¹ * (K * (deltaBeta β ^ 2 * |β| ^ 2)) :=
          mul_le_mul_of_nonneg_left (h_tri.trans h_rhs) (inv_nonneg.mpr habs_pos.le)
      _ = K * (|β|⁻¹ * (deltaBeta β ^ 2 * |β| ^ 2)) := by ring
      _ = K * (deltaBeta β ^ (3 / 2 : ℝ) / |Real.log (deltaBeta β)|) := by rw [h_bal_mul]
  have htc2_pos : 0 < tildeC2Const 2 := by
    rw [tildeC2Const_eq]; have := c2Const_pos (by omega : 2 ≤ 2); positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let γ0 : ℝ := tildeC2Const 2 * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.log 2
  have hγ0_pos : 0 < γ0 := by dsimp only [γ0]; positivity
  let M_log : ℝ := 4 * K * (1 + (2 : ℝ) ^ (3 / 2 : ℝ)) / γ0 + Real.log 2 + 4
  have h_prod_lim : Tendsto
      (fun β ↦ Real.sqrt (2 * deltaBeta β) * |Real.log (2 * deltaBeta β)|) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨B₁, hB₁⟩ := Filter.eventually_atBot.mp
      ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (1 / 4) (by norm_num))
    rw [Filter.eventually_atBot]
    refine ⟨min B₁ (min (-Real.sqrt 2 - 1) (-(2 * Real.sqrt 2 / ε) - 1)), fun β hβ_le ↦ ?_⟩
    have hβ : β < -Real.sqrt 2 :=
      lt_of_le_of_lt (hβ_le.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
    have hβ_neg : β < 0 := hβ.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
    have hβ_ε : 2 * Real.sqrt 2 / ε < -β := by
      have := hβ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have hδ := deltaBeta_pos hβ
    have hδ4 := hB₁ β (hβ_le.trans (min_le_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hδ4
    have hlog_neg : Real.log (2 * deltaBeta β) < 0 :=
      Real.log_neg (by positivity) (by linarith)
    have h_abs_le : |Real.log (2 * deltaBeta β)| ≤ |Real.log (deltaBeta β)| := by
      rw [abs_of_neg hlog_neg, Real.log_mul two_pos.ne' hδ.ne',
        abs_log_deltaBeta_eq_neg_log hβ]
      linarith [hlog2_pos]
    have h_prod_le : Real.sqrt (2 * deltaBeta β) * |Real.log (2 * deltaBeta β)| ≤
        Real.sqrt 2 * (-β)⁻¹ := by
      calc Real.sqrt (2 * deltaBeta β) * |Real.log (2 * deltaBeta β)|
          = Real.sqrt 2 * (Real.sqrt (deltaBeta β) * |Real.log (2 * deltaBeta β)|) := by
            rw [Real.sqrt_mul two_pos.le, mul_assoc]
        _ ≤ Real.sqrt 2 * (Real.sqrt (deltaBeta β) * |Real.log (deltaBeta β)|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h_abs_le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 * (-1 / β) := by rw [sqrt_deltaBeta_mul_abs_log hβ]
        _ = Real.sqrt 2 * (-β)⁻¹ := by ring
    have h_div_lt : Real.sqrt 2 * (-β)⁻¹ < ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (neg_pos.mpr hβ_neg)]
      have h1 := (div_lt_iff₀ hε).mp hβ_ε
      rw [mul_comm] at h1
      linarith [Real.sqrt_pos.mpr two_pos]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact h_prod_le.trans_lt h_div_lt
  let η_req : ℝ := min (1 / (2 * Real.sqrt 2)) (1 / (|β₀| + 1))
  have hη_pos : 0 < η_req := lt_min (by positivity) (by positivity)
  obtain ⟨B_fin, hB_fin⟩ := Filter.eventually_atBot.mp
    ((((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (Real.exp (-2) / 4) (by positivity)).and
      ((Metric.tendsto_nhds.mp h_prod_lim) η_req hη_pos)).and
      ((tendsto_abs_log_deltaBeta_atBot.eventually_gt_atTop M_log).and
        (eventually_le_atBot β₀)))
  let β₁ : ℝ := B_fin - 1
  obtain ⟨⟨hδ_e2, hprod_η⟩, ⟨hlog_M, hβ₁_le⟩⟩ := hB_fin β₁ (by linarith)
  have hβ₁ : β₁ < -Real.sqrt 2 := lt_of_le_of_lt hβ₁_le hβ₀_lt
  let δ₁ := deltaBeta β₁
  have hδ₁ : 0 < δ₁ := deltaBeta_pos hβ₁
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ₁] at hδ_e2
  let δ₂ := 2 * δ₁
  have hδ₂_pos : 0 < δ₂ := by dsimp only [δ₂]; positivity
  have hδ₂_e2 : δ₂ < Real.exp (-2) := by dsimp only [δ₂]; linarith [Real.exp_pos (-2)]
  have hlog_δ₂_lt : Real.log δ₂ < -2 := by
    have := Real.log_lt_log hδ₂_pos hδ₂_e2; rwa [Real.log_exp] at this
  have h_prod2_pos : 0 < Real.sqrt δ₂ * |Real.log δ₂| :=
    mul_pos (Real.sqrt_pos.mpr hδ₂_pos) (abs_pos.mpr (by linarith))
  rw [Real.dist_eq, sub_zero, abs_of_pos h_prod2_pos] at hprod_η
  let β₂ : ℝ := -(Real.sqrt δ₂ * |Real.log δ₂|)⁻¹
  have hβ₂ : β₂ < -Real.sqrt 2 := by
    have h1 : Real.sqrt δ₂ * |Real.log δ₂| < 1 / (2 * Real.sqrt 2) :=
      hprod_η.trans_le (min_le_left _ _)
    rw [one_div] at h1
    have h2 : 2 * Real.sqrt 2 < (Real.sqrt δ₂ * |Real.log δ₂|)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) h_prod2_pos]; exact h1
    dsimp only [β₂]; linarith [Real.sqrt_pos.mpr two_pos]
  have hβ₂_le : β₂ ≤ β₀ := by
    have h1 : Real.sqrt δ₂ * |Real.log δ₂| < 1 / (|β₀| + 1) :=
      hprod_η.trans_le (min_le_right _ _)
    rw [one_div] at h1
    have h2 : |β₀| + 1 < (Real.sqrt δ₂ * |Real.log δ₂|)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) h_prod2_pos]; exact h1
    dsimp only [β₂]; linarith [neg_abs_le β₀]
  have hδ₂_eq : deltaBeta β₂ = δ₂ := by
    symm
    refine eq_deltaBeta_of_mem_Ioo hβ₂ ⟨hδ₂_pos, hδ₂_e2⟩ ?_
    dsimp only [β₂]
    field_simp [h_prod2_pos.ne']
  have hscale : 2 * deltaBeta β₁ = 1 * deltaBeta β₂ := by rw [hδ₂_eq, one_mul]
  obtain ⟨hV_eq, hZ_eq⟩ := V_and_Zkt_eq_of_mul_deltaBeta_eq 2 hscale
  have hJ_eq : J 2 β₁ = J 1 β₂ := by dsimp only [J]; rw [hV_eq, hZ_eq]
  have b_1 := hJ_bd hβ₁_le 2 ⟨by norm_num, le_rfl⟩
  have b_2 := hJ_bd hβ₂_le 1 ⟨le_rfl, by norm_num⟩
  rw [← hJ_eq, hδ₂_eq, one_mul] at b_2
  have hlog_diff : |Real.log δ₁| - |Real.log δ₂| = Real.log 2 := by
    rw [abs_log_deltaBeta_eq_neg_log hβ₁, abs_of_neg (by linarith : Real.log δ₂ < 0)]
    dsimp only [δ₂]
    rw [Real.log_mul two_pos.ne' hδ₁.ne']; ring
  have h_lhs_eq : (tildeC2Const 2 * (2 * δ₁) ^ (3 / 2 : ℝ) * |Real.log δ₁| - J 2 β₁) +
      (J 2 β₁ - tildeC2Const 2 * δ₂ ^ (3 / 2 : ℝ) * |Real.log δ₂|) =
      γ0 * δ₁ ^ (3 / 2 : ℝ) := by
    have hmul_rpow : (2 * δ₁) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * δ₁ ^ (3 / 2 : ℝ) :=
      Real.mul_rpow two_pos.le hδ₁.le
    dsimp only [δ₂, γ0]
    calc (tildeC2Const 2 * (2 * δ₁) ^ (3 / 2 : ℝ) * |Real.log δ₁| - J 2 β₁) +
          (J 2 β₁ - tildeC2Const 2 * (2 * δ₁) ^ (3 / 2 : ℝ) * |Real.log (2 * δ₁)|)
        = tildeC2Const 2 * (2 * δ₁) ^ (3 / 2 : ℝ) *
            (|Real.log δ₁| - |Real.log (2 * δ₁)|) := by ring
      _ = tildeC2Const 2 * ((2 : ℝ) ^ (3 / 2 : ℝ) * δ₁ ^ (3 / 2 : ℝ)) * Real.log 2 := by
          dsimp only [δ₂] at hlog_diff
          rw [hmul_rpow, hlog_diff]
      _ = tildeC2Const 2 * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.log 2 * δ₁ ^ (3 / 2 : ℝ) := by ring
  have h_tri : γ0 * δ₁ ^ (3 / 2 : ℝ) ≤
      K * (δ₁ ^ (3 / 2 : ℝ) / |Real.log δ₁|) + K * (δ₂ ^ (3 / 2 : ℝ) / |Real.log δ₂|) := by
    have b_1' : |tildeC2Const 2 * (2 * δ₁) ^ (3 / 2 : ℝ) * |Real.log δ₁| - J 2 β₁| ≤
        K * (δ₁ ^ (3 / 2 : ℝ) / |Real.log δ₁|) := by rw [abs_sub_comm]; exact b_1
    have h0 := (abs_add_le _ _).trans (add_le_add b_1' b_2)
    rw [h_lhs_eq, abs_of_pos (mul_pos hγ0_pos (Real.rpow_pos_of_pos hδ₁ _))] at h0
    exact h0
  have hδ₁_32_pos : 0 < δ₁ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hδ₁ _
  have hlog2_ge : |Real.log δ₁| - Real.log 2 = |Real.log δ₂| := by linarith
  have hlog2_pos_abs : 0 < |Real.log δ₂| := abs_pos.mpr (by linarith)
  have hlog2_gt : 4 * K * (1 + (2 : ℝ) ^ (3 / 2 : ℝ)) / γ0 < |Real.log δ₂| := by
    dsimp only [M_log] at hlog_M; linarith
  have h_div_bound : K * (δ₁ ^ (3 / 2 : ℝ) / |Real.log δ₁|) +
      K * (δ₂ ^ (3 / 2 : ℝ) / |Real.log δ₂|) ≤
      (K * (1 + (2 : ℝ) ^ (3 / 2 : ℝ)) / |Real.log δ₂|) * δ₁ ^ (3 / 2 : ℝ) := by
    have h1 : 1 / |Real.log δ₁| ≤ 1 / |Real.log δ₂| :=
      one_div_le_one_div_of_le hlog2_pos_abs (by linarith)
    have h2 : δ₂ ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * δ₁ ^ (3 / 2 : ℝ) :=
      Real.mul_rpow two_pos.le hδ₁.le
    calc K * (δ₁ ^ (3 / 2 : ℝ) / |Real.log δ₁|) + K * (δ₂ ^ (3 / 2 : ℝ) / |Real.log δ₂|)
        = K * δ₁ ^ (3 / 2 : ℝ) * (1 / |Real.log δ₁|) +
            K * (2 : ℝ) ^ (3 / 2 : ℝ) * δ₁ ^ (3 / 2 : ℝ) * (1 / |Real.log δ₂|) := by
          rw [h2]; ring
      _ ≤ K * δ₁ ^ (3 / 2 : ℝ) * (1 / |Real.log δ₂|) +
            K * (2 : ℝ) ^ (3 / 2 : ℝ) * δ₁ ^ (3 / 2 : ℝ) * (1 / |Real.log δ₂|) := by
          gcongr
      _ = (K * (1 + (2 : ℝ) ^ (3 / 2 : ℝ)) / |Real.log δ₂|) * δ₁ ^ (3 / 2 : ℝ) := by ring
  have h_cancel := le_of_mul_le_mul_right (h_tri.trans h_div_bound) hδ₁_32_pos
  have h_lt_quarter : K * (1 + (2 : ℝ) ^ (3 / 2 : ℝ)) / |Real.log δ₂| < γ0 / 4 := by
    rw [div_lt_iff₀ hlog2_pos_abs]
    have h1 := (div_lt_iff₀ hγ0_pos).mp hlog2_gt
    have h2 : γ0 / 4 * |Real.log δ₂| = (|Real.log δ₂| * γ0) / 4 := by ring
    have h3 : 4 * (K * (1 + (2 : ℝ) ^ (3 / 2 : ℝ))) = 4 * K * (1 + (2 : ℝ) ^ (3 / 2 : ℝ)) := by
      ring
    linarith only [h1, h2, h3]
  linarith only [h_cancel, h_lt_quarter, hγ0_pos]

end Papers.arxiv_2411_07951
